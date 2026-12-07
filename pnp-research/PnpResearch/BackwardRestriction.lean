import PnpResearch.SelectedWires

/-! Read the output backward at a given base. A forcing input of AND or OR
is sufficient by itself. When both inputs force the output take the first.
List membership represents demand, so repeated occurrences cost one row
when taking complements in the truth table. -/

namespace PnpResearch

def Gate.forcingArgs {m : Nat} (g : Gate m) (base : Assignment m) : List (Fin m) :=
  match g with
  | .const _ => []
  | .neg i => [i]
  | .conj i j => if !base i then [i] else if !base j then [j] else [i,j]
  | .disj i j => if base i then [i] else if base j then [j] else [i,j]

theorem Gate.forcingArgs_sound {m : Nat} (g : Gate m) (base x : Assignment m)
    (h : ∀ i ∈ g.forcingArgs base, x i = base i) : g.eval x = g.eval base := by
  cases g with
  | const => rfl
  | neg i => simp [Gate.eval, h i (by simp [forcingArgs])]
  | conj i j | disj i j =>
    cases bi : base i <;> cases bj : base j <;> simp [forcingArgs, bi, bj] at h <;>
      simp_all [Gate.eval]

namespace Circuit

private def oldInputs {m : Nat} (required : List (Fin (m+1))) : List (Fin m) :=
  required.filterMap (Fin.cases none some)

private theorem mem_oldInputs {m : Nat} {required : List (Fin (m+1))} {i : Fin m}
    (h : i.succ ∈ required) : i ∈ oldInputs required :=
  List.mem_filterMap.mpr ⟨i.succ, h, rfl⟩

/-- The first list contains directly required inputs, the second absolute
IDs of required shared gates. Stop at such a gate and fix its base value.
Only gates demanded by the output are traced. -/
def backward {m : Nat} (D : Circuit m) (base : Assignment m) :
    List (Fin m) × List Nat :=
  match D with
  | .output i => ([i], [])
  | .gate g rest =>
    let (required, cuts) := rest.backward (extend (g.eval base) base)
    let older := oldInputs required
    if 0 ∈ required then
      if 1 < rest.uses 0 then (older, m :: cuts)
      else (g.forcingArgs base ++ older, cuts)
    else (older, cuts)

private theorem backward_sound_of_keep {m : Nat} (D : Circuit m) (base x : Assignment m)
    (keep : Nat → Bool) (hrows : ∀ i ∈ (D.backward base).1, x i = base i)
    (hkeep : ∀ j ∈ (D.backward base).2, keep j = true)
    (hobs : D.selectedAnswers keep x = D.selectedAnswers keep base) :
    D.eval x = D.eval base := by
  induction D with
  | output i => exact hrows i (by simp [backward])
  | @gate m g rest ih =>
    let u := extend (g.eval x) x
    let v := extend (g.eval base) base
    let req := (rest.backward v).1
    let cuts := (rest.backward v).2
    change rest.eval u = rest.eval v
    have obs : rest.selectedAnswers keep u = rest.selectedAnswers keep v := by
      simp only [selectedAnswers] at hobs
      split at hobs
      · exact (List.cons.inj hobs).2
      · exact hobs
    by_cases demand : 0 ∈ req
    · by_cases shared : 1 < rest.uses 0
      · have spec : (gate g rest).backward base = (oldInputs req, m :: cuts) := by
          simp [backward, req, cuts, v, demand, shared]
        rw [spec] at hrows hkeep
        have hm := hkeep m (by simp)
        have hg : g.eval x = g.eval base := by
          simp [selectedAnswers, shared, hm] at hobs
          exact hobs.1
        apply ih v u (fun i => Fin.cases (fun _ => hg) (fun j hj => hrows j (mem_oldInputs hj)) i)
          (fun j hj => hkeep j (List.mem_cons_of_mem _ hj)) obs
      · have spec : (gate g rest).backward base = (g.forcingArgs base ++ oldInputs req, cuts) := by
          simp [backward, req, cuts, v, demand, shared]
        rw [spec] at hrows hkeep
        have hg := g.forcingArgs_sound base x (fun i hi => hrows i (List.mem_append_left _ hi))
        exact ih v u (fun i => Fin.cases (fun _ => hg)
          (fun j hj => hrows j (List.mem_append_right _ (mem_oldInputs hj))) i) hkeep obs
    · have spec : (gate g rest).backward base = (oldInputs req, cuts) := by
        simp [backward, req, cuts, v, demand]
      rw [spec] at hrows hkeep
      exact ih v u (fun i => Fin.cases (fun h => False.elim (demand h))
        (fun j hj => hrows j (mem_oldInputs hj)) i) hkeep obs

/-- Agreement on the returned rows and the returned shared values forces
the actual output on every completion, with no inner complexity assumption. -/
theorem backward_sound {m : Nat} (D : Circuit m) (base x : Assignment m)
    (hrows : ∀ i ∈ (D.backward base).1, x i = base i)
    (hobs : D.selectedAnswers (fun j => decide (j ∈ (D.backward base).2)) x =
      D.selectedAnswers (fun j => decide (j ∈ (D.backward base).2)) base) :
    D.eval x = D.eval base :=
  backward_sound_of_keep D base x _ hrows (fun _ h => decide_eq_true h) hobs

/-- Fully expand the output and each kept shared wire to forcing inputs.
The rows so obtained certify their joint value without counting a fiber. -/
def forcingRows {m : Nat} (D : Circuit m) (keep : Nat → Bool) (base : Assignment m) :
    List (Fin m) :=
  match D with
  | .output i => [i]
  | .gate g rest =>
    let req := rest.forcingRows keep (extend (g.eval base) base)
    if 0 ∈ req ∨ (1 < rest.uses 0 ∧ keep m = true) then g.forcingArgs base ++ oldInputs req
    else oldInputs req

/-- The face rows chosen before cutting occur among the fully expanded
certificate rows. This lets the count charge their union only once. -/
theorem backward_rows_subset {m : Nat} (D : Circuit m) (keep : Nat → Bool) (base : Assignment m) :
    (D.backward base).1 ⊆ D.forcingRows keep base := by
  induction D with
  | output => exact fun _ h => h
  | @gate m g rest ih =>
    let v := extend (g.eval base) base
    let req := (rest.backward v).1
    let full := rest.forcingRows keep v
    have sub : req ⊆ full := ih v
    have older : oldInputs req ⊆ oldInputs full := by
      intro i hi
      obtain ⟨j, hj, he⟩ := List.mem_filterMap.mp hi
      exact List.mem_filterMap.mpr ⟨j, sub hj, he⟩
    intro i hi
    by_cases hot : 0 ∈ req
    · have includeGate : 0 ∈ full ∨ (1 < rest.uses 0 ∧ keep m = true) := Or.inl (sub hot)
      change i ∈ (if 0 ∈ full ∨ (1 < rest.uses 0 ∧ keep m = true) then _ else _)
      rw [ite_eq_left includeGate]
      by_cases shared : 1 < rest.uses 0
      · have ho : i ∈ oldInputs req := by simpa [backward, req, v, hot, shared] using hi
        exact List.mem_append_right _ (older ho)
      · have both : i ∈ g.forcingArgs base ++ oldInputs req := by
          simpa [backward, req, v, hot, shared] using hi
        exact List.mem_append.mpr ((List.mem_append.mp both).imp_right (fun h => older h))
    · have ho : i ∈ oldInputs req := by simpa [backward, req, v, hot] using hi
      change i ∈ (if 0 ∈ full ∨ (1 < rest.uses 0 ∧ keep m = true) then _ else _)
      split
      · exact List.mem_append_right _ (older ho)
      · exact older ho

theorem forcingRows_sound {m : Nat} (D : Circuit m) (keep : Nat → Bool) (base x : Assignment m)
    (hrows : ∀ i ∈ D.forcingRows keep base, x i = base i) :
    D.selectedBranch keep x = D.selectedBranch keep base := by
  induction D with
  | output i =>
    exact Prod.ext rfl (hrows i (by simp [forcingRows]))
  | @gate m g rest ih =>
    let u := extend (g.eval x) x
    let v := extend (g.eval base) base
    let req := rest.forcingRows keep v
    by_cases h : 0 ∈ req ∨ (1 < rest.uses 0 ∧ keep m = true)
    · have hs : (gate g rest).forcingRows keep base = g.forcingArgs base ++ oldInputs req := by
        exact ite_eq_left h
      rw [hs] at hrows
      have hg := g.forcingArgs_sound base x (fun i hi => hrows i (List.mem_append_left _ hi))
      have eq := ih v u (fun i => Fin.cases (fun _ => hg)
        (fun j hj => hrows j (List.mem_append_right _ (mem_oldInputs hj))) i)
      obtain ⟨ho, he⟩ := Prod.mk.inj eq
      apply Prod.ext
      · simp only [selectedBranch, selectedAnswers]
        split <;> simp_all [u,v]
      · exact he
    · have hs : (gate g rest).forcingRows keep base = oldInputs req := by
        exact ite_eq_right h
      rw [hs] at hrows
      have eq := ih v u (fun i => Fin.cases (fun h0 => False.elim (h (Or.inl h0)))
        (fun j hj => hrows j (mem_oldInputs hj)) i)
      obtain ⟨ho, he⟩ := Prod.mk.inj eq
      apply Prod.ext
      · simpa only [selectedBranch, selectedAnswers, ite_eq_right (fun hk => h (Or.inr hk))] using ho
      · exact he

end Circuit
end PnpResearch
