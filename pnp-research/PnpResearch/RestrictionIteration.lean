import PnpResearch.RestrictionTree

namespace PnpResearch.RestrictionIteration

/-- Independent draws represented as a multiset of histories, newest round first. -/
def histories (rounds : List σ) : Nat → List (List σ)
  | 0 => [[]]
  | i+1 => (histories rounds i).flatMap (fun h => rounds.map (fun r => r :: h))

theorem length_histories (rounds : List σ) (i : Nat) :
    (histories rounds i).length = rounds.length ^ i := by
  induction i with
  | zero => simp [histories]
  | succ i ih =>
    simp [histories, List.length_flatMap, List.map_const', List.sum_replicate_nat, ih, Nat.pow_succ]

theorem history_length {rounds : List σ} {i : Nat} {h : List σ}
    (hm : h ∈ histories rounds i) : h.length = i := by
  induction i generalizing h with
  | zero => simpa [histories] using hm
  | succ i ih =>
    obtain ⟨old, ho, hr⟩ := List.mem_flatMap.mp hm
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr
    simp [ih ho]

theorem history_subset {rounds : List σ} {i : Nat} {h : List σ}
    (hm : h ∈ histories rounds i) : h ⊆ rounds := by
  induction i generalizing h with
  | zero =>
    have e : h = [] := by simpa [histories] using hm
    simp [e]
  | succ i ih =>
    obtain ⟨old, ho, hh⟩ := List.mem_flatMap.mp hm
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hh
    intro s hs
    rcases List.mem_cons.mp hs with e | h
    · exact e ▸ hr
    · exact ih ho h

/-- Restrict the original table first by the oldest round. -/
def fillAt (fill : σ → Assignment w → Assignment w) :
    List σ → Assignment w → Assignment w
  | [], x => x
  | r :: old, x => fillAt fill old (fill r x)

def treeAt (choose : Nat → σ → RestrictionTree w → RestrictionTree w)
    (initial : RestrictionTree w) : List σ → RestrictionTree w
  | [] => initial
  | r :: old => choose old.length r (treeAt choose initial old)

def failures (fillers : List (Assignment w)) (t : RestrictionTree w) : Nat :=
  fillers.countP fun x => (t.eval x).isNone

/-- Finite form of the three conclusions of HHTT Lemma 5.6 at each permitted
round. The additive error is num/den under the specified filler distribution. -/
structure OneRound (rounds : List σ) (fillers : List (Assignment w))
    (fill : σ → Assignment w → Assignment w)
    (choose : Nat → σ → RestrictionTree w → RestrictionTree w)
    (depthBudget leafBudget : Nat → Nat) (steps num den : Nat) : Prop where
  bounded : ∀ i, i < steps → ∀ t : RestrictionTree w,
    t.depth ≤ depthBudget i → t.maxLeaves ≤ leafBudget i →
    ∀ r ∈ rounds, (choose i r t).depth ≤ depthBudget (i+1) ∧
      (choose i r t).maxLeaves ≤ leafBudget (i+1)
  sound : ∀ i, i < steps → ∀ t : RestrictionTree w,
    t.depth ≤ depthBudget i → t.maxLeaves ≤ leafBudget i →
    ∀ r ∈ rounds, ∀ x v, (choose i r t).eval x = some v → t.eval (fill r x) = some v
  error : ∀ i, i < steps → ∀ t : RestrictionTree w,
    t.depth ≤ depthBudget i → t.maxLeaves ≤ leafBudget i →
    (rounds.map (fun r => failures fillers (choose i r t))).sum * den ≤
      rounds.length * (failures fillers t * den + num * fillers.length)

variable {w : Nat} {rounds : List σ} {fillers : List (Assignment w)}
    {fill : σ → Assignment w → Assignment w}
    {choose : Nat → σ → RestrictionTree w → RestrictionTree w}
    {depthBudget leafBudget : Nat → Nat} {steps num den : Nat}

theorem iterate_sound
    (one : OneRound rounds fillers fill choose depthBudget leafBudget steps num den)
    (initial : RestrictionTree w) (hd : initial.depth ≤ depthBudget 0)
    (hl : initial.maxLeaves ≤ leafBudget 0) {i : Nat} (hi : i ≤ steps)
    {h : List σ} (hm : h ∈ histories rounds i) :
    (treeAt choose initial h).depth ≤ depthBudget i ∧
    (treeAt choose initial h).maxLeaves ≤ leafBudget i ∧
    ∀ x v, (treeAt choose initial h).eval x = some v →
      initial.eval (fillAt fill h x) = some v := by
  induction i generalizing h with
  | zero =>
    have e : h = [] := by simpa [histories] using hm
    subst h
    exact ⟨hd, hl, fun _ _ e => e⟩
  | succ i ih =>
    obtain ⟨old, ho, hr⟩ := List.mem_flatMap.mp hm
    obtain ⟨r, hmem, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hoD, hoL, hoSound⟩ := ih (by omega) ho
    have cap := one.bounded i (by omega) _ hoD hoL r hmem
    simp only [treeAt, history_length ho, fillAt]
    exact ⟨cap.1, cap.2, fun x v hv =>
      hoSound _ _ (one.sound i (by omega) _ hoD hoL r hmem x v hv)⟩

private theorem sum_map_flatMap (xs : List α) (f : α → List β) (g : β → Nat) :
    ((xs.flatMap f).map g).sum = (xs.map (fun x => ((f x).map g).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

private theorem aggregate (xs : List α) (next prev : α → Nat) (den copies price : Nat)
    (step : ∀ x ∈ xs, next x * den ≤ copies * (prev x * den + price)) :
    (xs.map next).sum * den ≤ copies * ((xs.map prev).sum * den + xs.length * price) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := step x (by simp)
    have ht := ih (fun y hy => step y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
      Nat.succ_mul, Nat.mul_add] at hx ht ⊢
    omega

/-- The mean uniform failure probability after independent rounds is at most
the initial failure probability plus i times the one-round additive error.
Each history may have a different tree. No per-history error bound is needed. -/
theorem iterate_error
    (one : OneRound rounds fillers fill choose depthBudget leafBudget steps num den)
    (initial : RestrictionTree w) (hd : initial.depth ≤ depthBudget 0)
    (hl : initial.maxLeaves ≤ leafBudget 0) {i : Nat} (hi : i ≤ steps) :
    ((histories rounds i).map (fun h => failures fillers (treeAt choose initial h))).sum * den ≤
      (histories rounds i).length * (failures fillers initial * den + i * (num * fillers.length)) := by
  induction i with
  | zero => simp [histories, treeAt]
  | succ i ih =>
    let cost := num * fillers.length
    let prev (h : List σ) := failures fillers (treeAt choose initial h)
    let next (h : List σ) :=
      (rounds.map (fun r => failures fillers (treeAt choose initial (r :: h)))).sum
    have accumulated := aggregate (histories rounds i) next prev den rounds.length cost (by
      intro h hm
      obtain ⟨hD, hL, _⟩ := iterate_sound one initial hd hl (show i ≤ steps by omega) hm
      simpa [next, prev, treeAt, history_length hm, cost] using
        one.error i (by omega) _ hD hL)
    have earlier := ih (by omega)
    change ((histories rounds i).map prev).sum * den ≤
      (histories rounds i).length * (failures fillers initial * den + i * cost) at earlier
    have total := Nat.mul_le_mul_left rounds.length
      (Nat.add_le_add_right earlier ((histories rounds i).length * cost))
    have bound := Nat.le_trans accumulated total
    have atNext :
        ((histories rounds (i+1)).map (fun h => failures fillers (treeAt choose initial h))).sum =
        ((histories rounds i).map next).sum := by
      simp [histories, sum_map_flatMap, List.map_map, Function.comp_def, next]
    rw [atNext, length_histories, Nat.pow_succ]
    rw [length_histories] at bound
    simpa only [cost, Nat.succ_mul, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm,
      Nat.mul_assoc, Nat.add_assoc] using bound

end PnpResearch.RestrictionIteration
