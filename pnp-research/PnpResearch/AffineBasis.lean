import PnpResearch.Circuits

/-! Each free truth-table row contributes a column of bits to the observed
parities. A greedy column basis identifies the coordinates needed to
correct any reachable syndrome after arbitrarily fixing all other rows. -/

namespace PnpResearch

/-- The vector of parities contributed by the selected rows. -/
def columnSum {m k : Nat} (col : Fin m → Assignment k) :
    List (Fin m) → Assignment m → Assignment k
  | [], _, _ => false
  | i :: rows, bits, j => (bits i && col i j) ^^ columnSum col rows bits j

theorem columnSum_congr {m k : Nat} (col : Fin m → Assignment k)
    (rows : List (Fin m)) {u v : Assignment m}
    (h : ∀ i ∈ rows, u i = v i) : columnSum col rows u = columnSum col rows v := by
  induction rows with
  | nil => rfl
  | cons i rows ih =>
    have htail := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
    funext j
    simp only [columnSum, h i (by simp), htail]

theorem columnSum_xor {m k : Nat} (col : Fin m → Assignment k)
    (rows : List (Fin m)) (u v : Assignment m) :
    columnSum col rows (fun i => u i ^^ v i) =
      (fun j => columnSum col rows u j ^^ columnSum col rows v j) := by
  induction rows with
  | nil => rfl
  | cons i rows ih =>
    funext j
    simp only [columnSum, ih]
    cases u i <;> cases v i <;> cases col i j <;>
      cases columnSum col rows u j <;> cases columnSum col rows v j <;> rfl

theorem columnSum_append {m k : Nat} (col : Fin m → Assignment k)
    (xs ys : List (Fin m)) (bits : Assignment m) :
    columnSum col (xs ++ ys) bits =
      (fun j => columnSum col xs bits j ^^ columnSum col ys bits j) := by
  induction xs with
  | nil => funext j; simp [columnSum]
  | cons i xs ih => funext j; simp [columnSum, ih]

theorem columnSum_perm {m k : Nat} (col : Fin m → Assignment k)
    {xs ys : List (Fin m)} (hp : xs.Perm ys) (bits : Assignment m) :
    columnSum col xs bits = columnSum col ys bits := by
  induction hp with
  | nil => rfl
  | cons i _ ih => funext j; simp only [columnSum, ih]
  | swap a b rest =>
    funext j
    simp only [columnSum]
    cases (bits a && col a j) <;> cases (bits b && col b j) <;>
      cases columnSum col rest bits j <;> rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem columnSum_zero {m k : Nat} (col : Fin m → Assignment k)
    (rows : List (Fin m)) : columnSum col rows (fun _ => false) = (fun _ => false) := by
  induction rows with
  | nil => rfl
  | cons i rows ih => funext j; simp [columnSum, ih]

/-- Keep a column precisely when earlier chosen pivots cannot generate it.
The first list contains pivots and the second contains all remaining rows. -/
noncomputable def splitColumns {m k : Nat} (col : Fin m → Assignment k) :
    List (Fin m) → List (Fin m) × List (Fin m)
  | [] => ([], [])
  | i :: rest => by
    classical
    let (pivots, others) := splitColumns col rest
    exact if ∃ u, columnSum col pivots u = col i then (pivots, i :: others)
      else (i :: pivots, others)

noncomputable def columnRank {m k : Nat} (col : Fin m → Assignment k) (rows : List (Fin m)) : Nat :=
  (splitColumns col rows).1.length

theorem splitColumns_perm {m k : Nat} (col : Fin m → Assignment k) (rows : List (Fin m)) :
    rows.Perm ((splitColumns col rows).1 ++ (splitColumns col rows).2) := by
  classical
  induction rows with
  | nil => exact .nil
  | cons i rows ih =>
    by_cases h : ∃ u, columnSum col (splitColumns col rows).1 u = col i
    · simpa [splitColumns, h] using (ih.cons i).trans List.perm_middle.symm
    · simpa [splitColumns, h] using ih.cons i

private theorem pivot_fresh {m k : Nat} (col : Fin m → Assignment k)
    {i : Fin m} {rows : List (Fin m)} (h : i ∉ rows) :
    i ∉ (splitColumns col rows).1 := by
  intro hp
  exact h ((splitColumns_perm col rows).mem_iff.mpr (List.mem_append_left _ hp))

/-- Every sum of columns has a representation supported on the pivots. -/
theorem splitColumns_span {m k : Nat} (col : Fin m → Assignment k) (rows : List (Fin m))
    (hd : rows.Nodup) (bits : Assignment m) :
    ∃ u, columnSum col (splitColumns col rows).1 u = columnSum col rows bits := by
  classical
  induction rows with
  | nil => exact ⟨bits, rfl⟩
  | cons i rows ih =>
    obtain ⟨hi, hd⟩ := List.nodup_cons.mp hd
    obtain ⟨u, hu⟩ := ih hd
    by_cases h : ∃ v, columnSum col (splitColumns col rows).1 v = col i
    · simp only [splitColumns, h, ↓reduceIte]
      obtain ⟨v, hv⟩ := h
      cases hb : bits i with
      | false => exact ⟨u, by funext j; simp [columnSum, hb, hu]⟩
      | true =>
        refine ⟨fun j => v j ^^ u j, ?_⟩
        rw [columnSum_xor, hv, hu]
        funext j
        simp [columnSum, hb]
    · simp only [splitColumns, h, ↓reduceIte]
      let v : Assignment m := fun j => if j = i then bits i else u j
      have hv : columnSum col (splitColumns col rows).1 v =
          columnSum col (splitColumns col rows).1 u := by
        apply columnSum_congr
        intro j hj
        have hji : j ≠ i := fun e => pivot_fresh col hi (e ▸ hj)
        simp [v, hji]
      refine ⟨v, ?_⟩
      funext j
      simp [columnSum, hv, hu, v]

/-- The zero syndrome has only the zero coefficient vector on the pivot rows. -/
theorem splitColumns_independent {m k : Nat} (col : Fin m → Assignment k)
    (rows : List (Fin m)) (hd : rows.Nodup) (bits : Assignment m)
    (hz : columnSum col (splitColumns col rows).1 bits = (fun _ => false)) :
    ∀ i ∈ (splitColumns col rows).1, bits i = false := by
  classical
  induction rows with
  | nil => simp [splitColumns]
  | cons i rows ih =>
    obtain ⟨_, hd⟩ := List.nodup_cons.mp hd
    by_cases h : ∃ u, columnSum col (splitColumns col rows).1 u = col i
    · simp only [splitColumns, h, ↓reduceIte] at hz ⊢
      exact ih hd hz
    · simp only [splitColumns, h, ↓reduceIte] at hz ⊢
      cases hb : bits i with
      | false =>
        have ht : columnSum col (splitColumns col rows).1 bits = (fun _ => false) := by
          funext j
          simpa [columnSum, hb] using congrFun hz j
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hb
        · exact ih hd ht j hj
      | true =>
        exfalso
        apply h
        refine ⟨bits, ?_⟩
        funext j
        have hzero := congrFun hz j
        simp only [columnSum, hb, Bool.true_and] at hzero
        have he : col i j = columnSum col (splitColumns col rows).1 bits j := by
          simpa using hzero
        exact he.symm

/-- Any reachable syndrome is compatible with arbitrary nonpivot values. -/
theorem realize_columnSum {m k : Nat} (col : Fin m → Assignment k) (rows : List (Fin m))
    (hd : rows.Nodup) (reachable other : Assignment m) :
    ∃ v : Assignment m, columnSum col rows v = columnSum col rows reachable ∧
      ∀ i, i ∉ (splitColumns col rows).1 → v i = other i := by
  classical
  let piv := (splitColumns col rows).1
  let rest := (splitColumns col rows).2
  have hp : rows.Perm (piv ++ rest) := splitColumns_perm col rows
  have hdisj := (List.nodup_append.mp (hp.nodup_iff.mp hd)).2.2
  obtain ⟨u, hu⟩ := splitColumns_span col rows hd (fun i => reachable i ^^ other i)
  let correction : Assignment m := fun i => if i ∈ piv then u i else false
  have hleft : columnSum col piv correction = columnSum col piv u :=
    columnSum_congr col piv (fun i hi => by simp [correction, hi])
  have hright : columnSum col rest correction = (fun _ => false) := by
    rw [← columnSum_zero col rest]
    apply columnSum_congr
    intro i hi
    have hn : i ∉ piv := fun h => hdisj i h i hi rfl
    simp [correction, hn]
  have hc : columnSum col rows correction = columnSum col rows (fun i => reachable i ^^ other i) := by
    rw [columnSum_perm col hp, columnSum_append, hleft, hright]
    simpa [piv] using hu
  refine ⟨fun i => other i ^^ correction i, ?_, fun i hi => by simp [correction, piv, hi]⟩
  rw [columnSum_xor, hc, columnSum_xor]
  funext j
  change (columnSum col rows other j ^^ (columnSum col rows reachable j ^^
    columnSum col rows other j)) = columnSum col rows reachable j
  cases columnSum col rows other j <;> cases columnSum col rows reachable j <;> rfl

end PnpResearch
