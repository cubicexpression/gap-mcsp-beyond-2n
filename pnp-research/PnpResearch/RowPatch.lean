import PnpResearch.Encoding

/-! A truth-table row can be patched at a cost of at most two gates per
inner variable, including the OR that combines the row test with the base. -/

namespace PnpResearch

private theorem first_literal (n : Nat) (b : Bool) :
    ∃ c : Circuit (n + 1), c.size ≤ 1 ∧
      ∀ x, c.eval x = true ↔ x 0 = b := by
  cases b with
  | false =>
    refine ⟨(Circuit.output 0).negate, by simp [Circuit.size_negate, Circuit.size], ?_⟩
    intro x
    rw [Circuit.eval_negate]
    change (!(x 0)) = true ↔ x 0 = false
    cases x 0 <;> decide
  | true => exact ⟨.output 0, Nat.zero_le 1, fun _ => Iff.rfl⟩

private theorem point_indicator (n : Nat) (target : Assignment (n + 1)) :
    ∃ c : Circuit (n + 1), c.size ≤ 2 * n + 1 ∧
      ∀ x, c.eval x = true ↔ x = target := by
  induction n with
  | zero =>
    obtain ⟨literal, hs, he⟩ := first_literal 0 (target 0)
    refine ⟨literal, hs, ?_⟩
    intro x
    rw [he]
    constructor
    · intro h
      funext i
      exact Fin.cases h (fun j => Fin.elim0 j) i
    · intro h
      rw [h]
  | succ n ih =>
    obtain ⟨head, hs, he⟩ := first_literal (n + 1) (target 0)
    obtain ⟨tail, ts, te⟩ := ih (fun i => target i.succ)
    refine ⟨head.andCircuit (tail.rename Fin.succ), ?_, ?_⟩
    · rw [Circuit.size_andCircuit, Circuit.size_rename]
      omega
    · intro x
      rw [Circuit.eval_andCircuit, Bool.and_eq_true, he, Circuit.eval_rename, te]
      constructor
      · rintro ⟨hhead, htail⟩
        funext i
        exact Fin.cases hhead (fun j => congrFun htail j) i
      · rintro rfl
        exact ⟨rfl, rfl⟩

/-- A singleton table has a circuit using at most n negations and n−1 AND gates. -/
theorem hasCircuitSize_rowIndicator {n : Nat} (hn : 0 < n) (row : Fin (2 ^ n)) :
    HasCircuitSize (fun x => decide (assignmentIndex x = row)) (2 * n - 1) := by
  cases n with
  | zero => omega
  | succ k =>
    obtain ⟨c, hs, he⟩ := point_indicator k (indexAssignment (k + 1) row)
    refine ⟨c, by omega, ?_⟩
    intro x
    apply Bool.eq_iff_iff.mpr
    change c.eval x = true ↔ decide (assignmentIndex x = row) = true
    rw [he, decide_eq_true_eq]
    constructor
    · rintro rfl
      exact assignmentIndex_indexAssignment _ row
    · intro h
      rw [← indexAssignment_assignmentIndex _ x, h]

/-- Turn the listed rows on while preserving the base on all other rows. -/
theorem hasCircuitSize_patchRows {n s₀ : Nat} (hn : 0 < n) {base : BoolFunction n}
    (hbase : HasCircuitSize base s₀) (rows : List (Fin (2 ^ n))) :
    HasCircuitSize (fun x => base x || decide (assignmentIndex x ∈ rows))
      (s₀ + 2 * n * rows.length) := by
  induction rows with
  | nil => simpa using hbase
  | cons row rows ih =>
    obtain ⟨tail, ts, te⟩ := ih
    obtain ⟨indicator, hs, he⟩ := hasCircuitSize_rowIndicator hn row
    refine ⟨tail.orCircuit indicator, ?_, ?_⟩
    · rw [Circuit.size_orCircuit, List.length_cons, Nat.mul_succ]
      omega
    · intro x
      rw [Circuit.eval_orCircuit, te, he]
      simp only [List.mem_cons, Bool.decide_or]
      ac_rfl

end PnpResearch
