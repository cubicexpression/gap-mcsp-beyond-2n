import PnpResearch.BranchCompletion

namespace PnpResearch.ANF

/-- Restoring one computed wire costs at most its degree minus one,
regardless of how often it occurs in a multilinear postcondition. -/
theorem substitute_head {n : Nat} (p : ANF (n+1)) (wire : ANF n) :
    ∃ r : ANF n, r.degree ≤ p.degree + (wire.degree - 1) ∧
      ∀ x, r.eval x = p.eval (extend (wire.eval x) x) := by
  cases p with
  | node a b =>
    by_cases zero : b.isZero = true
    · refine ⟨a, by simp [degree, zero], fun x => ?_⟩
      simp [eval, extend, Function.comp_def, b.eval_zero zero]
    · refine ⟨a.add (wire.mul b), ?_, fun x => ?_⟩
      · apply Nat.le_trans (degree_add_le ..)
        simp only [degree, zero, Bool.false_eq_true, ↓reduceIte]
        have := degree_mul_le wire b
        omega
      · simp [eval_add, eval_mul, eval, extend, Function.comp_def]

/-- Substitution of affine polynomials cannot raise Boolean degree.
Drop an identically zero difference before charging its variable. -/
theorem substitute_affine {m L : Nat} (p : ANF m) (vars : Fin m → ANF L)
    (aff : ∀ i, (vars i).degree ≤ 1) :
    ∃ r : ANF L, r.degree ≤ p.degree ∧ ∀ z, r.eval z = p.eval (fun i => (vars i).eval z) := by
  induction p with
  | const b =>
    exact ⟨constantPoly L b, by simp [degree_constantPoly, degree], eval_constantPoly b⟩
  | node a b ia ib =>
    obtain ⟨lo, hlo, elo⟩ := ia (fun i => vars i.succ) (fun i => aff i.succ)
    by_cases zero : b.isZero = true
    · exact ⟨lo, by simpa [degree, zero] using hlo,
        fun z => by simp [eval, b.eval_zero zero, elo, Function.comp_def]⟩
    · obtain ⟨d, hd, ed⟩ := ib (fun i => vars i.succ) (fun i => aff i.succ)
      refine ⟨lo.add ((vars 0).mul d), ?_, fun z => by
        simp only [eval_add, eval_mul, elo, ed, eval, Function.comp_def]⟩
      apply Nat.le_trans (degree_add_le ..)
      simp only [degree, zero, Bool.false_eq_true, ↓reduceIte]
      exact Nat.max_le.mpr ⟨Nat.le_trans hlo (Nat.le_max_left ..),
        Nat.le_trans (degree_mul_le ..) (by have := aff 0; omega)⟩

/-- A free input coordinate as a polynomial on a face. -/
def variableAt : {n : Nat} → Fin n → ANF n
  | 0, i => i.elim0
  | n+1, i => Fin.cases (.node (constantPoly n false) (constantPoly n true))
      (fun j => .node (variableAt j) (constantPoly n false)) i

private theorem falsePoly_zero (n : Nat) : (constantPoly n false).isZero = true := by
  induction n <;> simp [constantPoly, isZero, *]

theorem variableAt_spec {n : Nat} (i : Fin n) :
    (variableAt i).degree ≤ 1 ∧ ∀ x, (variableAt i).eval x = x i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨?_, fun x => by simp [variableAt, eval, eval_constantPoly]⟩
      simp [variableAt, degree, degree_constantPoly]
      split <;> decide
    · exact ⟨by simpa [variableAt, degree, falsePoly_zero] using (ih j).1,
        fun x => by simp [variableAt, eval, eval_constantPoly, (ih j).2, Function.comp_def]⟩

theorem restrict_to_rows {m : Nat} (p : ANF m) (rows : List (Fin m)) (base : Assignment m) :
    ∃ r : ANF rows.length, r.degree ≤ p.degree ∧ ∀ z, r.eval z = p.eval (writePattern rows z base) := by
  let vars (i : Fin m) : ANF rows.length := if h : i ∈ rows then
    variableAt ⟨rows.idxOf i, List.idxOf_lt_length_of_mem h⟩ else constantPoly _ (base i)
  have low (i) : (vars i).degree ≤ 1 := by
    unfold vars
    split
    · exact (variableAt_spec _).1
    · simp [degree_constantPoly]
  obtain ⟨r, hd, he⟩ := p.substitute_affine vars low
  refine ⟨r, hd, fun z => (he z).trans (congrArg p.eval (funext fun i => ?_))⟩
  by_cases h : i ∈ rows <;> simp [vars, writePattern, h, (variableAt_spec _).2, eval_constantPoly]

end PnpResearch.ANF
