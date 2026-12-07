import PnpResearch.GapMCSP

/-!
# A fixed bijective truth-table ordering

The first variable is the most significant bit. `encodeTruthTable f` is
an assignment of `2^n` bits, allowing an actual outer circuit to receive f.
The round-trip proofs prevent an informal change of input size or ordering.
-/

namespace PnpResearch

def assignmentIndex : {n : Nat} → Assignment n → Fin (2 ^ n)
  | 0, _ => ⟨0, by decide⟩
  | n + 1, x =>
    let j := assignmentIndex (fun i => x i.succ)
    ⟨if x 0 then j.val + 2 ^ n else j.val, by
      have hj := j.isLt
      simp only [Nat.pow_succ]
      split <;> omega⟩

def indexAssignment : (n : Nat) → Fin (2 ^ n) → Assignment n
  | 0, _ => fun i => Fin.elim0 i
  | n + 1, j =>
    if h : j.val < 2 ^ n then
      extend false (indexAssignment n ⟨j.val, h⟩)
    else
      extend true (indexAssignment n ⟨j.val - 2 ^ n, by
        have hj := j.isLt
        simp only [Nat.pow_succ] at hj
        omega⟩)

theorem indexAssignment_assignmentIndex (n : Nat) (x : Assignment n) :
    indexAssignment n (assignmentIndex x) = x := by
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    let j := assignmentIndex (fun i => x i.succ)
    have hj : j.val < 2 ^ n := j.isLt
    have he : indexAssignment n j = (fun i => x i.succ) := ih _
    have hnot : ¬ j.val + 2 ^ n < 2 ^ n := by omega
    cases hx : x 0
    · simp only [assignmentIndex, hx, Bool.false_eq_true, ↓reduceIte,
        indexAssignment]
      change (if h : j.val < 2 ^ n then _ else _) = x
      rw [dite_eq_left hj]
      change extend false (indexAssignment n j) = x
      rw [he]
      funext i
      refine Fin.cases ?_ (fun k => ?_) i
      · exact hx.symm
      · rfl
    · simp only [assignmentIndex, hx, ↓reduceIte, indexAssignment]
      change (if h : j.val + 2 ^ n < 2 ^ n then _ else _) = x
      rw [dite_eq_right hnot]
      have hsub : (⟨j.val + 2 ^ n - 2 ^ n, by omega⟩ : Fin (2 ^ n)) = j := by
        apply Fin.ext
        change j.val + 2 ^ n - 2 ^ n = j.val
        omega
      rw [hsub, he]
      funext i
      refine Fin.cases ?_ (fun k => ?_) i
      · exact hx.symm
      · rfl

theorem assignmentIndex_indexAssignment (n : Nat) (j : Fin (2 ^ n)) :
    assignmentIndex (indexAssignment n j) = j := by
  induction n with
  | zero => apply Fin.ext; have := j.isLt; simp only [Nat.pow_zero] at this; omega
  | succ n ih =>
    by_cases h : j.val < 2 ^ n
    · simp only [indexAssignment, dite_eq_left h, assignmentIndex, extend, Fin.cases_zero,
        Bool.false_eq_true, ↓reduceIte, Fin.cases_succ]
      change (⟨(assignmentIndex (indexAssignment n ⟨j.val, h⟩)).val, _⟩ :
        Fin (2 ^ (n + 1))) = j
      apply Fin.ext
      exact congrArg (fun t : Fin (2 ^ n) => t.val) (ih ⟨j.val, h⟩)
    · simp only [indexAssignment, dite_eq_right h, assignmentIndex, extend, Fin.cases_zero,
        ↓reduceIte, Fin.cases_succ]
      apply Fin.ext
      simp only [ih]
      have hj := j.isLt
      simp only [Nat.pow_succ] at hj
      omega

def encodeTruthTable {n : Nat} (f : BoolFunction n) : Assignment (2 ^ n) :=
  fun j => f (indexAssignment n j)

def decodeTruthTable {n : Nat} (table : Assignment (2 ^ n)) : BoolFunction n :=
  fun x => table (assignmentIndex x)

theorem decode_encode_truthTable {n : Nat} (f : BoolFunction n) :
    decodeTruthTable (encodeTruthTable f) = f := by
  funext x
  simp only [decodeTruthTable, encodeTruthTable, indexAssignment_assignmentIndex]

theorem encode_decode_truthTable {n : Nat} (table : Assignment (2 ^ n)) :
    encodeTruthTable (decodeTruthTable table) = table := by
  funext j
  simp only [encodeTruthTable, decodeTruthTable, assignmentIndex_indexAssignment]

def Circuit.decidesGap {n : Nat} (low high : Nat) (D : Circuit (2 ^ n)) : Prop :=
  DecidesGap low high (fun f => D.eval (encodeTruthTable f))

/-- A genuine circuit-size bound on the outer truth-table decider. -/
def GapHasCircuitSize (n low high bound : Nat) : Prop :=
  ∃ D : Circuit (2 ^ n), D.size ≤ bound ∧ D.decidesGap low high

/-- A lower bound over every circuit of the specified outer size. -/
def GapCircuitLowerBound (n low high bound : Nat) : Prop :=
  ∀ D : Circuit (2 ^ n), D.size ≤ bound → ¬ D.decidesGap low high

theorem gap_lower_bound_iff_no_small_circuit (n low high bound : Nat) :
    GapCircuitLowerBound n low high bound ↔ ¬ GapHasCircuitSize n low high bound := by
  unfold GapCircuitLowerBound GapHasCircuitSize
  constructor
  · intro h hex
    obtain ⟨D, hs, hd⟩ := hex
    exact h D hs hd
  · intro h D hs hd
    exact h ⟨D, hs, hd⟩

end PnpResearch
