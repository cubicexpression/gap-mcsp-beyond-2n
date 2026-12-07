import PnpResearch.FacePolynomial
import PnpResearch.PrincipalInnovations

namespace PnpResearch.CutSchedule

/-- A binary gate has a quadratic term exactly when its truth table has odd parity. -/
def nonlinearCharge (op : Bool → Bool → Bool) : Nat :=
  (op false false ^^ op false true ^^ op true false ^^ op true true).toNat

/-- Count each nonlinear physical gate once, plus each observed bit. -/
def transcriptDegreeBudget {n : Nat} : CutSchedule n → Nat
  | .outputs wires => wires.length
  | .gate op _ _ cut rest => rest.transcriptDegreeBudget + cut.toNat + nonlinearCharge op

private theorem gatePolynomial {n : Nat} (op : Bool → Bool → Bool) (l r : Fin n) :
    ∃ wire : ANF n, wire.degree ≤ 1 + nonlinearCharge op ∧
      ∀ x, wire.eval x = op (x l) (x r) := by
  let table := ANF.ofFunction (fun x : Assignment 2 => op (x 0) (x (0 : Fin 1).succ))
  have small : table.degree ≤ 1 + nonlinearCharge op := by
    let tab (a b c d x y : Bool) := if x then (if y then d else c) else (if y then b else a)
    have lookup : op = tab (op false false) (op false true) (op true false) (op true true) := by
      funext x y
      cases x <;> cases y <;> rfl
    have bound (a b c d : Bool) :
        (ANF.ofFunction (fun x : Assignment 2 => tab a b c d (x 0) (x 1))).degree ≤
          1 + nonlinearCharge (tab a b c d) := by
      cases a <;> cases b <;> cases c <;> cases d <;> decide
    dsimp only [table]
    rw [lookup]
    exact bound _ _ _ _
  let vars : Fin 2 → ANF n := Fin.cases (ANF.variableAt l) (fun _ => ANF.variableAt r)
  have affine (i) : (vars i).degree ≤ 1 :=
    Fin.cases (ANF.variableAt_spec l).1 (fun _ => (ANF.variableAt_spec r).1) i
  obtain ⟨wire, degree, eval⟩ := table.substitute_affine vars affine
  refine ⟨wire, Nat.le_trans degree small, fun x => ?_⟩
  rw [eval, ANF.eval_ofFunction]
  change op ((ANF.variableAt l).eval x) ((ANF.variableAt r).eval x) = _
  rw [(ANF.variableAt_spec l).2, (ANF.variableAt_spec r).2]

private theorem outputIndicator {n : Nat} (wires : List (Fin n)) (anchor : Assignment n) :
    ∃ p : ANF n, p.degree ≤ wires.length ∧
      ∀ x, p.eval x = true ↔ wires.map x = wires.map anchor := by
  induction wires with
  | nil => exact ⟨ANF.constantPoly n true, by simp [ANF.degree_constantPoly],
      fun x => by simp [ANF.eval_constantPoly]⟩
  | cons i rest ih =>
    obtain ⟨p, degree, spec⟩ := ih
    let test := DegreeQueryTree.answerFactor (ANF.variableAt i) (anchor i)
    have htest := Nat.le_trans (DegreeQueryTree.degree_answerFactor_le (ANF.variableAt i) (anchor i))
      (ANF.variableAt_spec i).1
    refine ⟨test.mul p, Nat.le_trans (ANF.degree_mul_le ..) (by dsimp [test]; omega), fun x => ?_⟩
    simp [test, ANF.eval_mul, DegreeQueryTree.eval_factor,
      (ANF.variableAt_spec i).2, spec]

/-- The whole observation fiber has a polynomial certificate even when many
observed bits reuse one physical gate. The prefix allows all binary gates. -/
theorem observe_indicator {n : Nat} (D : CutSchedule n) (anchor : Assignment n) :
    ∃ p : ANF n, p.degree ≤ D.transcriptDegreeBudget ∧
      ∀ x, p.eval x = true ↔ D.observe x = D.observe anchor := by
  induction D with
  | outputs wires =>
    obtain ⟨p, degree, spec⟩ := outputIndicator wires anchor
    exact ⟨p, degree, fun x => by simpa [observe] using spec x⟩
  | @gate n op l r cut rest ih =>
    let value := op (anchor l) (anchor r)
    obtain ⟨tail, degree, spec⟩ := ih (extend value anchor)
    obtain ⟨wire, hwire, ewire⟩ := gatePolynomial op l r
    cases cut with
    | false =>
      obtain ⟨p, hp, ep⟩ := tail.substitute_head wire
      refine ⟨p, by simp [transcriptDegreeBudget]; omega, fun x => ?_⟩
      simp [ep, spec, ewire, observe, value]
    | true =>
      let test := DegreeQueryTree.answerFactor (ANF.variableAt (0 : Fin (n + 1))) value
      have htest := Nat.le_trans (DegreeQueryTree.degree_answerFactor_le _ value)
        (ANF.variableAt_spec (0 : Fin (n+1))).1
      obtain ⟨p, hp, ep⟩ := (test.mul tail).substitute_head wire
      have hmul := ANF.degree_mul_le test tail
      refine ⟨p, by simp [transcriptDegreeBudget]; dsimp [test] at hmul hp; omega, fun x => ?_⟩
      simp [ep, test, ANF.eval_mul, DegreeQueryTree.eval_factor,
        (ANF.variableAt_spec (0 : Fin (n+1))).2, spec, ewire, observe, value, extend,
        Prod.ext_iff, and_assoc]

end PnpResearch.CutSchedule
