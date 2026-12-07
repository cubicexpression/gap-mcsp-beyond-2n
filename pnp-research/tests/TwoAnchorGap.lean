import PnpResearch.SignedExactMCSP

namespace PnpResearch.AnchorProjection.Regression

-- The truth-table program may reuse an input twice, include a dead gate,
-- and accept the false polarity. Its fiber consists of complementary words.
private def eqBits : CutSchedule 2 :=
  .gate Bool.or 0 0 false (.gate Bool.xor 1 2 false (.outputs [0]))
private def base (i : Fin 2) : Assignment 2 := fun _ => decide (i=1)

private theorem equal_bits (x : Assignment 2) (h : (eqBits.observe x).2 = [false]) :
    x = base 0 ∨ x = base 1 := by
  change [x 0 ^^ x 1] = [false] at h
  cases a : x 0 <;> cases b : x 1 <;> simp_all
  · left
    funext i
    exact Fin.cases a (fun j => by have e : j=0 := Fin.ext (by omega); subst j; exact b) i
  · right
    funext i
    exact Fin.cases a (fun j => by have e : j=0 := Fin.ext (by omega); subst j; exact b) i

example : (2*2-PinMatchingAudit.gates eqBits)^2 ≤ 100*2*(1+1) := by
  rw [Nat.pow_two]
  apply two_anchor_finite eqBits rfl (· = [false]) base (fun _ => rfl)
    (by decide +revert) [base 0,base 1] (fun x h => by simpa using equal_bits x h) (by decide)

-- Three weight-one inputs vary in every coordinate, with no complementary
-- pair. The actual acceptance fiber of the two-gate parity circuit has size four.
private def parity : CutSchedule 3 :=
  .gate Bool.xor 0 1 false (.gate Bool.xor 0 3 false (.outputs [0]))
private def unit (i j : Fin 3) := decide (i=j)
private def oddTables : List (Assignment 3) :=
  ((List.finRange 8).map (indexAssignment 3)).filter (fun x => (parity.observe x).2 == [true])

example : ∀ i k : Fin 3, ¬ ∀ j, unit k j = !unit i j := by decide

example : (2*3-PinMatchingAudit.gates parity)^2 ≤ 100*3*(3*2+1) := by
  rw [Nat.pow_two]
  apply varying_list_finite parity rfl (· = [true]) unit (by decide) (by decide)
    (by decide) oddTables _ (by decide)
  intro x yes
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨assignmentIndex x,List.mem_finRange _,
    indexAssignment_assignmentIndex _ _⟩,by simp [yes]⟩

-- XOR belongs to the one-gate full-binary catalog. The ordinary inner
-- basis requires more gates on the same two variables.
private def xorFn (x : Assignment 2) := x 0 ^^ x 1
example : xorFn ∈ BinaryBasisCatalog.catalog 2 1 :=
  BinaryBasisCatalog.covers ⟨.gate Bool.xor 0 1 false (.outputs [0]),by decide,fun _ => rfl⟩

set_option maxRecDepth 4096 in
example : (BinaryBasisCatalog.catalog 2 1).length = 2 + 16*4*3 := by decide

-- The prior manuscript's convention gives a negated literal size zero.
private def negRow (x : Assignment 1) := !(x 0)
example : SignedExactMCSP.Fits negRow 0 :=
  ⟨.output (.wire 0 true),by decide,funext (fun x => by simp [SignedExactMCSP.Program.eval,
    PhysicalPinReduction.Literal.value,negRow])⟩

-- Complement a shared result at a later operand and at the final selector.
private def signed : SignedExactMCSP.Program 2 :=
  .gate Bool.and (.wire 0 true) (.wire 1 false)
    (.gate Bool.xor (.wire 0 false) (.wire 0 true) (.output (.wire 0 true)))

example : signed.size = 2 ∧ ∀ j : Fin 4, signed.eval (indexAssignment 2 j) = false := by decide

end PnpResearch.AnchorProjection.Regression
