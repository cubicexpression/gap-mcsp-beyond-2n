import PnpResearch.SharingLadderAudit

open PnpResearch PnpResearch.SharingLadderAudit

-- Floor arithmetic includes the neighboring odd width.
example : conjunctionSharing (2^24) = 2^20 ∧ conjunctionSharing (2^24+1) = 2^20 := by
  unfold conjunctionSharing
  decide +kernel

-- The input may have any fixed polynomial amount of sharing, at every width
-- after a uniform threshold that can depend on the exponent and size factor.
example (tal : TalDyadicExpectedShrinkage) (c : Nat) :
    ∃ cutoff, ∀ n ≥ cutoff, ∀ D : Circuit (2^n),
      D.operandSharedCount ≤ n^7 → D.size^2 ≤ c^2*(2^n)^3 →
        ¬ D.decidesGap (seedLow n) (seedHigh n) := by
  obtain ⟨cutoff, hard⟩ := seedSharing_polynomial_of_tal tal c 7
  exact ⟨cutoff,fun n hn D r => hard n hn D (Nat.le_trans r (Nat.pow_le_pow_left (Nat.le_succ n) 7))⟩

example (tal : TalDyadicExpectedShrinkage) (sampler : QuadraticAddressSampler) (c : Nat) :
    ∃ cutoff, ∀ n ≥ cutoff, ∀ D : Circuit (2^n),
      D.operandSharedCount ≤ seedHigh n/n^6 → D.size^2 ≤ c^2*(2^n)^3 →
        ¬ D.decidesGap (seedLow n) (seedHigh n) :=
  seedSharing_high_div_sixth tal sampler c

-- A uniform single-address table can legally cost one constant gate.
example : PricedBits 0 1 1 := by
  let xs : List (Assignment 1) := uniformFillings 1
  refine ⟨xs, by decide, uniformFillings_kwise 1 1, ?_⟩
  intro x _
  refine ⟨Circuit.constant (x 0), by simp [Circuit.constant,Circuit.size], ?_⟩
  intro v
  rw [Circuit.eval_constant]
  change x 0 = x (assignmentIndex v)
  apply congrArg x
  apply Fin.ext
  have small := (assignmentIndex v).isLt
  change _ < 1 at small
  change 0 = _
  omega

private def trees : List (RestrictionTree 3) :=
  [.query 0 (fun b => if b then .leaf (.literal 0 true) else .leaf (.literal 1 true)),
   .leaf (.disj (.literal 1 true) (.literal 2 false))]

example : summaryPins trees = 4 := by decide
example : ∃ reads : List (Fin 3), reads.length ≤ 4 ∧
    ∀ z : Assignment 3, (∀ i ∈ reads, z i = true) →
      ∀ t ∈ trees, t.eval z = t.eval (fun _ => true) :=
  joint_read_certificate trees (fun _ => true)

-- A read on a fixed row can return a different bit when simulating a tree
-- on its filler. The transfer restores that bit off the physical face.
private def face : List (Fin 3) := [1,2]
example : fillRows face (fun _ => false) (fun _ => true) 0 = false ∧
    fillRows face (fun _ => true) (fun _ => false) 0 = true := by decide

#print axioms PnpResearch.SharingLadderAudit.seedSharing_conjunction_of_tal
#print axioms PnpResearch.SharingLadderAudit.conjunctionSharing_dominates_polynomial
#print axioms PnpResearch.SharingLadderAudit.seedSharing_polynomial_of_tal
#print axioms PnpResearch.SharingLadderAudit.seedSharing_high_div_sixth
#print axioms PnpResearch.SharingLadderAudit.physical_summary_affine_collision
