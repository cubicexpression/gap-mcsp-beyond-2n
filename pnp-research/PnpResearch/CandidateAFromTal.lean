import PnpResearch.CandidateAFromShrinkage
import PnpResearch.FormulaNormalization
import PnpResearch.OutputFanout

namespace PnpResearch

open RestrictionIteration DyadicRestriction

/-- The dyadic, integer specialization of Tal's expected shrinkage theorem
(HHTT Theorem 5.2). Here s is the minimum paper size of the original function.
For positive s, sqrt(s-1)+1 is the ceiling of the real square root. At zero it
is one. The published real upper bound implies this rounded one upon rounding
its absolute multiplicative constant up to an integer and clearing Q². -/
def TalDyadicExpectedShrinkage : Prop :=
  ∃ C : Nat, ∀ w h : Nat, 0 < w → 0 < h → ∀ f : Formula w, f.LiteralOnly →
    let s := f.paperResidualSize (fun _ => none)
    let Q := 2^h
    let rs := fullReference w h
    (rs.map f.paperResidualSize).sum * Q^2 ≤ rs.length * C * (s + Q*((s-1).sqrt+1))

private theorem root_le {s Q : Nat} (positive : 0 < Q) (size : s ≤ Q^2) :
    (s-1).sqrt+1 ≤ Q := by
  cases s with
  | zero => change 1 ≤ Q; omega
  | succ s =>
    simp only [Nat.add_one_sub_one]
    have lower := Nat.sqrt_le s
    by_cases bound : Q ≤ s.sqrt
    · have sq := Nat.mul_le_mul bound bound
      simp only [Nat.pow_two] at size
      omega
    · omega

private theorem sum_add_one (xs : List α) (f g : α → Nat) (bound : ∀ x, f x ≤ g x + 1) :
    (xs.map f).sum ≤ (xs.map g).sum + xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := bound x
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem smallBlockMean_of_tal (tal : TalDyadicExpectedShrinkage) :
    RestrictionBlockShrinkage.SmallBlockMean := by
  obtain ⟨C, shrink⟩ := tal
  refine ⟨2*C+1, ?_⟩
  intro w h hw hh f size
  let rs := fullReference w h
  let Q := 2^h
  have qp : 0 < Q := Nat.two_pow_pos _
  obtain ⟨value, norm_size, _⟩ := f.normalize_spec
  cases shape : f.normalize with
  | constant v =>
    have point (r : RowRestriction w) : f.residualCost r ≤ 0+1 := by
      apply f.residualCost_min r (.constant v)
      intro x
      simpa only [shape, Formula.NormalForm.toFormula, Formula.eval] using value (fillRound r x)
    have total := sum_add_one rs f.residualCost (fun _ => 0) point
    simp only [List.map_const', List.sum_replicate_nat, Nat.mul_zero, Nat.zero_add] at total
    exact Nat.le_trans total (by simp [rs, Nat.mul_add])
  | tree g literal =>
    have agree (x) : g.eval x = f.eval x := by
      simpa only [shape, Formula.NormalForm.toFormula] using value x
    let s := g.paperResidualSize (fun _ => none)
    have small : s ≤ Q^2 := by
      have bound := g.residualCost_le (fun _ => none)
      rw [g.residualCost_eq_max_paper] at bound
      simp only [shape, Formula.NormalForm.toFormula] at norm_size
      exact Nat.le_trans (Nat.le_trans (Nat.le_max_right ..) bound) (Nat.le_trans norm_size size)
    have root := Nat.mul_le_mul_left Q (root_le qp small)
    have twice : s+Q*((s-1).sqrt+1) ≤ 2*Q^2 := by
      rw [← Nat.pow_two] at root
      omega
    have mean := shrink w h hw hh g literal
    change (rs.map g.paperResidualSize).sum * Q^2 ≤ rs.length*C*(s+Q*((s-1).sqrt+1)) at mean
    have limited : (rs.map g.paperResidualSize).sum ≤ rs.length*(2*C) := by
      apply Nat.le_of_mul_le_mul_right (hc := Nat.pow_pos qp)
      calc
        _ ≤ _ := mean
        _ ≤ rs.length*C*(2*Q^2) := Nat.mul_le_mul_left _ twice
        _ = rs.length*(2*C)*Q^2 := by ac_rfl
    have point (r : RowRestriction w) : f.residualCost r ≤ g.paperResidualSize r + 1 := by
      obtain ⟨opt, correct⟩ := g.optimalResidual_spec r
      have bound := f.residualCost_min r (g.optimalResidual r)
        (fun x => (correct x).trans (agree (fillRound r x)))
      rw [opt, g.residualCost_eq_max_paper] at bound
      omega
    have total := sum_add_one rs f.residualCost g.paperResidualSize point
    change (rs.map f.residualCost).sum ≤ rs.length*(2*C+1)
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- The published expected-size inequality for an independent restriction
is the only mathematical input to the bounded-sharing Gap-MCSP conclusion. -/
theorem almostFormulaSeed_of_tal (tal : TalDyadicExpectedShrinkage) : AlmostFormulaSeed :=
  almostFormulaSeed_of_small_block_mean (smallBlockMean_of_tal tal)

/-- A single nonuniform family obeying the two resource bounds and deciding
the promise at every sufficiently large width. Fan-out counts operand ports. -/
def HasAlmostFormulaSeedFamily : Prop :=
  ∃ (c cutoff : Nat) (D : (n : Nat) → Circuit (2^n)), ∀ n ≥ cutoff,
    (D n).operandSharedCount ≤ n^2 ∧ (D n).size^2 ≤ c^2*(2^n)^3 ∧
      (D n).decidesGap (seedLow n) (seedHigh n)

theorem almostFormulaSeed_iff_no_family : AlmostFormulaSeed ↔ ¬ HasAlmostFormulaSeedFamily := by
  classical
  constructor
  · intro lower family
    obtain ⟨c, cutoff, D, good⟩ := family
    obtain ⟨n, large, _, hard⟩ := AlmostFormulaLowerBound.operand_fanout lower c cutoff
    obtain ⟨sharing, size, correct⟩ := good n large
    exact hard (D n) sharing size correct
  · intro noFamily c cutoff
    apply Classical.byContradiction
    intro noHardWidth
    let start := max cutoff 256
    have existsCircuit (n : Nat) (hn : start ≤ n) :
        ∃ D : Circuit (2^n), D.sharedGateCount ≤ n^2 ∧ D.size^2 ≤ c^2*(2^n)^3 ∧
          D.decidesGap (seedLow n) (seedHigh n) := by
      apply Classical.byContradiction
      intro noCircuit
      obtain ⟨late, wide⟩ := Nat.max_le.mp hn
      exact noHardWidth ⟨n, late, seed_strict_gap wide,
        fun D shared size correct => noCircuit ⟨D, shared, size, correct⟩⟩
    let D (n : Nat) : Circuit (2^n) :=
      if hn : start ≤ n then Classical.choose (existsCircuit n hn) else Circuit.constant false
    apply noFamily
    refine ⟨c, start, D, ?_⟩
    intro n hn
    obtain ⟨shared, size, correct⟩ := Classical.choose_spec (existsCircuit n hn)
    simp only [D, dite_eq_left hn]
    exact ⟨Nat.le_trans (Circuit.operandSharedCount_le_sharedGateCount _) shared, size, correct⟩

/-- Candidate A in the circuit-family wording of the research report. -/
theorem no_almostFormulaSeedFamily_of_tal (tal : TalDyadicExpectedShrinkage) :
    ¬ HasAlmostFormulaSeedFamily :=
  almostFormulaSeed_iff_no_family.mp (almostFormulaSeed_of_tal tal)

end PnpResearch
