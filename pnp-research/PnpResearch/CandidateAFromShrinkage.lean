import PnpResearch.SeedRestrictionTransfer
import PnpResearch.ConjunctionSampler
import PnpResearch.DyadicRestriction
import PnpResearch.FormulaShrinkage
import PnpResearch.BoundedReadShrinkage
import PnpResearch.RestrictionBlockShrinkage

namespace PnpResearch

open RestrictionIteration

private theorem history_gate_budget {u h m n : Nat} (hu : 0 < u) (hm : m ≤ n) :
    let s := 1+h*(u+1)
    u + m*(s+(s+u+2)+2) ≤ (4*h+10)*(n+1)*u := by
  dsimp only
  have hhu : h ≤ h*u := Nat.le_mul_of_pos_right h hu
  have charge : 1+h*(u+1)+(1+h*(u+1)+u+2)+2 ≤ (4*h+10)*u := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
    omega
  have base : u ≤ (4*h+10)*u := Nat.le_mul_of_pos_left _ (by omega)
  calc
    _ ≤ (4*h+10)*u + n*((4*h+10)*u) := Nat.add_le_add base (Nat.mul_le_mul hm charge)
    _ = _ := by
      rw [show (4*h+10)*(n+1)*u = (n+1)*((4*h+10)*u) by ac_rfl,
        Nat.succ_mul n ((4*h+10)*u)]
      exact Nat.add_comm ..

/-- The dyadic, integer form of HHTT Lemma 5.6 suffices for the project's
exact Candidate A. The proof constructs and prices the sampler and supplies
the required unbounded sequence of lengths for each outer size constant. -/
theorem almostFormulaSeed_of_low_error_shrinkage (shrinkage : LowErrorFormulaShrinkage) :
    AlmostFormulaSeed := by
  classical
  obtain ⟨A, J, hA, hJ, source⟩ := shrinkage
  apply almostFormulaSeed_of_round_samplers
  intro c start
  let h := 8*A
  let K := J*(2^h)^6
  let C := K*(2*c+8)
  obtain ⟨n₁, samplerBudget⟩ := seed_eventually_conjunction_budget C (4*h+10)
  obtain ⟨n₂, resourceBudget⟩ := seed_eventually_restriction_budgets (C+(2*c+8)) 3
  let j := max start (max n₁ n₂) + 1
  let n := 96*A*j
  let m := 8*j
  have hj : 0 < j := Nat.zero_lt_succ _
  have hfactor : 0 < 96*A := Nat.mul_pos (by decide) hA
  have reaches : j ≤ n := Nat.le_mul_of_pos_left _ hfactor
  have h₁ : n₁ ≤ n := by dsimp [j] at reaches; omega
  have h₂ : n₂ ≤ n := by dsimp [j] at reaches; omega
  have hstart : start ≤ n := by dsimp [j] at reaches; omega
  obtain ⟨hn, _, finalRoom⟩ := resourceBudget n h₂
  let B := 2*(c+n^2+1)
  let L := B + 3*n/2 + 2*n^2
  let k := (m+1)*(K*L)
  let degree := C+3*((n+1).log2+1)
  let u := 1+(2*degree+5)*(2*n+1)^degree
  let bits := ConjunctionSampler.sampler n degree
  let rs := DyadicRestriction.rounds bits h
  let depths (i : Nat) := i*(K*L)
  let sizes := dyadicLeafBudget A j B
  have even : n%2 = 0 := by dsimp [n]; rw [Nat.mul_assoc]; omega
  have Bpos : 0 < B := by dsimp [B]; omega
  obtain ⟨mle, liveBudget, first, last, each⟩ :=
    seed_dyadic_schedule hA hj Bpos (Nat.le_of_lt (Nat.lt_two_pow_self (n := A)))
  change m ≤ n at mle
  change sizes 0 = B*2^(3*n/2) at first
  change sizes m = B*2^(n/4) at last
  have arithmetic := seed_dyadic_depth_budget (c := c) (K := K) mle
    (s := B*2^(3*n/2)) (Nat.le_refl _)
  have kbound : k ≤ C*(n+1)^3 := arithmetic.2.1
  obtain ⟨enough, gateCap⟩ := samplerBudget n h₁
  change C*(n+1)^3 ≤ 2^degree at enough
  change (4*h+10)*(n+1)*u ≤ seedLow n at gateCap
  have kfit := Nat.le_trans kbound enough
  have bitPos : 0 < bits.length := ConjunctionSampler.sampler_length_pos .. 
  have rsPos : 0 < rs.length := DyadicRestriction.rounds_pos bitPos h
  have fair : KwiseUnbiased (2^degree) bits := ConjunctionSampler.sampler_kwise n degree
  have price (b) (hb : b ∈ bits) : HasCircuitSize (decodeTruthTable b) u := by
    simpa only [u, Nat.mul_comm] using ConjunctionSampler.sampler_hasCircuitSize hb
  have joint : DyadicCylinderLaw h k rs := DyadicRestriction.cylinder_law
    (bits := bits) (fun pins nd len => fair pins nd (Nat.le_trans len kfit)) h
  have dw : depths m ≤ k := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have co (i : Nat) (hi : i < m) (T : RestrictionTree (2^n))
      (dep : T.depth ≤ depths i) (sz : T.maxLeaves ≤ sizes i) :
      ∃ shrink : RowRestriction (2^n) → RestrictionTree (2^n),
        (∀ r ∈ rs, (shrink r).depth ≤ depths (i+1) ∧ (shrink r).maxLeaves ≤ sizes (i+1) ∧
          ∀ x v, (shrink r).eval x = some v → T.eval (fillRound r x) = some v) ∧
        (rs.map (fun r => failures (uniformFillings (2^n)) (shrink r))).sum * 2^(2*n^2) ≤
          rs.length * (failures (uniformFillings (2^n)) T * 2^(2*n^2) + (uniformFillings (2^n)).length) := by
    have small : sizes i ≤ B*2^(3*n/2) := Nat.le_trans (dyadicLeafBudget_le_initial ..) (Nat.le_of_eq first)
    have logCap := (seed_dyadic_depth_budget (c := c) (K := K) mle small).1
    have density : (2^h)^2 = 2^(16*A) := by rw [← Nat.pow_mul]; dsimp [h]; congr 1; omega
    have increment : depths i + K*L = depths (i+1) := (Nat.succ_mul ..).symm
    have nextk : depths (i+1) ≤ k := Nat.mul_le_mul_right _ (by omega : i+1 ≤ m+1)
    have depthOK : T.depth + K*L ≤ depths (i+1) := Nat.le_trans
      (Nat.add_le_add_right dep _) (Nat.le_of_eq increment)
    obtain ⟨g, all, err⟩ := source (2^n) h (2*n^2) L (sizes i) k (Nat.two_pow_pos _)
      (Nat.mul_pos (by decide) hA) (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
      (density ▸ (each i hi).1) logCap T sz (Nat.le_trans depthOK nextk) rs rsPos joint
    refine ⟨g, fun r hr => ?_, err⟩
    obtain ⟨height, shrink, sound⟩ := all r hr
    refine ⟨Nat.le_trans height depthOK, ?_, sound⟩
    apply Nat.le_of_mul_le_mul_right (hc := Nat.two_pow_pos (16*A))
    rw [density] at shrink
    exact Nat.le_trans shrink (by rw [Nat.mul_comm (sizes (i+1))]; exact (each i hi).2)
  let choose i r (T : RestrictionTree (2^n)) :=
    if fit : i < m ∧ T.depth ≤ depths i ∧ T.maxLeaves ≤ sizes i then
      Classical.choose (co i fit.1 T fit.2.1 fit.2.2) r else .failure
  have oneRound : OneRound rs (uniformFillings (2^n)) fillRound choose depths sizes m 1 (2^(2*n^2)) := by
    constructor
    · intro i hi T hd hs r hr
      have ⟨d,l,_⟩ := (Classical.choose_spec (co i hi T hd hs)).1 r hr
      simpa only [choose, dite_eq_left (show i < m ∧ _ ∧ _ from ⟨hi,hd,hs⟩)] using And.intro d l
    · intro i hi T hd hs r hr
      simpa only [choose, dite_eq_left (show i < m ∧ _ ∧ _ from ⟨hi,hd,hs⟩)] using
        ((Classical.choose_spec (co i hi T hd hs)).1 r hr).2.2
    · intro i hi T hd hs
      simpa only [choose, dite_eq_left (show i < m ∧ _ ∧ _ from ⟨hi,hd,hs⟩), Nat.one_mul] using
        (Classical.choose_spec (co i hi T hd hs)).2
  refine ⟨n, hstart, hn, ⟨{
    rounds := rs, fillers := bits, steps := m, denominator := 2^h
    starCost := 1+h*(u+1), oneCost := (1+h*(u+1))+u+2, fillerCost := u
    depthBudget := depths, leafBudget := sizes, choose := choose
    rounds_pos := rsPos, fillers_pos := bitPos, denominator_pos := Nat.two_pow_pos _, num_steps := mle
    regular := DyadicRestriction.regular fair (Nat.two_pow_pos _) h
    live_budget := Nat.le_of_eq liveBudget
    independent := fun pins nd len => fair pins nd (Nat.le_trans len (Nat.le_trans dw kfit))
    round_cost := DyadicRestriction.round_cost price h, filler_cost := price
    cheap_budget := Nat.le_trans (history_gate_budget (h := h) (u := u) (by dsimp [u]; omega) mle) gateCap
    initial_budget := fun S r hs hr => Nat.le_trans (seed_initial_transcript_budget even hs hr) (Nat.le_of_eq first.symm)
    final_budget := ?_, one_round := oneRound }⟩⟩
  have Ppos : 0 < (n+1)^3 := Nat.pow_pos (Nat.zero_lt_succ _)
  have n2 : n^2 ≤ (n+1)^3 := by
    have bigger := Nat.pow_le_pow_left (Nat.le_succ n) 2
    exact Nat.le_trans bigger (Nat.pow_le_pow_right (Nat.zero_lt_succ _) (by decide))
  have Bbound : B ≤ (C+(2*c+8))*(n+1)^3 := by
    have const := Nat.le_mul_of_pos_right c Ppos
    dsimp [B]
    simp only [Nat.add_mul, Nat.mul_assoc]
    omega
  have dbound := Nat.le_trans (Nat.le_trans dw kbound)
    (Nat.mul_le_mul_right ((n+1)^3) (Nat.le_add_right C (2*c+8)))
  rw [last]
  have lb := Nat.mul_le_mul_right (2^(n/4)) Bbound
  omega

/-- A bounded-read formula tail alone suffices for the exact seed. -/
theorem almostFormulaSeed_of_boundedRead (bounded : BoundedReadFormulaShrinkage) :
    AlmostFormulaSeed :=
  almostFormulaSeed_of_low_error_shrinkage (lowErrorFormulaShrinkage_of_boundedRead bounded)

/-- The only supplied estimate is a mean bound for one formula on a
fully independent restriction. The concentration and transfer are proved locally. -/
theorem almostFormulaSeed_of_small_block_mean (mean : RestrictionBlockShrinkage.SmallBlockMean) :
    AlmostFormulaSeed :=
  almostFormulaSeed_of_boundedRead (RestrictionBlockShrinkage.bounded_read_of_small_block_mean mean)

end PnpResearch
