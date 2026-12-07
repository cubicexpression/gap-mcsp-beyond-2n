import PnpResearch.IsolationGapBound
import PnpResearch.PerfectSoundness
import PnpResearch.SharingLadderAudit

namespace PnpResearch.IsolationGapBound.Regression

open GroupForest PinMatchingAudit

-- Exact arithmetic witnesses for rational slopes strictly below `2 + (log₂ 7 - 2) / 14`.
example : BelowIsolationConstant 72 35 := belowIsolationConstant_72_35

-- Tighter rational slope `893 / 434 > 72 / 35` witnessed by `2^87 < 7^31`.
example : 72 * 434 < 893 * 35 := by decide

example : BelowIsolationConstant 893 434 :=
  belowIsolationConstant_of_pow (p := 87) (q := 31) (by decide) (by decide)

-- Instantiation of the exact 72/35 bound at β = 1/4, c = 1 for both inner bases.
example :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      let t := 2 ^ (1 * n / 4)
      let a := t / (1 * n)
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 → ∀ accept : List Bool → Prop,
        (∀ f : BoolFunction n, GapYes a f → accept (d.observe (encodeTruthTable f)).2) →
        (∀ x, accept (d.observe x).2 → circuitComplexity (decodeTruthTable x) ≤ t) →
        72 * 2 ^ n ≤ 35 * gates d :=
  isolation_72_35_beta_eventually 1 4 1 (by decide) (by decide) (by decide)

example :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      let t := 2 ^ (1 * n / 4)
      let a := t / (1 * n)
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 → ∀ accept : List Bool → Prop,
        (∀ f : BoolFunction n, BinaryBasisCatalog.Fits f a → accept (d.observe (encodeTruthTable f)).2) →
        (∀ x, accept (d.observe x).2 → BinaryBasisCatalog.Fits (decodeTruthTable x) t) →
        72 * 2 ^ n ≤ 35 * gates d :=
  binary_isolation_72_35_beta_eventually 1 4 1 (by decide) (by decide) (by decide)

-- Instantiation of the Dedekind-cut symbolic slope bound strictly above 72/35 (at 893/434).
example :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      let t := 2 ^ (1 * n / 4)
      let a := t / (1 * n)
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 → ∀ accept : List Bool → Prop,
        (∀ f : BoolFunction n, BinaryBasisCatalog.Fits f a → accept (d.observe (encodeTruthTable f)).2) →
        (∀ x, accept (d.observe x).2 → BinaryBasisCatalog.Fits (decodeTruthTable x) t) →
        893 * 2 ^ n ≤ 434 * gates d :=
  binary_isolation_slope_beta_eventually 893 434 1 4 1
    (belowIsolationConstant_of_pow (p := 87) (q := 31) (by decide) (by decide))
    (by decide) (by decide) (by decide)

-- Exact sparse MCSP[s(n)] (zero gap, a = t = s) at s ≥ ⌈n^{5/3}⌉ and s ≥ ⌈n^{7/4}⌉.
example :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ s : Nat,
      n ^ 5 ≤ s ^ 3 → s ≤ 2 ^ (n - n / 4) →
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 → ∀ accept : List Bool → Prop,
        (∀ f : BoolFunction n,
          accept (d.observe (encodeTruthTable f)).2 ↔ circuitComplexity f ≤ s) →
        72 * 2 ^ n ≤ 35 * gates d :=
  exact_mcsp_5_3_slope_eventually 72 35 4 belowIsolationConstant_72_35 (by decide)

example :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ s : Nat,
      n ^ 7 ≤ s ^ 4 → s ≤ 2 ^ (n - n / 4) →
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 → ∀ accept : List Bool → Prop,
        (∀ f : BoolFunction n,
          accept (d.observe (encodeTruthTable f)).2 ↔ BinaryBasisCatalog.Fits f s) →
        893 * 2 ^ n ≤ 434 * gates d :=
  binary_exact_mcsp_7_4_slope_eventually 893 434 4
    (belowIsolationConstant_of_pow (p := 87) (q := 31) (by decide) (by decide))
    (by decide)

-- Discharged QuadraticAddressSampler hypothesis in SharingLadderAudit.
example : SharingLadderAudit.QuadraticAddressSampler :=
  SharingLadderAudit.quadraticAddressSampler

-- Perfect soundness at exact full-binary MCSP[s], with YES error at most 1/N.
example :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ s : Nat,
      n ^ 5 ≤ s ^ 3 → s ≤ 2 ^ (n - n / 4) →
      ∀ coins : List (PerfectSoundness.Outcome (2 ^ n)), 0 < coins.length →
        (∀ f : BoolFunction n, BinaryBasisCatalog.Fits f s →
          coins.countP (fun c => !c.accepts (encodeTruthTable f)) * 2 ^ n ≤ coins.length) →
        (∀ c ∈ coins, ∀ x, c.accepts x = true → BinaryBasisCatalog.Fits (decodeTruthTable x) s) →
        ∃ c ∈ coins, 72 * 2 ^ n ≤ 35 * gates c.circuit := by
  let P : IsolationDescent.Params := ⟨14, 5, by decide, by decide, by decide⟩
  obtain ⟨n₀, lower⟩ := PerfectSoundness.binary_gap_mcsp_eventually P 4 (by decide)
  obtain ⟨n₁, budget⟩ := karatsubaMenuBudget_eventually_le_pow_5_3 P
  refine ⟨max n₀ n₁, fun n hn s hlow hhigh coins nonempty err sound => ?_⟩
  obtain ⟨c, hc, hsize⟩ := lower n (by omega) s hhigh s (budget n (by omega) s hlow)
    coins nonempty err sound
  change 144 * 2 ^ n ≤ 70 * gates c.circuit at hsize
  exact ⟨c, hc, by omega⟩

end PnpResearch.IsolationGapBound.Regression
