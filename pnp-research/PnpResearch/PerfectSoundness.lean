import PnpResearch.IsolationGapBound
import PnpResearch.RestrictionSampling
import PnpResearch.TwoAnchorGap

/-! Perfect-soundness consequences of the deterministic lower bounds.
A finite list of circuit outcomes is sampled uniformly, with repetitions
representing multiplicities of equally likely coin strings. -/

namespace PnpResearch.PerfectSoundness

open GroupForest PinMatchingAudit ParametricSampler IsolationDescent IsolationGapBound

/-- A single deterministic outcome, including its accepting polarity. -/
structure Outcome (w : Nat) where
  circuit : CutSchedule w
  singleOutput : selectors circuit = 1
  accept : List Bool → Bool

def Outcome.accepts (c : Outcome w) (x : Assignment w) : Bool :=
  c.accept (c.circuit.observe x).2

/-- The union bound fixes one outcome that accepts every listed word.
Pointwise false-negative probabilities are bounded by `errorNum / errorDen`
using integer cross multiplication. -/
theorem exists_accepts_menu (coins : List (Outcome w)) (menu : List (Assignment w))
    (nonempty : 0 < coins.length) {errorNum errorDen : Nat}
    (room : menu.length * errorNum < errorDen)
    (err : ∀ x ∈ menu, coins.countP (fun c => !c.accepts x) * errorDen ≤
      coins.length * errorNum) :
    ∃ c ∈ coins, ∀ x ∈ menu, c.accepts x = true := by
  apply Classical.byContradiction
  intro hnone
  have bad (c) (hc : c ∈ coins) : menu.any (fun x => !c.accepts x) = true := by
    cases h : menu.any (fun x => !c.accepts x) with
    | true => rfl
    | false =>
      exfalso
      refine hnone ⟨c, hc, fun x hx => ?_⟩
      simpa using List.any_eq_false.mp h x hx
  have hcount := scaled_union_le coins menu (fun x c => !c.accepts x) errorDen
    (coins.length * errorNum) err
  rw [List.countP_eq_length.mpr bad] at hcount
  have hstrict : menu.length * (coins.length * errorNum) < coins.length * errorDen := by
    rw [← Nat.mul_assoc, Nat.mul_comm menu.length coins.length, Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left room nonempty
  omega

/-- At false-negative error at most one third, a perfectly sound circuit
distribution inherits the deterministic complementary-pair bound. -/
theorem two_anchor (coins : List (Outcome w)) (nonempty : 0 < coins.length)
    (base : Fin 2 → Assignment w) (comp : ∀ i, base 1 i = !base 0 i)
    (err : ∀ i, coins.countP (fun c => !c.accepts (base i)) * 3 ≤ coins.length)
    (cat : List (Assignment w)) (covers : ∀ c ∈ coins, ∀ x, c.accepts x = true → x ∈ cat)
    {H : Nat} (cap : cat.length.log2 ≤ H) :
    ∃ c ∈ coins, (2 * w - gates c.circuit) ^ 2 ≤ 100 * w * (H + 1) := by
  let menu := [base 0, base 1]
  have error : ∀ x ∈ menu, coins.countP (fun c => !c.accepts x) * 3 ≤ coins.length * 1 := by
    intro x hx
    simp only [menu, List.mem_cons, List.not_mem_nil, or_false, Nat.mul_one] at hx ⊢
    rcases hx with rfl | rfl
    · exact err 0
    · exact err 1
  obtain ⟨c, hc, yes⟩ := exists_accepts_menu coins menu nonempty (by simp [menu]) error
  have hbase : ∀ i, c.accepts (base i) = true := by
    intro i
    apply yes
    cases i using Fin.cases with
    | zero => simp [menu]
    | succ j =>
      have hj : j = 0 := Fin.ext (by omega)
      simp [hj, menu]
  refine ⟨c, hc, ?_⟩
  simpa only [Nat.pow_two] using AnchorProjection.two_anchor_finite c.circuit c.singleOutput
    (fun bits => c.accept bits = true) base comp hbase cat (covers c hc) cap

private theorem menu_bound_eventually_lt (depth : Nat) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, (n ^ 2 + 2) * (n ^ 2 + 1) ^ depth < 2 ^ n := by
  obtain ⟨n₀, hpoly⟩ := poly_le_two_pow (2 ^ (depth + 1) + 1) (2 * (depth + 1)) 1 (by decide)
  refine ⟨n₀, fun n hn => ?_⟩
  have hsq : n ^ 2 + 2 ≤ 2 * (n + 1) ^ 2 := by
    have expand : n ^ 2 + 2 * n + 1 = (n + 1) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.one_mul]
      omega
    rw [← expand]
    omega
  have hsq' : n ^ 2 + 1 ≤ 2 * (n + 1) ^ 2 := by omega
  have hpow : 0 < (n + 1) ^ (2 * (depth + 1)) := Nat.pow_pos (Nat.succ_pos n)
  have hbound := hpoly n hn
  rw [Nat.div_one, Nat.add_mul, Nat.one_mul] at hbound
  calc
    (n ^ 2 + 2) * (n ^ 2 + 1) ^ depth ≤ (2 * (n + 1) ^ 2) * (2 * (n + 1) ^ 2) ^ depth :=
      Nat.mul_le_mul hsq (Nat.pow_le_pow_left hsq' depth)
    _ = 2 ^ (depth + 1) * (n + 1) ^ (2 * (depth + 1)) := by
      rw [Nat.mul_comm, ← Nat.pow_succ, Nat.mul_pow, ← Nat.pow_mul]
    _ < 2 ^ n := by omega

/-- With false-negative error at most `1/N` and perfect soundness, at least
one supported circuit has the same gate lower bound as a deterministic circuit.
The catalog covers every accepting outcome and the YES cost is measured in
De Morgan gates. Both conditions are per truth table. -/
theorem sparse_language_eventually (P : Params) (k : Nat) (hk : 0 < k) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ t ≤ 2 ^ (n - n / k),
      ∀ coins : List (Outcome (2 ^ n)), 0 < coins.length →
      (∀ f : BoolFunction n, HasCircuitSize f (karatsubaMenuBudget P n) →
        coins.countP (fun c => !c.accepts (encodeTruthTable f)) * 2 ^ n ≤ coins.length) →
      ∀ cat : List (Assignment (2 ^ n)),
        (∀ c ∈ coins, ∀ x, c.accepts x = true → x ∈ cat) →
        cat.length ≤ circuitCountBound n t →
        ∃ c ∈ coins, (26 * P.q + P.p) * 2 ^ n ≤ 14 * P.q * gates c.circuit := by
  obtain ⟨n₀, family⟩ := sparse_language_test_family_eventually P k hk
  obtain ⟨n₁, n_large⟩ := menu_bound_eventually_lt P.depth
  refine ⟨max n₀ n₁, fun n hn t ht coins nonempty err cat covers cap => ?_⟩
  obtain ⟨menu, len, cheap, lower⟩ := family n (by omega)
  have room : menu.length * 1 < 2 ^ n := by
    rw [Nat.mul_one]
    exact Nat.lt_of_le_of_lt len (n_large n (by omega))
  have error : ∀ x ∈ menu, coins.countP (fun c => !c.accepts x) * 2 ^ n ≤ coins.length * 1 := by
    intro x hx
    simpa only [encode_decode_truthTable, Nat.mul_one] using err (decodeTruthTable x) (cheap x hx)
  obtain ⟨c, hc, yes⟩ := exists_accepts_menu coins menu nonempty room error
  exact ⟨c, hc, lower t ht c.circuit c.singleOutput (fun bits => c.accept bits = true)
    yes cat (covers c hc) cap⟩

/-- Perfect-soundness Gap-MCSP for the De Morgan inner basis. Taking `a = t`
gives exact MCSP at the same threshold. -/
theorem gap_mcsp_eventually (P : Params) (k : Nat) (hk : 0 < k) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ t ≤ 2 ^ (n - n / k), ∀ a, karatsubaMenuBudget P n ≤ a →
      ∀ coins : List (Outcome (2 ^ n)), 0 < coins.length →
        (∀ f : BoolFunction n, GapYes a f →
          coins.countP (fun c => !c.accepts (encodeTruthTable f)) * 2 ^ n ≤ coins.length) →
        (∀ c ∈ coins, ∀ x, c.accepts x = true → circuitComplexity (decodeTruthTable x) ≤ t) →
        ∃ c ∈ coins, (26 * P.q + P.p) * 2 ^ n ≤ 14 * P.q * gates c.circuit := by
  obtain ⟨n₀, lower⟩ := sparse_language_eventually P k hk
  refine ⟨n₀, fun n hn t ht a ha coins nonempty err sound => ?_⟩
  let cat := (smallFunctions n t).map encodeTruthTable
  apply lower n hn t ht coins nonempty _ cat _ (by simpa [cat] using smallFunctions_length_le n t)
  · exact fun f hf => err f (circuitComplexity_le_iff.mpr (hasCircuitSize_mono ha hf))
  · intro c hc x hx
    exact List.mem_map.mpr ⟨decodeTruthTable x,
      mem_smallFunctions (circuitComplexity_le_iff.mp (sound c hc x hx)), encode_decode_truthTable x⟩

/-- Perfect-soundness Gap-MCSP for the full-binary inner basis. -/
theorem binary_gap_mcsp_eventually (P : Params) (k : Nat) (hk : 0 < k) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ t ≤ 2 ^ (n - n / k), ∀ a, karatsubaMenuBudget P n ≤ a →
      ∀ coins : List (Outcome (2 ^ n)), 0 < coins.length →
        (∀ f : BoolFunction n, BinaryBasisCatalog.Fits f a →
          coins.countP (fun c => !c.accepts (encodeTruthTable f)) * 2 ^ n ≤ coins.length) →
        (∀ c ∈ coins, ∀ x, c.accepts x = true → BinaryBasisCatalog.Fits (decodeTruthTable x) t) →
        ∃ c ∈ coins, (26 * P.q + P.p) * 2 ^ n ≤ 14 * P.q * gates c.circuit := by
  obtain ⟨n₀, lower⟩ := sparse_language_eventually P k hk
  refine ⟨max 1 n₀, fun n hn t ht a ha coins nonempty err sound => ?_⟩
  let cat := (BinaryBasisCatalog.catalog n t).map encodeTruthTable
  apply lower n (by omega) t ht coins nonempty _ cat _
    (by simpa [cat] using BinaryBasisCatalog.size_bound n t)
  · exact fun f hf => err f (fits_of_hasCircuitSize (by omega) (hasCircuitSize_mono ha hf))
  · intro c hc x hx
    exact List.mem_map.mpr ⟨decodeTruthTable x,
      BinaryBasisCatalog.covers (sound c hc x hx), encode_decode_truthTable x⟩

end PnpResearch.PerfectSoundness
