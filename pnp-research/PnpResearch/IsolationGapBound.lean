import PnpResearch.IsolationDescent
import PnpResearch.KaratsubaSampler

/-! End-to-end unrestricted circuit lower bounds beyond `2N` for Gap-MCSP:
- Exact rational intermediate bound: `72 * 2^n ≤ 35 * gates d` (`2 + 2/35 = 72/35`),
- General symbolic bound: `(26 * q + p) * 2^n ≤ 14 * q * gates d` for every
  `0 < q`, `2 * q < p`, `2^p < 7^q` (approaching `2 + (log₂ 7 - 2)/14`),
- Dedekind-cut rational slope interface `BelowIsolationConstant num den`,
- Both De Morgan (`GapYes`/`circuitComplexity`) and full-binary (`BinaryBasisCatalog.Fits`)
  inner circuit models, and explicit Gap-MCSP `β`-threshold corollaries at
  `t = 2^(⌊β n⌋)`, `a = ⌊t / (c n)⌋` for every rational `0 < β < 1` and `c ≥ 1`. -/

namespace PnpResearch.IsolationGapBound

open GroupForest PinMatchingAudit ParametricSampler IsolationDescent
open scoped Classical

/-! ### Section 1: Pure-`Nat` polynomial-vs-exponential domination helpers -/

private theorem two_mul_add_two_le_two_pow (u : Nat) (hu : 4 ≤ u) :
    2 * u + 2 ≤ 2 ^ u := by
  induction u with
  | zero => omega
  | succ m ih =>
    by_cases hm : 4 ≤ m
    · have h1 := ih hm
      rw [Nat.pow_succ]
      omega
    · have : m = 3 := by omega
      subst this; decide

private theorem linear_le_two_pow (A : Nat) :
    ∃ u₀ : Nat, ∀ u ≥ u₀, A * (u + 1) ≤ 2 ^ u := by
  refine ⟨2 * (A + 8), fun u hu => ?_⟩
  let h := u / 2
  have hh_ge : A + 8 ≤ h := by dsimp [h]; omega
  have h1 : A ≤ 2 ^ h := by
    have := Nat.lt_two_pow_self (n := h)
    omega
  have h2 : u + 1 ≤ 2 ^ h := by
    have := two_mul_add_two_le_two_pow h (by omega)
    omega
  calc A * (u + 1) ≤ 2 ^ h * 2 ^ h := Nat.mul_le_mul h1 h2
    _ = 2 ^ (h + h) := (Nat.pow_add 2 h h).symm
    _ ≤ 2 ^ u := Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp [h]; omega)

/-- Every fixed polynomial `C * (n + 1)^d` is eventually dominated by `2^(n / k)`. -/
theorem poly_le_two_pow (C d k : Nat) (hk : 0 < k) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, C * (n + 1) ^ d ≤ 2 ^ (n / k) := by
  let S := d + 1
  obtain ⟨u₁, hu₁⟩ := linear_le_two_pow (S * k)
  let u₀ := max (C + 1) u₁
  refine ⟨(u₀ * S) * k, fun n hn => ?_⟩
  let m := n / k
  let u := m / S
  have hm_ge : u₀ * S ≤ m := (Nat.le_div_iff_mul_le hk).mpr hn
  have hu_ge : u₀ ≤ u := (Nat.le_div_iff_mul_le (by dsimp [S]; omega : 0 < S)).mpr hm_ge
  have hC_le : C ≤ 2 ^ u := by
    have := Nat.lt_two_pow_self (n := u)
    have : C < u := by omega
    omega
  have hn_lt : n < (m + 1) * k := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self m)
  have hm_lt : m < (u + 1) * S := (Nat.div_lt_iff_lt_mul (by dsimp [S]; omega : 0 < S)).mp (Nat.lt_succ_self u)
  have hn_le : n + 1 ≤ S * k * (u + 1) := by
    have h1 : m + 1 ≤ (u + 1) * S := by omega
    have h2 : (m + 1) * k ≤ (u + 1) * S * k := Nat.mul_le_mul_right k h1
    have heq : (u + 1) * S * k = S * k * (u + 1) := by ac_rfl
    omega
  have hpow_le : (n + 1) ^ d ≤ (2 ^ u) ^ d :=
    Nat.pow_le_pow_left (Nat.le_trans hn_le (hu₁ u (by omega))) d
  have hmul : C * (n + 1) ^ d ≤ 2 ^ u * (2 ^ u) ^ d := Nat.mul_le_mul hC_le hpow_le
  have hexp : 2 ^ u * (2 ^ u) ^ d = 2 ^ (u * S) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm]
  have huS_le : u * S ≤ m := by
    rw [Nat.mul_comm]; exact Nat.mul_div_le m S
  exact Nat.le_trans hmul (by rw [hexp]; exact Nat.pow_le_pow_right (by decide : 0 < 2) huS_le)

private theorem log_mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases hz : a = 0
  · simp [hz]
  · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le hz) h)

private theorem log_circuitCountBound (n t : Nat) (ht : t ≤ 2 ^ n) :
    (circuitCountBound n t).log2 + 1 ≤ 9 * (n + 1) * (t + 1) := by
  let w := n + t + 2
  have nsmall := Nat.lt_two_pow_self (n := n)
  have p := Nat.two_pow_pos n
  have width : w ≤ 2 ^ (n + 2) := by simp only [Nat.pow_add]; dsimp [w]; omega
  have tsmall : t + 1 ≤ 2 ^ (n + 2) := by simp only [Nat.pow_add]; omega
  let e := 2 * (n + 2) + 4
  have head : (t + 1) * w ≤ 2 ^ e := calc
    _ ≤ 2 ^ (n + 2) * 2 ^ (n + 2) := Nat.mul_le_mul tsmall width
    _ ≤ 2 ^ e := by rw [← Nat.pow_add]; apply Nat.pow_le_pow_right (by decide); dsimp [e]; omega
  have body : 16 * w ^ 2 ≤ 2 ^ e := calc
    _ ≤ 16 * (2 ^ (n + 2)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left width 2)
    _ = 2 ^ e := by
      change 2 ^ 4 * (2 ^ (n + 2)) ^ 2 = 2 ^ (2 * (n + 2) + 4)
      rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
  have bound : circuitCountBound n t ≤ 2 ^ (e * (t + 1)) := calc
    _ ≤ 2 ^ e * (2 ^ e) ^ t := Nat.mul_le_mul head (Nat.pow_le_pow_left body t)
    _ = _ := by rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.add_comm e]
  have logged := log_mono bound
  rw [Nat.log2_two_pow] at logged
  have h := Nat.mul_le_mul_right (t + 1) (show e + 1 ≤ 9 * (n + 1) by dsimp [e]; omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

/-! ### Section 2: Master asymptotic reduction from `isolation_descent_finite` -/

/-- Master asymptotic bound: for any `P : Params` and `k > 0`, eventually for all `n ≥ n₀`
and `t ≤ 2^(n - n/k)`, any single-output unrestricted circuit accepting every menu word
(every function of De Morgan circuit size at most `menuBudgetCoeff ... * (n+1)^(max bOrder 1)`)
whose accepting set is covered by a catalog of size at most `circuitCountBound n t`
must have `(26 * P.q + P.p) * 2^n ≤ 14 * P.q * gates d`. -/
private theorem isolation_master_eventually (P : Params) (k : Nat) (hk : 0 < k) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ t ≤ 2 ^ (n - n / k),
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 →
      ∀ accept : List Bool → Prop,
        (∀ f : BoolFunction n,
          HasCircuitSize f (menuBudgetCoeff P.bOrder P.h_pin P.depth * (n + 1) ^ (max P.bOrder 1)) →
          accept (d.observe (encodeTruthTable f)).2) →
        ∀ cat : List (Assignment (2 ^ n)),
          (∀ x, accept (d.observe x).2 → x ∈ cat) →
          cat.length ≤ circuitCountBound n t →
          (26 * P.q + P.p) * 2 ^ n ≤ 14 * P.q * gates d := by
  let K_coeff := max (100 * (P.D * P.D))
    (max (230400 * (P.q' * P.q')) (max (640 * P.q') (128 * P.q' + 100)))
  let C_big := 2 ^ P.depth * K_coeff * 18 * 2 ^ (P.depth + 2)
  let deg_big := 2 * P.depth + 3
  obtain ⟨n₁, hn₁⟩ := poly_le_two_pow (C_big + 1) deg_big k hk
  let n_thr := max 2 (max (EmpiricalThinning.threshold (3 * P.K_base) P.den)
    (EmpiricalThinning.threshold 12 P.den))
  refine ⟨max n₁ n_thr, fun n hn t ht d hone accept hyes cat hcov hcat_le => ?_⟩
  have hn_pos : 0 < n := by omega
  have hbudB : EmpiricalThinning.threshold (3 * P.K_base) P.den ≤ n := by omega
  have hbudM : EmpiricalThinning.threshold 12 P.den ≤ n := by omega
  have hden_pos : 0 < P.den := by have := P.den_ge_8; omega
  obtain ⟨empBases, empMasks, hb_sub, hm_sub, hb_pos, hb_le, hm_pos, hm_le, closeB, closeM⟩ :=
    hereditary_libraries_param n P.bOrder P.h_pin P.K_base P.den hn_pos hden_pos hbudB hbudM
  -- Suppose for contradiction that `14 * P.q * gates d < (26 * P.q + P.p) * 2^n`
  apply Nat.le_of_not_gt
  intro hlt
  have hsmall_gates : 14 * P.q * gates d ≤ (26 * P.q + P.p) * 2 ^ n := Nat.le_of_lt hlt
  let H := (circuitCountBound n t).log2
  have hcap : cat.length.log2 ≤ H := log_mono hcat_le
  -- Check that `d` accepts every depth-`≤ P.depth` menu word
  have hyes_menu : ∀ b ∈ (fun _ => false) :: (fun _ => true) :: empBases,
      ∀ rs, rs ⊆ empMasks → rs.length ≤ P.depth →
        accept (d.observe (HereditaryMenu.overlay rs b)).2 := by
    intro b hb rs hrs hlen
    have hb_pool : b ∈ basePool n P.bOrder := by
      rcases List.mem_cons.mp hb with rfl | h1
      · exact .head _
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact .tail _ (.head _)
        · exact .tail _ (.tail _ (hb_sub h2))
    have hprice : HasCircuitSize (decodeTruthTable (HereditaryMenu.overlay rs b))
        (menuBudgetCoeff P.bOrder P.h_pin P.depth * (n + 1) ^ (max P.bOrder 1)) := by
      apply hasCircuitSize_mono _ (overlay_price hb_pool rs (fun x hx => hm_sub (hrs hx)))
      exact Nat.le_trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) _)
        (polynomial_budget_param n P.bOrder P.h_pin P.depth)
    have hacc := hyes _ hprice
    rwa [encode_decode_truthTable] at hacc
  -- Invoke `isolation_descent_finite`
  have hbound := isolation_descent_finite P empBases empMasks hb_pos hm_pos closeB closeM
    d hone accept hyes_menu cat hcov hcap hsmall_gates
  -- Now show `2 ^ P.depth * max B (100 * (P.D * P.D) * (H + 1)) < 2 ^ n`, contradiction!
  let menuMaxLen := (empBases.length + 2) * (empMasks.length + 1) ^ P.depth
  let B := P.cutoff H menuMaxLen
  have hH_le : H + 1 ≤ 18 * (n + 1) * 2 ^ (n - n / k) := by
    have htop : 2 ^ (n - n / k) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _)
    have h1 := log_circuitCountBound n t (Nat.le_trans ht htop)
    have h2 : t + 1 ≤ 2 * 2 ^ (n - n / k) := by have := Nat.two_pow_pos (n - n / k); omega
    have h3 : 9 * (n + 1) * (t + 1) ≤ 9 * (n + 1) * (2 * 2 ^ (n - n / k)) := Nat.mul_le_mul_left _ h2
    have heq : 9 * (n + 1) * (2 * 2 ^ (n - n / k)) = 18 * (n + 1) * 2 ^ (n - n / k) := by grind
    omega
  have hmenu_bound : menuMaxLen + 1 ≤ 2 ^ (P.depth + 2) * (n + 1) ^ (2 * P.depth + 2) := by
    have hsq_le : n ^ 2 + 2 ≤ 2 * (n + 1) ^ 2 := by
      have h1 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by
        rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      omega
    have hsq_le1 : n ^ 2 + 1 ≤ 2 * (n + 1) ^ 2 := by omega
    have hbase_le : empBases.length + 2 ≤ 2 * (n + 1) ^ 2 := by omega
    have hmask_le : (empMasks.length + 1) ^ P.depth ≤ (2 * (n + 1) ^ 2) ^ P.depth :=
      Nat.pow_le_pow_left (by omega) P.depth
    have hprod : menuMaxLen ≤ 2 * (n + 1) ^ 2 * (2 * (n + 1) ^ 2) ^ P.depth :=
      Nat.mul_le_mul hbase_le hmask_le
    have hpow_eq : 2 * (n + 1) ^ 2 * (2 * (n + 1) ^ 2) ^ P.depth =
        2 ^ (P.depth + 1) * (n + 1) ^ (2 * P.depth + 2) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.pow_succ 2 P.depth, Nat.pow_add (n + 1) (2 * P.depth) 2]
      ac_rfl
    have hge1 : 1 ≤ 2 ^ (P.depth + 1) * (n + 1) ^ (2 * P.depth + 2) :=
      Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.succ_pos n))
    have hpow2 : 2 ^ (P.depth + 2) = 2 ^ (P.depth + 1) + 2 ^ (P.depth + 1) := by
      rw [Nat.pow_succ, Nat.mul_two]
    rw [hpow2, Nat.add_mul]
    rw [hpow_eq] at hprod
    omega
  have hB_le : max B (100 * (P.D * P.D) * (H + 1)) ≤ K_coeff * (menuMaxLen + 1) * (H + 1) := by
    have h1 : 100 * (P.D * P.D) * (H + 1) ≤ K_coeff * (menuMaxLen + 1) * (H + 1) := by
      have ha : 100 * (P.D * P.D) ≤ K_coeff := Nat.le_max_left ..
      have hb : K_coeff * 1 ≤ K_coeff * (menuMaxLen + 1) := Nat.mul_le_mul_left _ (by omega)
      exact Nat.mul_le_mul_right (H + 1) (by omega)
    have h2 : 230400 * (P.q' * P.q') * (menuMaxLen * H + 1) ≤ K_coeff * (menuMaxLen + 1) * (H + 1) := by
      have ha : 230400 * (P.q' * P.q') ≤ K_coeff :=
        Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
      have hb : menuMaxLen * H + 1 ≤ (menuMaxLen + 1) * (H + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      have hc := Nat.mul_le_mul ha hb
      rw [← Nat.mul_assoc K_coeff] at hc
      exact hc
    have h3 : 640 * P.q' * (menuMaxLen + 1) * (H + 1) ≤ K_coeff * (menuMaxLen + 1) * (H + 1) := by
      have ha : 640 * P.q' ≤ K_coeff :=
        Nat.le_trans (Nat.le_max_left ..) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)
    have h4 : 128 * P.q' + 100 ≤ K_coeff * (menuMaxLen + 1) * (H + 1) := by
      have ha : 128 * P.q' + 100 ≤ K_coeff :=
        Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
      have hb : 1 ≤ (menuMaxLen + 1) * (H + 1) := Nat.mul_pos (by omega) (by omega)
      have hc := Nat.mul_le_mul ha hb
      rw [Nat.mul_one] at hc
      rwa [← Nat.mul_assoc] at hc
    dsimp [B, Params.cutoff]
    omega
  have htot : 2 ^ P.depth * max B (100 * (P.D * P.D) * (H + 1)) ≤
      C_big * (n + 1) ^ deg_big * 2 ^ (n - n / k) := by
    have h1 := Nat.mul_le_mul_left (2 ^ P.depth) hB_le
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left K_coeff hmenu_bound) hH_le
    have h3 := Nat.mul_le_mul_left (2 ^ P.depth) h2
    have heq : 2 ^ P.depth * (K_coeff * (2 ^ (P.depth + 2) * (n + 1) ^ (2 * P.depth + 2)) *
        (18 * (n + 1) * 2 ^ (n - n / k))) =
        C_big * (n + 1) ^ deg_big * 2 ^ (n - n / k) := by
      dsimp [C_big, deg_big]
      have hpow : (n + 1) ^ (2 * P.depth + 3) = (n + 1) ^ (2 * P.depth + 2) * (n + 1) :=
        Nat.pow_succ (n + 1) (2 * P.depth + 2)
      rw [hpow]
      ac_rfl
    have h4 : 2 ^ P.depth * (K_coeff * (menuMaxLen + 1) * (H + 1)) ≤
        C_big * (n + 1) ^ deg_big * 2 ^ (n - n / k) := by
      rw [← heq]; exact h3
    exact Nat.le_trans h1 h4
  have hpoly : (C_big + 1) * (n + 1) ^ deg_big ≤ 2 ^ (n / k) := hn₁ n (by omega)
  have hpow_pos : 0 < (n + 1) ^ deg_big := Nat.pow_pos (Nat.succ_pos n)
  have hstrict_poly : C_big * (n + 1) ^ deg_big < 2 ^ (n / k) := by
    rw [Nat.add_mul, Nat.one_mul] at hpoly
    omega
  have hstrict_full : C_big * (n + 1) ^ deg_big * 2 ^ (n - n / k) < 2 ^ n := by
    have hmul := Nat.mul_lt_mul_of_pos_right hstrict_poly (Nat.two_pow_pos (n - n / k))
    have hjoin : 2 ^ (n / k) * 2 ^ (n - n / k) = 2 ^ n := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.div_le_self n k)]
    omega
  change 2 ^ n ≤ 2 ^ P.depth * max B (100 * (P.D * P.D) * (H + 1)) at hbound
  omega

/-! ### Section 3: Main unrestricted Gap-MCSP lower bounds (both inner bases) -/

/-- General unrestricted binary circuit lower bound for De Morgan Gap-MCSP at every
rational approximation `(26 * q + p) / (14 * q) < 2 + (log₂ 7 - 2) / 14`
(witnessed by exact integer inequality `2^p < 7^q`, `2 * q < p`). -/
theorem isolation_gap_eventually (p q k : Nat) (hq : 0 < q) (h2q : 2 * q < p) (h7 : 2 ^ p < 7 ^ q)
    (hk : 0 < k) :
    let P : Params := ⟨p, q, hq, h2q, h7⟩
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ t ≤ 2 ^ (n - n / k), ∀ a,
      menuBudgetCoeff P.bOrder P.h_pin P.depth * (n + 1) ^ (max P.bOrder 1) ≤ a →
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 → ∀ accept : List Bool → Prop,
        (∀ f : BoolFunction n, GapYes a f → accept (d.observe (encodeTruthTable f)).2) →
        (∀ x, accept (d.observe x).2 → circuitComplexity (decodeTruthTable x) ≤ t) →
        (26 * q + p) * 2 ^ n ≤ 14 * q * gates d := by
  let P : Params := ⟨p, q, hq, h2q, h7⟩
  obtain ⟨n₀, hn₀⟩ := isolation_master_eventually P k hk
  refine ⟨n₀, fun n hn t ht a ha d hone accept hyes hsound => ?_⟩
  let cat := (smallFunctions n t).map encodeTruthTable
  apply hn₀ n hn t ht d hone accept
    (fun f hf => hyes f (circuitComplexity_le_iff.mpr (hasCircuitSize_mono ha hf)))
    cat
    (fun x hx => List.mem_map.mpr ⟨decodeTruthTable x,
      mem_smallFunctions (circuitComplexity_le_iff.mp (hsound x hx)), encode_decode_truthTable x⟩)
    (by simpa [cat] using smallFunctions_length_le n t)

/-- General unrestricted binary circuit lower bound for full-binary Gap-MCSP
(`BinaryBasisCatalog.Fits` on both inner YES and inner NO endpoints). -/
theorem binary_isolation_gap_eventually (p q k : Nat) (hq : 0 < q) (h2q : 2 * q < p) (h7 : 2 ^ p < 7 ^ q)
    (hk : 0 < k) :
    let P : Params := ⟨p, q, hq, h2q, h7⟩
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ t ≤ 2 ^ (n - n / k), ∀ a,
      menuBudgetCoeff P.bOrder P.h_pin P.depth * (n + 1) ^ (max P.bOrder 1) ≤ a →
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 → ∀ accept : List Bool → Prop,
        (∀ f : BoolFunction n, BinaryBasisCatalog.Fits f a → accept (d.observe (encodeTruthTable f)).2) →
        (∀ x, accept (d.observe x).2 → BinaryBasisCatalog.Fits (decodeTruthTable x) t) →
        (26 * q + p) * 2 ^ n ≤ 14 * q * gates d := by
  let P : Params := ⟨p, q, hq, h2q, h7⟩
  obtain ⟨n₀, hn₀⟩ := isolation_master_eventually P k hk
  refine ⟨max n₀ 1, fun n hn t ht a ha d hone accept hyes hsound => ?_⟩
  let cat := (BinaryBasisCatalog.catalog n t).map encodeTruthTable
  apply hn₀ n (by omega) t ht d hone accept
    (fun f hf => hyes f (fits_of_hasCircuitSize (by omega) (hasCircuitSize_mono ha hf)))
    cat
    (fun x hx => List.mem_map.mpr ⟨decodeTruthTable x,
      BinaryBasisCatalog.covers (hsound x hx), encode_decode_truthTable x⟩)
    (by simpa [cat] using BinaryBasisCatalog.size_bound n t)

/-! ### Section 4: Explicit rational intermediate bound `72 / 35 = 2 + 2 / 35` -/

/-- Exact rational intermediate lower bound `s ≥ (72 / 35) * 2^n` (`p = 14, q = 5`, `2^14 < 7^5`)
for De Morgan inner Gap-MCSP. -/
theorem isolation_72_35_eventually (k : Nat) (hk : 0 < k) :
    let P : Params := ⟨14, 5, by decide, by decide, by decide⟩
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ t ≤ 2 ^ (n - n / k), ∀ a,
      menuBudgetCoeff P.bOrder P.h_pin P.depth * (n + 1) ^ (max P.bOrder 1) ≤ a →
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 → ∀ accept : List Bool → Prop,
        (∀ f : BoolFunction n, GapYes a f → accept (d.observe (encodeTruthTable f)).2) →
        (∀ x, accept (d.observe x).2 → circuitComplexity (decodeTruthTable x) ≤ t) →
        72 * 2 ^ n ≤ 35 * gates d := by
  obtain ⟨n₀, hn₀⟩ := isolation_gap_eventually 14 5 k (by decide) (by decide) (by decide) hk
  refine ⟨n₀, fun n hn t ht a ha d hone accept hyes hsound => ?_⟩
  have h := hn₀ n hn t ht a ha d hone accept hyes hsound
  omega

/-- Exact rational intermediate lower bound `s ≥ (72 / 35) * 2^n` for full-binary Gap-MCSP. -/
theorem binary_isolation_72_35_eventually (k : Nat) (hk : 0 < k) :
    let P : Params := ⟨14, 5, by decide, by decide, by decide⟩
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ t ≤ 2 ^ (n - n / k), ∀ a,
      menuBudgetCoeff P.bOrder P.h_pin P.depth * (n + 1) ^ (max P.bOrder 1) ≤ a →
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 → ∀ accept : List Bool → Prop,
        (∀ f : BoolFunction n, BinaryBasisCatalog.Fits f a → accept (d.observe (encodeTruthTable f)).2) →
        (∀ x, accept (d.observe x).2 → BinaryBasisCatalog.Fits (decodeTruthTable x) t) →
        72 * 2 ^ n ≤ 35 * gates d := by
  obtain ⟨n₀, hn₀⟩ := binary_isolation_gap_eventually 14 5 k (by decide) (by decide) (by decide) hk
  refine ⟨n₀, fun n hn t ht a ha d hone accept hyes hsound => ?_⟩
  have h := hn₀ n hn t ht a ha d hone accept hyes hsound
  omega

/-! ### Section 5: Explicit Gap-MCSP `β`-threshold corollaries (`t = 2^(⌊β n⌋)`, `a = ⌊t / (c n)⌋`) -/

private theorem beta_threshold_bounds {bNum bDen c C d n : Nat}
    (hbpos : 0 < bNum) (hblt : bNum < bDen) (hc : 1 ≤ c) (hn : 1 ≤ n)
    (hpoly : c * C * (n + 1) ^ (d + 1) ≤ 2 ^ (n / bDen)) :
    2 ^ (bNum * n / bDen) ≤ 2 ^ (n - n / bDen) ∧
      C * (n + 1) ^ d ≤ 2 ^ (bNum * n / bDen) / (c * n) := by
  have hbDen_pos : 0 < bDen := by omega
  constructor
  · apply Nat.pow_le_pow_right (by decide : 0 < 2)
    have h1 : bNum * n / bDen * bDen + n / bDen * bDen ≤ bDen * n := by
      have ha : bNum * n / bDen * bDen ≤ bNum * n := Nat.div_mul_le_self (bNum * n) bDen
      have hb : n / bDen * bDen ≤ n := Nat.div_mul_le_self n bDen
      have hc' : (bNum + 1) * n ≤ bDen * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hc'
      omega
    have h2 : (bNum * n / bDen + n / bDen) * bDen ≤ n * bDen := by
      rw [Nat.add_mul, Nat.mul_comm n bDen]; omega
    have h3 : bNum * n / bDen + n / bDen ≤ n := Nat.le_of_mul_le_mul_right h2 hbDen_pos
    omega
  · have hpow_ge : 2 ^ (n / bDen) ≤ 2 ^ (bNum * n / bDen) := by
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      exact Nat.div_le_div_right (Nat.le_mul_of_pos_left n hbpos)
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega))).mpr
    have h1 : C * (n + 1) ^ d * (c * n) ≤ c * C * (n + 1) ^ (d + 1) := by
      rw [Nat.pow_succ]
      have hle : n ≤ n + 1 := Nat.le_succ n
      have h2 := Nat.mul_le_mul_left (c * C * (n + 1) ^ d) hle
      grind
    omega

/-- Unrestricted Gap-MCSP lower bound at the standard thresholds `t = 2^(⌊β n⌋)`,
`a = ⌊t / (c n)⌋` for every rational `β = bNum / bDen ∈ (0, 1)`, `c ≥ 1`,
and every rational `(26*q + p)/(14*q) < 2 + (log₂ 7 - 2)/14`. -/
theorem isolation_beta_eventually (p q bNum bDen c : Nat)
    (hq : 0 < q) (h2q : 2 * q < p) (h7 : 2 ^ p < 7 ^ q)
    (hbpos : 0 < bNum) (hblt : bNum < bDen) (hc : 1 ≤ c) :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      let t := 2 ^ (bNum * n / bDen)
      let a := t / (c * n)
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 → ∀ accept : List Bool → Prop,
        (∀ f : BoolFunction n, GapYes a f → accept (d.observe (encodeTruthTable f)).2) →
        (∀ x, accept (d.observe x).2 → circuitComplexity (decodeTruthTable x) ≤ t) →
        (26 * q + p) * 2 ^ n ≤ 14 * q * gates d := by
  let P : Params := ⟨p, q, hq, h2q, h7⟩
  obtain ⟨n₁, hn₁⟩ := isolation_gap_eventually p q bDen hq h2q h7 (by omega)
  let C_yes := menuBudgetCoeff P.bOrder P.h_pin P.depth
  let d_yes := max P.bOrder 1
  obtain ⟨n₂, hn₂⟩ := poly_le_two_pow (c * C_yes) (d_yes + 1) bDen (by omega)
  refine ⟨max 1 (max n₁ n₂), fun n hn d hone accept hyes hsound => ?_⟩
  have ⟨ht, ha⟩ := beta_threshold_bounds hbpos hblt hc (by omega) (hn₂ n (by omega))
  exact hn₁ n (by omega) (2 ^ (bNum * n / bDen)) ht (2 ^ (bNum * n / bDen) / (c * n)) ha
    d hone accept hyes hsound

/-- Full-binary inner-basis Gap-MCSP lower bound at `t = 2^(⌊β n⌋)`, `a = ⌊t / (c n)⌋`. -/
theorem binary_isolation_beta_eventually (p q bNum bDen c : Nat)
    (hq : 0 < q) (h2q : 2 * q < p) (h7 : 2 ^ p < 7 ^ q)
    (hbpos : 0 < bNum) (hblt : bNum < bDen) (hc : 1 ≤ c) :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      let t := 2 ^ (bNum * n / bDen)
      let a := t / (c * n)
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 → ∀ accept : List Bool → Prop,
        (∀ f : BoolFunction n, BinaryBasisCatalog.Fits f a → accept (d.observe (encodeTruthTable f)).2) →
        (∀ x, accept (d.observe x).2 → BinaryBasisCatalog.Fits (decodeTruthTable x) t) →
        (26 * q + p) * 2 ^ n ≤ 14 * q * gates d := by
  let P : Params := ⟨p, q, hq, h2q, h7⟩
  obtain ⟨n₁, hn₁⟩ := binary_isolation_gap_eventually p q bDen hq h2q h7 (by omega)
  let C_yes := menuBudgetCoeff P.bOrder P.h_pin P.depth
  let d_yes := max P.bOrder 1
  obtain ⟨n₂, hn₂⟩ := poly_le_two_pow (c * C_yes) (d_yes + 1) bDen (by omega)
  refine ⟨max 1 (max n₁ n₂), fun n hn d hone accept hyes hsound => ?_⟩
  have ⟨ht, ha⟩ := beta_threshold_bounds hbpos hblt hc (by omega) (hn₂ n (by omega))
  exact hn₁ n (by omega) (2 ^ (bNum * n / bDen)) ht (2 ^ (bNum * n / bDen) / (c * n)) ha
    d hone accept hyes hsound

/-- Exact `72 / 35` lower bound at standard Gap-MCSP `β`-thresholds (De Morgan inner basis). -/
theorem isolation_72_35_beta_eventually (bNum bDen c : Nat)
    (hbpos : 0 < bNum) (hblt : bNum < bDen) (hc : 1 ≤ c) :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      let t := 2 ^ (bNum * n / bDen)
      let a := t / (c * n)
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 → ∀ accept : List Bool → Prop,
        (∀ f : BoolFunction n, GapYes a f → accept (d.observe (encodeTruthTable f)).2) →
        (∀ x, accept (d.observe x).2 → circuitComplexity (decodeTruthTable x) ≤ t) →
        72 * 2 ^ n ≤ 35 * gates d := by
  obtain ⟨n₀, hn₀⟩ := isolation_beta_eventually 14 5 bNum bDen c (by decide) (by decide) (by decide) hbpos hblt hc
  refine ⟨n₀, fun n hn d hone accept hyes hsound => ?_⟩
  have h := hn₀ n hn d hone accept hyes hsound
  omega

/-- Exact `72 / 35` lower bound at standard Gap-MCSP `β`-thresholds (full-binary inner basis). -/
theorem binary_isolation_72_35_beta_eventually (bNum bDen c : Nat)
    (hbpos : 0 < bNum) (hblt : bNum < bDen) (hc : 1 ≤ c) :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      let t := 2 ^ (bNum * n / bDen)
      let a := t / (c * n)
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 → ∀ accept : List Bool → Prop,
        (∀ f : BoolFunction n, BinaryBasisCatalog.Fits f a → accept (d.observe (encodeTruthTable f)).2) →
        (∀ x, accept (d.observe x).2 → BinaryBasisCatalog.Fits (decodeTruthTable x) t) →
        72 * 2 ^ n ≤ 35 * gates d := by
  obtain ⟨n₀, hn₀⟩ := binary_isolation_beta_eventually 14 5 bNum bDen c (by decide) (by decide) (by decide) hbpos hblt hc
  refine ⟨n₀, fun n hn d hone accept hyes hsound => ?_⟩
  have h := hn₀ n hn d hone accept hyes hsound
  omega

/-! ### Section 6: Dedekind-cut symbolic coefficient interface (`2 + (log₂ 7 - 2) / 14`) -/

/-- Exact pure-`Nat` characterization of rational slopes `num / den < 2 + (log₂ 7 - 2) / 14`:
either `num / den ≤ 2`, or `2^(14 * num - 26 * den) < 7^den`. -/
def BelowIsolationConstant (num den : Nat) : Prop :=
  0 < den ∧ (num ≤ 2 * den ∨ 2 ^ (14 * num - 26 * den) < 7 ^ den)

theorem belowIsolationConstant_72_35 : BelowIsolationConstant 72 35 :=
  ⟨by decide, Or.inr (by decide)⟩

/-- Any exact witness `2^p < 7^q` (`0 < q`) yields `BelowIsolationConstant (26 * q + p) (14 * q)`. -/
theorem belowIsolationConstant_of_pow {p q : Nat} (hq : 0 < q) (h7 : 2 ^ p < 7 ^ q) :
    BelowIsolationConstant (26 * q + p) (14 * q) := by
  refine ⟨by omega, Or.inr ?_⟩
  have hsub : 14 * (26 * q + p) - 26 * (14 * q) = 14 * p := by grind
  rw [hsub]
  have hpow : (2 ^ p) ^ 14 < (7 ^ q) ^ 14 := Nat.pow_lt_pow_left h7 (by decide)
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm p 14, Nat.mul_comm q 14] at hpow
  exact hpow

/-- Exact symbolic lower bound for De Morgan Gap-MCSP at every rational slope `num / den`
strictly below `2 + (log₂ 7 - 2) / 14`, at thresholds `t = 2^(⌊β n⌋)`, `a = ⌊t / (c n)⌋`. -/
theorem isolation_slope_beta_eventually (num den bNum bDen c : Nat)
    (hslope : BelowIsolationConstant num den)
    (hbpos : 0 < bNum) (hblt : bNum < bDen) (hc : 1 ≤ c) :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      let t := 2 ^ (bNum * n / bDen)
      let a := t / (c * n)
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 → ∀ accept : List Bool → Prop,
        (∀ f : BoolFunction n, GapYes a f → accept (d.observe (encodeTruthTable f)).2) →
        (∀ x, accept (d.observe x).2 → circuitComplexity (decodeTruthTable x) ≤ t) →
        num * 2 ^ n ≤ den * gates d := by
  by_cases hle2 : num ≤ 2 * den
  · obtain ⟨n₀, hn₀⟩ := isolation_beta_eventually 14 5 bNum bDen c (by decide) (by decide) (by decide) hbpos hblt hc
    refine ⟨n₀, fun n hn d hone accept hyes hsound => ?_⟩
    have h := hn₀ n hn d hone accept hyes hsound
    have h2 : 2 * 2 ^ n ≤ gates d := by omega
    have hmul := Nat.mul_le_mul_left den h2
    have hnum := Nat.mul_le_mul_right (2 ^ n) hle2
    have heq : 2 * den * 2 ^ n = den * (2 * 2 ^ n) := by ac_rfl
    omega
  · have h7 : 2 ^ (14 * num - 26 * den) < 7 ^ den := hslope.2.resolve_left hle2
    have h2q : 2 * den < 14 * num - 26 * den := by omega
    obtain ⟨n₀, hn₀⟩ := isolation_beta_eventually (14 * num - 26 * den) den bNum bDen c
      hslope.1 h2q h7 hbpos hblt hc
    refine ⟨n₀, fun n hn d hone accept hyes hsound => ?_⟩
    have h := hn₀ n hn d hone accept hyes hsound
    have hnum_eq : 26 * den + (14 * num - 26 * den) = 14 * num := by omega
    rw [hnum_eq] at h
    have h1 : 14 * (num * 2 ^ n) ≤ 14 * (den * gates d) := by
      have e1 : 14 * num * 2 ^ n = 14 * (num * 2 ^ n) := by ac_rfl
      have e2 : 14 * den * gates d = 14 * (den * gates d) := by ac_rfl
      omega
    exact Nat.le_of_mul_le_mul_left h1 (by decide)

/-- Exact symbolic lower bound for full-binary Gap-MCSP at every rational slope `num / den`
strictly below `2 + (log₂ 7 - 2) / 14`, at thresholds `t = 2^(⌊β n⌋)`, `a = ⌊t / (c n)⌋`. -/
theorem binary_isolation_slope_beta_eventually (num den bNum bDen c : Nat)
    (hslope : BelowIsolationConstant num den)
    (hbpos : 0 < bNum) (hblt : bNum < bDen) (hc : 1 ≤ c) :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      let t := 2 ^ (bNum * n / bDen)
      let a := t / (c * n)
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 → ∀ accept : List Bool → Prop,
        (∀ f : BoolFunction n, BinaryBasisCatalog.Fits f a → accept (d.observe (encodeTruthTable f)).2) →
        (∀ x, accept (d.observe x).2 → BinaryBasisCatalog.Fits (decodeTruthTable x) t) →
        num * 2 ^ n ≤ den * gates d := by
  by_cases hle2 : num ≤ 2 * den
  · obtain ⟨n₀, hn₀⟩ := binary_isolation_beta_eventually 14 5 bNum bDen c (by decide) (by decide) (by decide) hbpos hblt hc
    refine ⟨n₀, fun n hn d hone accept hyes hsound => ?_⟩
    have h := hn₀ n hn d hone accept hyes hsound
    have h2 : 2 * 2 ^ n ≤ gates d := by omega
    have hmul := Nat.mul_le_mul_left den h2
    have hnum := Nat.mul_le_mul_right (2 ^ n) hle2
    have heq : 2 * den * 2 ^ n = den * (2 * 2 ^ n) := by ac_rfl
    omega
  · have h7 : 2 ^ (14 * num - 26 * den) < 7 ^ den := hslope.2.resolve_left hle2
    have h2q : 2 * den < 14 * num - 26 * den := by omega
    obtain ⟨n₀, hn₀⟩ := binary_isolation_beta_eventually (14 * num - 26 * den) den bNum bDen c
      hslope.1 h2q h7 hbpos hblt hc
    refine ⟨n₀, fun n hn d hone accept hyes hsound => ?_⟩
    have h := hn₀ n hn d hone accept hyes hsound
    have hnum_eq : 26 * den + (14 * num - 26 * den) = 14 * num := by omega
    rw [hnum_eq] at h
    have h1 : 14 * (num * 2 ^ n) ≤ 14 * (den * gates d) := by
      have e1 : 14 * num * 2 ^ n = 14 * (num * 2 ^ n) := by ac_rfl
      have e2 : 14 * den * gates d = 14 * (den * gates d) := by ac_rfl
      omega
    exact Nat.le_of_mul_le_mul_left h1 (by decide)

/-! ### Section 7: Karatsuba `GF(2^{2 * 3^r})` upgrade — exact sparse `MCSP[s(n)]` -/

/-- Exact De Morgan gate budget for every depth-`≤ P.depth` hereditary menu word
built from `KaratsubaSampler.sampler n P.K_base` and `maskPop n P.h_pin`. -/
def karatsubaMenuBudget (P : Params) (n : Nat) : Nat :=
  KaratsubaSampler.karatsubaBudget n P.K_base + P.depth * roundCostMask n P.h_pin

private theorem roundCostMask_linear (h n : Nat) :
    roundCostMask n h ≤ (28 * h + 14) * n + (18 * h + 14) := by
  unfold roundCostMask flagCostMask wordCostParam
  simp only [Nat.pow_one]
  have h1 : (2 * n + 1) * 7 = 14 * n + 7 := by omega
  rw [h1]
  have h2 : h * (1 + (14 * n + 7) + 1) = 14 * h * n + 9 * h := by
    have : 1 + (14 * n + 7) + 1 = 14 * n + 9 := by omega
    rw [this, Nat.mul_add]
    have e1 : h * (14 * n) = 14 * h * n := by ac_rfl
    have e2 : h * 9 = 9 * h := by ac_rfl
    omega
  rw [h2]
  have h3 : (28 * h + 14) * n = 28 * h * n + 14 * n := Nat.add_mul ..
  have h4 : 2 * (1 + (14 * h * n + 9 * h)) = 2 + 28 * h * n + 18 * h := by grind
  omega

/-- A single finite list of cheap truth tables suffices for the deterministic
lower bound. The list is chosen before the circuit and the soundness catalog. -/
theorem sparse_language_test_family_with_support (P : Params) (k : Nat) (hk : 0 < k) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∃ menu : List (Assignment (2 ^ n)),
      menu.length ≤ (n ^ 2 + 2) * (n ^ 2 + 1) ^ P.depth ∧
      (∀ x ∈ menu, HasCircuitSize (decodeTruthTable x) (karatsubaMenuBudget P n)) ∧
      menu ⊆ menuList (maskPop n P.h_pin)
        ((fun _ => false) :: (fun _ => true) :: KaratsubaSampler.sampler n P.K_base) P.depth id ∧
      ∀ t ≤ 2 ^ (n - n / k),
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 →
      ∀ accept : List Bool → Prop,
        (∀ x ∈ menu, accept (d.observe x).2) →
        ∀ cat : List (Assignment (2 ^ n)),
          (∀ x, accept (d.observe x).2 → x ∈ cat) →
          cat.length ≤ circuitCountBound n t →
          (26 * P.q + P.p) * 2 ^ n ≤ 14 * P.q * gates d := by
  let K_coeff := max (100 * (P.D * P.D))
    (max (230400 * (P.q' * P.q')) (max (640 * P.q') (128 * P.q' + 100)))
  let C_big := 2 ^ P.depth * K_coeff * 18 * 2 ^ (P.depth + 2)
  let deg_big := 2 * P.depth + 3
  obtain ⟨n₁, hn₁⟩ := poly_le_two_pow (C_big + 1) deg_big k hk
  let n_thr := max 2 (max (EmpiricalThinning.threshold (3 * P.K_base) P.den)
    (EmpiricalThinning.threshold 12 P.den))
  refine ⟨max n₁ n_thr, fun n hn => ?_⟩
  have hn_pos : 0 < n := by omega
  have hbudB : EmpiricalThinning.threshold (3 * P.K_base) P.den ≤ n := by omega
  have hbudM : EmpiricalThinning.threshold 12 P.den ≤ n := by omega
  have hden_pos : 0 < P.den := by have := P.den_ge_8; omega
  let basePop := KaratsubaSampler.sampler n P.K_base
  have hpop_pos : 0 < basePop.length := KaratsubaSampler.sampler_length_pos n P.K_base
  have hpop_law : KwiseUnbiased P.K_base basePop := KaratsubaSampler.sampler_kwise n P.K_base
  obtain ⟨empBases, empMasks, hb_sub, hm_sub, hb_pos, hb_le, hm_pos, hm_le, closeB, closeM⟩ :=
    hereditary_libraries_of_pop n P.h_pin P.K_base P.den hn_pos hden_pos basePop hpop_pos hbudB hbudM
  let basesExt : List (Assignment (2 ^ n)) := (fun _ => false) :: (fun _ => true) :: empBases
  let menu := menuList empMasks basesExt P.depth id
  refine ⟨menu, ?_, ?_, ?_, ?_⟩
  · unfold menu
    rw [menuList_length]
    exact Nat.mul_le_mul (by simpa [basesExt] using Nat.add_le_add_right hb_le 2)
      (Nat.pow_le_pow_left (Nat.add_le_add_right hm_le 1) P.depth)
  · intro x hx
    obtain ⟨b, hb, rs, hrs, hlen, rfl⟩ := (mem_menuList_iff ..).mp hx
    have hb_price : HasCircuitSize (decodeTruthTable b) (KaratsubaSampler.karatsubaBudget n P.K_base) := by
      rcases List.mem_cons.mp hb with rfl | h1
      · exact ⟨Circuit.constant false, by simp [Circuit.constant, Circuit.size, KaratsubaSampler.karatsubaBudget], fun _ => rfl⟩
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact ⟨Circuit.constant true, by simp [Circuit.constant, Circuit.size, KaratsubaSampler.karatsubaBudget], fun _ => rfl⟩
        · exact KaratsubaSampler.sampler_hasCircuitSize (hb_sub h2)
    apply hasCircuitSize_mono _ (overlay_price_of_budget hb_price rs (fun x hx => hm_sub (hrs hx)))
    unfold karatsubaMenuBudget
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) _
  · intro x hx
    obtain ⟨b, hb, rs, hrs, hlen, eq⟩ := (mem_menuList_iff ..).mp hx
    apply (mem_menuList_iff ..).mpr
    exact ⟨b, (List.cons_subset_cons _ (List.cons_subset_cons _ hb_sub)) hb,
      rs, fun _ h => hm_sub (hrs h), hlen, eq⟩
  intro t ht d hone accept hyes cat hcov hcat_le
  apply Nat.le_of_not_gt
  intro hlt
  have hsmall_gates : 14 * P.q * gates d ≤ (26 * P.q + P.p) * 2 ^ n := Nat.le_of_lt hlt
  let H := (circuitCountBound n t).log2
  have hcap : cat.length.log2 ≤ H := log_mono hcat_le
  have hyes_menu : ∀ b ∈ basesExt, ∀ rs, rs ⊆ empMasks → rs.length ≤ P.depth →
        accept (d.observe (HereditaryMenu.overlay rs b)).2 := by
    intro b hb rs hrs hlen
    exact hyes _ ((mem_menuList_iff ..).mpr ⟨b, hb, rs, hrs, hlen, rfl⟩)
  have hbound := isolation_descent_finite_of_pop P basePop hpop_pos hpop_law
    empBases empMasks hb_pos hm_pos closeB closeM d hone accept hyes_menu cat hcov hcap hsmall_gates
  let menuMaxLen := (empBases.length + 2) * (empMasks.length + 1) ^ P.depth
  let B := P.cutoff H menuMaxLen
  have hH_le : H + 1 ≤ 18 * (n + 1) * 2 ^ (n - n / k) := by
    have htop : 2 ^ (n - n / k) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _)
    have h1 := log_circuitCountBound n t (Nat.le_trans ht htop)
    have h2 : t + 1 ≤ 2 * 2 ^ (n - n / k) := by have := Nat.two_pow_pos (n - n / k); omega
    have h3 : 9 * (n + 1) * (t + 1) ≤ 9 * (n + 1) * (2 * 2 ^ (n - n / k)) := Nat.mul_le_mul_left _ h2
    have heq : 9 * (n + 1) * (2 * 2 ^ (n - n / k)) = 18 * (n + 1) * 2 ^ (n - n / k) := by grind
    omega
  have hmenu_bound : menuMaxLen + 1 ≤ 2 ^ (P.depth + 2) * (n + 1) ^ (2 * P.depth + 2) := by
    have hsq_le : n ^ 2 + 2 ≤ 2 * (n + 1) ^ 2 := by
      have h1 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by
        rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      omega
    have hbase_le : empBases.length + 2 ≤ 2 * (n + 1) ^ 2 := by omega
    have hmask_le : (empMasks.length + 1) ^ P.depth ≤ (2 * (n + 1) ^ 2) ^ P.depth :=
      Nat.pow_le_pow_left (by omega) P.depth
    have hprod : menuMaxLen ≤ 2 * (n + 1) ^ 2 * (2 * (n + 1) ^ 2) ^ P.depth :=
      Nat.mul_le_mul hbase_le hmask_le
    have hpow_eq : 2 * (n + 1) ^ 2 * (2 * (n + 1) ^ 2) ^ P.depth =
        2 ^ (P.depth + 1) * (n + 1) ^ (2 * P.depth + 2) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.pow_succ 2 P.depth, Nat.pow_add (n + 1) (2 * P.depth) 2]
      ac_rfl
    have hge1 : 1 ≤ 2 ^ (P.depth + 1) * (n + 1) ^ (2 * P.depth + 2) :=
      Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.succ_pos n))
    have hpow2 : 2 ^ (P.depth + 2) = 2 ^ (P.depth + 1) + 2 ^ (P.depth + 1) := by
      rw [Nat.pow_succ, Nat.mul_two]
    rw [hpow2, Nat.add_mul]
    rw [hpow_eq] at hprod
    omega
  have hB_le : max B (100 * (P.D * P.D) * (H + 1)) ≤ K_coeff * (menuMaxLen + 1) * (H + 1) := by
    have h1 : 100 * (P.D * P.D) * (H + 1) ≤ K_coeff * (menuMaxLen + 1) * (H + 1) := by
      have ha : 100 * (P.D * P.D) ≤ K_coeff := Nat.le_max_left ..
      have hb : K_coeff * 1 ≤ K_coeff * (menuMaxLen + 1) := Nat.mul_le_mul_left _ (by omega)
      exact Nat.mul_le_mul_right (H + 1) (by omega)
    have h2 : 230400 * (P.q' * P.q') * (menuMaxLen * H + 1) ≤ K_coeff * (menuMaxLen + 1) * (H + 1) := by
      have ha : 230400 * (P.q' * P.q') ≤ K_coeff :=
        Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
      have hb : menuMaxLen * H + 1 ≤ (menuMaxLen + 1) * (H + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      have hc := Nat.mul_le_mul ha hb
      rw [← Nat.mul_assoc K_coeff] at hc
      exact hc
    have h3 : 640 * P.q' * (menuMaxLen + 1) * (H + 1) ≤ K_coeff * (menuMaxLen + 1) * (H + 1) := by
      have ha : 640 * P.q' ≤ K_coeff :=
        Nat.le_trans (Nat.le_max_left ..) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)
    have h4 : 128 * P.q' + 100 ≤ K_coeff * (menuMaxLen + 1) * (H + 1) := by
      have ha : 128 * P.q' + 100 ≤ K_coeff :=
        Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
      have hb : 1 ≤ (menuMaxLen + 1) * (H + 1) := Nat.mul_pos (by omega) (by omega)
      have hc := Nat.mul_le_mul ha hb
      rw [Nat.mul_one] at hc
      rwa [← Nat.mul_assoc] at hc
    dsimp [B, Params.cutoff]
    omega
  have htot : 2 ^ P.depth * max B (100 * (P.D * P.D) * (H + 1)) ≤
      C_big * (n + 1) ^ deg_big * 2 ^ (n - n / k) := by
    have h1 := Nat.mul_le_mul_left (2 ^ P.depth) hB_le
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left K_coeff hmenu_bound) hH_le
    have h3 := Nat.mul_le_mul_left (2 ^ P.depth) h2
    have heq : 2 ^ P.depth * (K_coeff * (2 ^ (P.depth + 2) * (n + 1) ^ (2 * P.depth + 2)) *
        (18 * (n + 1) * 2 ^ (n - n / k))) =
        C_big * (n + 1) ^ deg_big * 2 ^ (n - n / k) := by
      dsimp [C_big, deg_big]
      have hpow : (n + 1) ^ (2 * P.depth + 3) = (n + 1) ^ (2 * P.depth + 2) * (n + 1) :=
        Nat.pow_succ (n + 1) (2 * P.depth + 2)
      rw [hpow]
      ac_rfl
    have h4 : 2 ^ P.depth * (K_coeff * (menuMaxLen + 1) * (H + 1)) ≤
        C_big * (n + 1) ^ deg_big * 2 ^ (n - n / k) := by
      rw [← heq]; exact h3
    exact Nat.le_trans h1 h4
  have hpoly : (C_big + 1) * (n + 1) ^ deg_big ≤ 2 ^ (n / k) := hn₁ n (by omega)
  have hpow_pos : 0 < (n + 1) ^ deg_big := Nat.pow_pos (Nat.succ_pos n)
  have hstrict_poly : C_big * (n + 1) ^ deg_big < 2 ^ (n / k) := by
    rw [Nat.add_mul, Nat.one_mul] at hpoly
    omega
  have hstrict_full : C_big * (n + 1) ^ deg_big * 2 ^ (n - n / k) < 2 ^ n := by
    have hmul := Nat.mul_lt_mul_of_pos_right hstrict_poly (Nat.two_pow_pos (n - n / k))
    have hjoin : 2 ^ (n / k) * 2 ^ (n - n / k) = 2 ^ n := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.div_le_self n k)]
    omega
  change 2 ^ n ≤ 2 ^ P.depth * max B (100 * (P.D * P.D) * (H + 1)) at hbound
  omega

/-- A single finite list of cheap truth tables suffices for the deterministic
lower bound. The list is chosen before the circuit and the soundness catalog. -/
theorem sparse_language_test_family_eventually (P : Params) (k : Nat) (hk : 0 < k) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∃ menu : List (Assignment (2 ^ n)),
      menu.length ≤ (n ^ 2 + 2) * (n ^ 2 + 1) ^ P.depth ∧
      (∀ x ∈ menu, HasCircuitSize (decodeTruthTable x) (karatsubaMenuBudget P n)) ∧
      ∀ t ≤ 2 ^ (n - n / k),
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 →
      ∀ accept : List Bool → Prop,
        (∀ x ∈ menu, accept (d.observe x).2) →
        ∀ cat : List (Assignment (2 ^ n)),
          (∀ x, accept (d.observe x).2 → x ∈ cat) →
          cat.length ≤ circuitCountBound n t →
          (26 * P.q + P.p) * 2 ^ n ≤ 14 * P.q * gates d := by
  obtain ⟨n₀, family⟩ := sparse_language_test_family_with_support P k hk
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨menu, len, cheap, _, lower⟩ := family n hn
  exact ⟨menu, len, cheap, lower⟩

/-- General deterministic sparse-language lower bound beyond `2N` using the
Karatsuba `GF(2^{2 * 3^r})` base sampler (`O(n^{log₂ 3})` YES-menu cost). -/
theorem sparse_language_isolation_eventually (P : Params) (k : Nat) (hk : 0 < k) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ t ≤ 2 ^ (n - n / k),
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 →
      ∀ accept : List Bool → Prop,
        (∀ f : BoolFunction n,
          HasCircuitSize f (karatsubaMenuBudget P n) →
          accept (d.observe (encodeTruthTable f)).2) →
        ∀ cat : List (Assignment (2 ^ n)),
          (∀ x, accept (d.observe x).2 → x ∈ cat) →
          cat.length ≤ circuitCountBound n t →
          (26 * P.q + P.p) * 2 ^ n ≤ 14 * P.q * gates d := by
  obtain ⟨n₀, family⟩ := sparse_language_test_family_eventually P k hk
  refine ⟨n₀, fun n hn t ht d hone accept hyes cat hcov hcat_le => ?_⟩
  obtain ⟨menu, _, cheap, lower⟩ := family n hn
  apply lower t ht d hone accept _ cat hcov hcat_le
  intro x hx
  simpa only [encode_decode_truthTable] using hyes (decodeTruthTable x) (cheap x hx)

private theorem karatsubaMenuBudget_le_linear (P : Params) (n : Nat) :
    karatsubaMenuBudget P n ≤
      KaratsubaSampler.karatsubaBudget n P.K_base +
        (P.depth * (28 * P.h_pin + 14)) * n + (P.depth * (18 * P.h_pin + 14)) := by
  unfold karatsubaMenuBudget
  have h1 := Nat.mul_le_mul_left P.depth (roundCostMask_linear P.h_pin n)
  rw [Nat.mul_add, ← Nat.mul_assoc] at h1
  omega

/-- Every threshold with `n^5 ≤ s^3` eventually covers the entire cheap menu. -/
theorem karatsubaMenuBudget_eventually_le_pow_5_3 (P : Params) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ s, n ^ 5 ≤ s ^ 3 → karatsubaMenuBudget P n ≤ s := by
  obtain ⟨n₀, budget⟩ := KaratsubaSampler.karatsubaBudget_eventually_le_pow_5_3
    P.K_base (P.depth * (28 * P.h_pin + 14)) (P.depth * (18 * P.h_pin + 14))
  exact ⟨n₀, fun n hn s hs => Nat.le_trans (karatsubaMenuBudget_le_linear P n) (budget n hn s hs)⟩

/-- Exact sparse De Morgan `MCSP[s]` lower bound at the `8/5` threshold (`C * n^8 ≤ s^5`,
`s ≤ 2^(n - n/k)`): zero gap (`a = t = s`). -/
theorem exact_mcsp_8_5_eventually (p q k : Nat) (hq : 0 < q) (h2q : 2 * q < p) (h7 : 2 ^ p < 7 ^ q)
    (hk : 0 < k) :
    ∃ C n₀ : Nat, ∀ n ≥ n₀, ∀ s : Nat,
      C * n ^ 8 ≤ s ^ 5 → s ≤ 2 ^ (n - n / k) →
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 → ∀ accept : List Bool → Prop,
        (∀ f : BoolFunction n,
          accept (d.observe (encodeTruthTable f)).2 ↔ circuitComplexity f ≤ s) →
        (26 * q + p) * 2 ^ n ≤ 14 * q * gates d := by
  let P : Params := ⟨p, q, hq, h2q, h7⟩
  obtain ⟨n₀, hn₀⟩ := sparse_language_isolation_eventually P k hk
  obtain ⟨C, hC⟩ := KaratsubaSampler.karatsubaBudget_le_of_pow_8_5
    P.K_base (P.depth * (28 * P.h_pin + 14)) (P.depth * (18 * P.h_pin + 14))
  refine ⟨C, max 1 n₀, fun n hn s hlow hhigh d hone accept hdec => ?_⟩
  have hbud : karatsubaMenuBudget P n ≤ s :=
    Nat.le_trans (karatsubaMenuBudget_le_linear P n) (hC n (by omega) s hlow)
  let cat := (smallFunctions n s).map encodeTruthTable
  apply hn₀ n (by omega) s hhigh d hone accept
    (fun f hf => (hdec f).mpr (circuitComplexity_le_iff.mpr (hasCircuitSize_mono hbud hf)))
    cat
    (fun x hx => by
      have hacc : accept (d.observe (encodeTruthTable (decodeTruthTable x))).2 := by
        rwa [encode_decode_truthTable]
      exact List.mem_map.mpr ⟨decodeTruthTable x,
        mem_smallFunctions (circuitComplexity_le_iff.mp ((hdec (decodeTruthTable x)).mp hacc)),
        encode_decode_truthTable x⟩)
    (by simpa [cat] using smallFunctions_length_le n s)

/-- Exact sparse full-binary `MCSP[s]` lower bound at the `8/5` threshold (`C * n^8 ≤ s^5`,
`s ≤ 2^(n - n/k)`): zero gap (`a = t = s`). -/
theorem binary_exact_mcsp_8_5_eventually (p q k : Nat) (hq : 0 < q) (h2q : 2 * q < p) (h7 : 2 ^ p < 7 ^ q)
    (hk : 0 < k) :
    ∃ C n₀ : Nat, ∀ n ≥ n₀, ∀ s : Nat,
      C * n ^ 8 ≤ s ^ 5 → s ≤ 2 ^ (n - n / k) →
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 → ∀ accept : List Bool → Prop,
        (∀ f : BoolFunction n,
          accept (d.observe (encodeTruthTable f)).2 ↔ BinaryBasisCatalog.Fits f s) →
        (26 * q + p) * 2 ^ n ≤ 14 * q * gates d := by
  let P : Params := ⟨p, q, hq, h2q, h7⟩
  obtain ⟨n₀, hn₀⟩ := sparse_language_isolation_eventually P k hk
  obtain ⟨C, hC⟩ := KaratsubaSampler.karatsubaBudget_le_of_pow_8_5
    P.K_base (P.depth * (28 * P.h_pin + 14)) (P.depth * (18 * P.h_pin + 14))
  refine ⟨C, max 1 n₀, fun n hn s hlow hhigh d hone accept hdec => ?_⟩
  have hbud : karatsubaMenuBudget P n ≤ s :=
    Nat.le_trans (karatsubaMenuBudget_le_linear P n) (hC n (by omega) s hlow)
  let cat := (BinaryBasisCatalog.catalog n s).map encodeTruthTable
  apply hn₀ n (by omega) s hhigh d hone accept
    (fun f hf => (hdec f).mpr (fits_of_hasCircuitSize (by omega) (hasCircuitSize_mono hbud hf)))
    cat
    (fun x hx => by
      have hacc : accept (d.observe (encodeTruthTable (decodeTruthTable x))).2 := by
        rwa [encode_decode_truthTable]
      exact List.mem_map.mpr ⟨decodeTruthTable x,
        BinaryBasisCatalog.covers ((hdec (decodeTruthTable x)).mp hacc),
        encode_decode_truthTable x⟩)
    (by simpa [cat] using BinaryBasisCatalog.size_bound n s)

/-- Exact sparse De Morgan `MCSP[s]` lower bound for every threshold `s` with
`n^5 ≤ s^3` (i.e. `s ≥ ⌈n^{5/3}⌉`) and `s ≤ 2^(n - n/k)`. -/
theorem exact_mcsp_5_3_eventually (p q k : Nat) (hq : 0 < q) (h2q : 2 * q < p) (h7 : 2 ^ p < 7 ^ q)
    (hk : 0 < k) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ s : Nat,
      n ^ 5 ≤ s ^ 3 → s ≤ 2 ^ (n - n / k) →
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 → ∀ accept : List Bool → Prop,
        (∀ f : BoolFunction n,
          accept (d.observe (encodeTruthTable f)).2 ↔ circuitComplexity f ≤ s) →
        (26 * q + p) * 2 ^ n ≤ 14 * q * gates d := by
  let P : Params := ⟨p, q, hq, h2q, h7⟩
  obtain ⟨n₀, hn₀⟩ := sparse_language_isolation_eventually P k hk
  obtain ⟨n₁, hn₁⟩ := karatsubaMenuBudget_eventually_le_pow_5_3 P
  refine ⟨max n₀ n₁, fun n hn s hlow hhigh d hone accept hdec => ?_⟩
  have hbud := hn₁ n (by omega) s hlow
  let cat := (smallFunctions n s).map encodeTruthTable
  apply hn₀ n (by omega) s hhigh d hone accept
    (fun f hf => (hdec f).mpr (circuitComplexity_le_iff.mpr (hasCircuitSize_mono hbud hf)))
    cat
    (fun x hx => by
      have hacc : accept (d.observe (encodeTruthTable (decodeTruthTable x))).2 := by
        rwa [encode_decode_truthTable]
      exact List.mem_map.mpr ⟨decodeTruthTable x,
        mem_smallFunctions (circuitComplexity_le_iff.mp ((hdec (decodeTruthTable x)).mp hacc)),
        encode_decode_truthTable x⟩)
    (by simpa [cat] using smallFunctions_length_le n s)

/-- Exact sparse full-binary `MCSP[s]` lower bound for every threshold `s` with
`n^5 ≤ s^3` (i.e. `s ≥ ⌈n^{5/3}⌉`) and `s ≤ 2^(n - n/k)`. -/
theorem binary_exact_mcsp_5_3_eventually (p q k : Nat) (hq : 0 < q) (h2q : 2 * q < p) (h7 : 2 ^ p < 7 ^ q)
    (hk : 0 < k) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ s : Nat,
      n ^ 5 ≤ s ^ 3 → s ≤ 2 ^ (n - n / k) →
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 → ∀ accept : List Bool → Prop,
        (∀ f : BoolFunction n,
          accept (d.observe (encodeTruthTable f)).2 ↔ BinaryBasisCatalog.Fits f s) →
        (26 * q + p) * 2 ^ n ≤ 14 * q * gates d := by
  let P : Params := ⟨p, q, hq, h2q, h7⟩
  obtain ⟨n₀, hn₀⟩ := sparse_language_isolation_eventually P k hk
  obtain ⟨n₁, hn₁⟩ := karatsubaMenuBudget_eventually_le_pow_5_3 P
  refine ⟨max 1 (max n₀ n₁), fun n hn s hlow hhigh d hone accept hdec => ?_⟩
  have hbud := hn₁ n (by omega) s hlow
  let cat := (BinaryBasisCatalog.catalog n s).map encodeTruthTable
  apply hn₀ n (by omega) s hhigh d hone accept
    (fun f hf => (hdec f).mpr (fits_of_hasCircuitSize (by omega) (hasCircuitSize_mono hbud hf)))
    cat
    (fun x hx => by
      have hacc : accept (d.observe (encodeTruthTable (decodeTruthTable x))).2 := by
        rwa [encode_decode_truthTable]
      exact List.mem_map.mpr ⟨decodeTruthTable x,
        BinaryBasisCatalog.covers ((hdec (decodeTruthTable x)).mp hacc),
        encode_decode_truthTable x⟩)
    (by simpa [cat] using BinaryBasisCatalog.size_bound n s)

/-- Exact sparse De Morgan `MCSP[s]` lower bound for every threshold `s` with
`n^7 ≤ s^4` (i.e. `s ≥ ⌈n^{7/4}⌉`) and `s ≤ 2^(n - n/k)`. -/
theorem exact_mcsp_7_4_eventually (p q k : Nat) (hq : 0 < q) (h2q : 2 * q < p) (h7 : 2 ^ p < 7 ^ q)
    (hk : 0 < k) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ s : Nat,
      n ^ 7 ≤ s ^ 4 → s ≤ 2 ^ (n - n / k) →
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 → ∀ accept : List Bool → Prop,
        (∀ f : BoolFunction n,
          accept (d.observe (encodeTruthTable f)).2 ↔ circuitComplexity f ≤ s) →
        (26 * q + p) * 2 ^ n ≤ 14 * q * gates d := by
  obtain ⟨n₀, hn₀⟩ := exact_mcsp_5_3_eventually p q k hq h2q h7 hk
  refine ⟨max 1 n₀, fun n hn s hlow hhigh d hone accept hdec => ?_⟩
  have hn1 : 1 ≤ n := (Nat.max_le.mp hn).1
  have h53 : n ^ 5 ≤ s ^ 3 := by
    have h12 : (n ^ 5) ^ 4 ≤ (s ^ 3) ^ 4 := calc
      (n ^ 5) ^ 4 = n ^ 20 := by rw [← Nat.pow_mul]
      _ ≤ n ^ 21 := Nat.pow_le_pow_right hn1 (by decide : 20 ≤ 21)
      _ = (n ^ 7) ^ 3 := by rw [← Nat.pow_mul]
      _ ≤ (s ^ 4) ^ 3 := Nat.pow_le_pow_left hlow 3
      _ = (s ^ 3) ^ 4 := by rw [← Nat.pow_mul, ← Nat.pow_mul]
    exact (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp h12
  exact hn₀ n (by omega) s h53 hhigh d hone accept hdec

/-- Exact sparse full-binary `MCSP[s]` lower bound for every threshold `s` with
`n^7 ≤ s^4` (i.e. `s ≥ ⌈n^{7/4}⌉`) and `s ≤ 2^(n - n/k)`. -/
theorem binary_exact_mcsp_7_4_eventually (p q k : Nat) (hq : 0 < q) (h2q : 2 * q < p) (h7 : 2 ^ p < 7 ^ q)
    (hk : 0 < k) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ s : Nat,
      n ^ 7 ≤ s ^ 4 → s ≤ 2 ^ (n - n / k) →
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 → ∀ accept : List Bool → Prop,
        (∀ f : BoolFunction n,
          accept (d.observe (encodeTruthTable f)).2 ↔ BinaryBasisCatalog.Fits f s) →
        (26 * q + p) * 2 ^ n ≤ 14 * q * gates d := by
  obtain ⟨n₀, hn₀⟩ := binary_exact_mcsp_5_3_eventually p q k hq h2q h7 hk
  refine ⟨max 1 n₀, fun n hn s hlow hhigh d hone accept hdec => ?_⟩
  have hn1 : 1 ≤ n := (Nat.max_le.mp hn).1
  have h53 : n ^ 5 ≤ s ^ 3 := by
    have h12 : (n ^ 5) ^ 4 ≤ (s ^ 3) ^ 4 := calc
      (n ^ 5) ^ 4 = n ^ 20 := by rw [← Nat.pow_mul]
      _ ≤ n ^ 21 := Nat.pow_le_pow_right hn1 (by decide : 20 ≤ 21)
      _ = (n ^ 7) ^ 3 := by rw [← Nat.pow_mul]
      _ ≤ (s ^ 4) ^ 3 := Nat.pow_le_pow_left hlow 3
      _ = (s ^ 3) ^ 4 := by rw [← Nat.pow_mul, ← Nat.pow_mul]
    exact (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp h12
  exact hn₀ n (by omega) s h53 hhigh d hone accept hdec

/-- Dedekind-cut symbolic slope bound (`num / den < 2 + (log₂ 7 - 2) / 14`)
for exact sparse De Morgan `MCSP[s]` at every `s` with `n^5 ≤ s^3` and `s ≤ 2^(n - n/k)`. -/
theorem exact_mcsp_5_3_slope_eventually (num den k : Nat)
    (hslope : BelowIsolationConstant num den) (hk : 0 < k) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ s : Nat,
      n ^ 5 ≤ s ^ 3 → s ≤ 2 ^ (n - n / k) →
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 → ∀ accept : List Bool → Prop,
        (∀ f : BoolFunction n,
          accept (d.observe (encodeTruthTable f)).2 ↔ circuitComplexity f ≤ s) →
        num * 2 ^ n ≤ den * gates d := by
  by_cases hle2 : num ≤ 2 * den
  · obtain ⟨n₀, hn₀⟩ := exact_mcsp_5_3_eventually 14 5 k (by decide) (by decide) (by decide) hk
    refine ⟨n₀, fun n hn s hlow hhigh d hone accept hdec => ?_⟩
    have h := hn₀ n hn s hlow hhigh d hone accept hdec
    have h2 : 2 * 2 ^ n ≤ gates d := by omega
    have hmul := Nat.mul_le_mul_left den h2
    have hnum := Nat.mul_le_mul_right (2 ^ n) hle2
    have heq : 2 * den * 2 ^ n = den * (2 * 2 ^ n) := by ac_rfl
    omega
  · have h7 : 2 ^ (14 * num - 26 * den) < 7 ^ den := hslope.2.resolve_left hle2
    have h2q : 2 * den < 14 * num - 26 * den := by omega
    obtain ⟨n₀, hn₀⟩ := exact_mcsp_5_3_eventually (14 * num - 26 * den) den k hslope.1 h2q h7 hk
    refine ⟨n₀, fun n hn s hlow hhigh d hone accept hdec => ?_⟩
    have h := hn₀ n hn s hlow hhigh d hone accept hdec
    have hnum_eq : 26 * den + (14 * num - 26 * den) = 14 * num := by omega
    rw [hnum_eq] at h
    have h1 : 14 * (num * 2 ^ n) ≤ 14 * (den * gates d) := by
      have e1 : 14 * num * 2 ^ n = 14 * (num * 2 ^ n) := by ac_rfl
      have e2 : 14 * den * gates d = 14 * (den * gates d) := by ac_rfl
      omega
    exact Nat.le_of_mul_le_mul_left h1 (by decide)

/-- Dedekind-cut symbolic slope bound (`num / den < 2 + (log₂ 7 - 2) / 14`)
for exact sparse full-binary `MCSP[s]` at every `s` with `n^5 ≤ s^3` and `s ≤ 2^(n - n/k)`. -/
theorem binary_exact_mcsp_5_3_slope_eventually (num den k : Nat)
    (hslope : BelowIsolationConstant num den) (hk : 0 < k) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ s : Nat,
      n ^ 5 ≤ s ^ 3 → s ≤ 2 ^ (n - n / k) →
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 → ∀ accept : List Bool → Prop,
        (∀ f : BoolFunction n,
          accept (d.observe (encodeTruthTable f)).2 ↔ BinaryBasisCatalog.Fits f s) →
        num * 2 ^ n ≤ den * gates d := by
  by_cases hle2 : num ≤ 2 * den
  · obtain ⟨n₀, hn₀⟩ := binary_exact_mcsp_5_3_eventually 14 5 k (by decide) (by decide) (by decide) hk
    refine ⟨n₀, fun n hn s hlow hhigh d hone accept hdec => ?_⟩
    have h := hn₀ n hn s hlow hhigh d hone accept hdec
    have h2 : 2 * 2 ^ n ≤ gates d := by omega
    have hmul := Nat.mul_le_mul_left den h2
    have hnum := Nat.mul_le_mul_right (2 ^ n) hle2
    have heq : 2 * den * 2 ^ n = den * (2 * 2 ^ n) := by ac_rfl
    omega
  · have h7 : 2 ^ (14 * num - 26 * den) < 7 ^ den := hslope.2.resolve_left hle2
    have h2q : 2 * den < 14 * num - 26 * den := by omega
    obtain ⟨n₀, hn₀⟩ := binary_exact_mcsp_5_3_eventually (14 * num - 26 * den) den k hslope.1 h2q h7 hk
    refine ⟨n₀, fun n hn s hlow hhigh d hone accept hdec => ?_⟩
    have h := hn₀ n hn s hlow hhigh d hone accept hdec
    have hnum_eq : 26 * den + (14 * num - 26 * den) = 14 * num := by omega
    rw [hnum_eq] at h
    have h1 : 14 * (num * 2 ^ n) ≤ 14 * (den * gates d) := by
      have e1 : 14 * num * 2 ^ n = 14 * (num * 2 ^ n) := by ac_rfl
      have e2 : 14 * den * gates d = 14 * (den * gates d) := by ac_rfl
      omega
    exact Nat.le_of_mul_le_mul_left h1 (by decide)

/-- Dedekind-cut symbolic slope bound for exact sparse De Morgan `MCSP[s]` at `n^7 ≤ s^4`. -/
theorem exact_mcsp_7_4_slope_eventually (num den k : Nat)
    (hslope : BelowIsolationConstant num den) (hk : 0 < k) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ s : Nat,
      n ^ 7 ≤ s ^ 4 → s ≤ 2 ^ (n - n / k) →
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 → ∀ accept : List Bool → Prop,
        (∀ f : BoolFunction n,
          accept (d.observe (encodeTruthTable f)).2 ↔ circuitComplexity f ≤ s) →
        num * 2 ^ n ≤ den * gates d := by
  obtain ⟨n₀, hn₀⟩ := exact_mcsp_5_3_slope_eventually num den k hslope hk
  refine ⟨max 1 n₀, fun n hn s hlow hhigh d hone accept hdec => ?_⟩
  have hn1 : 1 ≤ n := (Nat.max_le.mp hn).1
  have h53 : n ^ 5 ≤ s ^ 3 := by
    have h12 : (n ^ 5) ^ 4 ≤ (s ^ 3) ^ 4 := calc
      (n ^ 5) ^ 4 = n ^ 20 := by rw [← Nat.pow_mul]
      _ ≤ n ^ 21 := Nat.pow_le_pow_right hn1 (by decide : 20 ≤ 21)
      _ = (n ^ 7) ^ 3 := by rw [← Nat.pow_mul]
      _ ≤ (s ^ 4) ^ 3 := Nat.pow_le_pow_left hlow 3
      _ = (s ^ 3) ^ 4 := by rw [← Nat.pow_mul, ← Nat.pow_mul]
    exact (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp h12
  exact hn₀ n (by omega) s h53 hhigh d hone accept hdec

/-- Dedekind-cut symbolic slope bound for exact sparse full-binary `MCSP[s]` at `n^7 ≤ s^4`. -/
theorem binary_exact_mcsp_7_4_slope_eventually (num den k : Nat)
    (hslope : BelowIsolationConstant num den) (hk : 0 < k) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ s : Nat,
      n ^ 7 ≤ s ^ 4 → s ≤ 2 ^ (n - n / k) →
      ∀ d : CutSchedule (2 ^ n), selectors d = 1 → ∀ accept : List Bool → Prop,
        (∀ f : BoolFunction n,
          accept (d.observe (encodeTruthTable f)).2 ↔ BinaryBasisCatalog.Fits f s) →
        num * 2 ^ n ≤ den * gates d := by
  obtain ⟨n₀, hn₀⟩ := binary_exact_mcsp_5_3_slope_eventually num den k hslope hk
  refine ⟨max 1 n₀, fun n hn s hlow hhigh d hone accept hdec => ?_⟩
  have hn1 : 1 ≤ n := (Nat.max_le.mp hn).1
  have h53 : n ^ 5 ≤ s ^ 3 := by
    have h12 : (n ^ 5) ^ 4 ≤ (s ^ 3) ^ 4 := calc
      (n ^ 5) ^ 4 = n ^ 20 := by rw [← Nat.pow_mul]
      _ ≤ n ^ 21 := Nat.pow_le_pow_right hn1 (by decide : 20 ≤ 21)
      _ = (n ^ 7) ^ 3 := by rw [← Nat.pow_mul]
      _ ≤ (s ^ 4) ^ 3 := Nat.pow_le_pow_left hlow 3
      _ = (s ^ 3) ^ 4 := by rw [← Nat.pow_mul, ← Nat.pow_mul]
    exact (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp h12
  exact hn₀ n (by omega) s h53 hhigh d hone accept hdec

end PnpResearch.IsolationGapBound
