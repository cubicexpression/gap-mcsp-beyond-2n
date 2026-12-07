import PnpResearch.ParametricSampler
import PnpResearch.PrivateXorForest
import PnpResearch.HereditaryDescent
import PnpResearch.PinTrialSelection

/-! Hereditary descent for the unrestricted isolation-surplus lower bound:
combines `IsolationEntropy.physical_suffix_isolation_bound`,
`CircuitExtremizer.circuit_census_alignment`,
`PrivateXorRewriteC.physical_excess_bound_aligned`,
Move 1 (`PrivateXorForest.private_xor_forest_projection`),
Move 2 (`SameRawPorts.PinBound` + `ParametricSampler.scaled_frequencies` + `PinTrialSelection`),
and `HereditaryDescent.width_from_moves` to prove the exact finite width bound
for any rational `p / q < log₂ 7` (`2 ^ p < 7 ^ q`, `2 * q < p`). -/

namespace PnpResearch.IsolationDescent

open GroupForest PinMatchingAudit SameRawNormalization NormalizeBinaryDAG
open GateListIR CircuitExtremizer PrivateGateRewrites PrivateXorRewriteC PrivateXorForest
open ParametricSampler PhysicalPinCredit PhysicalPinSavings PhysicalPinReduction
open scoped Classical

/-! ### Section 1: Pure-`Nat` rational amplification & parameter definitions -/

/-- Exact discrete Bernoulli inequality in `Nat`: `(a + 1)^k ≥ a^k + k * a^(k - 1)` for `1 ≤ k`. -/
theorem bernoulli_succ (a k : Nat) (hk : 1 ≤ k) :
    a ^ k + k * a ^ (k - 1) ≤ (a + 1) ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      have h1 := ih (by omega)
      simp only [Nat.add_sub_cancel] at h1
      have hpow : a ^ (m' + 1) ≤ (a + 1) ^ (m' + 1) := Nat.pow_le_pow_left (by omega) _
      have hmul := Nat.mul_le_mul_right a h1
      have hstep : (a + 1) ^ (m' + 2) = (a + 1) ^ (m' + 1) * a + (a + 1) ^ (m' + 1) := by
        rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]
      have hdist : (a ^ (m' + 1) + (m' + 1) * a ^ m') * a =
          a ^ (m' + 2) + (m' + 1) * a ^ (m' + 1) := by
        rw [Nat.add_mul, ← Nat.pow_succ, Nat.mul_assoc, ← Nat.pow_succ]
      have hadd : (m' + 1) * a ^ (m' + 1) + a ^ (m' + 1) = (m' + 2) * a ^ (m' + 1) := by grind
      rw [hdist] at hmul
      change a ^ (m' + 2) + (m' + 2) * a ^ (m' + 1) ≤ (a + 1) ^ (m' + 2)
      rw [hstep]
      omega

/-- Exact rational density below `log₂ 7` in pure `Nat`: if `2^p < 7^q` (`q > 0`),
then letting `K := 2^p`, we get `2^(K*p + 1) ≤ 7^(K*q)`. -/
theorem rational_density_below_log2_7 {p q : Nat} (_hq : 0 < q) (h7 : 2 ^ p < 7 ^ q) :
    let K := 2 ^ p
    2 ^ (K * p + 1) ≤ 7 ^ (K * q) := by
  intro K
  have hKpos : 1 ≤ K := Nat.two_pow_pos p
  have hbase : K + 1 ≤ 7 ^ q := h7
  have hbern := bernoulli_succ K K hKpos
  have hKeq : K * K ^ (K - 1) = K ^ K := by
    have h1 : K ^ ((K - 1) + 1) = K ^ (K - 1) * K := Nat.pow_succ K (K - 1)
    have h2 : (K - 1) + 1 = K := by omega
    rw [h2] at h1
    rw [h1, Nat.mul_comm]
  rw [hKeq] at hbern
  have hpow1 : (K + 1) ^ K ≤ (7 ^ q) ^ K := Nat.pow_le_pow_left hbase K
  have h2K : 2 ^ (K * p + 1) = K ^ K + K ^ K := by
    rw [Nat.pow_succ, Nat.mul_two, Nat.mul_comm K p, Nat.pow_mul]
  have h7eq : (7 ^ q) ^ K = 7 ^ (K * q) := by
    rw [← Nat.pow_mul, Nat.mul_comm]
  rw [h2K, ← h7eq]
  exact Nat.le_trans hbern hpow1

theorem p_lt_three_mul_q {p q : Nat} (h7 : 2 ^ p < 7 ^ q) : p < 3 * q := by
  have h78 : 7 ^ q ≤ 2 ^ (3 * q) := by
    have h1 : 7 ^ q ≤ 8 ^ q := Nat.pow_le_pow_left (by decide) q
    have h2 : (8 : Nat) ^ q = 2 ^ (3 * q) := by rw [show (8 : Nat) = 2 ^ 3 by decide, ← Nat.pow_mul]
    omega
  have hlt : 2 ^ p < 2 ^ (3 * q) := Nat.lt_of_lt_of_le h7 h78
  apply Nat.lt_of_not_ge
  intro hge
  exact Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 2) hge) hlt

/-- Explicit descent parameters depending ONLY on `(p, q)` with `0 < q`, `2 * q < p`, `2 ^ p < 7 ^ q`. -/
structure Params where
  p : Nat
  q : Nat
  hq : 0 < q
  h2q : 2 * q < p
  h7 : 2 ^ p < 7 ^ q

namespace Params

def K_amp (P : Params) : Nat := 2 ^ P.p
def p' (P : Params) : Nat := P.K_amp * P.p + 1
def q' (P : Params) : Nat := P.K_amp * P.q
def m_part (P : Params) : Nat := 96 * P.q'
def K_base (P : Params) : Nat := 4 * P.m_part
def bOrder (P : Params) : Nat := 4 * P.m_part
def h_pin (P : Params) : Nat := (2048 * P.q').log2 + 1
def Q_pin (P : Params) : Nat := 2 ^ P.h_pin
def M_D (P : Params) : Nat := 16 * P.K_amp * P.Q_pin
def D (P : Params) : Nat := 14 * P.q * P.M_D
def den (P : Params) : Nat := max (2 * 2 ^ (4 * P.m_part)) (1024 * P.q' * P.Q_pin ^ 2)
def r_nat (P : Params) : Nat := (26 * P.q + P.p) * P.M_D
def depth (P : Params) : Nat := (P.p - 2 * P.q) * P.M_D + 1

theorem q'_pos (P : Params) : 0 < P.q' := Nat.mul_pos (Nat.two_pow_pos P.p) P.hq

theorem p'_le_3q' (P : Params) : P.p' ≤ 3 * P.q' := by
  have h3 := p_lt_three_mul_q P.h7
  have hK : 1 ≤ P.K_amp := Nat.two_pow_pos P.p
  have h1 : P.K_amp * (P.p + 1) ≤ P.K_amp * (3 * P.q) := Nat.mul_le_mul_left _ (by omega)
  dsimp [p', q']
  grind

theorem two_pow_p'_le_seven_pow_q' (P : Params) : 2 ^ P.p' ≤ 7 ^ P.q' :=
  rational_density_below_log2_7 P.hq P.h7

theorem Q_pin_gt (P : Params) : 2048 * P.q' < P.Q_pin := by
  dsimp [Q_pin, h_pin]
  exact Nat.lt_log2_self

theorem Q_pin_ge_2048 (P : Params) : 2048 ≤ P.Q_pin := by
  have := P.Q_pin_gt
  have := P.q'_pos
  omega

theorem D_eq (P : Params) : P.D = 224 * P.q' * P.Q_pin := by
  dsimp [D, M_D, q']
  grind

theorem D_pos (P : Params) : 0 < P.D := by
  rw [P.D_eq]
  have hqp := P.q'_pos
  have hQp := P.Q_pin_ge_2048
  exact Nat.mul_pos (Nat.mul_pos (by decide) hqp) (by omega)

theorem r_sub_depth (P : Params) : (P.r_nat : Int) - (P.depth : Int) = 2 * (P.D : Int) - 1 := by
  have h1 : P.r_nat + 1 = 2 * P.D + P.depth := by
    dsimp [r_nat, D, depth]
    have hsub : (P.p - 2 * P.q) * P.M_D + 2 * P.q * P.M_D = P.p * P.M_D := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by have := P.h2q; omega)]
    grind
  omega

theorem fourteen_r_le_29D (P : Params) : 14 * P.r_nat ≤ 29 * P.D := by
  have h3 := p_lt_three_mul_q P.h7
  dsimp [r_nat, D]
  have h1 : 26 * P.q + P.p ≤ 29 * P.q := by omega
  have h2 := Nat.mul_le_mul_right P.M_D h1
  have h3' := Nat.mul_le_mul_left 14 h2
  have heq : 14 * (29 * P.q * P.M_D) = 29 * (14 * P.q * P.M_D) := by ac_rfl
  omega

theorem m_part_ge_2 (P : Params) : 2 ≤ P.m_part := by
  have := P.q'_pos; dsimp [m_part]; omega

theorem den_ge_suff (P : Params) : 2 * 1 * 2 ^ (4 * P.m_part - 4) ≤ P.den := by
  have h1 : 2 * 2 ^ (4 * P.m_part - 4) ≤ 2 * 2 ^ (4 * P.m_part) :=
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _))
  exact Nat.le_trans (by simpa using h1) (Nat.le_max_left ..)

theorem den_ge_pin (P : Params) : 1024 * P.q' * P.Q_pin ^ 2 ≤ P.den :=
  Nat.le_max_right ..

theorem den_ge_8 (P : Params) : 8 ≤ P.den := by
  have h1 := P.den_ge_pin
  have h2 := P.q'_pos
  have h3 := P.Q_pin_ge_2048
  have h4 : 1 ≤ P.Q_pin ^ 2 := Nat.pow_pos (by omega)
  have h5 : 1024 ≤ 1024 * P.q' * P.Q_pin ^ 2 := by
    calc 1024 = 1024 * 1 * 1 := by decide
      _ ≤ 1024 * P.q' * P.Q_pin ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h4
  omega

theorem K_base_ge (P : Params) : 4 * P.m_part - 4 ≤ P.K_base := by
  dsimp [K_base]; omega

theorem bOrder_ge (P : Params) : 4 * P.m_part - 4 ≤ 2 ^ P.bOrder := by
  have h := Nat.lt_two_pow_self (n := P.bOrder)
  dsimp [bOrder] at h ⊢
  omega

theorem scaled_den_conds (P : Params) :
    2 * P.Q_pin ≤ P.den ∧ 2 * P.Q_pin ^ 2 ≤ (P.Q_pin - 1) * P.den := by
  have h1 := P.den_ge_pin
  have hq := P.q'_pos
  have hQ := P.Q_pin_ge_2048
  have hQ2 : P.Q_pin ≤ P.Q_pin ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h4Q2 : 4 * P.Q_pin ^ 2 ≤ P.den := by
    have : 4 * P.Q_pin ^ 2 ≤ 1024 * P.q' * P.Q_pin ^ 2 := by
      have : 4 ≤ 1024 * P.q' := by omega
      exact Nat.mul_le_mul_right _ this
    omega
  constructor
  · omega
  · have hstep : 2 * P.Q_pin ^ 2 ≤ 1 * P.den := by omega
    exact Nat.le_trans hstep (Nat.mul_le_mul_right _ (by omega))

/-- Cutoff width `B` above which all error terms are absorbed into `w / 2`. -/
def cutoff (P : Params) (H menuMaxLen : Nat) : Nat :=
  max (100 * (P.D * P.D) * (H + 1))
    (max (230400 * (P.q' * P.q') * (menuMaxLen * H + 1))
      (max (640 * P.q' * (menuMaxLen + 1) * (H + 1)) (128 * P.q' + 100)))

end Params

/-! ### Section 2: Finite hereditary menu list `menuList` -/

/-- All mask sequences of length at most `k` drawn from `masks`. -/
def maskWords {α : Type} (masks : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 =>
      let prev := maskWords masks k
      prev ++ prev.flatMap (fun rs => masks.map (· :: rs))

theorem maskWords_length {α : Type} (masks : List α) (k : Nat) :
    (maskWords masks k).length = (masks.length + 1) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [maskWords, List.length_append, List.length_flatMap, List.length_map,
      List.map_const', List.sum_replicate_nat, ih, Nat.pow_succ, Nat.mul_add, Nat.mul_one]
    omega

theorem mem_maskWords_iff {α : Type} (masks : List α) (k : Nat) (rs : List α) :
    rs ∈ maskWords masks k ↔ rs ⊆ masks ∧ rs.length ≤ k := by
  induction k generalizing rs with
  | zero =>
    simp only [maskWords, List.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨fun _ h => False.elim (List.not_mem_nil h), rfl⟩
    · rintro ⟨_, rfl⟩; rfl
  | succ k ih =>
    simp only [maskWords, List.mem_append, List.mem_flatMap, List.mem_map]
    constructor
    · rintro (h | ⟨prev, hp, r, hr, rfl⟩)
      · obtain ⟨hsub, hlen⟩ := (ih rs).mp h
        exact ⟨hsub, by omega⟩
      · obtain ⟨hsub, hlen⟩ := (ih prev).mp hp
        refine ⟨fun x hx => ?_, by simp; omega⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact hr
        · exact hsub hxt
    · rintro ⟨hsub, hlen⟩
      by_cases hle : rs.length ≤ k
      · exact Or.inl ((ih rs).mpr ⟨hsub, hle⟩)
      · cases rs with
        | nil => simp at hle
        | cons r rest =>
          refine Or.inr ⟨rest, (ih rest).mpr ⟨fun x hx => hsub (.tail _ hx), by simp at hlen; omega⟩,
            r, hsub (.head _), rfl⟩

/-- Explicit finite enumeration of all depth-`≤ k` overlaid words restricted via `embed`. -/
def menuList {n w : Nat} (empMasks : List (RestrictionIteration.RowRestriction (2 ^ n)))
    (basesExt : List (Assignment (2 ^ n))) (k : Nat) (embed : Fin w → Fin (2 ^ n)) :
    List (Assignment w) :=
  basesExt.flatMap (fun b =>
    (maskWords empMasks k).map (fun rs i => HereditaryMenu.overlay rs b (embed i)))

theorem menuList_length {n w : Nat} (empMasks : List (RestrictionIteration.RowRestriction (2 ^ n)))
    (basesExt : List (Assignment (2 ^ n))) (k : Nat) (embed : Fin w → Fin (2 ^ n)) :
    (menuList empMasks basesExt k embed).length =
      basesExt.length * (empMasks.length + 1) ^ k := by
  simp [menuList, List.length_flatMap, List.map_const', List.sum_replicate_nat, maskWords_length]

theorem mem_menuList_iff {n w : Nat} (empMasks : List (RestrictionIteration.RowRestriction (2 ^ n)))
    (basesExt : List (Assignment (2 ^ n))) (k : Nat) (embed : Fin w → Fin (2 ^ n))
    (x : Assignment w) :
    x ∈ menuList empMasks basesExt k embed ↔
      ∃ b ∈ basesExt, ∃ rs, rs ⊆ empMasks ∧ rs.length ≤ k ∧
        x = fun i => HereditaryMenu.overlay rs b (embed i) := by
  simp only [menuList, List.mem_flatMap, List.mem_map, mem_maskWords_iff]
  constructor
  · rintro ⟨b, hb, rs, ⟨hsub, hlen⟩, rfl⟩
    exact ⟨b, hb, rs, hsub, hlen, rfl⟩
  · rintro ⟨b, hb, rs, hsub, hlen, rfl⟩
    exact ⟨b, hb, rs, ⟨hsub, hlen⟩, rfl⟩

theorem menuList_mono {n w : Nat} {empMasks : List (RestrictionIteration.RowRestriction (2 ^ n))}
    {basesExt : List (Assignment (2 ^ n))} {k₁ k₂ : Nat} (hle : k₁ ≤ k₂)
    {embed : Fin w → Fin (2 ^ n)} {x : Assignment w}
    (hx : x ∈ menuList empMasks basesExt k₁ embed) :
    x ∈ menuList empMasks basesExt k₂ embed := by
  obtain ⟨b, hb, rs, hsub, hlen, rfl⟩ := (mem_menuList_iff ..).mp hx
  exact (mem_menuList_iff ..).mpr ⟨b, hb, rs, hsub, Nat.le_trans hlen hle, rfl⟩

theorem base_mem_menuList {n w : Nat} (empMasks : List (RestrictionIteration.RowRestriction (2 ^ n)))
    (basesExt : List (Assignment (2 ^ n))) (k : Nat) (embed : Fin w → Fin (2 ^ n))
    {b : Assignment (2 ^ n)} (hb : b ∈ basesExt) :
    (fun i : Fin w => b (embed i)) ∈ menuList empMasks basesExt k embed := by
  apply (mem_menuList_iff ..).mpr
  refine ⟨b, hb, [], fun _ h => False.elim (List.not_mem_nil h), Nat.zero_le k, ?_⟩
  funext i; rfl

theorem menuList_forget {n w v : Nat} (empMasks : List (RestrictionIteration.RowRestriction (2 ^ n)))
    (basesExt : List (Assignment (2 ^ n))) (k : Nat)
    (embed : Fin w → Fin (2 ^ n)) (embedChild : Fin v → Fin w)
    {y : Assignment v} (hy : y ∈ menuList empMasks basesExt k (fun j => embed (embedChild j))) :
    ∃ x ∈ menuList empMasks basesExt k embed, y = fun j => x (embedChild j) := by
  obtain ⟨b, hb, rs, hsub, hlen, rfl⟩ := (mem_menuList_iff ..).mp hy
  exact ⟨fun i => HereditaryMenu.overlay rs b (embed i),
    (mem_menuList_iff ..).mpr ⟨b, hb, rs, hsub, hlen, rfl⟩, rfl⟩

private theorem getElem_idxOf_of_nodup {α : Type} [DecidableEq α] {xs : List α}
    (hnd : xs.Nodup) {i : Nat} (hi : i < xs.length) :
    xs.idxOf xs[i] = i := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a ls ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero => simp
    | succ i' =>
      have hi' : i' < ls.length := by simpa using hi
      have hne : a ≠ ls[i'] := fun e => hnot (e ▸ List.getElem_mem hi')
      have hbeq : (a == ls[i']) = false := beq_eq_false_iff_ne.mpr hne
      simp only [List.getElem_cons_succ, List.idxOf_cons, hbeq]
      exact congrArg (· + 1) (ih htail hi')

/-- Pointwise evaluation of `inputAt` on a free row recovers the child bit directly. -/
theorem inputAt_freeRows_val {w : Nat} (z : Mask) (y : Assignment (freeRows w z).length)
    (k : Fin (freeRows w z).length) :
    (inputAt z (freeRows w z)[k]).value y = y k := by
  have hmem : (freeRows w z)[k] ∈ freeRows w z := List.getElem_mem k.isLt
  have hnone : z ((freeRows w z)[k]).val = none := by
    have hfilt := (List.mem_filter.mp hmem).2
    cases h : z ((freeRows w z)[k]).val with
    | none => rfl
    | some b => rw [h] at hfilt; cases hfilt
  have hnd : (freeRows w z).Nodup := (List.nodup_finRange w).filter _
  have hidx : (freeRows w z).idxOf (freeRows w z)[k] = k.val := getElem_idxOf_of_nodup hnd k.isLt
  unfold inputAt
  split
  · rename_i b heq; rw [hnone] at heq; cases heq
  · rename_i heq
    simp only [Literal.value, Bool.xor_false]
    congr 1
    exact Fin.ext hidx

/-- Lifting a depth-`k` child menu word through a mask `r ∈ empMasks` produces a depth-`(k + 1)`
parent menu word. -/
theorem menuList_pin {n w : Nat} (empMasks : List (RestrictionIteration.RowRestriction (2 ^ n)))
    (basesExt : List (Assignment (2 ^ n))) (k : Nat) (embed : Fin w → Fin (2 ^ n))
    {r : RestrictionIteration.RowRestriction (2 ^ n)} (hr : r ∈ empMasks) :
    let z := projMask embed r
    let embed' : Fin (freeRows w z).length → Fin (2 ^ n) := fun j => embed (freeRows w z)[j]
    ∀ y ∈ menuList empMasks basesExt k embed',
      (fun i : Fin w => (inputAt z i).value y) ∈ menuList empMasks basesExt (k + 1) embed := by
  intro z embed' y hy
  obtain ⟨b, hb, rs, hsub, hlen, rfl⟩ := (mem_menuList_iff ..).mp hy
  apply (mem_menuList_iff ..).mpr
  refine ⟨b, hb, r :: rs, fun x hx => ?_, by simp; omega, ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hxt
    · exact hr
    · exact hsub hxt
  · funext i
    unfold inputAt
    split
    · rename_i val heq
      have hri : r (embed i) = some val := by
        simpa [z, projMask, i.isLt] using heq
      simp [Literal.value, HereditaryMenu.overlay, hri]
    · rename_i heq
      have hri : r (embed i) = none := by
        simpa [z, projMask, i.isLt] using heq
      have hmem : i ∈ freeRows w z := by
        apply List.mem_filter.mpr
        exact ⟨List.mem_finRange i, by simp [heq]⟩
      have hlt_idx := List.idxOf_lt_length_of_mem hmem
      have hget : (freeRows w z)[(freeRows w z).idxOf i]'hlt_idx = i :=
        List.getElem_idxOf hlt_idx
      simp only [Literal.value, Bool.xor_false, embed', HereditaryMenu.overlay,
        List.findSome?_cons, hri]
      change ((rs.findSome? fun mask => mask (embed ((freeRows w z)[(freeRows w z).idxOf i]'hlt_idx))).getD
        (b (embed ((freeRows w z)[(freeRows w z).idxOf i]'hlt_idx)))) = _
      rw [hget]

/-! ### Section 3: Pure-`Nat` algebra for census combination & Move 2 credit check -/

private theorem interface_length_le {w : Nat} (e : CutSchedule w) :
    (AffineFrontExtraction.interface e).length ≤ gates e + w := by
  have hex := AffineFrontExtraction.extraction e
  have hP : ((List.finRange w).filter
      (fun i => (AffineFrontExtraction.reads
        (AffineFrontExtraction.kept w (AffineFrontExtraction.ordered e w Fin.val))
        (AnchorFailure.outputNames e w Fin.val)).contains i.val)).length ≤ w := by
    have h1 := List.length_filter_le (l := List.finRange w)
      (fun i => (AffineFrontExtraction.reads
        (AffineFrontExtraction.kept w (AffineFrontExtraction.ordered e w Fin.val))
        (AnchorFailure.outputNames e w Fin.val)).contains i.val)
    simpa [List.length_finRange] using h1
  omega

/-- Combine the three physical bounds (suffix isolation entropy, census alignment,
and private-XOR excess) into the core dichotomy `w + 8 * q' * K ≤ 12 * q' * T + 4 * q' * (G + Q)`
whenever `w > cutoff` and `14 * q * s ≤ (26 * q + p) * w`. -/
theorem census_dichotomy {P : Params} {w H menuLen s u k K G Q T err : Nat}
    (hs_ratio : 14 * P.q * s ≤ (26 * P.q + P.p) * w)
    (hk_le : k ≤ s + w)
    (halign_u : 2 * u + 1 = s + K + J + 2 * Q)
    (halign_J : 2 * w + J ≤ s + K + 2 * G + 2 * H + 1)
    (hsuff : P.p' * w ≤ 2 * P.q' * u + P.p' * H + P.q' * (2 * (k / P.m_part) + 3 + ((k / P.m_part + 1) / 1 + 1)))
    (hexcess : K + 4 * w ≤ 2 * s + T + (menuLen + 11) * H + 1 + err)
    (herr_sq : err * err ≤ 100 * w * (menuLen * H + 1))
    (hw_big : P.cutoff H menuLen < w) :
    w + 8 * P.q' * K ≤ 12 * P.q' * T + 4 * P.q' * (G + Q) := by
  have h3p : P.p < 3 * P.q := p_lt_three_mul_q P.h7
  have h3p' : P.p' ≤ 3 * P.q' := P.p'_le_3q'
  have hq'_pos : 0 < P.q' := P.q'_pos
  -- Step 1: `s ≤ 3 * w` and `k ≤ 4 * w`
  have hs_le_3w : s ≤ 3 * w := by
    have h1 : 14 * P.q * s ≤ 14 * P.q * (3 * w) := by
      have : (26 * P.q + P.p) * w ≤ (42 * P.q) * w := Nat.mul_le_mul_right w (by omega)
      grind
    exact Nat.le_of_mul_le_mul_left h1 (by have := P.hq; omega)
  have hk_le_4w : k ≤ 4 * w := by omega
  -- Step 2: Rational surplus `14 * q' * s + w ≤ (26 * q' + p') * w`
  have hsurplus : 14 * P.q' * s + w ≤ (26 * P.q' + P.p') * w := by
    have hmul := Nat.mul_le_mul_left P.K_amp hs_ratio
    dsimp [Params.p', Params.q'] at *
    grind
  -- Step 3: Eliminate `J` and `u`
  have h2uw : 2 * u + 2 * w ≤ 2 * s + 2 * K + 2 * (G + Q) + 2 * H := by omega
  have hq2uw : 2 * P.q' * u + 2 * P.q' * w ≤ 2 * P.q' * s + 2 * P.q' * K + 2 * P.q' * (G + Q) + 2 * P.q' * H := by
    have h1 := Nat.mul_le_mul_left P.q' h2uw
    grind
  -- Step 4: Multiply `hexcess` by `6 * q'`
  have h6exc : 6 * P.q' * K + 24 * P.q' * w ≤
      12 * P.q' * s + 6 * P.q' * T + 6 * P.q' * ((menuLen + 11) * H + 1) + 6 * P.q' * err := by
    have h1 := Nat.mul_le_mul_left (6 * P.q') hexcess
    grind
  -- Step 5: Bound the 3 error components, each ≤ `w / 8` (total `8 * Err ≤ 3 * w`, so `2 * Err ≤ w`)
  have hdiv_bound : 8 * (P.q' * (3 * (k / P.m_part))) ≤ w := by
    have h1 : P.m_part * (k / P.m_part) ≤ k := Nat.mul_div_le k P.m_part
    have h2 : 4 * (8 * (P.q' * (3 * (k / P.m_part)))) = P.m_part * (k / P.m_part) := by
      dsimp [Params.m_part]; grind
    omega
  have herr_bound : 8 * (6 * P.q' * err) ≤ w := by
    have hw1 : 230400 * (P.q' * P.q') * (menuLen * H + 1) ≤ w := by
      have hcut := Nat.le_of_lt hw_big
      have hle : 230400 * (P.q' * P.q') * (menuLen * H + 1) ≤ P.cutoff H menuLen :=
        Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
      omega
    have hsq : (8 * (6 * P.q' * err)) * (8 * (6 * P.q' * err)) ≤ w * w := by
      calc (8 * (6 * P.q' * err)) * (8 * (6 * P.q' * err))
          = 2304 * (P.q' * P.q') * (err * err) := by grind
        _ ≤ 2304 * (P.q' * P.q') * (100 * w * (menuLen * H + 1)) := Nat.mul_le_mul_left _ herr_sq
        _ = (230400 * (P.q' * P.q') * (menuLen * H + 1)) * w := by grind
        _ ≤ w * w := Nat.mul_le_mul_right w hw1
    apply Nat.le_of_not_gt
    intro hgt
    exact Nat.not_lt_of_ge hsq (Nat.mul_lt_mul_of_lt_of_lt hgt hgt)
  have hlin_bound : 8 * ((P.p' + 2 * P.q') * H + 5 * P.q' + 6 * P.q' * ((menuLen + 11) * H + 1)) ≤ w := by
    have hw2 : 640 * P.q' * (menuLen + 1) * (H + 1) ≤ w := by
      have hcut := Nat.le_of_lt hw_big
      have hle : 640 * P.q' * (menuLen + 1) * (H + 1) ≤ P.cutoff H menuLen :=
        Nat.le_trans (Nat.le_max_left ..) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
      omega
    have h1 : (P.p' + 2 * P.q') * H ≤ 5 * P.q' * H := Nat.mul_le_mul_right H (by omega)
    have h2 : 5 * P.q' * H + 5 * P.q' + 6 * P.q' * ((menuLen + 11) * H + 1) ≤
        80 * P.q' * (menuLen + 1) * (H + 1) := by
      have hm1 : 6 * P.q' * menuLen * H ≤ 80 * P.q' * menuLen * H :=
        Nat.mul_le_mul_right H (Nat.mul_le_mul_right menuLen (by omega))
      have hm2 : 71 * P.q' * H ≤ 80 * P.q' * H := Nat.mul_le_mul_right H (by omega)
      grind
    grind
  -- Step 6: Combine everything!
  have hsuff' : P.p' * w ≤ 2 * P.q' * u + P.p' * H + P.q' * (3 * (k / P.m_part)) + 5 * P.q' := by
    have hdiv1 : (k / P.m_part + 1) / 1 = k / P.m_part + 1 := Nat.div_one _
    rw [hdiv1] at hsuff
    have hmul : P.q' * (2 * (k / P.m_part) + 3 + (k / P.m_part + 1 + 1)) =
        P.q' * (3 * (k / P.m_part)) + 5 * P.q' := by grind
    omega
  grind

/-- Pure-`Nat` heavy-trial bound: for `h = w / 2 + 1`, `4 * h * (h - 1) ≥ w * (w - 1)` for all `w`. -/
private theorem four_mul_half_ge (w : Nat) : w * (w - 1) ≤ 4 * ((w / 2 + 1) * (w / 2)) := by
  have h1 : w ≤ 2 * (w / 2) + 1 := by omega
  have h2 : w - 1 ≤ 2 * (w / 2) := by omega
  have h3 : w ≤ 2 * (w / 2 + 1) := by omega
  have h4 := Nat.mul_le_mul h3 h2
  grind

/-- Exact count identity between `freeRows` and pinned row count. -/
private theorem freeRows_add_pinned (w : Nat) (z : Mask) :
    (freeRows w z).length + (List.range w).countP (pinned z) = w := by
  have haux : ∀ (ls : List (Fin w)),
      (ls.filter (fun i => (z i.val).isNone)).length + ls.countP (fun i => pinned z i.val) = ls.length := by
    intro ls
    induction ls with
    | nil => simp
    | cons i ls ih =>
      rw [List.filter_cons, List.countP_cons, List.length_cons]
      have hpin_i : pinned z i.val = (z i.val).isSome := rfl
      rw [hpin_i]
      cases hz : z i.val <;> simp only [Option.isNone_none, Option.isNone_some, Option.isSome_none,
        Option.isSome_some, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
  have h1 := haux (List.finRange w)
  have hmap : (List.finRange w).map Fin.val = List.range w := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp
  have h2 : (List.range w).countP (pinned z) = (List.finRange w).countP (fun i => pinned z i.val) := by
    rw [← hmap, List.countP_map]; rfl
  rw [h2]
  exact h1.trans (List.length_finRange (n := w))

/-- Exact `Nat` arithmetic verification for Move 2 (`PinTrialSelection.ratio_witness` credit condition). -/
theorem move2_credit_check {P : Params} {w s D_slots K R G Q Tm totalSize totalWidth heavyCount : Nat}
    (hTm : 0 < Tm)
    (hw_ge : 128 * P.q' + 100 ≤ w)
    (hs_le : s ≤ 3 * w)
    (hDK : D_slots + K = s + 1)
    (hR_le : R ≤ s)
    (hGQ_le : G + Q ≤ 2 * s)
    (hcase2 : w + 16 * P.q' * K ≤ 8 * P.q' * (G + Q))
    (hwidth_le : totalWidth ≤ 4 * P.Q_pin ^ 2 * P.den * Tm * w)
    (hwidth_low : 4 * P.Q_pin ^ 2 * P.den * Tm * w ≤ totalWidth + w * (4 * P.Q_pin * Tm * (P.den + 2 * P.Q_pin)))
    (hheavy : heavyCount ≤ 4 * (4 * Tm * (P.den + 4 * P.Q_pin ^ 2)))
    (hpin : totalSize + D_slots * (4 * P.Q_pin * Tm * (P.den - 2 * P.Q_pin)) +
      (G + Q - 2) * (2 * Tm * ((P.Q_pin - 1) * P.den - 2 * P.Q_pin ^ 2)) ≤
      (4 * P.Q_pin ^ 2 * P.den * Tm) * s +
      R * (4 * Tm * (P.den + 4 * P.Q_pin ^ 2)) +
      s * (6 * (Tm * (P.den + 4 * P.Q_pin ^ 2)))) :
    P.D * w * totalSize + 1 * w * totalWidth + P.D * s * w * heavyCount <
      P.D * s * totalWidth := by
  let Qp := P.Q_pin
  let den := P.den
  let q' := P.q'
  let D := P.D
  have hq'_pos : 0 < q' := P.q'_pos
  have hQp_gt : 2048 * q' < Qp := P.Q_pin_gt
  have hQp_ge : 2048 ≤ Qp := P.Q_pin_ge_2048
  have hD_eq : D = 224 * q' * Qp := P.D_eq
  have hD_pos : 0 < D := P.D_pos
  have hden_ge : 1024 * q' * Qp ^ 2 ≤ den := P.den_ge_pin
  have hden_4Q2 : 4 * Qp ^ 2 ≤ den := by
    have : 4 ≤ 1024 * q' := by omega
    exact Nat.le_trans (Nat.mul_le_mul_right _ this) hden_ge
  have hden_2Q : 2 * Qp ≤ den := P.scaled_den_conds.1
  have hden_Q : 2 * Qp ^ 2 ≤ (Qp - 1) * den := P.scaled_den_conds.2
  have hw_pos : 0 < w := by omega
  have hden_pos : 0 < den := by
    have := Nat.pow_pos (a := Qp) (n := 2) (by omega)
    omega
  -- Reduce to cancelling `w > 0` after eliminating `totalSize` and `trials.length * s`
  suffices hmain : totalWidth + D * s * heavyCount +
      D * s * (4 * Qp * Tm * (den + 2 * Qp)) +
      D * (R * (4 * Tm * (den + 4 * Qp ^ 2)) + s * (6 * (Tm * (den + 4 * Qp ^ 2)))) <
      D * (D_slots * (4 * Qp * Tm * (den - 2 * Qp)) +
        (G + Q - 2) * (2 * Tm * ((Qp - 1) * den - 2 * Qp ^ 2))) by
    have hmul_w : w * (totalWidth + D * s * heavyCount +
        D * s * (4 * Qp * Tm * (den + 2 * Qp)) +
        D * (R * (4 * Tm * (den + 4 * Qp ^ 2)) + s * (6 * (Tm * (den + 4 * Qp ^ 2))))) <
        w * (D * (D_slots * (4 * Qp * Tm * (den - 2 * Qp)) +
          (G + Q - 2) * (2 * Tm * ((Qp - 1) * den - 2 * Qp ^ 2)))) :=
      Nat.mul_lt_mul_of_pos_left hmain hw_pos
    have hpin_mul := Nat.mul_le_mul_left (D * w) hpin
    have hwl_mul := Nat.mul_le_mul_left (D * s) hwidth_low
    grind
  -- Now prove `hmain` by bounding every term as a clean multiple of `w * Tm * den`!
  -- Unit `U := w * Tm * den > 0`
  let U := w * Tm * den
  have hU_pos : 0 < U := Nat.mul_pos (Nat.mul_pos hw_pos hTm) hden_pos
  -- Bound 1: `totalWidth ≤ 4 * Qp^2 * U`
  have hb1 : totalWidth ≤ 4 * Qp ^ 2 * U := by
    dsimp [U]; grind
  -- Bound 2: `heavyCount ≤ 32 * Tm * den` so `D * s * heavyCount ≤ 96 * D * U`
  have hden4 : den + 4 * Qp ^ 2 ≤ 2 * den := by omega
  have hb2 : D * s * heavyCount ≤ 96 * D * U := by
    have hh1 : heavyCount ≤ 32 * Tm * den := by
      have : 4 * (4 * Tm * (den + 4 * Qp ^ 2)) ≤ 4 * (4 * Tm * (2 * den)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hden4)
      grind
    have hh2 := Nat.mul_le_mul (Nat.mul_le_mul_left D hs_le) hh1
    dsimp [U]; grind
  -- Bound 3: `D * (R * bothPin + 6 * s * bothFire) ≤ 60 * D * U`
  have hb3 : D * (R * (4 * Tm * (den + 4 * Qp ^ 2)) + s * (6 * (Tm * (den + 4 * Qp ^ 2)))) ≤ 60 * D * U := by
    have h1 : R * (4 * Tm * (den + 4 * Qp ^ 2)) ≤ 24 * w * Tm * den := by
      have := Nat.mul_le_mul (Nat.le_trans hR_le hs_le) (Nat.mul_le_mul_left (4 * Tm) hden4)
      grind
    have h2 : s * (6 * (Tm * (den + 4 * Qp ^ 2))) ≤ 36 * w * Tm * den := by
      have := Nat.mul_le_mul hs_le (Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left Tm hden4))
      grind
    have h3 := Nat.mul_le_mul_left D (Nat.add_le_add h1 h2)
    dsimp [U]; grind
  -- Step 4: Expand `D_slots * pinLow` and `(G + Q - 2) * fireLow` cleanly without `Nat` subtraction
  -- First note `2 ≤ G + Q` (since `w ≥ 128 * q'` and `w ≤ 8 * q' * (G + Q)`)
  have hGQ_ge2 : 2 ≤ G + Q := by
    have h1 : 8 * q' * 2 ≤ 8 * q' * (G + Q) := by
      dsimp [q'] at *; omega
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  -- Express `D_slots * 4 * Qp * Tm * (den - 2 * Qp)` + `D_slots * 8 * Qp^2 * Tm` = `D_slots * 4 * Qp * Tm * den`
  have hpinLow_eq : D_slots * (4 * Qp * Tm * (den - 2 * Qp)) + D_slots * (8 * Qp ^ 2 * Tm) =
      D_slots * (4 * Qp * Tm * den) := by
    rw [← Nat.mul_add]
    congr 1
    have heq1 : 8 * Qp ^ 2 * Tm = 4 * Qp * Tm * (2 * Qp) := by rw [Nat.pow_two]; grind
    rw [heq1, ← Nat.mul_add, Nat.sub_add_cancel hden_2Q]
  -- Express `(G + Q - 2) * 2 * Tm * ((Qp - 1) * den - 2 * Qp^2)` cleanly
  have hfireLow_eq : (G + Q - 2) * (2 * Tm * ((Qp - 1) * den - 2 * Qp ^ 2)) +
      (G + Q - 2) * (2 * Tm * den) + (G + Q - 2) * (4 * Qp ^ 2 * Tm) +
      2 * (2 * Qp * Tm * den) = (G + Q) * (2 * Qp * Tm * den) := by
    have h1 : 2 * Tm * ((Qp - 1) * den - 2 * Qp ^ 2) + 2 * Tm * den + 4 * Qp ^ 2 * Tm =
        2 * Qp * Tm * den := by
      have e1 : 4 * Qp ^ 2 * Tm = 2 * Tm * (2 * Qp ^ 2) := by grind
      have e2 : 2 * Tm * ((Qp - 1) * den - 2 * Qp ^ 2) + 2 * Tm * (2 * Qp ^ 2) =
          2 * Tm * ((Qp - 1) * den) := by rw [← Nat.mul_add, Nat.sub_add_cancel hden_Q]
      have e3 : 2 * Tm * ((Qp - 1) * den) + 2 * Tm * den = 2 * Tm * (Qp * den) := by
        rw [← Nat.mul_add, ← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ Qp)]
      grind
    have h2 : (G + Q - 2) * (2 * Tm * ((Qp - 1) * den - 2 * Qp ^ 2)) +
        (G + Q - 2) * (2 * Tm * den) + (G + Q - 2) * (4 * Qp ^ 2 * Tm) =
        (G + Q - 2) * (2 * Qp * Tm * den) := by
      rw [← Nat.mul_add, ← Nat.mul_add, h1]
    rw [h2, ← Nat.add_mul, Nat.sub_add_cancel hGQ_ge2]
  -- Express `s * (4 * Qp * Tm * (den + 2 * Qp))` = `s * (4 * Qp * Tm * den) + s * (8 * Qp^2 * Tm)`
  have hpinUp_eq : s * (4 * Qp * Tm * (den + 2 * Qp)) =
      s * (4 * Qp * Tm * den) + s * (8 * Qp ^ 2 * Tm) := by
    rw [Nat.mul_add, Nat.mul_add]
    congr 1
    have : 4 * Qp * Tm * (2 * Qp) = 8 * Qp ^ 2 * Tm := by rw [Nat.pow_two]; grind
    rw [this]
  -- Core surplus: `s * 4 * Qp * Tm * den + (w / (8 * q')) * 2 * Qp * Tm * den ≤ D_slots * 4 * Qp * Tm * den + (G + Q) * 2 * Qp * Tm * den`
  -- In exact Nat (multiplied by `4 * q'`):
  have hsurplus_core : 4 * q' * (s * (4 * Qp * Tm * den)) + Qp * U ≤
      4 * q' * (D_slots * (4 * Qp * Tm * den) + (G + Q) * (2 * Qp * Tm * den)) := by
    have h1 := Nat.mul_le_mul_right (Qp * Tm * den) hcase2
    have h4 : s * (4 * Qp * Tm * den) ≤ D_slots * (4 * Qp * Tm * den) + K * (4 * Qp * Tm * den) := by
      rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have h5 := Nat.mul_le_mul_left (4 * q') h4
    dsimp [U]; grind
  -- Bound the small subtraction / `1/den` terms in units of `D * U`!
  -- (a) `D_slots ≤ s + 1 ≤ 4 * w` (since `w ≥ 100`)
  have hDslots_le : D_slots ≤ 4 * w := by omega
  -- (b) `s * (8 * Qp^2 * Tm) + D_slots * (8 * Qp^2 * Tm) + (G + Q - 2) * (4 * Qp^2 * Tm) ≤ 80 * w * Qp^2 * Tm ≤ U`
  have hsmall_Q2 : (s * (8 * Qp ^ 2 * Tm) + D_slots * (8 * Qp ^ 2 * Tm) +
      (G + Q - 2) * (4 * Qp ^ 2 * Tm)) ≤ U := by
    have h1 : s * (8 * Qp ^ 2 * Tm) ≤ 24 * w * (Qp ^ 2 * Tm) := by
      have := Nat.mul_le_mul_right (8 * Qp ^ 2 * Tm) hs_le; grind
    have h2 : D_slots * (8 * Qp ^ 2 * Tm) ≤ 32 * w * (Qp ^ 2 * Tm) := by
      have := Nat.mul_le_mul_right (8 * Qp ^ 2 * Tm) hDslots_le; grind
    have h3 : (G + Q - 2) * (4 * Qp ^ 2 * Tm) ≤ 24 * w * (Qp ^ 2 * Tm) := by
      have := Nat.mul_le_mul_right (4 * Qp ^ 2 * Tm) (show G + Q - 2 ≤ 6 * w by omega); grind
    have h4 : 80 * w * (Qp ^ 2 * Tm) ≤ U := by
      have hden80 : 80 * Qp ^ 2 ≤ den := by
        have : 80 ≤ 1024 * q' := by omega
        exact Nat.le_trans (Nat.mul_le_mul_right _ this) hden_ge
      have := Nat.mul_le_mul_left (w * Tm) hden80
      dsimp [U]; grind
    grind
  -- (c) `(G + Q - 2) * (2 * Tm * den) ≤ 12 * U`
  have hsmall_Gm : (G + Q - 2) * (2 * Tm * den) ≤ 12 * U := by
    have := Nat.mul_le_mul_right (2 * Tm * den) (show G + Q - 2 ≤ 6 * w by omega)
    have heq : 6 * w * (2 * Tm * den) = 12 * U := by dsimp [U]; ac_rfl
    omega
  -- (d) `2 * (2 * Qp * Tm * den) * (4 * q') = 16 * q' * Qp * Tm * den` vs `Qp * U = w * Qp * Tm * den`
  -- Since `128 * q' ≤ w`, `8 * (16 * q' * Qp * Tm * den) ≤ Qp * U`!
  have hsmall_two : 4 * q' * (2 * (2 * Qp * Tm * den)) * 8 ≤ Qp * U := by
    have h1 := Nat.mul_le_mul_right (Qp * Tm * den) (show 128 * q' ≤ w by omega)
    have heq1 : 128 * q' * (Qp * Tm * den) = 4 * q' * (2 * (2 * Qp * Tm * den)) * 8 := by ac_rfl
    have heq2 : w * (Qp * Tm * den) = Qp * U := by dsimp [U]; ac_rfl
    omega
  -- Final assembly: multiply everything by `4 * q'` and compare against `D * Qp * U`!
  -- Multiply `hsurplus_core` by `D`:
  have hsurplus_D : 4 * q' * (D * (s * (4 * Qp * Tm * den))) + D * Qp * U ≤
      4 * q' * (D * (D_slots * (4 * Qp * Tm * den) + (G + Q) * (2 * Qp * Tm * den))) := by
    have h1 := Nat.mul_le_mul_left D hsurplus_core
    rw [Nat.mul_add] at h1
    have eq1 : D * (4 * q' * (s * (4 * Qp * Tm * den))) = 4 * q' * (D * (s * (4 * Qp * Tm * den))) := by ac_rfl
    have eq2 : D * (Qp * U) = D * Qp * U := by ac_rfl
    have eq3 : D * (4 * q' * (D_slots * (4 * Qp * Tm * den) + (G + Q) * (2 * Qp * Tm * den))) =
        4 * q' * (D * (D_slots * (4 * Qp * Tm * den) + (G + Q) * (2 * Qp * Tm * den))) := by ac_rfl
    omega
  -- Show `4 * q' * (totalWidth + 169 * D * U + D * 4 * Qp * Tm * den) < D * Qp * U`!
  have hstrict : 4 * q' * (4 * Qp ^ 2 * U + 169 * D * U) + 4 * q' * (D * (2 * (2 * Qp * Tm * den))) <
      D * Qp * U := by
    -- `D * Qp * U = 224 * q' * Qp^2 * U`
    -- `4 * q' * (4 * Qp^2 * U) = 16 * q' * Qp^2 * U`
    -- `4 * q' * (169 * D * U) = 676 * q' * D * U < (676 / 2048) * Qp * D * U < (1/2) * D * Qp * U`
    -- `4 * q' * (D * 4 * Qp * Tm * den) * 8 ≤ D * Qp * U`
    have hpart1 : 4 * q' * (4 * Qp ^ 2 * U) * 14 = D * Qp * U := by
      rw [hD_eq, Nat.pow_two]; ac_rfl
    have hpart2 : 4 * q' * (169 * D * U) * 3 < D * Qp * U := by
      have h1 : 4 * 169 * 3 * q' < Qp := by omega
      have h2 := Nat.mul_lt_mul_of_pos_right h1 (Nat.mul_pos hD_pos hU_pos)
      have heq1 : 4 * 169 * 3 * q' * (D * U) = 4 * q' * (169 * D * U) * 3 := by ac_rfl
      have heq2 : Qp * (D * U) = D * Qp * U := by ac_rfl
      omega
    have hpart3 : 4 * q' * (D * (2 * (2 * Qp * Tm * den))) * 8 ≤ D * Qp * U := by
      have h1 := Nat.mul_le_mul_left D hsmall_two
      have heq1 : D * (4 * q' * (2 * (2 * Qp * Tm * den)) * 8) =
          4 * q' * (D * (2 * (2 * Qp * Tm * den))) * 8 := by ac_rfl
      have heq2 : D * (Qp * U) = D * Qp * U := by ac_rfl
      omega
    -- `1/14 + 1/3 + 1/8 = (12 + 56 + 21) / 168 = 89 / 168 < 1`!
    rw [Nat.mul_add]
    omega
  -- Now compare `4 * q' * LHS` vs `4 * q' * RHS` using `hpinLow_eq`, `hfireLow_eq`, `hpinUp_eq`!
  have hscaled : 4 * q' * (totalWidth + D * s * heavyCount +
      D * s * (4 * Qp * Tm * (den + 2 * Qp)) +
      D * (R * (4 * Tm * (den + 4 * Qp ^ 2)) + s * (6 * (Tm * (den + 4 * Qp ^ 2))))) <
      4 * q' * (D * (D_slots * (4 * Qp * Tm * (den - 2 * Qp)) +
        (G + Q - 2) * (2 * Tm * ((Qp - 1) * den - 2 * Qp ^ 2)))) := by
    have hL_bound : totalWidth + D * s * heavyCount +
        D * (R * (4 * Tm * (den + 4 * Qp ^ 2)) + s * (6 * (Tm * (den + 4 * Qp ^ 2)))) +
        D * (s * (8 * Qp ^ 2 * Tm) + D_slots * (8 * Qp ^ 2 * Tm) + (G + Q - 2) * (4 * Qp ^ 2 * Tm)) +
        D * ((G + Q - 2) * (2 * Tm * den)) ≤
        4 * Qp ^ 2 * U + 169 * D * U := by
      have hs1 := Nat.mul_le_mul_left D hsmall_Q2
      have hs2 := Nat.mul_le_mul_left D hsmall_Gm
      have hsumD : 96 * D * U + 60 * D * U + D * U + D * (12 * U) = 169 * D * U := by
        have eq1 : D * (12 * U) = 12 * D * U := by ac_rfl
        have eq2 : D * U = 1 * D * U := by simp
        rw [eq1, eq2, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul,
          ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
      omega
    have h4q_L := Nat.mul_le_mul_left (4 * q') hL_bound
    have hD_eq1 := congrArg (D * ·) hpinLow_eq
    have hD_eq2 := congrArg (D * ·) hfireLow_eq
    have hD_eq3 := congrArg (D * ·) hpinUp_eq
    have h4q_eq1 := congrArg (4 * q' * ·) hD_eq1
    have h4q_eq2 := congrArg (4 * q' * ·) hD_eq2
    have h4q_eq3 := congrArg (4 * q' * ·) hD_eq3
    have eA : 4 * q' * (D * s * (4 * Qp * Tm * (den + 2 * Qp))) =
        4 * q' * (D * (s * (4 * Qp * Tm * (den + 2 * Qp)))) := by ac_rfl
    grind
  exact Nat.lt_of_mul_lt_mul_left hscaled

/-! ### Section 4: The finite hereditary descent theorem -/

private theorem observe_len_eq_selectors' {w : Nat} (d : CutSchedule w) (x : Assignment w) :
    (d.observe x).2.length = selectors d := by
  induction d with
  | outputs => simp [CutSchedule.observe, selectors]
  | gate _ _ _ cut _ ih => cases cut <;> exact ih _

private theorem gates_core_eq_size' {w : Nat} (net : Net w) : gates net.core = net.size := by
  induction net with
  | outputs => rfl
  | gate _ _ _ _ _ ih => exact congrArg (· + 1) ih

private theorem log_mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases hz : a = 0
  · simp [hz]
  · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le hz) h)

/-- Turn a `Net w` with 1-bit evaluations accepting `menu` into a `CutSchedule w` with
`selectors = 1`, `gates ≤ net.size`, and an explicit accepting predicate. -/
private theorem schedule_of_net {w H : Nat} (menu cat : List (Assignment w))
    (hne : menu ≠ []) (hcap : cat.length.log2 ≤ H) (hw : H < w)
    (net : Net w) (accept : List Bool → Prop)
    (hlen : ∀ x, (net.eval x).length = 1)
    (hyes : ∀ x ∈ menu, accept (net.eval x))
    (hcov : ∀ x, accept (net.eval x) → x ∈ cat) :
    ∃ (d : CutSchedule w) (acc : List Bool → Prop),
      selectors d = 1 ∧ gates d ≤ net.size ∧
      (∀ x ∈ menu, acc (d.observe x).2) ∧
      (∀ x, acc (d.observe x).2 → x ∈ cat) := by
  obtain ⟨net', htr, hsz, heq⟩ := NormalizeBinaryDAG.trim net
  obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil menu hne
  have hsel_le : selectors net'.core ≤ 1 := by
    have h1 := net'.selector_bound x0
    rw [heq x0, hlen x0] at h1
    exact h1
  have hsel1 : selectors net'.core = 1 := by
    apply Classical.byContradiction
    intro hne1
    have hsel0 : selectors net'.core = 0 := by omega
    have hempty : ∀ x, (net'.core.observe x).2 = [] := fun x =>
      List.length_eq_zero_iff.mp ((observe_len_eq_selectors' net'.core x).trans hsel0)
    have hconst : ∀ x, net.eval x = net.eval x0 := fun x => by
      rw [← heq x, ← heq x0, ← net'.core_eval x, ← net'.core_eval x0, hempty x, hempty x0]
    have hfull : ∀ x, x ∈ cat := fun x => hcov x (hconst x ▸ hyes x0 hx0)
    have hle := width_le_log2_of_full cat hfull
    omega
  refine ⟨net'.core, fun bs => accept (net'.decode bs), hsel1, ?_, ?_, ?_⟩
  · rw [gates_core_eq_size']; exact hsz
  · intro x hx
    rw [net'.core_eval, heq x]
    exact hyes x hx
  · intro x hx
    rw [net'.core_eval, heq x] at hx
    exact hcov x hx

/-- Turn a `Residual w` with 1-bit evaluations accepting `menu` into a `CutSchedule w` with
`selectors = 1`, `gates ≤ c.size`, and an explicit accepting predicate. -/
private theorem schedule_of_residual {w H : Nat} (menu cat : List (Assignment w))
    (hne : menu ≠ []) (hcap : cat.length.log2 ≤ H) (hw : H < w)
    (c : Residual w) (accept : List Bool → Prop)
    (hlen : ∀ x, (c.eval x).length = 1)
    (hyes : ∀ x ∈ menu, accept (c.eval x))
    (hcov : ∀ x, accept (c.eval x) → x ∈ cat) :
    ∃ (d : CutSchedule w) (acc : List Bool → Prop),
      selectors d = 1 ∧ gates d ≤ c.size ∧
      (∀ x ∈ menu, acc (d.observe x).2) ∧
      (∀ x, acc (d.observe x).2 → x ∈ cat) := by
  obtain ⟨net, decode, _, hsz, hdec, hsel⟩ := NormalizeBinaryDAG.residual_core c
  obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil menu hne
  have hsel_le : selectors net.core ≤ 1 := by
    have h1 := hsel x0
    rw [hlen x0] at h1
    exact h1
  have hsel1 : selectors net.core = 1 := by
    apply Classical.byContradiction
    intro hne1
    have hsel0 : selectors net.core = 0 := by omega
    have hempty : ∀ x, (net.core.observe x).2 = [] := fun x =>
      List.length_eq_zero_iff.mp ((observe_len_eq_selectors' net.core x).trans hsel0)
    have hconst : ∀ x, c.eval x = c.eval x0 := fun x => by
      rw [← hdec x, ← hdec x0, hempty x, hempty x0]
    have hfull : ∀ x, x ∈ cat := fun x => hcov x (hconst x ▸ hyes x0 hx0)
    have hle := width_le_log2_of_full cat hfull
    omega
  refine ⟨net.core, fun bs => accept (decode bs), hsel1, ?_, ?_, ?_⟩
  · rw [gates_core_eq_size']; exact hsz
  · intro x hx
    rw [hdec x]
    exact hyes x hx
  · intro x hx
    rw [hdec x] at hx
    exact hcov x hx

/-- Generic finite width bound from hereditary isolation-surplus descent over any
nonempty `P.K_base`-wise unbiased base population `basePop`. -/
theorem isolation_descent_finite_of_pop (P : Params) {n H : Nat}
    (basePop : List (Assignment (2 ^ n))) (hpop_pos : 0 < basePop.length)
    (hlaw : KwiseUnbiased P.K_base basePop)
    (empBases : List (Assignment (2 ^ n))) (empMasks : List (RestrictionIteration.RowRestriction (2 ^ n)))
    (hb_pos : 0 < empBases.length) (hm_pos : 0 < empMasks.length)
    (closeB : ∀ pins : List (Fin (2 ^ n) × Bool), pins.length ≤ P.K_base →
      EmpiricalThinning.Close 1 P.den basePop empBases (matchesPins pins))
    (closeM : ∀ (free : List (Fin (2 ^ n))) (fixed : List (Fin (2 ^ n) × Bool)),
      free.length + fixed.length ≤ 2 →
      EmpiricalThinning.Close 1 P.den (maskPop n P.h_pin) empMasks
        (HereditarySampler.inCylinder free fixed))
    (d₀ : CutSchedule (2 ^ n)) (one₀ : selectors d₀ = 1)
    (accept₀ : List Bool → Prop)
    (yes₀ : ∀ b ∈ (fun _ => false) :: (fun _ => true) :: empBases,
      ∀ rs, rs ⊆ empMasks → rs.length ≤ P.depth →
        accept₀ (d₀.observe (HereditaryMenu.overlay rs b)).2)
    (cat₀ : List (Assignment (2 ^ n)))
    (covers₀ : ∀ x, accept₀ (d₀.observe x).2 → x ∈ cat₀)
    (cap₀ : cat₀.length.log2 ≤ H)
    (hsmall_gates : 14 * P.q * gates d₀ ≤ (26 * P.q + P.p) * 2 ^ n) :
    let menuMaxLen := (empBases.length + 2) * (empMasks.length + 1) ^ P.depth
    let B := P.cutoff H menuMaxLen
    2 ^ n ≤ 2 ^ P.depth * max B (100 * (P.D * P.D) * (H + 1)) := by
  intro menuMaxLen B
  let basesExt : List (Assignment (2 ^ n)) := (fun _ => false) :: (fun _ => true) :: empBases
  have h0_ext : (fun _ => false) ∈ basesExt := .head _
  have h1_ext : (fun _ => true) ∈ basesExt := .tail _ (.head _)
  have hmenu_len_le (k w : Nat) (hk : k ≤ P.depth) (embed : Fin w → Fin (2 ^ n)) :
      (menuList empMasks basesExt k embed).length ≤ menuMaxLen := by
    rw [menuList_length]
    have hlen_ext : basesExt.length = empBases.length + 2 := by simp [basesExt]
    rw [hlen_ext]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)
  -- Hereditary invariant `Good k m s`: there is an injective `embed : Fin m → Fin (2^n)`,
  -- a single-output `CutSchedule m` of size ≤ `s`, and a catalog `cat` of log2-size ≤ `H`
  -- covering every accepted word while accepting the entire depth-`k` menu!
  let Good (k m s : Nat) : Prop :=
    k ≤ P.depth ∧
    ∃ (embed : Fin m → Fin (2 ^ n)) (d : CutSchedule m) (accept : List Bool → Prop)
      (cat : List (Assignment m)),
      Function.Injective embed ∧
      selectors d = 1 ∧
      gates d ≤ s ∧
      cat.length.log2 ≤ H ∧
      (∀ x ∈ menuList empMasks basesExt k embed, accept (d.observe x).2) ∧
      (∀ x, accept (d.observe x).2 → x ∈ cat)
  -- Start state at depth `P.depth`
  have hstart : Good P.depth (2 ^ n) (gates d₀) := by
    refine ⟨Nat.le_refl _, id, d₀, accept₀, cat₀, Function.injective_id, one₀, Nat.le_refl _, cap₀, ?_, covers₀⟩
    intro x hx
    obtain ⟨b, hb, rs, hsub, hlen, rfl⟩ := (mem_menuList_iff ..).mp hx
    exact yes₀ b hb rs hsub hlen
  have hcost : (P.D : Int) * (gates d₀ : Int) ≤ (P.r_nat : Int) * ((2 ^ n : Nat) : Int) := by
    have hnat : P.D * gates d₀ ≤ P.r_nat * 2 ^ n := by
      dsimp [Params.D, Params.r_nat]
      have h1 := Nat.mul_le_mul_right P.M_D hsmall_gates
      have eq1 : 14 * P.q * gates d₀ * P.M_D = 14 * P.q * P.M_D * gates d₀ := by ac_rfl
      have eq2 : (26 * P.q + P.p) * 2 ^ n * P.M_D = (26 * P.q + P.p) * P.M_D * 2 ^ n := by ac_rfl
      omega
    exact_mod_cast hnat
  -- Terminal lemma at depth 0
  have hterm : ∀ m s, Good 0 m s →
      m ≤ B ∨ ∃ c : AnchorProjection.Anchored m H, (internalUses c.circuit).length ≤ s := by
    intro m s ⟨_, embed, d, accept, cat, _, hone, hgs, hcap, hyes, hcov⟩
    obtain ⟨net, htr, hsz, heq⟩ := NormalizeBinaryDAG.normalized_trimmed d
    let base (i : Fin 2) : Assignment m := fun _ => decide (i = 1)
    have h0m : (fun _ : Fin m => false) ∈ menuList empMasks basesExt 0 embed :=
      base_mem_menuList empMasks basesExt 0 embed h0_ext
    have h1m : (fun _ : Fin m => true) ∈ menuList empMasks basesExt 0 embed :=
      base_mem_menuList empMasks basesExt 0 embed h1_ext
    have hbase_mem (i : Fin 2) : base i ∈ menuList empMasks basesExt 0 embed := by
      cases i with
      | mk val hlt =>
        cases val with
        | zero => exact h0m
        | succ v =>
          cases v with
          | zero => exact h1m
          | succ _ => omega
    have hsel_le : selectors net.core ≤ 1 := by
      have h1 := net.selector_bound (base 0)
      rw [heq, observe_len_eq_selectors', hone] at h1
      exact h1
    by_cases hlive : selectors net.core = 1
    · right
      let pred (bs : List Bool) := accept (net.decode bs)
      refine ⟨⟨net.core, hlive, net.core_essential, net.core_trimmed htr,
        pred, 0, base, fun j => ⟨1, 0, by decide⟩,
        fun i => by
          change accept (net.decode (net.core.observe (base i)).2)
          rw [net.core_eval, heq]
          exact hyes _ (hbase_mem i),
        cat,
        fun x hx => hcov x (by rw [← heq, ← net.core_eval]; exact hx),
        hcap, Nat.mul_le_mul_left 2 hcap⟩, ?_⟩
      rw [net.core_size]
      exact Nat.le_trans hsz hgs
    · left
      have hsel0 : selectors net.core = 0 := by omega
      have hempty : ∀ x, (net.core.observe x).2 = [] := fun x =>
        List.length_eq_zero_iff.mp ((observe_len_eq_selectors' net.core x).trans hsel0)
      have hfull : ∀ x, x ∈ cat := fun x => by
        apply hcov x
        rw [← heq x, ← net.core_eval x, hempty x, ← hempty (base 0), net.core_eval, heq]
        exact hyes _ (hbase_mem 0)
      have hle := width_le_log2_of_full cat hfull
      have hB_ge : 100 * (P.D * P.D) * (H + 1) ≤ B := Nat.le_max_left ..
      have hD1 := P.D_pos
      have : H ≤ 100 * (P.D * P.D) * (H + 1) := by
        have h1 : 1 ≤ P.D * P.D := Nat.mul_pos hD1 hD1
        have h2 : 100 * 1 * (H + 1) ≤ 100 * (P.D * P.D) * (H + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
        omega
      omega
  -- One-step projection lemma above cutoff `B`
  have hproj : ∀ k m s (z : Int), B < m → Good (k + 1) m s → z ≤ (P.r_nat : Int) →
      (P.D : Int) * (s : Int) ≤ z * (m : Int) →
      ∃ m' s', Good k m' s' ∧ m ≤ 2 * m' ∧ (P.D : Int) * (s' : Int) ≤ (z - 1) * (m' : Int) := by
    intro k w s z hw_big ⟨hk_le, embed, d, accept, cat, hinj, hone, hgs, hcap, hyes, hcov⟩ hz_le hcost_w
    let menu := menuList empMasks basesExt (k + 1) embed
    have h0_mem : (fun _ : Fin w => false) ∈ menu :=
      base_mem_menuList empMasks basesExt (k + 1) embed h0_ext
    have h1_mem : (fun _ : Fin w => true) ∈ menu :=
      base_mem_menuList empMasks basesExt (k + 1) embed h1_ext
    have hmenu_ne : menu ≠ [] := List.ne_nil_of_mem h0_mem
    have hB_ge_term : 100 * (P.D * P.D) * (H + 1) ≤ B := Nat.le_max_left ..
    have hB_ge_100 : 128 * P.q' + 100 ≤ B :=
      Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
    have hH_lt_w : 2 * H + 2 ≤ w := by
      have hD1 := P.D_pos
      have h1 : 1 ≤ P.D * P.D := Nat.mul_pos hD1 hD1
      have h2 : 100 * 1 * (H + 1) ≤ 100 * (P.D * P.D) * (H + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
      omega
    -- Step A: Shortcut if `z ≤ 2 * D - 1` (impossible above `B` by `two_anchor_finite`!)
    have hz_ge : 2 * (P.D : Int) ≤ z := by
      apply Classical.byContradiction
      intro hlt
      have hz_low : z ≤ 2 * (P.D : Int) - 1 := by omega
      have hscaled := Int.le_trans hcost_w (Int.mul_le_mul_of_nonneg_right hz_low (Int.natCast_nonneg w))
      have hrat : P.D * s + w ≤ P.D * (2 * w) := by
        rw [Int.sub_mul, Int.one_mul] at hscaled
        have h : (P.D : Int) * s + w ≤ (P.D : Int) * (2 * w) := by
          rw [← Int.mul_assoc, Int.mul_comm (P.D : Int) 2]; omega
        exact_mod_cast h
      let base (i : Fin 2) : Assignment w := fun _ => decide (i = 1)
      have hbase_yes (i : Fin 2) : accept (d.observe (base i)).2 := by
        cases i with
        | mk val hlt =>
          cases val with
          | zero => exact hyes _ h0_mem
          | succ v =>
            cases v with
            | zero => exact hyes _ h1_mem
            | succ _ => omega
      have htwo := AnchorProjection.two_anchor_finite d hone accept base (fun _ => rfl) hbase_yes cat hcov hcap
      have hdef : (2 * w - s) * (2 * w - s) ≤ 100 * w * (H + 1) :=
        Nat.le_trans (Nat.mul_le_mul (Nat.sub_le_sub_left hgs _) (Nat.sub_le_sub_left hgs _)) htwo
      have hw_le := HereditaryDescent.terminal_width P.D_pos hrat hdef
      omega
    -- Step B: Shortcut if `(D : Int) * s ≤ (z - 1) * w` already holds!
    by_cases hstay : (P.D : Int) * (s : Int) ≤ (z - 1) * (w : Int)
    · refine ⟨w, s, ⟨by omega, embed, d, accept, cat, hinj, hone, hgs, hcap,
        fun x hx => hyes x (menuList_mono (Nat.le_succ k) hx), hcov⟩, by omega, hstay⟩
    -- Step C: Extract lexicographic extremizer `e` on `(menu, cat)`
    obtain ⟨e, outSign, hlex, hess, _, hge_le, hpin_all⟩ :=
      exists_lex_extremizer d hone accept menu cat hmenu_ne (by omega) hyes hcov
    have hs_e_le : gates e ≤ s := Nat.le_trans hge_le hgs
    -- Shortcut if `e` itself already achieves `(D : Int) * gates e ≤ (z - 1) * w`!
    by_cases hstay_e : (P.D : Int) * (gates e : Int) ≤ (z - 1) * (w : Int)
    · refine ⟨w, gates e, ⟨by omega, embed, e, fun bs => bs = [outSign], cat, hinj, hlex.1.1,
        Nat.le_refl _, hcap,
        fun x hx => hlex.1.2.2.1 x (menuList_mono (Nat.le_succ k) hx), hlex.1.2.2.2⟩,
        by omega, hstay_e⟩
    -- Now `e` sits cleanly in `14 * q * gates e ≤ (26 * q + p) * w` and `2 * D ≤ z ≤ r_nat`!
    have hz_nat : 0 ≤ z := by omega
    let zNat : Nat := z.toNat
    have hz_eq : (zNat : Int) = z := Int.toNat_of_nonneg hz_nat
    have hzNat_le : zNat ≤ P.r_nat := by omega
    have hDs_le_zw : P.D * gates e ≤ zNat * w := by
      have h1 : (P.D : Int) * (gates e : Int) ≤ (zNat : Int) * (w : Int) := by
        rw [hz_eq]
        exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hs_e_le) (Int.natCast_nonneg P.D)) hcost_w
      exact_mod_cast h1
    have hratio_e : 14 * P.q * gates e ≤ (26 * P.q + P.p) * w := by
      have h1 : P.D * gates e ≤ P.r_nat * w := Nat.le_trans hDs_le_zw (Nat.mul_le_mul_right w hzNat_le)
      have h2 : (14 * P.q * gates e) * P.M_D ≤ ((26 * P.q + P.p) * w) * P.M_D := by
        dsimp [Params.D, Params.r_nat] at h1
        have e1 : 14 * P.q * gates e * P.M_D = 14 * P.q * P.M_D * gates e := by ac_rfl
        have e2 : (26 * P.q + P.p) * w * P.M_D = (26 * P.q + P.p) * P.M_D * w := by ac_rfl
        omega
      have hMD_pos : 0 < P.M_D := by
        dsimp [Params.M_D]
        exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos P.p)) (by have := P.Q_pin_ge_2048; omega)
      exact Nat.le_of_mul_le_mul_right h2 hMD_pos
    -- Step D: Invoke the three physical bounds on `e`!
    have hconst_01 : (e.observe (fun _ => false)).2 = (e.observe (fun _ => true)).2 := by
      rw [hlex.1.2.2.1 _ h0_mem, hlex.1.2.2.1 _ h1_mem]
    have halign := circuit_census_alignment e hess hlex.1.2.1 hlex.1.1 hconst_01 (fun _ => false) cat
      (fun y hy => hlex.1.2.2.2 y (by rw [hy]; exact hlex.1.2.2.1 _ h0_mem)) hcap
    have hsuff := IsolationEntropy.physical_suffix_isolation_bound_of_pop
      (n := n) (K := P.K_base) (den := P.den) (N := w) (H := H)
      (m := P.m_part) (j := 1) (p := P.p') (q := P.q')
      basePop hpop_pos hlaw
      P.m_part_ge_2 (by decide) P.q'_pos P.two_pow_p'_le_seven_pow_q'
      P.den_ge_suff P.K_base_ge empBases hb_pos closeB embed hinj
      e hlex.1.1 hlex.1.2.1 (fun bs => bs = [outSign])
      (fun x hx => hlex.1.2.2.1 _ (base_mem_menuList empMasks basesExt (k + 1) embed (.tail _ (.tail _ hx))))
      cat hlex.1.2.2.2 hcap
    -- Build `bases := empBases.map (fun f i => f (embed i))` for `physical_excess_bound_aligned`
    let bases := empBases.map (fun f (i : Fin w) => f (embed i))
    have hbases_sub : ∀ x ∈ bases, x ∈ menu := by
      intro x hx
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
      exact base_mem_menuList empMasks basesExt (k + 1) embed (.tail _ (.tail _ hf))
    have hbases_pos : 0 < bases.length := by simp [bases, hb_pos]
    have hK_ge2 : 2 ≤ P.K_base := by have := P.m_part_ge_2; dsimp [Params.K_base]; omega
    have hsingle : ∀ (i : Fin w) (b : Bool), bases.length ≤ 4 * bases.countP (fun x => x i == b) := by
      intro i b
      have h1 := base_single_lower_of_pop basePop hpop_pos hlaw (by omega)
        (by have := P.den_ge_8; omega) empBases closeB embed i b
      simpa [bases, List.countP_map, Function.comp_def] using h1
    have hpair : ∀ (i j : Fin w), i ≠ j → ∃ x ∈ bases, x i = false ∧ x j = true := by
      intro i j hij
      obtain ⟨f, hf, hf0, hf1⟩ := base_pair_exists_of_pop basePop hpop_pos hlaw hK_ge2
        P.den_ge_8 empBases hb_pos closeB embed hinj i j hij false true
      exact ⟨fun u => f (embed u), List.mem_map.mpr ⟨f, hf, rfl⟩, hf0, hf1⟩
    obtain ⟨err, herr_sq, hexcess⟩ :=
      physical_excess_bound_aligned hlex hess h0_mem h1_mem hbases_sub hbases_pos hsingle hpair (by omega) hcap
    -- Menu length bound
    have hmenu_le : menu.length ≤ menuMaxLen := hmenu_len_le (k + 1) w hk_le embed
    have hcut_mono : P.cutoff H menu.length ≤ B := by
      dsimp [B, Params.cutoff]
      have h1 : menu.length * H + 1 ≤ menuMaxLen * H + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right H hmenu_le) 1
      have h2 : 230400 * (P.q' * P.q') * (menu.length * H + 1) ≤
          230400 * (P.q' * P.q') * (menuMaxLen * H + 1) := Nat.mul_le_mul_left _ h1
      have h3 : 640 * P.q' * (menu.length + 1) * (H + 1) ≤
          640 * P.q' * (menuMaxLen + 1) * (H + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hmenu_le 1))
      omega
    -- Apply `census_dichotomy`!
    let gs_ord := AffineFrontExtraction.ordered e w Fin.val
    let out_id := outputID e w Fin.val
    let T_xor := (constPrivMixedXors w gs_ord out_id menu).length
    let gs_pin := gateIDs e
    let D_slots := total gs_pin (fun g => (SameRawPorts.rawInputs e g).length)
    let G_cnt := gs_pin.countP (fun g => nonlinearAt e g && !(SameRawPorts.rawInputs e g).isEmpty)
    let Q_cnt := gs_pin.countP (fun g => nonlinearAt e g && ((SameRawPorts.rawInputs e g).length == 2))
    let R_cnt := gs_pin.countP (fun g => (SameRawPorts.rawInputs e g).length == 2)
    have hdich : w + 8 * P.q' * excess e ≤ 12 * P.q' * T_xor + 4 * P.q' * (G_cnt + Q_cnt) :=
      census_dichotomy (P := P) (H := H) (menuLen := menu.length)
        hratio_e (interface_length_le e) halign.2.2.2.2.2.2.1 halign.2.2.2.2.2.2.2
        hsuff hexcess herr_sq (Nat.lt_of_le_of_lt hcut_mono hw_big)
    -- Step E: Branch on Case 1 (`w ≤ 24 * q' * T_xor`, Move 1) vs Case 2 (`24 * q' * T_xor < w`, Move 2)!
    by_cases hcase1 : w ≤ 24 * P.q' * T_xor
    · -- === MOVE 1: Private-XOR forest projection ===
      obtain ⟨v, embedChild, net, hv_le, hv_ge, hinjC, hnet_cost, hnet_len, hnet_menu, hnet_cat⟩ :=
        private_xor_forest_projection hlex hess h0_mem h1_mem (by omega)
      have hw_child_half : w ≤ 2 * (w - v) := by omega
      have hH_lt_child : H < w - v := by omega
      let embed' : Fin (w - v) → Fin (2 ^ n) := fun j => embed (embedChild j)
      have hinj' : Function.Injective embed' := hinj.comp hinjC
      let cat' := cat.map (fun x (j : Fin (w - v)) => x (embedChild j))
      have hcat'_cap : cat'.length.log2 ≤ H := by simpa [cat'] using hcap
      let menu' := menuList empMasks basesExt k embed'
      have hmenu'_ne : menu' ≠ [] := List.ne_nil_of_mem (base_mem_menuList empMasks basesExt k embed' h0_ext)
      have hnet_yes' : ∀ y ∈ menu', net.eval y = [outSign] := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := menuList_forget empMasks basesExt k embed embedChild hy
        exact hnet_menu x (menuList_mono (Nat.le_succ k) hx)
      obtain ⟨d', acc', hone', hgs', hyes', hcov'⟩ :=
        schedule_of_net menu' cat' hmenu'_ne hcat'_cap hH_lt_child net (fun bs => bs = [outSign])
          hnet_len hnet_yes' hnet_cat
      -- Check ratio drop `(D : Int) * net.size ≤ (z - 1) * (w - v)`!
      have hw_le_48v : w ≤ 48 * P.q' * v := by
        have hw_le_wm1 : w ≤ 24 * P.q' * (w - 1) := by
          have hq1 : 1 ≤ P.q' := P.q'_pos
          have h1 : 24 * 1 * (w - 1) ≤ 24 * P.q' * (w - 1) :=
            Nat.mul_le_mul_right (w - 1) (Nat.mul_le_mul_left 24 hq1)
          omega
        have hmin : w ≤ 24 * P.q' * min T_xor (w - 1) := by
          by_cases h : T_xor ≤ w - 1
          · rw [Nat.min_eq_left h]; exact hcase1
          · rw [Nat.min_eq_right (by omega)]; exact hw_le_wm1
        have h1 : 24 * P.q' * min T_xor (w - 1) ≤ 24 * P.q' * (2 * v) := Nat.mul_le_mul_left _ hv_ge
        grind
      have h14z : 14 * zNat ≤ 29 * P.D := Nat.le_trans (Nat.mul_le_mul_left 14 hzNat_le) P.fourteen_r_le_29D
      have hdrop_nat : P.D * net.size + (w - v) ≤ zNat * (w - v) := by
        have h1 := Nat.mul_le_mul_left P.D hnet_cost
        have h2 : 2 * (P.D * net.size) + 5 * P.D * v ≤ 2 * (zNat * w) := by
          have h3 := Nat.mul_le_mul_left 2 hDs_le_zw
          grind
        have hzw_split : zNat * w = zNat * (w - v) + zNat * v := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        have hmargin : 2 * (w - v) + 2 * zNat * v ≤ 5 * P.D * v := by
          have hD_ge : 112 * P.q' ≤ P.D := by
            rw [P.D_eq]; have hQ := P.Q_pin_ge_2048; have hqp := P.q'_pos
            have : 112 * P.q' * 1 ≤ 224 * P.q' * P.Q_pin := Nat.mul_le_mul (by omega) (by omega)
            omega
          have h7a : 14 * (w - v) ≤ 672 * P.q' * v := by
            have := Nat.mul_le_mul_left 14 (Nat.le_trans (Nat.sub_le w v) hw_le_48v)
            grind
          have h7b : 672 * P.q' * v ≤ 6 * P.D * v := by
            have := Nat.mul_le_mul_right v (Nat.mul_le_mul_left 6 hD_ge)
            grind
          have h7c : 14 * zNat * v ≤ 29 * P.D * v := Nat.mul_le_mul_right v h14z
          have h7sum : 7 * (2 * (w - v) + 2 * zNat * v) ≤ 7 * (5 * P.D * v) := by grind
          exact Nat.le_of_mul_le_mul_left h7sum (by decide)
        grind
      refine ⟨w - v, net.size, ⟨by omega, embed', d', acc', cat', hinj', hone', hgs', hcat'_cap, hyes', hcov'⟩,
        hw_child_half, ?_⟩
      have h1 : (P.D : Int) * (net.size : Int) + ((w - v : Nat) : Int) ≤ (zNat : Int) * ((w - v : Nat) : Int) := by
        exact_mod_cast hdrop_nat
      rw [hz_eq] at h1
      rw [Int.sub_mul, Int.one_mul]
      omega
    · -- === MOVE 2: Physical pin-trial restriction ===
      have hcase2 : w + 16 * P.q' * excess e ≤ 8 * P.q' * (G_cnt + Q_cnt) := by grind
      have hs_le_3w : gates e ≤ 3 * w := by
        have h3p := p_lt_three_mul_q P.h7
        have h1 : 14 * P.q * gates e ≤ 14 * P.q * (3 * w) := by
          have : (26 * P.q + P.p) * w ≤ (42 * P.q) * w := Nat.mul_le_mul_right w (by omega)
          grind
        exact Nat.le_of_mul_le_mul_left h1 (by have := P.hq; omega)
      have hR_le_s : R_cnt ≤ gates e := by
        have hlen : gs_pin.length = gates e := by simp [gs_pin, gateIDs, trace_ids]
        exact Nat.le_trans (List.countP_le_length) (Nat.le_of_eq hlen)
      have hGQ_le_2s : G_cnt + Q_cnt ≤ 2 * gates e := by
        have hlen : gs_pin.length = gates e := by simp [gs_pin, gateIDs, trace_ids]
        have hG : G_cnt ≤ gates e := Nat.le_trans (List.countP_le_length) (Nat.le_of_eq hlen)
        have hQ : Q_cnt ≤ gates e := Nat.le_trans (List.countP_le_length) (Nat.le_of_eq hlen)
        omega
      let mult := 4 * P.Q_pin ^ 2 * P.den
      let trials := scaledTrials embed mult empMasks
      have hmult_pos : 0 < mult := by
        have h1 := P.Q_pin_ge_2048
        have h2 := P.den_ge_8
        exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) (by omega)
      have htr_len : trials.length = 4 * P.Q_pin ^ 2 * P.den * empMasks.length := by
        rw [scaledTrials_length]; dsimp [mult]; ac_rfl
      have ⟨hfreq, hpinUp⟩ := scaled_frequencies P.scaled_den_conds.1 P.scaled_den_conds.2 empMasks closeM embed hinj
      obtain ⟨cRes, hcRes_ev, hcRes_bound⟩ := hpin_all trials _ _ _ _ hfreq
      let widthFn (m : Mask) : Nat := (freeRows w m).length
      let sizeFn (m : Mask) : Nat := (cRes m).size
      have hsubw : ∀ m ∈ trials, widthFn m ≤ w := fun m _ => by
        dsimp only [widthFn]; have := freeRows_add_pinned w m; omega
      have hsum_w_add : total trials widthFn + total trials (fun m => (List.range w).countP (pinned m)) =
          trials.length * w := by
        have haux : ∀ (ls : List Mask),
            total ls widthFn + total ls (fun m => (List.range w).countP (pinned m)) = ls.length * w := by
          intro ls; induction ls with
          | nil => simp [total]
          | cons m ls ih =>
            have h1 := freeRows_add_pinned w m
            simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
            change (freeRows w m).length + _ + _ = _
            omega
        exact haux trials
      have htotal_w_le : total trials widthFn ≤ 4 * P.Q_pin ^ 2 * P.den * empMasks.length * w := by
        rw [← htr_len]; omega
      have htotal_pin_le : total trials (fun m => (List.range w).countP (pinned m)) ≤
          w * (4 * P.Q_pin * empMasks.length * (P.den + 2 * P.Q_pin)) := by
        have hswap := swap_counts trials (List.range w) pinned
        rw [hswap]
        have haux : ∀ (ls : List Nat), (∀ x ∈ ls, x < w) →
            total ls (fun x => trials.countP (fun m => pinned m x)) ≤
              ls.length * (4 * P.Q_pin * empMasks.length * (P.den + 2 * P.Q_pin)) := by
          intro ls hls; induction ls with
          | nil => simp [total]
          | cons x ls ih =>
            have h1 : trials.countP (fun m => pinned m x) ≤
                4 * P.Q_pin * empMasks.length * (P.den + 2 * P.Q_pin) := hpinUp x (hls x (.head _))
            have h2 := ih (fun y hy => hls y (.tail _ hy))
            simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at h2 ⊢
            omega
        simpa [List.length_range] using haux (List.range w) (fun _ h => List.mem_range.mp h)
      have htotal_w_low : 4 * P.Q_pin ^ 2 * P.den * empMasks.length * w ≤
          total trials widthFn + w * (4 * P.Q_pin * empMasks.length * (P.den + 2 * P.Q_pin)) := by
        rw [← htr_len]; omega
      -- Heavy-trial upper bound via `PinTrialSelection.heavy_trial_bound`
      have hheavy_le : trials.countP (fun m => decide (2 * widthFn m < w)) ≤
          4 * (4 * empMasks.length * (P.den + 4 * P.Q_pin ^ 2)) := by
        let h_thr := w / 2 + 1
        have hpred_eq : (fun m => decide (2 * widthFn m < w)) =
            (fun m => decide (h_thr ≤ (List.range w).countP (pinned m))) := by
          funext m
          have h1 := freeRows_add_pinned w m
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq, widthFn, h_thr]
          omega
        rw [hpred_eq]
        have hht := PinTrialSelection.heavy_trial_bound trials w h_thr
          (4 * empMasks.length * (P.den + 4 * P.Q_pin ^ 2)) hfreq.pair
        have h4 := four_mul_half_ge w
        have hhh_pos : 0 < h_thr * (h_thr - 1) := by dsimp [h_thr]; apply Nat.mul_pos <;> omega
        have hmul : trials.countP (fun m => decide (h_thr ≤ (List.range w).countP (pinned m))) * (h_thr * (h_thr - 1)) ≤
            (4 * (4 * empMasks.length * (P.den + 4 * P.Q_pin ^ 2))) * (h_thr * (h_thr - 1)) := by
          have hstep := Nat.mul_le_mul_right (4 * empMasks.length * (P.den + 4 * P.Q_pin ^ 2)) h4
          have hsub_thr : h_thr - 1 = w / 2 := rfl
          have heq : 4 * ((w / 2 + 1) * (w / 2)) * (4 * empMasks.length * (P.den + 4 * P.Q_pin ^ 2)) =
              4 * (4 * empMasks.length * (P.den + 4 * P.Q_pin ^ 2)) * (h_thr * (h_thr - 1)) := by
            rw [hsub_thr]; dsimp [h_thr]; ac_rfl
          omega
        exact Nat.le_of_mul_le_mul_right hmul hhh_pos
      -- Check `PinTrialSelection.ratio_witness` credit condition!
      have hcredit : P.D * w * total trials sizeFn + 1 * w * total trials widthFn +
          P.D * gates e * w * trials.countP (fun m => decide (2 * widthFn m < w)) <
          P.D * gates e * total trials widthFn := by
        have hpin_clean : total trials sizeFn +
            D_slots * (4 * P.Q_pin * empMasks.length * (P.den - 2 * P.Q_pin)) +
            (G_cnt + Q_cnt - 2) * (2 * empMasks.length * ((P.Q_pin - 1) * P.den - 2 * P.Q_pin ^ 2)) ≤
            (4 * P.Q_pin ^ 2 * P.den * empMasks.length) * gates e +
            R_cnt * (4 * empMasks.length * (P.den + 4 * P.Q_pin ^ 2)) +
            gates e * (6 * (empMasks.length * (P.den + 4 * P.Q_pin ^ 2))) := by
          rw [← htr_len]; exact hcRes_bound
        exact move2_credit_check (P := P) hm_pos (by omega) hs_le_3w halign.2.2.1 hR_le_s hGQ_le_2s
          hcase2 htotal_w_le htotal_w_low hheavy_le hpin_clean
      -- Extract an actual wide mask `m_sel ∈ trials` with strict `1 / D` ratio drop!
      obtain ⟨m_sel, hm_mem, hm_wide, hm_drop⟩ :=
        PinTrialSelection.ratio_witness trials widthFn sizeFn w (gates e) P.D 1 hsubw hcredit
      obtain ⟨r_sel, hr_mem, hr_eq⟩ := mem_scaledTrials hmult_pos hm_mem
      subst hr_eq
      let w' := (freeRows w (projMask embed r_sel)).length
      let embed' : Fin w' → Fin (2 ^ n) := fun j => embed (freeRows w (projMask embed r_sel))[j]
      have hinj' : Function.Injective embed' := by
        have hnd_fr : (freeRows w (projMask embed r_sel)).Nodup := (List.nodup_finRange w).filter _
        intro a b heq
        have hget : (freeRows w (projMask embed r_sel))[a] = (freeRows w (projMask embed r_sel))[b] := hinj heq
        have h1 := getElem_idxOf_of_nodup hnd_fr a.isLt
        have h2 := getElem_idxOf_of_nodup hnd_fr b.isLt
        apply Fin.ext
        rw [← h1, ← h2]
        exact congrArg (freeRows w (projMask embed r_sel)).idxOf hget
      let cat' := cat.map (fun x (j : Fin w') => x (freeRows w (projMask embed r_sel))[j])
      have hcat'_cap : cat'.length.log2 ≤ H := by simpa [cat'] using hcap
      have hH_lt_w' : H < w' := by change H < widthFn (projMask embed r_sel); omega
      let menu' := menuList empMasks basesExt k embed'
      have hmenu'_ne : menu' ≠ [] := List.ne_nil_of_mem (base_mem_menuList empMasks basesExt k embed' h0_ext)
      have hc_len : ∀ y : Assignment w', ((cRes (projMask embed r_sel)).eval y).length = 1 := fun y => by
        rw [hcRes_ev, observe_len_eq_selectors', hlex.1.1]
      have hc_yes : ∀ y ∈ menu', (cRes (projMask embed r_sel)).eval y = [outSign] := fun y hy => by
        rw [hcRes_ev]
        exact hlex.1.2.2.1 _ (menuList_pin empMasks basesExt k embed hr_mem y hy)
      have hc_cov : ∀ y : Assignment w', (cRes (projMask embed r_sel)).eval y = [outSign] → y ∈ cat' := by
        intro y hy
        rw [hcRes_ev] at hy
        have hmem := hlex.1.2.2.2 _ hy
        refine List.mem_map.mpr ⟨fun i => (inputAt (projMask embed r_sel) i).value y, hmem, ?_⟩
        funext j
        exact inputAt_freeRows_val (projMask embed r_sel) y j
      obtain ⟨d', acc', hone', hgs', hyes', hcov'⟩ :=
        schedule_of_residual menu' cat' hmenu'_ne hcat'_cap hH_lt_w' (cRes (projMask embed r_sel))
          (fun bs => bs = [outSign]) hc_len hc_yes hc_cov
      -- Check ratio drop `(D : Int) * sizeFn ≤ (z - 1) * w'`!
      have hdrop_nat : P.D * (cRes (projMask embed r_sel)).size + w' ≤ zNat * w' := by
        have h1 : w * (P.D * (cRes (projMask embed r_sel)).size + w') ≤ w * (zNat * w') := by
          have h2 : P.D * gates e * w' ≤ zNat * w * w' := Nat.mul_le_mul_right w' hDs_le_zw
          have e1 : w * (P.D * (cRes (projMask embed r_sel)).size + w') =
              P.D * w * (cRes (projMask embed r_sel)).size + 1 * w * w' := by
            rw [Nat.mul_add]; congr 1 <;> ac_rfl
          have e2 : w * (zNat * w') = zNat * w * w' := by ac_rfl
          change P.D * w * (cRes (projMask embed r_sel)).size + 1 * w * w' < P.D * gates e * w' at hm_drop
          omega
        exact Nat.le_of_mul_le_mul_left h1 (by omega)
      refine ⟨w', (cRes (projMask embed r_sel)).size,
        ⟨by omega, embed', d', acc', cat', hinj', hone', hgs', hcat'_cap, hyes', hcov'⟩,
        hm_wide, ?_⟩
      have h1 : (P.D : Int) * ((cRes (projMask embed r_sel)).size : Int) + (w' : Int) ≤ (zNat : Int) * (w' : Int) := by
        exact_mod_cast hdrop_nat
      rw [hz_eq] at h1
      rw [Int.sub_mul, Int.one_mul]
      omega
  -- Invoke `HereditaryDescent.width_from_moves`!
  exact HereditaryDescent.width_from_moves (Good := Good) (D := P.D) (B := B) (H := H)
    (N := 2 ^ n) (s := gates d₀) (depth := P.depth) (r := P.r_nat)
    P.D_pos (by rw [P.r_sub_depth]; exact Int.le_refl _) hproj hterm hstart hcost

/-- End-to-end finite width bound from hereditary isolation-surplus descent:
if `d : CutSchedule (2^n)` accepts every depth-`≤ P.depth` menu word built from
empirical libraries `(empBases, empMasks)` and accepts only words in `cat` (`cat.length.log2 ≤ H`),
and has `14 * P.q * gates d ≤ (26 * P.q + P.p) * 2^n`, then `2^n` is bounded by
`2 ^ P.depth * P.cutoff H menuMaxLen`. -/
theorem isolation_descent_finite (P : Params) {n H : Nat}
    (empBases : List (Assignment (2 ^ n))) (empMasks : List (RestrictionIteration.RowRestriction (2 ^ n)))
    (hb_pos : 0 < empBases.length) (hm_pos : 0 < empMasks.length)
    (closeB : ∀ pins : List (Fin (2 ^ n) × Bool), pins.length ≤ P.K_base →
      EmpiricalThinning.Close 1 P.den (baseBits n P.bOrder) empBases (matchesPins pins))
    (closeM : ∀ (free : List (Fin (2 ^ n))) (fixed : List (Fin (2 ^ n) × Bool)),
      free.length + fixed.length ≤ 2 →
      EmpiricalThinning.Close 1 P.den (maskPop n P.h_pin) empMasks
        (HereditarySampler.inCylinder free fixed))
    (d₀ : CutSchedule (2 ^ n)) (one₀ : selectors d₀ = 1)
    (accept₀ : List Bool → Prop)
    (yes₀ : ∀ b ∈ (fun _ => false) :: (fun _ => true) :: empBases,
      ∀ rs, rs ⊆ empMasks → rs.length ≤ P.depth →
        accept₀ (d₀.observe (HereditaryMenu.overlay rs b)).2)
    (cat₀ : List (Assignment (2 ^ n)))
    (covers₀ : ∀ x, accept₀ (d₀.observe x).2 → x ∈ cat₀)
    (cap₀ : cat₀.length.log2 ≤ H)
    (hsmall_gates : 14 * P.q * gates d₀ ≤ (26 * P.q + P.p) * 2 ^ n) :
    let menuMaxLen := (empBases.length + 2) * (empMasks.length + 1) ^ P.depth
    let B := P.cutoff H menuMaxLen
    2 ^ n ≤ 2 ^ P.depth * max B (100 * (P.D * P.D) * (H + 1)) :=
  isolation_descent_finite_of_pop P (baseBits n P.bOrder) (nonempty n P.bOrder 0).1
    (fun ps nd len => base_law n P.bOrder ps nd (Nat.le_trans len (Nat.le_of_lt Nat.lt_two_pow_self)))
    empBases empMasks hb_pos hm_pos closeB closeM d₀ one₀ accept₀ yes₀ cat₀ covers₀ cap₀ hsmall_gates

end PnpResearch.IsolationDescent
