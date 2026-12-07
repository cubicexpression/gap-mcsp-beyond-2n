import PnpResearch.EmpiricalPrimaryLabels
import PnpResearch.BinaryBasisCatalog
import PnpResearch.PhysicalPinCredit

/-! Parametric base and mask samplers, full-binary inner-basis compilation,
and exact denominator-cleared empirical bridges for local affine frequencies
and physical pin-trial credits. -/

namespace PnpResearch.ParametricSampler

open RestrictionIteration
open scoped Classical

/-- Compile a De Morgan inner circuit over positive address width to a
full-binary `CutSchedule` of the exact same gate count. -/
def compileToCutSchedule : {n : Nat} → 0 < n → Circuit n → CutSchedule n
  | _, _, .output i => .outputs [i]
  | _, hn, .gate (.const b) rest =>
      .gate (fun _ _ => b) ⟨0, hn⟩ ⟨0, hn⟩ false (compileToCutSchedule (Nat.succ_pos _) rest)
  | _, _, .gate (.neg i) rest =>
      .gate (fun a _ => !a) i i false (compileToCutSchedule (Nat.succ_pos _) rest)
  | _, _, .gate (.conj i j) rest =>
      .gate (· && ·) i j false (compileToCutSchedule (Nat.succ_pos _) rest)
  | _, _, .gate (.disj i j) rest =>
      .gate (· || ·) i j false (compileToCutSchedule (Nat.succ_pos _) rest)

theorem compileToCutSchedule_spec {n : Nat} (hn : 0 < n) (c : Circuit n) :
    PinMatchingAudit.gates (compileToCutSchedule hn c) = c.size ∧
      ∀ x, ((compileToCutSchedule hn c).observe x).2 = [c.eval x] := by
  induction c with
  | output i => exact ⟨rfl, fun _ => rfl⟩
  | gate g rest ih =>
    obtain ⟨sz, ev⟩ := ih (Nat.succ_pos _)
    cases g with
    | const b => exact ⟨congrArg (· + 1) sz, fun x => ev (extend b x)⟩
    | neg i => exact ⟨congrArg (· + 1) sz, fun x => ev (extend (!(x i)) x)⟩
    | conj i j => exact ⟨congrArg (· + 1) sz, fun x => ev (extend (x i && x j) x)⟩
    | disj i j => exact ⟨congrArg (· + 1) sz, fun x => ev (extend (x i || x j) x)⟩

theorem fits_of_hasCircuitSize {n s : Nat} (hn : 0 < n) {f : BoolFunction n}
    (h : HasCircuitSize f s) : BinaryBasisCatalog.Fits f s := by
  obtain ⟨c, hsz, hev⟩ := h
  obtain ⟨gsz, gev⟩ := compileToCutSchedule_spec hn c
  exact ⟨compileToCutSchedule hn c, gsz.symm ▸ hsz, fun x => (gev x).trans (by rw [hev x])⟩

def baseBits (n bOrder : Nat) : List (Assignment (2 ^ n)) :=
  ConjunctionSampler.sampler n bOrder

def maskBits (n : Nat) : List (Assignment (2 ^ n)) :=
  ConjunctionSampler.sampler n 1

def maskPop (n h : Nat) : List (RowRestriction (2 ^ n)) :=
  HereditarySampler.masks (maskBits n) h

def basePool (n bOrder : Nat) : List (Assignment (2 ^ n)) :=
  (fun _ => false) :: (fun _ => true) :: baseBits n bOrder

theorem base_law (n bOrder : Nat) : KwiseUnbiased (2 ^ bOrder) (baseBits n bOrder) :=
  ConjunctionSampler.sampler_kwise n bOrder

theorem mask_bits_law (n : Nat) : KwiseUnbiased 2 (maskBits n) := by
  simpa [maskBits] using ConjunctionSampler.sampler_kwise n 1

theorem mask_law (n h : Nat) (free : List (Fin (2 ^ n))) (fixed : List (Fin (2 ^ n) × Bool))
    (distinct : (fixed.map Prod.fst ++ free).Nodup) (small : fixed.length + free.length ≤ 2) :
    (maskPop n h).countP (HereditarySampler.inCylinder free fixed) *
      ((2 ^ h) ^ (fixed.length + free.length) * 2 ^ fixed.length) =
      (maskPop n h).length * (2 ^ h - 1) ^ free.length :=
  HereditarySampler.mask_cylinder (mask_bits_law n) h free fixed distinct small

theorem nonempty (n bOrder h : Nat) :
    0 < (baseBits n bOrder).length ∧ 0 < (maskPop n h).length := by
  have hb := ConjunctionSampler.sampler_length_pos n bOrder
  have hm := ConjunctionSampler.sampler_length_pos n 1
  exact ⟨hb, by rw [maskPop, HereditarySampler.population_length]; exact Nat.mul_pos (Nat.pow_pos hm) hm⟩

def wordCostParam (n d : Nat) : Nat := 1 + (2 * n + 1) ^ d * (2 * d + 5)

def flagCostMask (n h : Nat) : Nat := 1 + h * (wordCostParam n 1 + 1)

def roundCostMask (n h : Nat) : Nat := 2 * flagCostMask n h + wordCostParam n 1 + 4

theorem base_price {n bOrder : Nat} {b : Assignment (2 ^ n)} (hb : b ∈ basePool n bOrder) :
    HasCircuitSize (decodeTruthTable b) (wordCostParam n bOrder) := by
  rcases List.mem_cons.mp hb with rfl | h
  · exact ⟨Circuit.constant false, by simp [Circuit.constant, Circuit.size, wordCostParam], fun _ => rfl⟩
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨Circuit.constant true, by simp [Circuit.constant, Circuit.size, wordCostParam], fun _ => rfl⟩
  · exact ConjunctionSampler.sampler_hasCircuitSize h

theorem mask_price {n h : Nat} (r : RowRestriction (2 ^ n)) (hr : r ∈ maskPop n h) :
    HasCircuitSize (decodeTruthTable (fun i => (r i).isNone)) (flagCostMask n h + 1) ∧
    HasCircuitSize (decodeTruthTable (fun i => (r i).getD false))
      (flagCostMask n h + wordCostParam n 1 + 1) := by
  obtain ⟨fs, hf, member⟩ := List.mem_flatMap.mp hr
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp member
  have flag := DyadicRestriction.mask_cost (u := wordCostParam n 1) fs
    (fun f hmem => ConjunctionSampler.sampler_hasCircuitSize (d := 1) (history_subset hf hmem))
  rw [history_length hf] at flag
  obtain ⟨c, hc, ec⟩ := flag
  obtain ⟨d, hd, ed⟩ := ConjunctionSampler.sampler_hasCircuitSize (d := 1) hv
  change c.size ≤ flagCostMask n h at hc
  change d.size ≤ wordCostParam n 1 at hd
  constructor
  · refine ⟨c.negate, by rw [Circuit.size_negate]; omega, fun x => ?_⟩
    rw [Circuit.eval_negate, ec]
    change (!DyadicRestriction.star fs _) = ((HereditarySampler.pinRow fs v _).isNone)
    cases he : DyadicRestriction.star fs (assignmentIndex x) <;> simp [HereditarySampler.pinRow, he]
  · refine ⟨c.andCircuit d, by rw [Circuit.size_andCircuit]; omega, fun x => ?_⟩
    simp only [Circuit.eval_andCircuit, ec, ed, decodeTruthTable, HereditarySampler.pinRow]
    cases DyadicRestriction.star fs (assignmentIndex x) <;> simp

theorem overlay_price_of_budget {n h baseBudget : Nat} {b : Assignment (2 ^ n)}
    (hb : HasCircuitSize (decodeTruthTable b) baseBudget)
    (rs : List (RowRestriction (2 ^ n))) (hr : rs ⊆ maskPop n h) :
    HasCircuitSize (decodeTruthTable (HereditaryMenu.overlay rs b))
      (baseBudget + rs.length * roundCostMask n h) := by
  induction rs with
  | nil =>
    have heq : HereditaryMenu.overlay ([] : List (RowRestriction (2 ^ n))) b = b := by
      funext i; rfl
    simpa [heq] using hb
  | cons r rs ih =>
    obtain ⟨f, one⟩ := mask_price r (hr (.head _))
    have prior := ih (fun _ hx => hr (.tail _ hx))
    have hh := fillRound_hasCircuitSize r _ f one prior
    rw [HereditarySampler.overlay_cons]
    suffices eqn : baseBudget + rs.length * roundCostMask n h +
        ((flagCostMask n h + 1) + (flagCostMask n h + wordCostParam n 1 + 1) + 2) =
        baseBudget + (r :: rs).length * roundCostMask n h by
      simpa only [eqn] using hh
    simp only [roundCostMask, List.length_cons, Nat.succ_mul]
    omega

theorem overlay_price {n bOrder h : Nat} {b : Assignment (2 ^ n)} (hb : b ∈ basePool n bOrder)
    (rs : List (RowRestriction (2 ^ n))) (hr : rs ⊆ maskPop n h) :
    HasCircuitSize (decodeTruthTable (HereditaryMenu.overlay rs b))
      (wordCostParam n bOrder + rs.length * roundCostMask n h) :=
  overlay_price_of_budget (base_price hb) rs hr

def menuBudgetCoeff (bOrder h depth : Nat) : Nat :=
  (1 + 2 ^ bOrder * (2 * bOrder + 5)) + depth * (2 * (1 + h * 16) + 15 + 4)

theorem polynomial_budget_param (n bOrder h depth : Nat) :
    wordCostParam n bOrder + depth * roundCostMask n h ≤
      menuBudgetCoeff bOrder h depth * (n + 1) ^ (max bOrder 1) := by
  let D := max bOrder 1
  let W := (n + 1) ^ D
  have hpos : 1 ≤ n + 1 := Nat.succ_pos n
  have hW1 : 1 ≤ W := Nat.pow_pos hpos
  have hWb : (n + 1) ^ bOrder ≤ W := Nat.pow_le_pow_right hpos (Nat.le_max_left ..)
  have hWlin : n + 1 ≤ W := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hpos (Nat.le_max_right bOrder 1)
  have hpowB : (2 * n + 1) ^ bOrder ≤ 2 ^ bOrder * W := by
    have h1 := Nat.pow_le_pow_left (show 2 * n + 1 ≤ 2 * (n + 1) by omega) bOrder
    rw [Nat.mul_pow] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ hWb)
  have hwc : wordCostParam n bOrder ≤ (1 + 2 ^ bOrder * (2 * bOrder + 5)) * W := by
    unfold wordCostParam
    have hmul := Nat.mul_le_mul_right (2 * bOrder + 5) hpowB
    have hre : 2 ^ bOrder * W * (2 * bOrder + 5) = 2 ^ bOrder * (2 * bOrder + 5) * W := by ac_rfl
    rw [hre] at hmul
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hW1 hmul
  have hwc1 : wordCostParam n 1 ≤ 15 * W := by
    unfold wordCostParam
    simp only [Nat.pow_one]
    omega
  have hfc : flagCostMask n h ≤ (1 + h * 16) * W := by
    unfold flagCostMask
    have h1 : h * (wordCostParam n 1 + 1) ≤ h * (16 * W) :=
      Nat.mul_le_mul_left h (by omega)
    have hre : h * (16 * W) = (h * 16) * W := by ac_rfl
    rw [hre] at h1
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hW1 h1
  have hrc : roundCostMask n h ≤ (2 * (1 + h * 16) + 15 + 4) * W := by
    unfold roundCostMask
    have h2 : 2 * flagCostMask n h ≤ 2 * ((1 + h * 16) * W) := Nat.mul_le_mul_left 2 hfc
    have hre : 2 * ((1 + h * 16) * W) = 2 * (1 + h * 16) * W := by ac_rfl
    rw [hre] at h2
    simp only [Nat.add_mul]
    omega
  have hd : depth * roundCostMask n h ≤ depth * (2 * (1 + h * 16) + 15 + 4) * W := by
    have h := Nat.mul_le_mul_left depth hrc
    simpa only [Nat.mul_assoc] using h
  unfold menuBudgetCoeff
  rw [Nat.add_mul]
  exact Nat.add_le_add hwc hd

theorem menu_word_price {n bOrder h depth : Nat}
    (lib : List (RowRestriction (2 ^ n))) (sample : List (Assignment (2 ^ n)))
    (maskSub : lib ⊆ maskPop n h) (baseSub : sample ⊆ basePool n bOrder)
    {U : Fin (2 ^ n) → Prop} {word : Subtype U → Bool}
    (hw : HereditaryMenu.InMenu lib sample depth U word) :
    ∃ full : Assignment (2 ^ n),
      HasCircuitSize (decodeTruthTable full)
        (menuBudgetCoeff bOrder h depth * (n + 1) ^ (max bOrder 1)) ∧
      ∀ i : Subtype U, word i = full i.val := by
  obtain ⟨b, hb, rs, hs, len, agree⟩ := hw
  refine ⟨HereditaryMenu.overlay rs b, ?_, agree⟩
  apply hasCircuitSize_mono _ (overlay_price (baseSub hb) rs (fun i hi => maskSub (hs hi)))
  exact Nat.le_trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _)
    (polynomial_budget_param n bOrder h depth)

private def words (abc : List α) : Nat → List (List α)
  | 0 => [[]]
  | m + 1 =>
      let old := words abc m
      old ++ (old.flatMap fun s => abc.map (· :: s))

private theorem words_length (abc : List α) (m : Nat) :
    (words abc m).length = (abc.length + 1) ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [words, List.length_append, List.length_flatMap, List.length_map, List.map_const',
      List.sum_replicate_nat, ih, Nat.pow_succ, Nat.mul_add, Nat.mul_one]
    omega

private theorem word_mem (abc : List α) (m : Nat) {w : List α} (sub : w ⊆ abc) (len : w.length ≤ m) :
    w ∈ words abc m := by
  induction m generalizing w with
  | zero =>
    have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this, words]
  | succ m ih =>
    by_cases short : w.length ≤ m
    · exact List.mem_append_left _ (ih sub short)
    · cases w with
      | nil => simp at short
      | cons x xs =>
        exact List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨xs, ih (fun a h => sub (.tail _ h)) (by simpa using len),
            List.mem_map.mpr ⟨x, sub (.head _), rfl⟩⟩)

private def pairs (xs : List α) (ys : List β) := xs.flatMap (fun x => ys.map (x, ·))

private theorem len_pairs (xs : List α) (ys : List β) :
    (pairs xs ys).length = xs.length * ys.length := by
  simp [pairs, List.length_flatMap, List.map_const', List.sum_replicate_nat]

private theorem in_pairs {xs : List α} {ys : List β} {x : α} {y : β}
    (hx : x ∈ xs) (hy : y ∈ ys) : (x, y) ∈ pairs xs ys :=
  List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩

/-- Generic empirical base and mask libraries for any nonempty base population
`basePop`: bases approximate all `K`-row cylinders of `basePop`, while masks
approximate all `2`-row cylinders of `maskPop n h`. -/
theorem hereditary_libraries_of_pop (n h K den : Nat) (hn : 0 < n) (hd : 0 < den)
    (basePop : List (Assignment (2 ^ n))) (hpop_pos : 0 < basePop.length)
    (budgetB : EmpiricalThinning.threshold (3 * K) den ≤ n)
    (budgetM : EmpiricalThinning.threshold 12 den ≤ n) :
    ∃ (empBases : List (Assignment (2 ^ n))) (empMasks : List (RowRestriction (2 ^ n))),
      empBases ⊆ basePop ∧ empMasks ⊆ maskPop n h ∧
      0 < empBases.length ∧ empBases.length ≤ n ^ 2 ∧
      0 < empMasks.length ∧ empMasks.length ≤ n ^ 2 ∧
      (∀ pins : List (Fin (2 ^ n) × Bool), pins.length ≤ K →
        EmpiricalThinning.Close 1 den basePop empBases (matchesPins pins)) ∧
      (∀ (free : List (Fin (2 ^ n))) (fixed : List (Fin (2 ^ n) × Bool)),
        free.length + fixed.length ≤ 2 →
        EmpiricalThinning.Close 1 den (maskPop n h) empMasks
          (HereditarySampler.inCylinder free fixed)) := by
  let rows := List.finRange (2 ^ n)
  let vals := pairs rows [false, true]
  let baseWords := words vals K
  let rowWords2 := words rows 2
  let bitWords2 := words vals 2
  let fs := baseWords.map matchesPins
  let gs := (pairs rowWords2 bitWords2).map fun z => HereditarySampler.inCylinder z.1 z.2
  have maxadd : 2 ^ n * 2 + 1 ≤ 2 ^ (3 * n) := by
    have pos := Nat.two_pow_pos n
    have exp : n + 2 ≤ 3 * n := by omega
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) exp
    rw [Nat.pow_add] at pow
    omega
  have hfs : fs.length ≤ 2 ^ (3 * K * n) := by
    simp only [fs, List.length_map, baseWords, words_length]
    have h1 : (vals.length + 1) ^ K ≤ (2 ^ (3 * n)) ^ K :=
      Nat.pow_le_pow_left (by simpa [vals, len_pairs, rows] using maxadd) K
    rw [← Nat.pow_mul] at h1
    have eqn : 3 * n * K = 3 * K * n := by ac_rfl
    simpa only [eqn] using h1
  have hgs : gs.length ≤ 2 ^ (12 * n) := by
    simp only [gs, List.length_map, len_pairs, rowWords2, bitWords2, words_length]
    have hA : (rows.length + 1) ^ 2 ≤ (2 ^ (3 * n)) ^ 2 :=
      Nat.pow_le_pow_left (by simp only [rows, List.length_finRange]; omega) 2
    have hB : (vals.length + 1) ^ 2 ≤ (2 ^ (3 * n)) ^ 2 :=
      Nat.pow_le_pow_left (by simpa [vals, len_pairs, rows] using maxadd) 2
    have hM := Nat.mul_le_mul hA hB
    rw [← Nat.pow_mul, ← Nat.pow_add] at hM
    have eqn : 3 * n * 2 + 3 * n * 2 = 12 * n := by omega
    simpa only [eqn] using hM
  have posM := (nonempty n 0 h).2
  obtain ⟨bs, bsIn, pb, lb, gB⟩ := EmpiricalThinning.thin _ hpop_pos fs (3 * K) den n hd hfs budgetB
  obtain ⟨ms, msIn, pm, lm, gM⟩ := EmpiricalThinning.thin _ posM gs 12 den n hd hgs budgetM
  have inVals (pin : Fin (2 ^ n) × Bool) : pin ∈ vals := by
    apply in_pairs (List.mem_finRange _)
    cases pin.2 <;> simp
  refine ⟨bs, ms, bsIn, msIn, pb, lb, pm, lm, ?_, ?_⟩
  · intro pins len
    exact gB _ (List.mem_map.mpr ⟨pins, word_mem vals K (fun _ _ => inVals _) len, rfl⟩)
  · intro free fixed len
    apply gM
    apply List.mem_map.mpr
    exact ⟨(free, fixed), in_pairs (word_mem rows 2 (fun i _ => List.mem_finRange i) (by omega))
      (word_mem vals 2 (fun _ _ => inVals _) (by omega)), rfl⟩

/-- Parametric empirical base and mask libraries: bases approximate all
`K`-row cylinders of `baseBits n bOrder`, while masks approximate all
`2`-row cylinders of `maskPop n h`. -/
theorem hereditary_libraries_param (n bOrder h K den : Nat) (hn : 0 < n) (hd : 0 < den)
    (budgetB : EmpiricalThinning.threshold (3 * K) den ≤ n)
    (budgetM : EmpiricalThinning.threshold 12 den ≤ n) :
    ∃ (empBases : List (Assignment (2 ^ n))) (empMasks : List (RowRestriction (2 ^ n))),
      empBases ⊆ baseBits n bOrder ∧ empMasks ⊆ maskPop n h ∧
      0 < empBases.length ∧ empBases.length ≤ n ^ 2 ∧
      0 < empMasks.length ∧ empMasks.length ≤ n ^ 2 ∧
      (∀ pins : List (Fin (2 ^ n) × Bool), pins.length ≤ K →
        EmpiricalThinning.Close 1 den (baseBits n bOrder) empBases (matchesPins pins)) ∧
      (∀ (free : List (Fin (2 ^ n))) (fixed : List (Fin (2 ^ n) × Bool)),
        free.length + fixed.length ≤ 2 →
        EmpiricalThinning.Close 1 den (maskPop n h) empMasks
          (HereditarySampler.inCylinder free fixed)) :=
  hereditary_libraries_of_pop n h K den hn hd (baseBits n bOrder) (nonempty n bOrder h).1 budgetB budgetM

/-- Surjective local affine forms of width at most `maxWidth` inherit the
empirical raw-cylinder multiplicative upper bound on at most `2 * maxWidth`
rows, with no global independence across pieces required. -/
theorem local_label_frequency {k N : Nat} (fs : Fin k → AffineFrontExtraction.Form N)
    (ls : List (Fin k)) (_nd : ls.Nodup) (small : ls.length ≤ maxWidth)
    (onto : ∀ target : Assignment ls.length, ∃ x : Assignment N, ∀ j : Fin ls.length, (fs ls[j]).eval x = target j)
    (sample : List (Assignment N)) (den num : Nat) (positive : 0 < den)
    (raw_freq : ∀ rs : List (Fin N), rs.Nodup → rs.length ≤ 2 * maxWidth → ∀ y : Assignment rs.length,
      (sample.map (AffinePrimaryLabels.restrict rs)).count y * 2 ^ rs.length * den ≤ sample.length * num)
    (target : Assignment ls.length) :
    sample.countP (fun x => decide (AffinePrimaryLabels.view fs ls x = target)) *
      2 ^ ls.length * den ≤ sample.length * num := by
  classical
  let rs := AffinePrimaryLabels.rows fs ls
  let localSample := sample.map (AffinePrimaryLabels.restrict rs)
  let d := sample.length * num / (2 ^ rs.length * den)
  have rb := AffinePrimaryLabels.row_budget fs ls
  have rsSmall : rs.length ≤ 2 * maxWidth := by dsimp [rs]; omega
  have denominator : 0 < 2 ^ rs.length * den := Nat.mul_pos (Nat.two_pow_pos _) positive
  have bound (y : Assignment rs.length) : localSample.count y ≤ d := by
    apply (Nat.le_div_iff_mul_le denominator).mpr
    simpa [localSample, Nat.mul_assoc] using raw_freq rs rb.1 rsSmall y
  have empir : 2 ^ rs.length * d * den ≤ localSample.length * num := by
    have h := Nat.div_mul_le_self (sample.length * num) (2 ^ rs.length * den)
    simpa [localSample, d, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using h
  let col := fun i j => (AffinePrimaryLabels.localForm fs ls j).coeff i
  let off := fun j => (AffinePrimaryLabels.localForm fs ls j).offset
  have transform (x : Assignment N) :
      affineTranscript col (List.finRange rs.length) off (AffinePrimaryLabels.restrict rs x) =
        AffinePrimaryLabels.view fs ls x := by
    rw [show col = (fun i j => (AffinePrimaryLabels.localForm fs ls j).coeff i) from rfl,
      show off = (fun j => (AffinePrimaryLabels.localForm fs ls j).offset) from rfl,
      ← AffineFrontExtraction.columns_for]
    exact funext (AffinePrimaryLabels.local_eval fs ls x)
  have hrank : columnRank col (List.finRange rs.length) = ls.length := by
    apply AffinePrimaryLabels.rank_of_surjective _ off
    intro z
    obtain ⟨x, hits⟩ := onto z
    exact ⟨AffinePrimaryLabels.restrict rs x, (transform x).trans (funext hits)⟩
  obtain ⟨anchor, agree⟩ := onto target
  have h := AffineSampleCounts.relative_frequency col off hrank
    localSample d den num bound empir (AffinePrimaryLabels.restrict rs anchor)
  have yes : AffinePrimaryLabels.view fs ls anchor = target := funext agree
  have prob : (fun x => decide (affineTranscript col (List.finRange rs.length) off
        (AffinePrimaryLabels.restrict rs x) =
        affineTranscript col (List.finRange rs.length) off (AffinePrimaryLabels.restrict rs anchor))) =
      (fun x => decide (AffinePrimaryLabels.view fs ls x = target)) := by
    funext x; rw [transform x, transform anchor, yes]
  rw [← prob]
  simpa only [localSample, List.countP_map, Function.comp_def, List.length_map] using h

private theorem relative_cap (c pop hits samples pow den : Nat) (pos : 0 < pop)
    (law : hits * pow = pop)
    (upper : (den : Int) * ((pop : Int) * c - (samples : Int) * hits) ≤ (samples : Int) * pop) :
    c * pow * den ≤ samples * (den + pow) := by
  have hp : (hits : Int) * pow = pop := by exact_mod_cast law
  have a := Int.mul_le_mul_of_nonneg_right upper (Int.natCast_nonneg pow)
  have b : (pop : Int) * (c * pow * den) ≤ (pop : Int) * (samples * (den + pow)) := calc
    _ = (den : Int) * (pop * c - samples * hits) * pow + samples * den * (hits * pow) := by grind
    _ ≤ samples * pop * pow + samples * den * (hits * pow) := Int.add_le_add_right a _
    _ = _ := by rw [hp]; grind
  exact Nat.le_of_mul_le_mul_left
    (show pop * (c * pow * den) ≤ pop * (samples * (den + pow)) by exact_mod_cast b) pos

/-- Generic version of `physical_frequency_param` for any nonempty `K`-wise
unbiased base population `basePop`. -/
theorem physical_frequency_of_pop {n K den maxWidth k N : Nat}
    (basePop : List (Assignment (2 ^ n))) (hpop_pos : 0 < basePop.length)
    (hlaw : KwiseUnbiased K basePop)
    (positive : 0 < den) (hK : 2 * maxWidth ≤ K)
    (bases : List (Assignment (2 ^ n)))
    (close : ∀ pins : List (Fin (2 ^ n) × Bool), pins.length ≤ K →
      EmpiricalThinning.Close 1 den basePop bases (matchesPins pins))
    (embed : Fin N → Fin (2 ^ n)) (inject : Function.Injective embed)
    (fs : Fin k → AffineFrontExtraction.Form N) (ls : List (Fin k))
    (nd : ls.Nodup) (small : ls.length ≤ maxWidth)
    (onto : ∀ target : Assignment ls.length, ∃ x : Assignment N, ∀ j : Fin ls.length, (fs ls[j]).eval x = target j)
    (target : Assignment ls.length) :
    bases.countP (fun x => decide (AffinePrimaryLabels.view fs ls (fun i => x (embed i)) = target)) *
      2 ^ ls.length * den ≤ bases.length * (den + 2 ^ (2 * maxWidth)) := by
  classical
  let fromRaw (x : Assignment (2 ^ n)) : Assignment N := fun i => x (embed i)
  have freq (rs : List (Fin N)) (distinct : rs.Nodup) (rsSmall : rs.length ≤ 2 * maxWidth)
      (y : Assignment rs.length) :
      ((bases.map fromRaw).map (AffinePrimaryLabels.restrict rs)).count y * 2 ^ rs.length * den ≤
        (bases.map fromRaw).length * (den + 2 ^ (2 * maxWidth)) := by
    let pins := List.ofFn (fun j : Fin rs.length => (embed rs[j], y j))
    have plen : pins.length = rs.length := List.length_ofFn
    have num := close pins (by omega)
    have names : pins.map Prod.fst = rs.map embed := by
      apply List.ext_getElem (by simp [pins])
      intro j hp hr
      simp [pins]
    have disj : (rs.map embed).Nodup :=
      List.Pairwise.map embed (fun a b ne h => ne (inject h)) distinct
    have law := hlaw pins (names ▸ disj) (by omega)
    have same (x : Assignment (2 ^ n)) :
        matchesPins pins x = decide (AffinePrimaryLabels.restrict rs (fromRaw x) = y) := by
      apply Bool.eq_iff_iff.mpr
      simp [matchesPins, pins, fromRaw]
      exact ⟨fun h => funext h, fun h i => congrFun h i⟩
    have counts : ((bases.map fromRaw).map (AffinePrimaryLabels.restrict rs)).count y =
        bases.countP (matchesPins pins) := by
      rw [List.count_eq_countP]
      simp only [List.countP_map, Function.comp_def]
      apply List.countP_congr
      intro x _
      rw [same]
      simp [beq_iff_eq]
    rw [counts, List.length_map]
    have cap := relative_cap (bases.countP (matchesPins pins)) basePop.length
      (basePop.countP (matchesPins pins)) bases.length (2 ^ rs.length) den
      hpop_pos (by simpa [plen] using law)
      (by simpa [EmpiricalThinning.discrepancy] using num.1)
    have bound : 2 ^ rs.length ≤ 2 ^ (2 * maxWidth) := Nat.pow_le_pow_right (by decide) rsSmall
    exact Nat.le_trans cap (Nat.mul_le_mul_left _ (by omega))
  have out := local_label_frequency fs ls nd small onto (bases.map fromRaw) den
    (den + 2 ^ (2 * maxWidth)) positive freq target
  simpa [List.countP_map, Function.comp_def, fromRaw] using out

/-- Parametric version of `EmpiricalPrimaryLabels.physical_frequency` for any
surjective local label list of length at most `maxWidth`. -/
theorem physical_frequency_param {n bOrder K den maxWidth k N : Nat}
    (positive : 0 < den) (hK : 2 * maxWidth ≤ K) (hOrder : 2 * maxWidth ≤ 2 ^ bOrder)
    (bases : List (Assignment (2 ^ n)))
    (close : ∀ pins : List (Fin (2 ^ n) × Bool), pins.length ≤ K →
      EmpiricalThinning.Close 1 den (baseBits n bOrder) bases (matchesPins pins))
    (embed : Fin N → Fin (2 ^ n)) (inject : Function.Injective embed)
    (fs : Fin k → AffineFrontExtraction.Form N) (ls : List (Fin k))
    (nd : ls.Nodup) (small : ls.length ≤ maxWidth)
    (onto : ∀ target : Assignment ls.length, ∃ x : Assignment N, ∀ j : Fin ls.length, (fs ls[j]).eval x = target j)
    (target : Assignment ls.length) :
    bases.countP (fun x => decide (AffinePrimaryLabels.view fs ls (fun i => x (embed i)) = target)) *
      2 ^ ls.length * den ≤ bases.length * (den + 2 ^ (2 * maxWidth)) :=
  physical_frequency_of_pop (K := 2 * maxWidth) (baseBits n bOrder) (nonempty n bOrder 0).1
    (fun ps nd len => base_law n bOrder ps nd (Nat.le_trans len hOrder))
    positive (Nat.le_refl _) bases (fun ps len => close ps (Nat.le_trans len hK))
    embed inject fs ls nd small onto target

/-- Lower bound from `Close 1 den`: exact rational lower bound without division. -/
private theorem close_lower_bound {pop xs : List α} {f : α → Bool} {den numD denD : Nat}
    (hpop : 0 < pop.length) (_hden : 0 < den)
    (law : pop.countP f * denD = pop.length * numD)
    (hclose : EmpiricalThinning.Close 1 den pop xs f) :
    xs.length * (numD * den) ≤ xs.countP f * (denD * den) + xs.length * denD := by
  have low := hclose.2
  simp only [EmpiricalThinning.discrepancy, Int.natCast_one, Int.one_mul] at low
  have hmul := Int.mul_le_mul_of_nonneg_right low (Int.natCast_nonneg denD)
  have hlaw : (pop.countP f : Int) * denD = (pop.length : Int) * numD := by exact_mod_cast law
  have hcomb : (pop.length : Int) * ((xs.length : Int) * (numD * den)) ≤
      (pop.length : Int) * ((xs.countP f : Int) * (denD * den) + (xs.length : Int) * denD) := by
    have h1 : (den : Int) * ((xs.length : Int) * ((pop.countP f : Int) * denD) -
        (pop.length : Int) * (xs.countP f : Int) * denD) ≤
        (xs.length : Int) * (pop.length : Int) * denD := by
      have eq1 : -((den : Int) * ((pop.length : Int) * (xs.countP f : Int) -
          (xs.length : Int) * (pop.countP f : Int))) * (denD : Int) =
          (den : Int) * ((xs.length : Int) * ((pop.countP f : Int) * denD) -
          (pop.length : Int) * (xs.countP f : Int) * denD) := by grind
      rw [← eq1]; exact hmul
    rw [hlaw] at h1
    grind
  have hnat : pop.length * (xs.length * (numD * den)) ≤
      pop.length * (xs.countP f * (denD * den) + xs.length * denD) := by exact_mod_cast hcomb
  exact Nat.le_of_mul_le_mul_left hnat hpop

/-- Upper bound from `Close 1 den`: exact rational upper bound without division. -/
private theorem close_upper_bound {pop xs : List α} {f : α → Bool} {den numD denD : Nat}
    (hpop : 0 < pop.length)
    (law : pop.countP f * denD = pop.length * numD)
    (hclose : EmpiricalThinning.Close 1 den pop xs f) :
    xs.countP f * (denD * den) ≤ xs.length * (numD * den + denD) := by
  have up := hclose.1
  simp only [EmpiricalThinning.discrepancy, Int.natCast_one, Int.one_mul] at up
  have hmul := Int.mul_le_mul_of_nonneg_right up (Int.natCast_nonneg denD)
  have hlaw : (pop.countP f : Int) * denD = (pop.length : Int) * numD := by exact_mod_cast law
  have hcomb : (pop.length : Int) * ((xs.countP f : Int) * (denD * den)) ≤
      (pop.length : Int) * ((xs.length : Int) * (numD * den + denD)) := by
    have h1 : (den : Int) * ((pop.length : Int) * (xs.countP f : Int) * denD -
        (xs.length : Int) * ((pop.countP f : Int) * denD)) ≤
        (xs.length : Int) * (pop.length : Int) * denD := by
      have eq1 : (den : Int) * ((pop.length : Int) * (xs.countP f : Int) -
          (xs.length : Int) * (pop.countP f : Int)) * (denD : Int) =
          (den : Int) * ((pop.length : Int) * (xs.countP f : Int) * denD -
          (xs.length : Int) * ((pop.countP f : Int) * denD)) := by grind
      rw [← eq1]; exact hmul
    rw [hlaw] at h1
    grind
  have hnat : pop.length * (xs.countP f * (denD * den)) ≤
      pop.length * (xs.length * (numD * den + denD)) := by exact_mod_cast hcomb
  exact Nat.le_of_mul_le_mul_left hnat hpop

/-- Generic 1-row empirical frequency lower bound for any nonempty `K`-wise unbiased `basePop`. -/
theorem base_single_lower_of_pop {n K den N : Nat}
    (basePop : List (Assignment (2 ^ n))) (hpop_pos : 0 < basePop.length)
    (hlaw : KwiseUnbiased K basePop) (hK : 1 ≤ K)
    (hden : 4 ≤ den) (bases : List (Assignment (2 ^ n)))
    (close : ∀ pins : List (Fin (2 ^ n) × Bool), pins.length ≤ K →
      EmpiricalThinning.Close 1 den basePop bases (matchesPins pins))
    (embed : Fin N → Fin (2 ^ n)) (i : Fin N) (b : Bool) :
    bases.length ≤ 4 * bases.countP (fun x => x (embed i) == b) := by
  have hlaw1 : basePop.countP (matchesPins [(embed i, b)]) * 2 =
      basePop.length * 1 := by
    simpa using hlaw [(embed i, b)] (by simp) (by simpa using hK)
  have hlow := close_lower_bound hpop_pos (by omega) hlaw1 (close [(embed i, b)] hK)
  have hpred : (fun x : Assignment (2 ^ n) => x (embed i) == b) = matchesPins [(embed i, b)] := by
    funext x; simp [matchesPins]
  rw [hpred]
  have h4 : bases.length * den ≤ 4 * bases.countP (matchesPins [(embed i, b)]) * den := by
    have hge : 4 * bases.length ≤ bases.length * den := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left bases.length hden
    have hlow' : bases.length * den ≤ bases.countP (matchesPins [(embed i, b)]) * (2 * den) + bases.length * 2 := by
      simpa [Nat.one_mul] using hlow
    have hmul2 := Nat.mul_le_mul_left 2 hlow'
    grind
  exact Nat.le_of_mul_le_mul_right h4 (by omega)

/-- 1-row empirical frequency lower bound on `empBases`: every single row bit
occurs on at least a quarter of `empBases` once `den ≥ 4`. -/
theorem base_single_lower {n bOrder K den N : Nat} (hK : 1 ≤ K) (hOrder : 1 ≤ 2 ^ bOrder)
    (hden : 4 ≤ den) (bases : List (Assignment (2 ^ n)))
    (close : ∀ pins : List (Fin (2 ^ n) × Bool), pins.length ≤ K →
      EmpiricalThinning.Close 1 den (baseBits n bOrder) bases (matchesPins pins))
    (embed : Fin N → Fin (2 ^ n)) (i : Fin N) (b : Bool) :
    bases.length ≤ 4 * bases.countP (fun x => x (embed i) == b) :=
  base_single_lower_of_pop (K := 1) (baseBits n bOrder) (nonempty n bOrder 0).1
    (fun ps nd len => base_law n bOrder ps nd (Nat.le_trans len hOrder)) (Nat.le_refl 1)
    hden bases (fun ps len => close ps (Nat.le_trans len hK)) embed i b

/-- Generic 2-row empirical positivity for any nonempty `K`-wise unbiased `basePop`. -/
theorem base_pair_exists_of_pop {n K den N : Nat}
    (basePop : List (Assignment (2 ^ n))) (hpop_pos : 0 < basePop.length)
    (hlaw : KwiseUnbiased K basePop) (hK : 2 ≤ K)
    (hden : 8 ≤ den) (bases : List (Assignment (2 ^ n))) (hpos : 0 < bases.length)
    (close : ∀ pins : List (Fin (2 ^ n) × Bool), pins.length ≤ K →
      EmpiricalThinning.Close 1 den basePop bases (matchesPins pins))
    (embed : Fin N → Fin (2 ^ n)) (inject : Function.Injective embed)
    (i j : Fin N) (hne : i ≠ j) (a b : Bool) :
    ∃ x ∈ bases, x (embed i) = a ∧ x (embed j) = b := by
  let pins : List (Fin (2 ^ n) × Bool) := [(embed i, a), (embed j, b)]
  have hnd : (pins.map Prod.fst).Nodup := by
    simp only [pins, List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, List.nodup_nil,
      and_true]
    exact ⟨fun h => hne (inject h), List.not_mem_nil⟩
  have hlaw2 : basePop.countP (matchesPins pins) * 4 =
      basePop.length * 1 := by
    simpa [pins] using hlaw pins hnd (by simpa [pins] using hK)
  have hlow := close_lower_bound hpop_pos (by omega) hlaw2 (close pins (by simpa [pins] using hK))
  have hgt : 0 < bases.countP (matchesPins pins) := by
    apply Classical.byContradiction
    intro h0
    have hz : bases.countP (matchesPins pins) = 0 := by omega
    rw [hz] at hlow
    have : bases.length * 8 ≤ bases.length * den := Nat.mul_le_mul_left _ hden
    grind
  obtain ⟨x, hx, hhit⟩ := List.countP_pos_iff.mp hgt
  refine ⟨x, hx, ?_⟩
  simpa [pins, matchesPins] using hhit

/-- 2-row empirical positivity on `empBases`: every pair of distinct rows hits
all four bit combinations once `den ≥ 8`. -/
theorem base_pair_exists {n bOrder K den N : Nat} (hK : 2 ≤ K) (hOrder : 2 ≤ 2 ^ bOrder)
    (hden : 8 ≤ den) (bases : List (Assignment (2 ^ n))) (hpos : 0 < bases.length)
    (close : ∀ pins : List (Fin (2 ^ n) × Bool), pins.length ≤ K →
      EmpiricalThinning.Close 1 den (baseBits n bOrder) bases (matchesPins pins))
    (embed : Fin N → Fin (2 ^ n)) (inject : Function.Injective embed)
    (i j : Fin N) (hne : i ≠ j) (a b : Bool) :
    ∃ x ∈ bases, x (embed i) = a ∧ x (embed j) = b :=
  base_pair_exists_of_pop (K := 2) (baseBits n bOrder) (nonempty n bOrder 0).1
    (fun ps nd len => base_law n bOrder ps nd (Nat.le_trans len hOrder)) (Nat.le_refl 2)
    hden bases hpos (fun ps len => close ps (Nat.le_trans len hK)) embed inject i j hne a b

/-- Project a global row restriction onto the `w` surviving rows indexed by `embed`. -/
def projMask {w n : Nat} (embed : Fin w → Fin (2 ^ n)) (r : RowRestriction (2 ^ n)) :
    PhysicalPinCredit.Mask :=
  fun i => if h : i < w then r (embed ⟨i, h⟩) else none

/-- Repeat the projected empirical masks `mult` times so all empirical probability
denominators cancel exactly without floor/ceiling rounding. -/
def scaledTrials {w n : Nat} (embed : Fin w → Fin (2 ^ n)) (mult : Nat)
    (empMasks : List (RowRestriction (2 ^ n))) : List PhysicalPinCredit.Mask :=
  (empMasks.map (projMask embed)).flatMap (List.replicate mult)

theorem scaledTrials_length {w n : Nat} (embed : Fin w → Fin (2 ^ n)) (mult : Nat)
    (empMasks : List (RowRestriction (2 ^ n))) :
    (scaledTrials embed mult empMasks).length = empMasks.length * mult := by
  simp [scaledTrials, List.length_flatMap, List.map_map, Function.comp_def, List.map_const', List.sum_replicate_nat]

theorem scaledTrials_countP {w n : Nat} (embed : Fin w → Fin (2 ^ n)) (mult : Nat)
    (empMasks : List (RowRestriction (2 ^ n))) (p : PhysicalPinCredit.Mask → Bool) :
    (scaledTrials embed mult empMasks).countP p =
      empMasks.countP (fun r => p (projMask embed r)) * mult := by
  unfold scaledTrials
  induction empMasks with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.flatMap_cons, List.countP_append, List.countP_cons, ih,
      List.countP_replicate]
    cases p (projMask embed r) <;> simp [Nat.add_mul, Nat.add_comm]

theorem mem_scaledTrials {w n : Nat} {embed : Fin w → Fin (2 ^ n)} {mult : Nat}
    (_hm : 0 < mult) {empMasks : List (RowRestriction (2 ^ n))} {z : PhysicalPinCredit.Mask}
    (hz : z ∈ scaledTrials embed mult empMasks) :
    ∃ r ∈ empMasks, projMask embed r = z := by
  obtain ⟨m, hm1, hm2⟩ := List.mem_flatMap.mp hz
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm1
  have eq := (List.mem_replicate.mp hm2).2
  exact ⟨r, hr, eq.symm⟩

private theorem countP_disjoint_or {α : Type} (xs : List α) (p q : α → Bool)
    (disj : ∀ x, !(p x && q x) = true) :
    xs.countP (fun x => p x || q x) = xs.countP p + xs.countP q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hd := disj x
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

/-- Exact denominator-cleared `PhysicalPinCredit.Frequencies` and upper pin-rate
bound on `scaledTrials` with `mult = 4 * Q^2 * den`, where `Q = 2^h`. -/
theorem scaled_frequencies {n h den w : Nat} (hden : 2 * 2 ^ h ≤ den) (hQ : 2 * (2 ^ h) ^ 2 ≤ (2 ^ h - 1) * den)
    (empMasks : List (RowRestriction (2 ^ n)))
    (close : ∀ (free : List (Fin (2 ^ n))) (fixed : List (Fin (2 ^ n) × Bool)),
      free.length + fixed.length ≤ 2 →
      EmpiricalThinning.Close 1 den (maskPop n h) empMasks
        (HereditarySampler.inCylinder free fixed))
    (embed : Fin w → Fin (2 ^ n)) (inject : Function.Injective embed) :
    let Q := 2 ^ h
    let T := empMasks.length
    let trials := scaledTrials embed (4 * Q ^ 2 * den) empMasks
    PhysicalPinCredit.Frequencies w trials
      (4 * Q * T * (den - 2 * Q))
      (4 * T * (den + 4 * Q ^ 2))
      (2 * T * ((Q - 1) * den - 2 * Q ^ 2))
      (T * (den + 4 * Q ^ 2)) ∧
    ∀ x, x < w → trials.countP (fun z => PhysicalPinCredit.pinned z x) ≤
      4 * Q * T * (den + 2 * Q) := by
  let Q := 2 ^ h
  let T := empMasks.length
  let mult := 4 * Q ^ 2 * den
  have hQpos : 0 < Q := Nat.two_pow_pos h
  have hdenpos : 0 < den := by omega
  have hpop : 0 < (maskPop n h).length := (nonempty n 0 h).2
  -- Helper for 1-row fixed cylinder: prob = 1 / (2Q)
  have cyl1 (u : Fin (2 ^ n)) (b : Bool) :
      T * den ≤ empMasks.countP (HereditarySampler.inCylinder [] [(u, b)]) * (2 * Q * den) + T * (2 * Q) ∧
      empMasks.countP (HereditarySampler.inCylinder [] [(u, b)]) * (2 * Q * den) ≤ T * (den + 2 * Q) := by
    have hlaw : (maskPop n h).countP (HereditarySampler.inCylinder [] [(u, b)]) * (2 * Q) =
        (maskPop n h).length * 1 := by
      have h1 := mask_law n h [] [(u, b)] (by simp) (by simp)
      simpa [Q, Nat.mul_comm] using h1
    have hc := close [] [(u, b)] (by simp)
    exact ⟨by simpa [T] using close_lower_bound hpop hdenpos hlaw hc,
      by simpa [T] using close_upper_bound hpop hlaw hc⟩
  -- Helper for 1-free + 1-fixed cylinder: prob = (Q - 1) / (2 * Q^2)
  have cyl11 (u v : Fin (2 ^ n)) (hne : u ≠ v) (b : Bool) :
      T * ((Q - 1) * den) ≤
        empMasks.countP (HereditarySampler.inCylinder [v] [(u, b)]) * (2 * Q ^ 2 * den) +
        T * (2 * Q ^ 2) := by
    have hlaw : (maskPop n h).countP (HereditarySampler.inCylinder [v] [(u, b)]) * (2 * Q ^ 2) =
        (maskPop n h).length * (Q - 1) := by
      have h1 := mask_law n h [v] [(u, b)] (by simp [hne]) (by simp)
      have eq1 : Q ^ 2 * 2 = 2 * Q ^ 2 := by ac_rfl
      simpa [Q, eq1] using h1
    have hc := close [v] [(u, b)] (by simp)
    simpa [T] using close_lower_bound hpop hdenpos hlaw hc
  -- Helper for 2-row fixed cylinder: prob = 1 / (4 * Q^2)
  have cyl2 (u v : Fin (2 ^ n)) (hne : u ≠ v) (a b : Bool) :
      empMasks.countP (HereditarySampler.inCylinder [] [(u, a), (v, b)]) * (4 * Q ^ 2 * den) ≤
        T * (den + 4 * Q ^ 2) := by
    have hlaw : (maskPop n h).countP (HereditarySampler.inCylinder [] [(u, a), (v, b)]) * (4 * Q ^ 2) =
        (maskPop n h).length * 1 := by
      have h1 := mask_law n h [] [(u, a), (v, b)] (by simp [hne]) (by simp)
      have eq1 : Q ^ 2 * 4 = 4 * Q ^ 2 := by ac_rfl
      simpa [Q, eq1] using h1
    have hc := close [] [(u, a), (v, b)] (by simp)
    simpa [T] using close_upper_bound hpop hlaw hc
  -- Express `pinned` at x < w as disjoint union of [(embed x, false)] and [(embed x, true)]
  have pin_split (x : Nat) (hx : x < w) :
      empMasks.countP (fun r => PhysicalPinCredit.pinned (projMask embed r) x) =
        empMasks.countP (HereditarySampler.inCylinder [] [(embed ⟨x, hx⟩, false)]) +
        empMasks.countP (HereditarySampler.inCylinder [] [(embed ⟨x, hx⟩, true)]) := by
    have eqf : (fun r => PhysicalPinCredit.pinned (projMask embed r) x) =
        (fun r => HereditarySampler.inCylinder [] [(embed ⟨x, hx⟩, false)] r ||
          HereditarySampler.inCylinder [] [(embed ⟨x, hx⟩, true)] r) := by
      funext r
      simp only [PhysicalPinCredit.pinned, projMask, hx, ↓reduceDIte, HereditarySampler.inCylinder,
        List.all_nil, List.all_cons, Bool.true_and, Bool.and_true]
      cases r (embed ⟨x, hx⟩) with
      | none => rfl
      | some b => cases b <;> rfl
    rw [eqf]
    apply countP_disjoint_or
    intro r
    simp only [HereditarySampler.inCylinder, List.all_nil, List.all_cons, Bool.true_and, Bool.and_true]
    cases r (embed ⟨x, hx⟩) with
    | none => rfl
    | some b => cases b <;> rfl
  -- Express `pinned x && pinned y` as disjoint sum of the 4 value pairs
  have pair_split (x y : Nat) (hx : x < w) (hy : y < w) :
      empMasks.countP (fun r => PhysicalPinCredit.pinned (projMask embed r) x &&
          PhysicalPinCredit.pinned (projMask embed r) y) =
        empMasks.countP (HereditarySampler.inCylinder [] [(embed ⟨x, hx⟩, false), (embed ⟨y, hy⟩, false)]) +
        empMasks.countP (HereditarySampler.inCylinder [] [(embed ⟨x, hx⟩, false), (embed ⟨y, hy⟩, true)]) +
        empMasks.countP (HereditarySampler.inCylinder [] [(embed ⟨x, hx⟩, true), (embed ⟨y, hy⟩, false)]) +
        empMasks.countP (HereditarySampler.inCylinder [] [(embed ⟨x, hx⟩, true), (embed ⟨y, hy⟩, true)]) := by
    let c (a b : Bool) (r : RowRestriction (2 ^ n)) :=
      HereditarySampler.inCylinder [] [(embed ⟨x, hx⟩, a), (embed ⟨y, hy⟩, b)] r
    have hdisj (a₁ b₁ a₂ b₂ : Bool) (hne : a₁ ≠ a₂ ∨ b₁ ≠ b₂) (r : RowRestriction (2 ^ n)) :
        !(c a₁ b₁ r && c a₂ b₂ r) = true := by
      simp only [c, HereditarySampler.inCylinder, List.all_nil, List.all_cons, Bool.true_and, Bool.and_true]
      cases hr1 : r (embed ⟨x, hx⟩) with
      | none => simp
      | some v1 =>
        cases hr2 : r (embed ⟨y, hy⟩) with
        | none => simp
        | some v2 => cases v1 <;> cases v2 <;> cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp_all
    have hsum : empMasks.countP (fun r => (c false false r || c false true r) ||
          (c true false r || c true true r)) =
        empMasks.countP (c false false) + empMasks.countP (c false true) +
        empMasks.countP (c true false) + empMasks.countP (c true true) := by
      have hd12 := hdisj false false false true (.inr Bool.noConfusion)
      have hd34 := hdisj true false true true (.inr Bool.noConfusion)
      have hd_top : ∀ r, !((c false false r || c false true r) && (c true false r || c true true r)) = true := by
        intro r
        have h13 := hdisj false false true false (.inl Bool.noConfusion) r
        have h14 := hdisj false false true true (.inl Bool.noConfusion) r
        have h23 := hdisj false true true false (.inl Bool.noConfusion) r
        have h24 := hdisj false true true true (.inl Bool.noConfusion) r
        cases h1 : c false false r <;> cases h2 : c false true r <;>
          cases h3 : c true false r <;> cases h4 : c true true r <;> simp_all
      rw [countP_disjoint_or _ _ _ hd_top, countP_disjoint_or _ _ _ hd12, countP_disjoint_or _ _ _ hd34]
      omega
    rw [← hsum]
    congr 1
    funext r
    simp only [c, PhysicalPinCredit.pinned, projMask, hx, hy, ↓reduceDIte,
      HereditarySampler.inCylinder, List.all_nil, List.all_cons, Bool.true_and, Bool.and_true]
    cases r (embed ⟨x, hx⟩) with
    | none => rfl
    | some a =>
      cases r (embed ⟨y, hy⟩) with
      | none => cases a <;> rfl
      | some b => cases a <;> cases b <;> rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- pin lower bound
    intro x hx
    rw [scaledTrials_countP, pin_split x hx]
    have h0 := (cyl1 (embed ⟨x, hx⟩) false).1
    have h1 := (cyl1 (embed ⟨x, hx⟩) true).1
    have hmul0 := Nat.mul_le_mul_left (2 * Q) h0
    have hmul1 := Nat.mul_le_mul_left (2 * Q) h1
    have hsub : 4 * Q * T * (den - 2 * Q) + 4 * Q * T * (2 * Q) = 4 * Q * T * den := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hden]
    grind
  · -- pair upper bound
    intro x y hx hy hne
    rw [scaledTrials_countP, pair_split x y hx hy]
    have hne' : embed ⟨x, hx⟩ ≠ embed ⟨y, hy⟩ := fun eq => hne (congrArg Fin.val (inject eq))
    have h00 := cyl2 (embed ⟨x, hx⟩) (embed ⟨y, hy⟩) hne' false false
    have h01 := cyl2 (embed ⟨x, hx⟩) (embed ⟨y, hy⟩) hne' false true
    have h10 := cyl2 (embed ⟨x, hx⟩) (embed ⟨y, hy⟩) hne' true false
    have h11 := cyl2 (embed ⟨x, hx⟩) (embed ⟨y, hy⟩) hne' true true
    grind
  · -- hit lower bound
    intro e he
    rw [scaledTrials_countP]
    have eqp : (fun r => PhysicalPinCredit.fires (projMask embed r) e) =
        HereditarySampler.inCylinder [] [(embed ⟨e.1, he⟩, e.2)] := by
      funext r
      simp [PhysicalPinCredit.fires, projMask, he, HereditarySampler.inCylinder]
    rw [eqp]
    have h1 := (cyl1 (embed ⟨e.1, he⟩) e.2).1
    have hmul := Nat.mul_le_mul_left (2 * Q) h1
    have hsub : 2 * T * ((Q - 1) * den - 2 * Q ^ 2) + 2 * T * (2 * Q ^ 2) = 2 * T * ((Q - 1) * den) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hQ]
    have hqle : (Q - 1) * den ≤ Q * den := Nat.mul_le_mul_right den (Nat.sub_le Q 1)
    have hqle2 := Nat.mul_le_mul_left (2 * T) hqle
    grind
  · -- freeHit lower bound
    intro e x he hx hne
    rw [scaledTrials_countP]
    have hne' : embed ⟨e.1, he⟩ ≠ embed ⟨x, hx⟩ := fun eq => hne (congrArg Fin.val (inject eq))
    have eqp : (fun r => !PhysicalPinCredit.pinned (projMask embed r) x &&
          PhysicalPinCredit.fires (projMask embed r) e) =
        HereditarySampler.inCylinder [embed ⟨x, hx⟩] [(embed ⟨e.1, he⟩, e.2)] := by
      funext r
      simp only [PhysicalPinCredit.pinned, PhysicalPinCredit.fires, projMask, he, hx, ↓reduceDIte,
        HereditarySampler.inCylinder, List.all_cons, List.all_nil, Bool.and_true]
      cases r (embed ⟨x, hx⟩) <;> cases r (embed ⟨e.1, he⟩) <;> simp
    rw [eqp]
    have h1 := cyl11 (embed ⟨e.1, he⟩) (embed ⟨x, hx⟩) hne' e.2
    have hmul := Nat.mul_le_mul_left 2 h1
    have hsub : 2 * T * ((Q - 1) * den - 2 * Q ^ 2) + 2 * T * (2 * Q ^ 2) = 2 * T * ((Q - 1) * den) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hQ]
    grind
  · -- pairHit upper bound
    intro e f he hf hne
    rw [scaledTrials_countP]
    have hne' : embed ⟨e.1, he⟩ ≠ embed ⟨f.1, hf⟩ := fun eq => hne (congrArg Fin.val (inject eq))
    have eqp : (fun r => PhysicalPinCredit.fires (projMask embed r) e &&
          PhysicalPinCredit.fires (projMask embed r) f) =
        HereditarySampler.inCylinder [] [(embed ⟨e.1, he⟩, e.2), (embed ⟨f.1, hf⟩, f.2)] := by
      funext r
      simp [PhysicalPinCredit.fires, projMask, he, hf, HereditarySampler.inCylinder]
    rw [eqp]
    exact cyl2 (embed ⟨e.1, he⟩) (embed ⟨f.1, hf⟩) hne' e.2 f.2
  · -- pin upper bound
    intro x hx
    rw [scaledTrials_countP, pin_split x hx]
    have h0 := (cyl1 (embed ⟨x, hx⟩) false).2
    have h1 := (cyl1 (embed ⟨x, hx⟩) true).2
    have hmul0 := Nat.mul_le_mul_left (2 * Q) h0
    have hmul1 := Nat.mul_le_mul_left (2 * Q) h1
    grind

end PnpResearch.ParametricSampler
