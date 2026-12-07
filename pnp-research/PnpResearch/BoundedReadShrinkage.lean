import PnpResearch.DyadicRestriction
import PnpResearch.RestrictionHeavyStep

namespace PnpResearch

open RestrictionConditioning RestrictionIteration RestrictionHeavyStep

/-- Only the row symbols read by this formula must obey the product law. -/
def DyadicLawOn {w : Nat} (h k : Nat) (support : List (Fin w))
    (rs : List (RowRestriction w)) : Prop :=
  ∀ pins : List (Fin w × Option Bool), (pins.map Prod.fst).Nodup → pins.length ≤ k →
    (pins.map Prod.fst) ⊆ support →
    let fixed := pins.countP (fun p => p.2.isSome)
    mass rs pins * (2^h)^pins.length * 2^fixed = rs.length * (2^h-1)^fixed

def SmallResidual (r : RowRestriction w) (f : Formula w) (den bound : Nat) : Prop :=
  ∃ g : Formula w, g.leaves * den ≤ bound ∧ ∀ x, g.eval x = f.eval (fillRound r x)

noncomputable def residualFails (den bound : Nat) (f : Formula w) (r : RowRestriction w) : Bool :=
  @decide (¬ SmallResidual r f den bound) (Classical.propDecidable _)

/-- Integer support-local form of HHTT Lemma 5.4. A single read-t formula
of size s has residual size O(s/Q² + t Q⁴ L) except with probability 2^-e,
where Q=2^h and L bounds log₂(s·2^e). -/
def BoundedReadFormulaShrinkage : Prop :=
  ∃ C : Nat, 0 < C ∧ ∀ (w h e L s t : Nat), 0 < w → 0 < h → 0 < e →
    (2^h)^2 ≤ s → s*2^e ≤ 2^L → ∀ f : Formula w, f.leaves ≤ s →
    (∀ i, f.readRows.count i ≤ t) → ∀ rs : List (RowRestriction w),
    DyadicLawOn h (C*(2^h)^2*L) f.readRows rs →
    rs.countP (residualFails ((2^h)^2) (C*(s+t*((2^h)^6*L))) f) * 2^e ≤ rs.length

private def kept {w : Nat} (pins : List (Fin w × Bool)) (x : Assignment w)
    (r : RowRestriction w) := pins.all (fun p => fillRound r x p.1 == p.2)

/-- Fixing the filled bits on a path preserves the dyadic law on fresh
restriction symbols, for each independent filler separately. -/
theorem dyadicLawOn_after_path {w h k j : Nat} {rs : List (RowRestriction w)}
    (law : DyadicCylinderLaw h k rs) (positive : 0 < rs.length)
    (pins : List (Fin w × Bool)) (x : Assignment w) (support : List (Fin w))
    (budget : pins.length + j ≤ k) (freshSupport : ∀ i ∈ pins.map Prod.fst, i ∉ support) :
    DyadicLawOn h j support (rs.filter (kept pins x)) := by
  intro future nd lim sep
  let seen := (List.finRange w).filter (fun i => decide (i ∈ pins.map Prod.fst))
  have sn : seen.Nodup := (List.nodup_finRange _).filter _
  have sm (i) : i ∈ seen ↔ i ∈ pins.map Prod.fst := by simp [seen]
  have sl : seen.length ≤ pins.length := by
    simpa only [List.length_map] using sn.length_le_of_subset (fun a ha => (sm a).mp ha)
  have inter : (seen ++ future.map Prod.fst).Nodup := List.nodup_append.mpr
    ⟨sn, nd, fun i hi j hj eq => freshSupport i ((sm _).mp hi) (eq ▸ sep hj)⟩
  have same : MatchesReference k rs rs := fun _ _ _ => rfl
  have loc : ∀ a b : RowRestriction w, (∀ i ∈ seen, a i = b i) → kept pins x a = kept pins x b := by
    intro a b agree
    apply Bool.eq_iff_iff.mpr
    simp only [kept, List.all_eq_true, beq_iff_eq, fillRound]
    constructor <;> intro valid p hp
    · rw [← agree p.1 ((sm _).mpr (List.mem_map_of_mem hp))]
      exact valid p hp
    · rw [agree p.1 ((sm _).mpr (List.mem_map_of_mem hp))]
      exact valid p hp
  have conditional := fresh_count_after_test same positive (fun _ => none) seen future inter
    (by omega) (fun prior ids => DyadicRestriction.cylinder_factor law prior future
      (by simpa only [List.map_append, ids] using inter) (by
        have e : prior.length = seen.length := by simpa using congrArg List.length ids
        omega)) _ loc
  have original := law future nd (by omega)
  let A := (2^h)^future.length
  let B := 2^(future.countP (fun p => p.2.isSome))
  let Z := (2^h-1)^(future.countP (fun p => p.2.isSome))
  let few := rs.filter (kept pins x)
  change mass few future * A * B = few.length * Z
  change mass rs future * A * B = rs.length * Z at original
  change mass few future * rs.length = mass rs future * few.length at conditional
  apply Nat.eq_of_mul_eq_mul_right positive
  calc
    _ = (mass few future * rs.length)*A*B := by ac_rfl
    _ = (mass rs future*A*B)*few.length := by rw [conditional]; ac_rfl
    _ = _ := by rw [original]; ac_rfl

private theorem sum_add (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem swapped (rs : List (RowRestriction w)) (xs : List (Assignment w))
    (p : World w → Bool) :
    (worlds rs id xs).countP p = (xs.map (fun x => rs.countP fun r => p (r,x))).sum := by
  induction rs with
  | nil => simp [worlds, List.map_const']
  | cons r rs ih =>
    change ((xs.map (fun x => (r,x))) ++ worlds rs id xs).countP p = _
    simp only [List.countP_append, List.countP_map, ih, List.countP_cons, Function.comp_def]
    rw [sum_add, weighted_count]
    omega

private theorem sum_le_scaled (xs : List α) (f g : α → Nat) (den : Nat)
    (h : ∀ x, f x * den ≤ g x) : (xs.map f).sum * den ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simpa only [List.map_cons, List.sum_cons, Nat.add_mul] using Nat.add_le_add (h x) ih

private theorem cell_tail (rs : List (RowRestriction w)) (xs : List (Assignment w))
    (pins : List (Fin w × Bool)) (bad : RowRestriction w → Bool) (den : Nat)
    (each : ∀ x, (rs.filter (kept pins x)).countP bad * den ≤ (rs.filter (kept pins x)).length) :
    (cell (worlds rs id xs) pins).countP (fun z => bad z.1) * den ≤
      (cell (worlds rs id xs) pins).length := by
  have total := sum_le_scaled xs _ _ den each
  simp only [cell, ← List.countP_eq_length_filter, List.countP_filter, swapped, kept] at total ⊢
  exact total

private noncomputable def selectResidual (den bound : Nat) (r : RowRestriction w) (f : Formula w) :
    Option (Formula w) := by
  classical
  exact if h : SmallResidual r f den bound then some h.choose else none

private theorem selectResidual_spec {den bound : Nat} {r : RowRestriction w} {f g : Formula w}
    (hg : selectResidual den bound r f = some g) :
    g.leaves * den ≤ bound ∧ ∀ x, g.eval x = f.eval (fillRound r x) := by
  classical
  unfold selectResidual at hg
  split at hg
  · rename_i h
    obtain rfl := Option.some.inj hg
    exact h.choose_spec
  · contradiction

private theorem selectResidual_fails (den bound : Nat) (r : RowRestriction w) (f : Formula w) :
    (selectResidual den bound r f).isNone = residualFails den bound f r := by
  classical
  by_cases h : SmallResidual r f den bound <;> simp [selectResidual, residualFails, h]

private theorem lowError_of_boundedRead_and_fair (bounded : BoundedReadFormulaShrinkage)
    (filled : ∀ {w h k : Nat} {rs : List (RowRestriction w)}, DyadicCylinderLaw h k rs →
      MarginalsAgree k ((worlds rs id (uniformFillings w)).map (fun z => fillRound z.1 z.2))
        (uniformFillings w)) :
    LowErrorFormulaShrinkage := by
  classical
  obtain ⟨C, posC, source⟩ := bounded
  refine ⟨2*C, C+1, by omega, by omega, ?_⟩
  intro w h e L s k hw hh he hsize hlog T Tsize hk rs pop law
  let Q := 2^h
  let R := Q^6 * L
  let t := s / R
  let j := C*Q^2*L
  let price := C*(s+t*R)
  have posQ : 0 < Q := Nat.two_pow_pos _
  have posS : 0 < s := Nat.lt_of_lt_of_le (Nat.pow_pos posQ) hsize
  have posL : 0 < L := by
    have hp : 2 ≤ 2^e := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ e from he)
    have hs := Nat.le_mul_of_pos_left (2^e) posS
    cases L <;> simp_all
    omega
  have posR : 0 < R := Nat.mul_pos (Nat.pow_pos posQ) posL
  have cap : s / (t+1) ≤ R := by
    have small : s < (t+1)*R := (Nat.div_lt_iff_lt_mul posR).mp (Nat.lt_succ_self t)
    exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (by simpa [Nat.mul_comm] using small))
  have priceBound : price ≤ (2*C)*s := by
    have tr : t*R ≤ s := Nat.div_mul_le_self ..
    calc
      _ ≤ C*(s+s) := Nat.mul_le_mul_left _ (Nat.add_le_add_left tr s)
      _ = _ := by rw [Nat.mul_add, Nat.two_mul, Nat.add_mul]
  have jsmall : j ≤ C*R := calc
    _ ≤ C*(Q^6)*L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right posQ (by decide)))
    _ = _ := Nat.mul_assoc _ _ _
  have whole : T.depth + R + j ≤ k := by
    change T.depth + (C+1)*Q^6*L ≤ k at hk
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_assoc] at hk
    change T.depth + (C*R+R) ≤ k at hk
    omega
  let dp (i : Nat) := if i = 0 then T.depth else T.depth + R
  let sizes (i : Nat) := if i = 0 then s else price/Q^2
  let small := selectResidual (w := w) (Q^2) price
  have run := oneRound_of_boundedRead rs id (uniformFillings w)
    (by simp [uniformFillings, Nat.two_pow_pos]) (fun _ => small) dp sizes (fun _ => t)
    1 1 (2^e) k (filled law)
    (fun i hi => by
      have iz : i = 0 := by omega
      simp only [iz,dp,ite_true]
      omega)
    (fun i hi => by
      have iz : i = 0 := by omega
      simpa [iz,sizes,dp] using Nat.add_le_add_left cap T.depth)
    (by
      intro i hi r _ f g hg
      have iz : i = 0 := by omega
      obtain ⟨sCost, equivalent⟩ := selectResidual_spec hg
      exact ⟨by simpa [iz,sizes] using (Nat.le_div_iff_mul_le (Nat.pow_pos posQ)).mpr sCost,
        equivalent⟩)
    (by
      intro i hi pins pinLen f fs fr untouched
      have iz : i = 0 := by omega
      have pd : pins.length ≤ T.depth + R := by simpa [iz,dp] using pinLen
      have sh : f.leaves ≤ s := by simpa [iz,sizes] using fs
      have filtered (x : Assignment w) := source w h e L s t hw hh he hsize hlog f sh fr
        (rs.filter (kept pins x)) (dyadicLawOn_after_path (j := j) law pop pins x f.readRows
          (by omega) (fun idx idxmem => List.count_eq_zero.mp (untouched idx idxmem)))
      have charge := cell_tail rs (uniformFillings w) pins (residualFails (Q^2) price f) (2^e) filtered
      simpa only [small, selectResidual_fails, Nat.mul_one] using charge)
  let shr (r : RowRestriction w) := prune small r (T.splitHeavy t) []
  refine ⟨shr, ?_, ?_⟩
  · intro r hr
    obtain ⟨d,l⟩ := run.bounded 0 (by decide) T (by simp [dp]) (by simpa [sizes] using Tsize) r hr
    change (shr r).depth ≤ T.depth+R at d
    change (shr r).maxLeaves ≤ price/Q^2 at l
    have depthOK : T.depth+R ≤ T.depth+(C+1)*Q^6*L := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_assoc]
      change T.depth+R ≤ T.depth+(C*R+R)
      omega
    exact ⟨Nat.le_trans d depthOK, Nat.le_trans ((Nat.le_div_iff_mul_le (Nat.pow_pos posQ)).mp l) priceBound,
      run.sound 0 (by decide) T (by simp [dp]) (by simpa [sizes] using Tsize) r hr⟩
  · simpa only [shr, id_eq, Nat.one_mul] using run.error 0 (by decide) T (by simp [dp]) (by simpa [sizes] using Tsize)

/-- The unbounded-read, low-error hybrid-tree theorem follows from the
bounded-read formula theorem with constants A=2C and B=C+1. -/
theorem lowErrorFormulaShrinkage_of_boundedRead (bounded : BoundedReadFormulaShrinkage) :
    LowErrorFormulaShrinkage := by
  apply lowError_of_boundedRead_and_fair bounded
  intro w h k rs law
  have fresh := uniformFillings_kwise w k
  have filled := DyadicRestriction.filled_kwise_of_law law fresh
  have H : KwiseUnbiased k ((worlds rs id (uniformFillings w)).map (fun z => fillRound z.1 z.2)) := by
    simpa [worlds, List.map_flatMap, List.map_map, Function.comp_def] using filled
  intro pins nd len
  rw [← fresh pins nd len, ← H pins nd len]
  ac_rfl

end PnpResearch
