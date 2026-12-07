import PnpResearch.ConjunctionSampler
import PnpResearch.DyadicRestriction
import PnpResearch.HereditaryMenuAudit

/-! A finite address-circuit-priced population for hereditary pinning.
Unlike a shrinking restriction with rare live bits, pin *on* the rare event
that every flag is true. Each tuple of seeds has its product multiplicity. -/

namespace PnpResearch.HereditarySampler

open RestrictionIteration
open DyadicRestriction (star passes)

def pinRow (flags : List (Assignment w)) (value : Assignment w) : RowRestriction w :=
  fun i => if star flags i then some (value i) else none

def masks (bits : List (Assignment w)) (h : Nat) : List (RowRestriction w) :=
  (histories bits h).flatMap fun flags => bits.map (pinRow flags)

theorem population_length (bits : List (Assignment w)) (h : Nat) :
    (masks bits h).length = bits.length^h * bits.length := by
  simp [masks,List.length_flatMap,List.map_const',List.sum_replicate_nat,length_histories]

/-- A cylinder names its free positions and the precise bits at its pinned ones. -/
def inCylinder (free : List (Fin w)) (fixed : List (Fin w × Bool)) (row : RowRestriction w) : Bool :=
  free.all (fun i => (row i).isNone) && fixed.all (fun p => row p.1 == some p.2)

private theorem matches_flags (free : List (Fin w)) (fixed : List (Fin w × Bool))
    (flags : List (Assignment w)) (value : Assignment w) :
    inCylinder free fixed (pinRow flags value) =
      (passes (fixed.map Prod.fst) free (star flags) && matchesPins fixed value) := by
  apply Bool.eq_iff_iff.mpr
  simp only [inCylinder,passes,matchesPins,Bool.and_eq_true,List.all_eq_true,List.mem_map]
  constructor
  · rintro ⟨hf,hp⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro i ⟨⟨j,b⟩,hb,rfl⟩
      have v := hp (j,b) hb
      cases h : star flags j <;> simp_all [pinRow]
    · intro i hi
      have v := hf i hi
      cases h : star flags i <;> simp_all [pinRow]
    · rintro ⟨i,b⟩ hi
      have v := hp (i,b) hi
      cases h : star flags i <;> simp_all [pinRow]
  · rintro ⟨⟨hp,hf⟩,hb⟩
    constructor
    · intro i hi
      have v := hf i hi
      cases h : star flags i <;> simp_all [pinRow]
    · rintro ⟨i,b⟩ hi
      have v := hp i ⟨(i,b),hi,rfl⟩
      have bval := hb (i,b) hi
      simp_all [pinRow]

/-- Exact product law on any k distinct rows: a free row has probability
(Q−1)/Q; a specified pinned bit has probability 1/(2Q), where Q=2^h.
The fresh fair bit word is independent of all h flag words. -/
theorem mask_cylinder {bits : List (Assignment w)} (fair : KwiseUnbiased k bits)
    (h : Nat) (free : List (Fin w)) (fixed : List (Fin w × Bool))
    (distinct : (fixed.map Prod.fst ++ free).Nodup) (small : fixed.length+free.length ≤ k) :
    (masks bits h).countP (inCylinder free fixed) *
      ((2^h)^(fixed.length+free.length)*2^fixed.length) =
      (masks bits h).length*(2^h-1)^free.length := by
  let samples := histories bits h
  let event := fun (fs : List (Assignment w)) => passes (fixed.map Prod.fst) free (star fs)
  let hit := bits.countP (matchesPins fixed)
  have flag := DyadicRestriction.mixed_mask_count (Nat.two_pow_pos h) samples star
    (DyadicRestriction.mask_moments fair h) (fixed.map Prod.fst) free distinct (by simpa using small)
  simp only [List.length_map] at flag
  change samples.countP event * _ = _ at flag
  have bitCount : hit*2^fixed.length = bits.length :=
    fair fixed (List.nodup_append.mp distinct).1 (by omega)
  have inner (fs : List (Assignment w)) :
      (bits.map (pinRow fs)).countP (inCylinder free fixed) = if event fs then hit else 0 := by
    simp only [List.countP_map,Function.comp_def,matches_flags]
    change bits.countP (fun x => event fs && matchesPins fixed x) = _
    cases he : event fs <;> simp [hit]
  have hits : (masks bits h).countP (inCylinder free fixed) = samples.countP event*hit := by
    simp only [masks,List.countP_flatMap,Function.comp_def]
    rw [List.map_congr_left (fun fs _ => inner fs),weighted_count]
  rw [hits,population_length]
  calc
    _ = (samples.countP event*(2^h)^(fixed.length+free.length))*(hit*2^fixed.length) := by ac_rfl
    _ = _ := by rw [flag,bitCount]; simp only [samples,length_histories]; ac_rfl

def bits (n : Nat) := ConjunctionSampler.sampler n 4

theorem base_law (n : Nat) : KwiseUnbiased 16 (bits n) :=
  ConjunctionSampler.sampler_kwise n 4

theorem mask_law (n h : Nat) (free : List (Fin (2^n))) (fixed : List (Fin (2^n) × Bool))
    (distinct : (fixed.map Prod.fst ++ free).Nodup) (small : fixed.length+free.length ≤ 16) :
    (masks (bits n) h).countP (inCylinder free fixed) *
      ((2^h)^(fixed.length+free.length)*2^fixed.length) =
      (masks (bits n) h).length*(2^h-1)^free.length :=
  mask_cylinder (base_law n) h free fixed distinct small

theorem nonempty (n h : Nat) : 0 < (bits n).length ∧ 0 < (masks (bits n) h).length := by
  have pos := ConjunctionSampler.sampler_length_pos n 4
  exact ⟨pos,by rw [population_length]; exact Nat.mul_pos (Nat.pow_pos pos) pos⟩

def wordCost (n : Nat) := 1+(2*n+1)^4*13

def flagCost (n h : Nat) := 1+h*(wordCost n+1)

theorem mask_price {n h : Nat} (r : RowRestriction (2^n)) (hr : r∈masks (bits n) h) :
    HasCircuitSize (decodeTruthTable (fun i => (r i).isNone)) (flagCost n h + 1) ∧
    HasCircuitSize (decodeTruthTable (fun i => (r i).getD false)) (flagCost n h + wordCost n + 1) := by
  obtain ⟨fs,hf,member⟩ := List.mem_flatMap.mp hr
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp member
  have flag := DyadicRestriction.mask_cost (u:=wordCost n) fs
    (fun f hmem => ConjunctionSampler.sampler_hasCircuitSize (d:=4) (history_subset hf hmem))
  rw [history_length hf] at flag
  obtain ⟨c,hc,ec⟩ := flag
  obtain ⟨d,hd,ed⟩ := ConjunctionSampler.sampler_hasCircuitSize (d:=4) hv
  change c.size ≤ flagCost n h at hc
  change d.size ≤ wordCost n at hd
  constructor
  · refine ⟨c.negate,by rw [Circuit.size_negate]; omega,fun x => ?_⟩
    rw [Circuit.eval_negate,ec]
    change (!star fs _) = ((pinRow fs v _).isNone)
    cases he : star fs (assignmentIndex x) <;> simp [pinRow,he]
  · refine ⟨c.andCircuit d, by rw [Circuit.size_andCircuit]; omega,fun x => ?_⟩
    simp only [Circuit.eval_andCircuit,ec,ed,decodeTruthTable,pinRow]
    cases star fs (assignmentIndex x) <;> simp

/-- The two constant anchors can be adjoined to the sampling population
without assigning their extra occurrences to the 16-wise base law. -/
def bases (n : Nat) : List (Assignment (2^n)) :=
  (fun _=>false) :: (fun _=>true) :: bits n

theorem base_price {n : Nat} {b : Assignment (2^n)} (hb : b∈bases n) :
    HasCircuitSize (decodeTruthTable b) (wordCost n) := by
  rcases List.mem_cons.mp hb with rfl|h
  · exact ⟨Circuit.constant false,by simp [Circuit.constant,Circuit.size,wordCost],fun _=>rfl⟩
  rcases List.mem_cons.mp h with rfl|h
  · exact ⟨Circuit.constant true,by simp [Circuit.constant,Circuit.size,wordCost],fun _=>rfl⟩
  · exact ConjunctionSampler.sampler_hasCircuitSize (d:=4) h

theorem overlay_cons (r : RowRestriction w) (rs : List (RowRestriction w)) (b : Assignment w) :
    HereditaryMenu.overlay (r::rs) b = fillRound r (HereditaryMenu.overlay rs b) := by
  funext i
  cases h : r i <;> simp [HereditaryMenu.overlay,fillRound,h]

def roundCost (n h : Nat) := 2*flagCost n h + wordCost n + 4

/-- Every ordered list of masks, including repeated or conflicting masks,
has a priced gate implementation under the same earliest-wins semantics
as the hereditary menu used in the reduction. -/
theorem overlay_price {n h : Nat} {b : Assignment (2^n)} (hb : b∈bases n)
    (rs : List (RowRestriction (2^n))) (hr : rs ⊆ masks (bits n) h) :
    HasCircuitSize (decodeTruthTable (HereditaryMenu.overlay rs b))
      (wordCost n + rs.length*roundCost n h) := by
  induction rs with
  | nil => change HasCircuitSize (decodeTruthTable b) (wordCost n+0*roundCost n h)
           simpa using base_price hb
  | cons r rs ih =>
    obtain ⟨f,one⟩ := mask_price r (hr (.head _))
    have prior := ih (fun _ hx => hr (.tail _ hx))
    have hh := fillRound_hasCircuitSize r _ f one prior
    rw [overlay_cons]
    suffices eqn : wordCost n + rs.length*roundCost n h +
        ((flagCost n h+1)+(flagCost n h+wordCost n+1)+2) =
        wordCost n+(r::rs).length*roundCost n h by simpa only [eqn] using hh
    simp only [roundCost,List.length_cons,Nat.succ_mul]
    omega

/-- Concrete polynomial bound, with fixed flag count h and menu depth D. -/
theorem polynomial_budget (n h D : Nat) :
    wordCost n + D*roundCost n h ≤ (209+D*(215+420*h))*(n+1)^4 := by
  let W := (n+1)^4
  have one : 1≤W := Nat.pow_pos (Nat.zero_lt_succ n)
  have basePower := Nat.pow_le_pow_left (by omega : 2*n+1 ≤ 2*(n+1)) 4
  rw [Nat.mul_pow] at basePower
  change (2*n+1)^4 ≤ 16*W at basePower
  have wc : wordCost n ≤ 209*W := by unfold wordCost; omega
  have hcost : h*(wordCost n+1) ≤ h*(210*W) :=
    Nat.mul_le_mul_left h (by omega)
  have fcost : flagCost n h ≤ (1+210*h)*W := by
    have eqn : h*(210*W)=210*h*W := by ac_rfl
    rw [eqn] at hcost
    unfold flagCost
    rw [Nat.add_mul,Nat.one_mul]; omega
  have rc : roundCost n h ≤ (215+420*h)*W := by
    unfold roundCost
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at fcost ⊢
    omega
  have mult := Nat.mul_le_mul_left D rc
  change wordCost n + D*roundCost n h ≤ (209+D*(215+420*h))*W
  rw [Nat.add_mul,Nat.mul_assoc]
  exact Nat.add_le_add wc mult

/-- Every witness in a restricted hereditary menu extends to an actual
full table of this cost. Any sublibrary or multiset of the priced seeds
is allowed: selecting a short representative empirical library is a
separate probabilistic step. -/
theorem menu_word {n h D : Nat} (lib : List (RowRestriction (2^n)))
    (sample : List (Assignment (2^n))) (maskSub : lib ⊆ masks (bits n) h)
    (baseSub : sample ⊆ bases n) {U : Fin (2^n) → Prop} {word : Subtype U → Bool}
    (hw : HereditaryMenu.InMenu lib sample D U word) :
    ∃ full : Assignment (2^n),
      HasCircuitSize (decodeTruthTable full) ((209+D*(215+420*h))*(n+1)^4) ∧
      ∀ i : Subtype U, word i = full i.val := by
  obtain ⟨b,hb,rs,hs,len,agree⟩ := hw
  refine ⟨HereditaryMenu.overlay rs b, ?_, agree⟩
  apply hasCircuitSize_mono _ (overlay_price (baseSub hb) rs (fun i hi => maskSub (hs hi)))
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _) (polynomial_budget n h D)

end PnpResearch.HereditarySampler
