import PnpResearch.PhysicalAnchorBound
import PnpResearch.GapMCSP
import PnpResearch.BinaryBasisCatalog
import PnpResearch.Encoding
import PnpResearch.PairPacking

namespace PnpResearch.AnchorProjection

open GroupForest

private theorem log_mono {a b : Nat} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases hz : a=0
  · simp [hz]
  · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le hz) h)

private theorem sq_mono {x y : Nat} (xy : x ≤ y) : x*x ≤ y*y := Nat.mul_le_mul xy xy

/-- Transfer the finite estimate to every unannotated full-binary gate
schedule, including circuits with constants, useless gates and arbitrary
reuse. Output selection and the accepting predicate can be arbitrary
subject to having one Boolean output. -/
theorem finite_anchor_budget (d : CutSchedule w) (one : selectors d = 1)
    (accept : List Bool → Prop) (first : Fin L) (base : Fin L → Assignment w)
    (varies : ∀ j, ∃ i k, base i j ≠ base k j) (yes : ∀ i, accept (d.observe (base i)).2)
    (cat : List (Assignment w)) (covers : ∀ x, accept (d.observe x).2 → x ∈ cat)
    (cap : cat.length.log2 ≤ H) (budget : L*cat.length.log2 ≤ 2*H) :
    let deficit := 2*w-PinMatchingAudit.gates d
    deficit*deficit ≤ 100*w*(H+1) := by
  obtain ⟨net,tr,sz,eq⟩ := NormalizeBinaryDAG.normalized_trimmed d
  have agree x := (net.core_eval x).trans (eq x)
  have limit := net.selector_bound (base first)
  rw [eq,output_length,one] at limit
  let pred (bs : List Bool) := accept (net.decode bs)
  have anchors i : pred (net.core.observe (base i)).2 := by simpa only [pred,agree] using yes i
  have cover (x : Assignment w) (h : pred (net.core.observe x).2) : x ∈ cat := by
    apply covers; simpa only [pred,agree] using h
  by_cases live : selectors net.core = 1
  · let c : Anchored w H L := ⟨net.core,live,net.core_essential,net.core_trimmed tr,
      pred,first,base,varies,anchors,cat,cover,cap,budget⟩
    have h := two_anchor_of_lowering physical_lowering c
    change (2*w-(internalUses net.core).length)*(2*w-(internalUses net.core).length) ≤ _ at h
    rw [net.core_size] at h
    exact Nat.le_trans (sq_mono (Nat.sub_le_sub_left sz _)) h
  · have empty (x : Assignment w) : (net.core.observe x).2 = [] := List.length_eq_zero_iff.mp (by
      rw [output_length]; omega)
    have h := anchors first
    rw [empty] at h
    have small := full_catalog cat fun x => cover x (by rw [empty]; exact h)
    have t : 2*w-PinMatchingAudit.gates d ≤ 2*(H+1) := by omega
    have b := Nat.mul_le_mul (Nat.sub_le (2*w) (PinMatchingAudit.gates d)) t
    exact Nat.le_trans b (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega))


/-- On every coordinate some two accepted menu words disagree. Different
coordinates can use different pairs. The list and catalog may repeat words. -/
theorem varying_list_finite (d : CutSchedule w) (one : selectors d = 1)
    (accept : List Bool → Prop) (base : Fin L → Assignment w) (nonempty : 0 < L)
    (varies : ∀ j, ∃ i k, base i j ≠ base k j) (yes : ∀ i, accept (d.observe (base i)).2)
    (cat : List (Assignment w)) (covers : ∀ x, accept (d.observe x).2 → x ∈ cat)
    (cap : cat.length.log2 ≤ h) :
    let deficit := 2*w-PinMatchingAudit.gates d
    deficit*deficit ≤ 100*w*(L*h+1) := by
  have catalogCap := Nat.mul_le_mul_left L cap
  have widthCap := Nat.mul_le_mul_right h (show 1 ≤ L by omega)
  exact finite_anchor_budget d one accept ⟨0,nonempty⟩ base varies yes cat covers
    (Nat.le_trans cap (by simpa using widthCap)) (by omega)

/-- A complementary pair needs the smaller budget H itself. -/
theorem two_anchor_finite (d : CutSchedule w) (one : selectors d = 1)
    (accept : List Bool → Prop) (base : Fin 2 → Assignment w)
    (comp : ∀ i, base 1 i = !base 0 i) (yes : ∀ i, accept (d.observe (base i)).2)
    (cat : List (Assignment w)) (covers : ∀ x, accept (d.observe x).2 → x ∈ cat)
    (cap : cat.length.log2 ≤ H) :
    let deficit := 2*w-PinMatchingAudit.gates d
    deficit*deficit ≤ 100*w*(H+1) := by
  apply finite_anchor_budget d one accept 0 base _ yes cat covers cap (Nat.mul_le_mul_left _ cap)
  intro j
  exact ⟨1,0,by rw [comp]; cases base 0 j <;> decide⟩

/-- Exact finite OPS application, with the project's inclusive bound on
the size of a YES witness and strict bound defining a NO. -/
theorem strict_gap_finite (n t a : Nat) (fits : 1 ≤ a) (d : CutSchedule (2^n)) (one : selectors d = 1)
    (accept : List Bool → Prop)
    (yes : ∀ f : BoolFunction n, GapYes a f → accept (d.observe (encodeTruthTable f)).2)
    (sound : ∀ x, accept (d.observe x).2 → circuitComplexity (decodeTruthTable x) ≤ t)
    :
    let deficit := 2*(2^n)-PinMatchingAudit.gates d
    deficit*deficit ≤ 100*(2^n)*((circuitCountBound n t).log2+1) := by
  let bit (i : Fin 2) := decide (i=1)
  let base (i : Fin 2) := encodeTruthTable (fun _ : Assignment n => bit i)
  have small (i : Fin 2) : GapYes a (fun _ : Assignment n => bit i) :=
    circuitComplexity_le_iff.mpr ⟨Circuit.constant (bit i),fits,Circuit.eval_constant _⟩
  let cat := (smallFunctions n t).map encodeTruthTable
  apply two_anchor_finite d one accept base (fun _ => rfl) (fun i => yes _ (small i)) cat
  · intro x accepted
    exact List.mem_map.mpr ⟨decodeTruthTable x,mem_smallFunctions
      (circuitComplexity_le_iff.mp (sound x accepted)),encode_decode_truthTable _⟩
  · apply log_mono
    simpa [cat] using smallFunctions_length_le n t

/-- Full-binary inner basis and full-binary outer basis. A strict NO
means that there is no inner binary program of at most t gates. -/
theorem binary_gap_finite (n t a : Nat) (positive : 0 < n) (fits : 1 ≤ a)
    (d : CutSchedule (2^n)) (one : selectors d = 1) (accept : List Bool → Prop)
    (yes : ∀ f : BoolFunction n, BinaryBasisCatalog.Fits f a → accept (d.observe (encodeTruthTable f)).2)
    (sound : ∀ x, accept (d.observe x).2 → BinaryBasisCatalog.Fits (decodeTruthTable x) t) :
    let deficit := 2*(2^n)-PinMatchingAudit.gates d
    deficit*deficit ≤ 100*(2^n)*((circuitCountBound n t).log2+1) := by
  let bit (i : Fin 2) := decide (i=1)
  let base (i : Fin 2) := encodeTruthTable (fun _ : Assignment n => bit i)
  have small (i : Fin 2) : BinaryBasisCatalog.Fits (fun _ : Assignment n => bit i) a :=
    ⟨.gate (fun _ _ => bit i) ⟨0,positive⟩ ⟨0,positive⟩ false (.outputs [0]),fits,fun _ => rfl⟩
  let cat := (BinaryBasisCatalog.catalog n t).map encodeTruthTable
  apply two_anchor_finite d one accept base (fun _ => rfl) (fun i => yes _ (small i)) cat
  · intro x accepted
    exact List.mem_map.mpr ⟨decodeTruthTable x,BinaryBasisCatalog.covers (sound x accepted),encode_decode_truthTable _⟩
  · apply log_mono
    simpa [cat] using BinaryBasisCatalog.size_bound n t

private theorem log_count (n t : Nat) (lt : t ≤ 2^n) :
    (circuitCountBound n t).log2 + 1 ≤ 9*(n+1)*(t+1) := by
  let w := n+t+2
  have nsmall := Nat.lt_two_pow_self (n := n)
  have p := Nat.two_pow_pos n
  have width : w ≤ 2^(n+2) := by simp only [Nat.pow_add]; dsimp [w]; omega
  have tsmall : t+1 ≤ 2^(n+2) := by simp only [Nat.pow_add]; omega
  let k := 2*(n+2)+4
  have head : (t+1)*w ≤ 2^k := calc
    _ ≤ 2^(n+2)*2^(n+2) := Nat.mul_le_mul tsmall width
    _ ≤ 2^k := by rw [← Nat.pow_add]; apply Nat.pow_le_pow_right (by decide); dsimp [k]; omega
  have body : 16*w^2 ≤ 2^k := calc
    _ ≤ 16*(2^(n+2))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left width 2)
    _ = 2^k := by
      change 2^4 * (2^(n+2))^2 = 2^(2*(n+2)+4)
      rw [← Nat.pow_mul,← Nat.pow_add]
      congr 1
      omega
  have bound : circuitCountBound n t ≤ 2^(k*(t+1)) := calc
    _ ≤ 2^k*(2^k)^t := Nat.mul_le_mul head (Nat.pow_le_pow_left body t)
    _ = _ := by rw [← Nat.pow_mul,← Nat.pow_add,Nat.mul_add,Nat.mul_one,Nat.add_comm k]
  have logged := log_mono bound
  rw [Nat.log2_two_pow] at logged
  have h := Nat.mul_le_mul_right (t+1) (show k+1 ≤ 9*(n+1) by dsimp [k]; omega)
  rw [Nat.add_mul,Nat.one_mul] at h
  omega

private theorem growth (C k : Nat) (pos : 0 < k) :
    ∃ n₀, ∀ n ≥ n₀, C*(n+1) ≤ 2^(n/k) := by
  refine ⟨(2*(C*k+8))*k,fun n large => ?_⟩
  let m := n/k
  have high : 2*(C*k+8) ≤ m := (Nat.le_div_iff_mul_le pos).mpr large
  have next : n < (m+1)*k := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self m)
  have first : C*k ≤ 2^(m/2) := by have := Nat.lt_two_pow_self (n := m/2); omega
  have rem : m+1 ≤ 2^(m/2) := by have := eight_blocks (m/2) (by omega); omega
  calc
    C*(n+1) ≤ C*((m+1)*k) := Nat.mul_le_mul_left _ (by omega)
    _ = (C*k)*(m+1) := by ac_rfl
    _ ≤ 2^(m/2)*2^(m/2) := Nat.mul_le_mul first rem
    _ ≤ _ := by rw [← Nat.pow_add]; apply Nat.pow_le_pow_right (by decide); omega

theorem eventual_deficit (k q : Nat) (kpos : 0 < k) :
    ∃ n₀, ∀ n ≥ n₀, ∀ t ≤ 2^(n-n/k), ∀ D : Nat,
    D*D ≤ 100*(2^n)*((circuitCountBound n t).log2+1) → D*q ≤ 2^n := by
  let C := 1800*(q*q)
  obtain ⟨n₀,cheap⟩ := growth C k kpos
  refine ⟨n₀,fun n large t small D bound => ?_⟩
  let N := 2^n
  let H := (circuitCountBound n t).log2
  have frac := Nat.div_le_self n k
  have top : 2^(n-n/k) ≤ N := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have logged := log_count n t (Nat.le_trans small top)
  have lim : t+1 ≤ 2*2^(n-n/k) := by have := Nat.two_pow_pos (n-n/k); omega
  have fee : 100*(q*q)*(H+1) ≤ N := calc
    _ ≤ 100*(q*q)*(9*(n+1)*(t+1)) := Nat.mul_le_mul_left _ logged
    _ ≤ 100*(q*q)*(9*(n+1)*(2*2^(n-n/k))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lim)
    _ = (C*(n+1))*2^(n-n/k) := by dsimp [C]; rw [show 1800 = 100*9*2 by decide]; ac_rfl
    _ ≤ 2^(n/k)*2^(n-n/k) := Nat.mul_le_mul_right _ (cheap n large)
    _ = N := by rw [← Nat.pow_add,Nat.add_sub_of_le frac]
  change D*D ≤ 100*N*(H+1) at bound
  have square : (D*q)*(D*q) ≤ N*N := calc
    _ = D*D*(q*q) := by ac_rfl
    _ ≤ (100*N*(H+1))*(q*q) := Nat.mul_le_mul_right _ bound
    _ = N*(100*(q*q)*(H+1)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ fee
  apply Nat.le_of_not_gt
  exact fun h => (Nat.not_lt_of_ge square) (Nat.mul_lt_mul_of_lt_of_lt h h)

/-- The unrestricted two-anchor asymptotic lower bound, in integer
quantifiers. Every fixed exponent below one fits some fixed k, and q
gives any desired inverse-integer tolerance on gates per row. -/
theorem strict_gap_eventually (k q : Nat) (kpos : 0 < k) :
    ∃ n₀, ∀ n ≥ n₀, ∀ t ≤ 2^(n-n/k), ∀ a, 1 ≤ a →
    ∀ d : CutSchedule (2^n), selectors d = 1 → ∀ accept : List Bool → Prop,
      (∀ f : BoolFunction n, GapYes a f → accept (d.observe (encodeTruthTable f)).2) →
      (∀ x, accept (d.observe x).2 → circuitComplexity (decodeTruthTable x) ≤ t) →
      (2*(2^n)-PinMatchingAudit.gates d)*q ≤ 2^n := by
  obtain ⟨cut,estimate⟩ := eventual_deficit k q kpos
  exact ⟨cut,fun n big t small a fits d one accept yes sound => estimate n big t small _
    (strict_gap_finite n t a fits d one accept yes sound)⟩

/-- A YES-complete binary tester with larger deficit accepts an actual strict NO. -/
theorem accepted_strict_no (n t a : Nat) (positive : 0 < n) (fits : 1 ≤ a)
    (d : CutSchedule (2^n)) (one : selectors d = 1) (accept : List Bool → Prop)
    (yes : ∀ f : BoolFunction n, BinaryBasisCatalog.Fits f a → accept (d.observe (encodeTruthTable f)).2)
    (deficit : let D := 2*(2^n)-PinMatchingAudit.gates d
      100*(2^n)*((circuitCountBound n t).log2+1) < D*D) :
    ∃ x, accept (d.observe x).2 ∧ ¬ BinaryBasisCatalog.Fits (decodeTruthTable x) t := by
  apply Classical.byContradiction
  intro none
  have sound x (pass : accept (d.observe x).2) : BinaryBasisCatalog.Fits (decodeTruthTable x) t :=
    Classical.byContradiction (fun h => none ⟨x,pass,h⟩)
  exact Nat.not_lt_of_ge (binary_gap_finite n t a positive fits d one accept yes sound) deficit

/-- The same unrestricted all-length lower bound with all sixteen gates
also available to the inner circuits at both thresholds. -/
theorem binary_gap_eventually (k q : Nat) (kpos : 0 < k) :
    ∃ n₀, ∀ n ≥ n₀, ∀ t ≤ 2^(n-n/k), ∀ a, 1 ≤ a →
    ∀ d : CutSchedule (2^n), selectors d = 1 → ∀ accept : List Bool → Prop,
      (∀ f : BoolFunction n, BinaryBasisCatalog.Fits f a → accept (d.observe (encodeTruthTable f)).2) →
      (∀ x, accept (d.observe x).2 → BinaryBasisCatalog.Fits (decodeTruthTable x) t) →
      (2*(2^n)-PinMatchingAudit.gates d)*q ≤ 2^n := by
  obtain ⟨cut,estimate⟩ := eventual_deficit k q kpos
  exact ⟨cut+1,fun n big t small a fits d one accept yes sound => estimate n (by omega) t small _
    (binary_gap_finite n t a (by omega) fits d one accept yes sound)⟩

end PnpResearch.AnchorProjection
