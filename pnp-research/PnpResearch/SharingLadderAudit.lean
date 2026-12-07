import PnpResearch.CandidateAFromTal
import PnpResearch.PrincipalFreezing
import PnpResearch.KaratsubaSampler

/-! Physical bounded-sharing lower bounds. The error exponent and the sharing
allowance are independent parameters here. All sampling is over finite lists
with multiplicities. -/

namespace PnpResearch.SharingLadderAudit

open RestrictionIteration

private theorem room_of_live {n r e m H live cutoff rows : Nat}
    (scale : r + 2*n + 1 ≤ e) (rounds : m ≤ n) (nonempty : 0 < H)
    (budget : cutoff + 1 ≤ rows) (average : H*rows ≤ live) :
    H*cutoff*2^e + 2^r*(H*m)*2^n < live*2^e := by
  have step : m ≤ 2^n := Nat.le_trans rounds (Nat.le_of_lt Nat.lt_two_pow_self)
  have loss : 2^r*m*2^n < 2^e := calc
    _ ≤ 2^r*2^n*2^n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ step)
    _ = 2^(r+n+n) := by simp only [Nat.pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)
  calc
    _ = H*(cutoff*2^e + 2^r*m*2^n) := by rw [Nat.mul_add]; ac_rfl
    _ < H*((cutoff+1)*2^e) := Nat.mul_lt_mul_of_pos_left (by rw [Nat.add_one_mul]; omega) nonempty
    _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_left H budget) average)

/-- All models of the filled table must have a genuine inner circuit at the
stated price. In particular, the restriction bits for successive rounds are
separate draws, and the tree is simplified before its actual transcript is picked. -/
private theorem run_rounds {n a b countExp m h e k u rows : Nat}
    (D : Circuit (2^n)) (bits : List (Assignment (2^n)))
    (depth leaves : Nat → Nat)
    (choose : Nat → RowRestriction (2^n) → RestrictionTree (2^n) → RestrictionTree (2^n))
    (law : OneRound (DyadicRestriction.rounds bits h) (uniformFillings (2^n))
      fillRound choose depth leaves m 1 (2^e))
    (fair : KwiseUnbiased k bits) (nonempty : 0 < bits.length) (positive : 0 < k)
    (cost : ∀ x ∈ bits, HasCircuitSize (decodeTruthTable x) u)
    (cheap : let s := 1+h*(u+1); u+m*(s+(s+u+2)+2) ≤ a)
    (scale : D.sharedGateCount + 2*n + 1 ≤ e) (rounds : m ≤ n)
    (live : (2^h)^m * rows ≤ 2^n) (reach : depth m ≤ k)
    (start : 2*(D.size+D.sharedGateCount+1) ≤ leaves 0)
    (space : depth m + leaves m + countExp + 1 ≤ rows)
    (hb : 0 < b) (count : circuitCountBound n (b-1) < 2^countExp) :
    ¬ D.decidesGap a b := by
  let rs := DyadicRestriction.rounds bits h
  let H := histories rs m
  let E : RestrictionExperiment (2^n) (List (RowRestriction (2^n))) :=
    ⟨H, freeRows id, fixedRows id, bits, uniformFillings (2^n)⟩
  have pos : 0 < H.length := by
    simpa [H, length_histories] using Nat.pow_pos (DyadicRestriction.rounds_pos nonempty h) (n := m)
  have marginal : MarginalsAgree (depth m) E.fillers E.reference := by
    intro pins nd len
    rw [show E.fillers = bits from rfl, show E.reference = uniformFillings (2^n) from rfl,
      ←uniformFillings_kwise _ _ pins nd len, ←fair pins nd (Nat.le_trans len reach)]
    ac_rfl
  have avg : H.length * rows ≤ (H.map (fun v => (freeRows id v).length)).sum := by
    apply Nat.le_of_mul_le_mul_right (hc := Nat.pow_pos (Nat.two_pow_pos h) (n := m))
    have eq := sum_freeRows_histories rs id m 1 (2^h)
      (fun i => by simpa using DyadicRestriction.regular fair positive h i)
    simp only [Nat.one_pow, Nat.mul_one] at eq
    rw [show (H.map (fun v => (freeRows id v).length)).sum * (2^h)^m = _ from eq]
    calc
      _ = H.length * ((2^h)^m * rows) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ live
  apply E.refutes_gap (K := countExp) (depth := depth m) (leaves := leaves m)
    (scale := 2^e) (error := m) D hb (fun r _ => freeRows_nodup id r) ?_ marginal nonempty
    (by simp [E, uniformFillings, Nat.two_pow_pos]) ?_ count (room_of_live scale rounds pos space avg)
  · intro v hv x hx
    have hc := fillAt_hasCircuitSize id v x
      (fun r hr => DyadicRestriction.round_cost cost h r (history_subset hv hr)) (cost x hx)
    rw [fillAt_eq_fillRows, history_length hv] at hc
    exact circuitComplexity_le_iff.mpr (hasCircuitSize_mono cheap hc)
  · intro f _ hf
    have cap : (RestrictionTree.leaf f).maxLeaves ≤ leaves 0 := Nat.le_trans hf start
    let trees := treeAt choose (.leaf f)
    refine ⟨trees, ?_, ?_⟩
    · intro v hv
      obtain ⟨hd, hl, sound⟩ := iterate_sound law (.leaf f) (Nat.zero_le _) cap (Nat.le_refl m) hv
      refine ⟨hd, hl, fun x b hv => ?_⟩
      have eq := sound x b hv
      change some (f.eval (fillAt (fun r => fillRound (id r)) v x)) = some b at eq
      rw [fillAt_eq_fillRows] at eq
      exact Option.some.inj eq
    · have he := iterate_error law (.leaf f) (Nat.zero_le _) cap (Nat.le_refl m)
      simpa [E, H, trees, RestrictionExperiment.failureCount, failures, RestrictionTree.eval,
        Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using he

/-- The project's exact finite expected-shrinkage premise supplies the
one-round estimate before choosing any resources or sharing cap. -/
theorem low_error (tal : TalDyadicExpectedShrinkage) : LowErrorFormulaShrinkage :=
  lowErrorFormulaShrinkage_of_boundedRead
    (RestrictionBlockShrinkage.bounded_read_of_small_block_mean (smallBlockMean_of_tal tal))

theorem make_rounds {w h e L k m A J : Nat} (s : Nat → Nat)
    (hw : 0 < w) (hh : 0 < h) (he : 0 < e)
    (source : ∀ (w h e L s k : Nat), 0 < w → 0 < h → 0 < e → (2^h)^2 ≤ s →
      s * 2^e ≤ 2^L → ∀ T : RestrictionTree w, T.maxLeaves ≤ s →
      T.depth + J*(2^h)^6*L ≤ k →
      ∀ rs : List (RowRestriction w), 0 < rs.length → DyadicCylinderLaw h k rs →
      ∃ shrink : RowRestriction w → RestrictionTree w,
        (∀ r ∈ rs, (shrink r).depth ≤ T.depth + J*(2^h)^6*L ∧
          (shrink r).maxLeaves * (2^h)^2 ≤ A*s ∧
          ∀ x v, (shrink r).eval x = some v → T.eval (fillRound r x) = some v) ∧
        (rs.map (fun r => failures (uniformFillings w) (shrink r))).sum * 2^e ≤
          rs.length * (failures (uniformFillings w) T * 2^e + (uniformFillings w).length))
    (rs : List (RowRestriction w)) (positive : 0 < rs.length) (joint : DyadicCylinderLaw h k rs)
    (budget : ∀ i < m, (2^h)^2 ≤ s i ∧ s i * 2^e ≤ 2^L ∧ A*s i ≤ (2^h)^2 * s (i+1))
    (fit : m*(J*(2^h)^6*L) ≤ k) :
    ∃ choose, OneRound rs (uniformFillings w) fillRound choose (fun i => i*(J*(2^h)^6*L))
      s m 1 (2^e) := by
  classical
  let inc := J*(2^h)^6*L
  have co (i : Nat) (hi : i < m) (T : RestrictionTree w) (dep : T.depth ≤ i*inc) (sz : T.maxLeaves ≤ s i) :
      ∃ shrink : RowRestriction w → RestrictionTree w,
        (∀ r ∈ rs, (shrink r).depth ≤ (i+1)*inc ∧ (shrink r).maxLeaves ≤ s (i+1) ∧
          ∀ x v, (shrink r).eval x = some v → T.eval (fillRound r x) = some v) ∧
        (rs.map (fun r => failures (uniformFillings w) (shrink r))).sum * 2^e ≤
          rs.length * (failures (uniformFillings w) T * 2^e + (uniformFillings w).length) := by
    obtain ⟨floor, logcap, shrinkstep⟩ := budget i hi
    have height : T.depth + inc ≤ (i+1)*inc := by rw [Nat.succ_mul]; omega
    obtain ⟨g, all, err⟩ := source w h e L (s i) k hw hh he floor logcap T sz
      (Nat.le_trans height (Nat.le_trans (Nat.mul_le_mul_right _ hi) fit)) rs positive joint
    refine ⟨g, fun r hr => ?_, err⟩
    obtain ⟨hd, hl, sound⟩ := all r hr
    refine ⟨Nat.le_trans hd height, ?_, sound⟩
    apply Nat.le_of_mul_le_mul_right (hc := Nat.pow_pos (Nat.two_pow_pos h))
    exact Nat.le_trans hl (by rw [Nat.mul_comm (s (i+1))]; exact shrinkstep)
  let choose i r (T : RestrictionTree w) :=
    if fit : i < m ∧ T.depth ≤ i*inc ∧ T.maxLeaves ≤ s i then
      Classical.choose (co i fit.1 T fit.2.1 fit.2.2) r else .failure
  refine ⟨choose, ?_, ?_, ?_⟩
  · intro i hi T hd hs r hr
    have ⟨d,l,_⟩ := (Classical.choose_spec (co i hi T hd hs)).1 r hr
    simpa only [choose, dite_eq_left (show i < m ∧ T.depth ≤ i*inc ∧ T.maxLeaves ≤ s i from ⟨hi,hd,hs⟩)] using And.intro d l
  · intro i hi T hd hs r hr
    simpa only [choose, dite_eq_left (show i < m ∧ T.depth ≤ i*inc ∧ T.maxLeaves ≤ s i from ⟨hi,hd,hs⟩)] using
      ((Classical.choose_spec (co i hi T hd hs)).1 r hr).2.2
  · intro i hi T hd hs
    simpa only [choose, dite_eq_left (show i < m ∧ T.depth ≤ i*inc ∧ T.maxLeaves ≤ s i from ⟨hi,hd,hs⟩), Nat.one_mul] using
      (Classical.choose_spec (co i hi T hd hs)).2

/-- A hardwired row-sampler interface. Only exact joint row marginals and the
price of each possible truth table enter. The seed length need not be small. -/
def PricedBits (n k u : Nat) : Prop :=
  ∃ bits : List (Assignment (2^n)), 0 < bits.length ∧ KwiseUnbiased k bits ∧
    ∀ x ∈ bits, HasCircuitSize (decodeTruthTable x) u

theorem raw_budget {u h m n : Nat} (hu : 0 < u) (hm : m ≤ n) :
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
    _ = _ := by rw [show (4*h+10)*(n+1)*u = (n+1)*((4*h+10)*u) by ac_rfl,
                       Nat.succ_mul n ((4*h+10)*u)]; exact Nat.add_comm ..

/-- For every large width, and a variable fork count r, it suffices to have
a cheap exact source of order O(n(n+r)). This includes odd widths. The
arithmetic hypothesis on k only pays for coordinates on one successful path. -/
theorem seedSharing_of_priced_bits (tal : TalDyadicExpectedShrinkage) (c : Nat) :
    ∃ C cutoff : Nat, 0 < C ∧ ∀ n ≥ cutoff, ∀ r u : Nat,
      let k := C*(n+1)*(n+r+1)
      0 < u → k ≤ seedHigh n → C*(n+1)*u ≤ seedLow n →
      PricedBits n k u → ∀ D : Circuit (2^n), D.operandSharedCount ≤ r →
        D.size^2 ≤ c^2*(2^n)^3 → ¬ D.decidesGap (seedLow n) (seedHigh n) := by
  classical
  obtain ⟨A, J, hA, hJ, source⟩ := low_error tal
  let h := 8*A
  let period := 96*A
  let B := 2*(c+2)*2^(2*period)
  let K := J*(2^h)^6
  let C := 4*h+10 + K*(B+8)
  obtain ⟨cutoff, resources⟩ := seed_eventually_restriction_budgets B 0
  refine ⟨C, max cutoff period, by dsimp [C]; omega, ?_⟩
  intro n hn r u k hu cheapDepth cheapSampler bits D forks sz
  have hp : 0 < period := Nat.mul_pos (by decide) hA
  obtain ⟨nlarge, nperiod⟩ := Nat.max_le.mp hn
  obtain ⟨wide, _, room⟩ := resources n nlarge
  simp only [Nat.pow_zero, Nat.mul_one] at room
  let j := n / period
  let n₀ := period*j
  let m := 8*j
  have hj : 0 < j := (Nat.le_div_iff_mul_le hp).mpr (by simpa using nperiod)
  have n₀le : n₀ ≤ n := by simpa [n₀,j,Nat.mul_comm] using Nat.div_mul_le_self n period
  have next : n < n₀+period := by
    have := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self j)
    simpa only [Nat.succ_mul, n₀, Nat.mul_comm j period] using this
  have Bpos : 0 < B := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  obtain ⟨mle, liveSmall, first, last, each⟩ := seed_dyadic_schedule hA hj Bpos
    (Nat.le_of_lt (Nat.lt_two_pow_self (n := A)))
  change m ≤ n₀ at mle
  change (2^h)^m * 2^(n₀/3) = 2^n₀ at liveSmall
  let s := dyadicLeafBudget A j B
  change s 0 = B*2^(3*n₀/2) at first
  change s m = B*2^(n₀/4) at last
  have live : (2^h)^m * 2^(n/3) ≤ 2^n := by
    rw [← Nat.pow_mul, ← Nat.pow_add] at liveSmall ⊢
    have eq := (Nat.pow_right_inj (by decide : 1 < 2)).mp liveSmall
    apply Nat.pow_le_pow_right (by decide)
    dsimp [n₀,period] at eq n₀le ⊢
    omega
  let D' := D.trimAtOutput
  obtain ⟨smaller, fewer⟩ := D.trimAtOutput_budgets
  have rbound := Nat.le_trans fewer forks
  have rcheap : r ≤ k := by
    have mulpos : 0 < C*(n+1) := Nat.mul_pos (by dsimp [C]; omega) (by omega)
    have := Nat.le_mul_of_pos_left (n+r+1) mulpos
    omega
  have rN : r ≤ 2^((3*n+1)/2) := by
    have sq := Nat.sqrt_le n
    have sqbig := Nat.le_mul_self n.sqrt
    apply Nat.le_trans (Nat.le_trans rcheap cheapDepth)
    apply Nat.pow_le_pow_right (by decide)
    omega
  have sN : D'.size ≤ c * 2^((3*n+1)/2) := by
    apply Nat.le_trans smaller
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [Nat.mul_pow, ← Nat.pow_mul]
    apply Nat.le_trans sz
    apply Nat.mul_le_mul_left
    rw [← Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    omega
  have start : 2*(D'.size+D'.sharedGateCount+1) ≤ s 0 := by
    rw [first]
    have pad : 2^((3*n+1)/2) ≤ 2^(2*period)*2^(3*n₀/2) := by
      rw [← Nat.pow_add]
      apply Nat.pow_le_pow_right (by decide)
      omega
    have one := Nat.two_pow_pos ((3*n+1)/2)
    calc
      _ ≤ 2*((c+2)*2^((3*n+1)/2)) := by rw [Nat.add_mul]; change D'.sharedGateCount ≤ r at rbound; omega
      _ ≤ 2*((c+2)*(2^(2*period)*2^(3*n₀/2))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ pad)
      _ = _ := by dsimp [B]; ac_rfl
  let e := r+2*n+1
  let L := B+2*n+e
  have incfit : m*(K*L) ≤ k := by
    have lhs : L ≤ (B+8)*(n+r+1) := by
      have := Nat.le_mul_of_pos_right B (show 0 < n+r+1 by omega)
      dsimp [L,e]
      rw [Nat.add_mul]
      omega
    calc
      _ ≤ (n+1)*(K*((B+8)*(n+r+1))) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ lhs)
      _ = (K*(B+8))*(n+1)*(n+r+1) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
  have density : (2^h)^2 = 2^(16*A) := by rw [← Nat.pow_mul]; dsimp [h]; congr 1; omega
  have budget (i : Nat) (hi : i < m) :
      (2^h)^2 ≤ s i ∧ s i * 2^e ≤ 2^L ∧ A*s i ≤ (2^h)^2 * s (i+1) := by
    refine ⟨density ▸ (each i hi).1, ?_, density ▸ (each i hi).2⟩
    have si := Nat.le_trans (dyadicLeafBudget_le_initial A j B i) (Nat.le_of_eq first)
    have small : s i ≤ 2^B * 2^(2*n) := Nat.le_trans si (Nat.mul_le_mul
      (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) (by omega)))
    simpa only [L, Nat.pow_add] using Nat.mul_le_mul_right (2^e) small
  obtain ⟨xs, nx, fair, price⟩ := bits
  let rs := DyadicRestriction.rounds xs h
  obtain ⟨choose, law⟩ := make_rounds s (Nat.two_pow_pos n) (Nat.mul_pos (by decide) hA)
    (show 0 < e by dsimp [e]; omega) source rs (DyadicRestriction.rounds_pos nx h)
    (DyadicRestriction.cylinder_law fair h) budget incfit
  have kpos : 0 < k := Nat.mul_pos (Nat.mul_pos (by dsimp [C]; omega) (by omega)) (by omega)
  have cheap := Nat.le_trans (raw_budget (h := h) hu (Nat.le_trans mle n₀le))
    (Nat.le_trans (Nat.mul_le_mul_right u (Nat.mul_le_mul_right (n+1) (Nat.le_add_right ..))) cheapSampler)
  have positive : 0 < seedHigh n := Nat.two_pow_pos _
  have hsq : seedHigh n ≤ (seedHigh n)^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ positive
  have paid : m*(K*L) + s m + (seedHigh n)^2 + 1 ≤ 2^(n/3) := by
    rw [last]
    have := Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by decide : 0 < 2) (show n₀/4 ≤ n/4 by omega))
    omega
  change D'.sharedGateCount ≤ r at rbound
  have hard := run_rounds D' xs _ s choose law fair nx kpos price cheap
    (show D'.sharedGateCount+2*n+1 ≤ e by dsimp [e]; omega) (Nat.le_trans mle n₀le) live
    incfit start paid positive (seed_circuit_count_lt wide)
  simpa only [D', Circuit.decidesGap, Circuit.eval_trimAtOutput] using hard

/-- Every hash polynomial of degree below k on GF(2^m) (with `m = 2 * 3^r ∈ [n, 3n)`)
can be hardwired using `O(k n^{log₂ 3}) ≤ 1910 * k * (n + 1)^2` gates, and its output bit
has `k` exact uniform marginals. Discharged constructively by `KaratsubaSampler`. -/
def QuadraticAddressSampler : Prop :=
  ∃ F : Nat, 0 < F ∧ ∀ n k, 0 < n → 0 < k → k ≤ 2^n →
    PricedBits n k (F*k*(n+1)^2)

theorem quadraticAddressSampler : QuadraticAddressSampler :=
  ⟨1910, by decide, fun n k hn hk _ =>
    ⟨KaratsubaSampler.sampler n k,
      KaratsubaSampler.sampler_length_pos n k,
      KaratsubaSampler.sampler_kwise n k,
      fun _ hx => hasCircuitSize_mono (KaratsubaSampler.karatsubaBudget_le_sq hn hk)
        (KaratsubaSampler.sampler_hasCircuitSize hx)⟩⟩

private theorem extension_cost (G : Nat) : ∃ cutoff, ∀ n ≥ cutoff,
    G*(n+1)^4*(n+seedHigh n/n^6+1) ≤ seedLow n := by
  obtain ⟨cutoff, poly⟩ := seed_eventually_polynomial_cheap (20*G) 6
  refine ⟨max cutoff (320*G+1), ?_⟩
  intro n hn
  obtain ⟨h₀, large⟩ := Nat.max_le.mp hn
  have pos : 0 < n := by omega
  let r := seedHigh n / n^6
  let b := seedHigh n
  have base : (20*G)*(n+1)^6 ≤ b := Nat.le_trans (poly n h₀) (Nat.div_le_self ..)
  have rat : r*n^6 ≤ b := Nat.div_mul_le_self b (n^6)
  have off : 2*(G*(n+1)^4*(n+1)*(10*n)) ≤ b := calc
    _ ≤ 2*(G*(n+1)^4*(n+1)*(10*(n+1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    _ = (20*G)*(n+1)^6 := by rw [show 6=4+1+1 by decide, Nat.pow_add, Nat.pow_add, Nat.pow_one]; simp only [show 20=2*10 by decide]; ac_rfl
    _ ≤ _ := base
  have inc : 2*(G*(n+1)^4*r*(10*n)) ≤ b := calc
    _ ≤ 2*(G*(2*n)^4*r*(10*n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))))
    _ = (320*G)*(n^4*r*n) := by rw [Nat.mul_pow]; simp only [show 320=2*2^4*10 by decide]; ac_rfl
    _ ≤ n*(n^4*r*n) := Nat.mul_le_mul_right _ (by omega)
    _ = r*n^6 := by rw [show 6=4+1+1 by decide, Nat.pow_add, Nat.pow_add, Nat.pow_one]; ac_rfl
    _ ≤ _ := rat
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 10*n)).mpr
  change G*(n+1)^4*(n+r+1)*(10*n) ≤ b
  rw [show n+r+1=(n+1)+r by omega, Nat.mul_add, Nat.add_mul]
  omega

/-- The paper's larger cutoff at every sufficiently large width. Tal and a
model-explicit finite-field sampler are the only external inputs. -/
theorem seedSharing_high_div_sixth (tal : TalDyadicExpectedShrinkage)
    (field : QuadraticAddressSampler) (c : Nat) :
    ∃ cutoff, ∀ n ≥ cutoff, ∀ D : Circuit (2^n),
      D.operandSharedCount ≤ seedHigh n/n^6 → D.size^2 ≤ c^2*(2^n)^3 →
        ¬ D.decidesGap (seedLow n) (seedHigh n) := by
  obtain ⟨C, n₀, hC, transfer⟩ := seedSharing_of_priced_bits tal c
  obtain ⟨F, hF, source⟩ := field
  obtain ⟨n₁, price⟩ := extension_cost (F*C*C)
  refine ⟨max (max n₀ n₁) 1, ?_⟩
  intro n hn
  obtain ⟨early, npos⟩ := Nat.max_le.mp hn
  obtain ⟨h₀, h₁⟩ := Nat.max_le.mp early
  let r := seedHigh n/n^6
  let k := C*(n+1)*(n+r+1)
  let u := F*k*(n+1)^2
  have mult : 0 < C*(n+1) := Nat.mul_pos hC (by omega)
  have kp : 0 < k := Nat.mul_pos mult (Nat.zero_lt_succ _)
  have up : 0 < u := Nat.mul_pos (Nat.mul_pos hF kp) (Nat.pow_pos (by omega))
  have paid : C*(n+1)*u ≤ seedLow n := by
    apply Nat.le_trans _ (price n h₁)
    apply Nat.le_of_eq
    change C*(n+1)*(F*(C*(n+1)*(n+r+1))*(n+1)^2) = (F*C*C)*(n+1)^4*(n+r+1)
    rw [show 4=2+1+1 by decide, Nat.pow_add, Nat.pow_add, Nat.pow_one]; ac_rfl
  have raw : k ≤ u := Nat.le_trans (Nat.le_mul_of_pos_left _ hF)
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega : 0<n+1) (n:=2)))
  have cap : k ≤ seedHigh n := Nat.le_trans raw (Nat.le_trans (Nat.le_mul_of_pos_left _ mult)
    (Nat.le_trans paid (Nat.div_le_self ..)))
  have width : seedHigh n ≤ 2^n := by
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.le_trans (Nat.le_mul_self _) (Nat.sqrt_le n)
  exact transfer n h₀ r u up cap paid (source n k npos kp (Nat.le_trans cap width))

/-- Unconditional form of `seedSharing_high_div_sixth` discharging `QuadraticAddressSampler`
via the formalized Karatsuba `GF(2^{2 * 3^r})` sampler (`KaratsubaSampler`). -/
theorem seedSharing_high_div_sixth_of_tal (tal : TalDyadicExpectedShrinkage) (c : Nat) :
    ∃ cutoff, ∀ n ≥ cutoff, ∀ D : Circuit (2^n),
      D.operandSharedCount ≤ seedHigh n/n^6 → D.size^2 ≤ c^2*(2^n)^3 →
        ¬ D.decidesGap (seedLow n) (seedHigh n) :=
  seedSharing_high_div_sixth tal quadraticAddressSampler c

/-- The cost of freezing the one reached specialization of each group.
Extremely many other specializations can exist without contributing pins. -/
def summaryPins {w : Nat} (ts : List (RestrictionTree w)) : Nat :=
  (ts.map (fun t => t.depth+t.maxLeaves)).sum

theorem joint_read_certificate {w : Nat} (ts : List (RestrictionTree w)) (x : Assignment w) :
    ∃ reads : List (Fin w), reads.length ≤ summaryPins ts ∧
      ∀ z : Assignment w, (∀ i ∈ reads, z i = x i) → ∀ t ∈ ts, t.eval z = t.eval x := by
  induction ts with
  | nil => exact ⟨[],by simp [summaryPins],by simp⟩
  | cons t ts ih =>
    obtain ⟨first, cost, agrees⟩ := t.exists_read_certificate x
    obtain ⟨rest, costs, stable⟩ := ih
    refine ⟨first++rest, ?_, ?_⟩
    · simpa only [List.length_append, summaryPins,List.map_cons,List.sum_cons] using Nat.add_le_add cost costs
    · intro z hz u hu
      rcases List.mem_cons.mp hu with eq | mem
      · subst u; exact agrees z (fun i hi => hz i (List.mem_append_left _ hi))
      · exact stable z (fun i hi => hz i (List.mem_append_right _ hi)) u mem

/-- After pinning, equality of the remaining affine sums suffices because the
contributions outside the live rows agree pointwise. -/
private theorem full_sums {w k : Nat} (col : Fin w → Assignment k)
    (live : List (Fin w)) (nd : live.Nodup) (x y : Assignment w)
    (fixed : ∀ i, i ∉ live → x i = y i)
    (same : columnSum col live x = columnSum col live y) :
    columnSum col (List.finRange w) x = columnSum col (List.finRange w) y := by
  let rest := (List.finRange w).filter (fun i => decide (i ∉ live))
  have mem (i : Fin w) : i ∈ rest ↔ i ∉ live := by simp [rest, List.mem_finRange]
  have distinct : (live++rest).Nodup := List.nodup_append.mpr
    ⟨nd, (List.nodup_finRange _).filter _, fun i hi j hj eq => (mem j).mp hj (eq ▸ hi)⟩
  have perm : (List.finRange w).Perm (live++rest) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) distinct).mpr
    intro i; by_cases hi : i ∈ live <;> simp [List.mem_finRange, mem, hi]
  rw [columnSum_perm col perm, columnSum_perm col perm, columnSum_append, columnSum_append,
    same, columnSum_congr col rest (fun i hi => fixed i ((mem i).mp hi))]

/-- Common finite last step for rung 4 and physical OPS restrictions. The
trees are the ones selected by the actual cheap anchor. Distinct affine
answers are charged by the supplied number of basis measurements. Queries
made off the face continue to see the *original filler* when simulated. -/
theorem physical_summary_affine_collision {n a b k : Nat} (gap : a < b)
    (D : Circuit (2^n)) (free : List (Fin (2^n))) (distinct : free.Nodup)
    (fixed x : Assignment (2^n)) (trees : List (RestrictionTree (2^n)))
    (col : Fin (2^n) → Assignment k)
    (cheap : GapYes a (decodeTruthTable (fillRows free fixed x)))
    (certifies : ∀ z, (∀ t ∈ trees, t.eval z = t.eval x) →
      columnSum col (List.finRange (2^n)) (fillRows free fixed z) =
        columnSum col (List.finRange (2^n)) (fillRows free fixed x) →
      ∀ f ∈ D.principalComputationsAt id (fillRows free fixed x),
        f (fillRows free fixed z) = f (fillRows free fixed x))
    (count : circuitCountBound n (b-1) < 2^(free.length-summaryPins trees-k)) :
    ∃ no : BoolFunction n, GapNo b no ∧
      D.branch (encodeTruthTable no) = D.branch (fillRows free fixed x) ∧ ¬ D.decidesGap a b := by
  let base := fillRows free fixed x
  obtain ⟨reads, cost, stable⟩ := joint_read_certificate trees x
  let live := free.filter (fun i => decide (i ∉ reads))
  have member (i) : i ∈ live ↔ i ∈ free ∧ i ∉ reads := by simp [live]
  have length : free.length ≤ live.length + reads.length := by
    rw [← List.length_append]
    apply distinct.length_le_of_subset
    intro i hi
    by_cases pin : i ∈ reads
    · exact List.mem_append_right _ pin
    · exact List.mem_append_left _ ((member i).mpr ⟨hi,pin⟩)
  have nd : live.Nodup := distinct.filter _
  have rank := columnRank_le_outputs col live nd
  obtain ⟨no, hno, outside, obs⟩ := hard_completion_on_affine_fiber (by omega : 0 < b)
    base base live nd col (fun _ => false) (Nat.lt_of_lt_of_le count (Nat.pow_le_pow_right (by decide) (by omega)))
  have sums : columnSum col live (encodeTruthTable no) = columnSum col live base := by
    funext j
    exact Bool.xor_right_inj.mp (congrFun obs j)
  have all := full_sums col live nd _ _ outside sums
  let z := fillRows free x (encodeTruthTable no)
  have pin (i) (hr : i ∈ reads) : z i = x i := by
    by_cases hi : i ∈ free
    · simpa [z,base,fillRows,hi] using outside i (fun h => ((member i).mp h).2 hr)
    · simp [z,fillRows,hi]
  have actual : fillRows free fixed z = encodeTruthTable no := by
    funext i; by_cases hi : i ∈ free
    · simp [z,fillRows,hi]
    · simpa [base,fillRows,hi] using (outside i (fun h => hi ((member i).mp h).1)).symm
  have same := certifies z (stable z pin) (actual ▸ all)
  rw [actual] at same
  have physical := (D.principalComputationsAt_agree_iff id base (encodeTruthTable no)).mp same
  refine ⟨no,hno,physical,gap_collision_refutes cheap hno ?_⟩
  simpa only [Circuit.branch,id_eq,base,encode_decode_truthTable] using congrArg Prod.snd physical.symm

/-- An explicit superpolynomial allowance affordable with the core library's
signed-conjunction sampler, without the finite-field premise. -/
def conjunctionSharing (n : Nat) : Nat :=
  2^(n.sqrt/(8*((n+1).log2+1)))

private theorem log_square_room (M : Nat) : ∃ cutoff, ∀ n ≥ cutoff,
    M*((n+1).log2+1)^2 ≤ n.sqrt := by
  obtain ⟨cutoff, bound⟩ := seed_eventually_quasipolynomial_cheap 1 (2*M)
  refine ⟨max cutoff 1, ?_⟩
  intro n hn
  obtain ⟨large, positive⟩ := Nat.max_le.mp hn
  let v := n+1
  let L := v.log2+1
  have hp : 0<v := Nat.zero_lt_succ _
  have logp : 1 ≤ v.log2 := (Nat.le_log2 (by omega : v ≠ 0)).mpr (by change 2 ≤ n+1; omega)
  have base := Nat.log2_self_le (show v ≠ 0 by omega)
  have power : 2^(v.log2*(2*M*L)) ≤ 2^n.sqrt := calc
    _ = (2^v.log2)^(2*M*L) := Nat.pow_mul ..
    _ ≤ v^(2*M*L) := Nat.pow_le_pow_left base _
    _ ≤ v^(2*M*L+2*M) := Nat.pow_le_pow_right hp (Nat.le_add_right ..)
    _ ≤ _ := Nat.le_trans (by simpa [v,L,seedLow] using bound n large) (Nat.div_le_self ..)
  have order : M*L^2 ≤ v.log2*(2*M*L) := calc
    _ = L*(M*L) := by rw [Nat.pow_two]; ac_rfl
    _ ≤ (2*v.log2)*(M*L) := Nat.mul_le_mul_right _ (by dsimp [L]; omega)
    _ = _ := by ac_rfl
  exact Nat.le_trans order ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp power)

private theorem exponent_budget (C L p s : Nat) (hL : 0 < L)
    (poly : (2*((C+9)+3*(C+3)))*L^2 ≤ s) (frac : p*(8*L) ≤ s) :
    let e := C+2*L+1+p
    C+L+(e+3+(L+1)*e)+(4+L) ≤ s := by
  let e₀ := C+2*L+1
  have Lsq : L ≤ L^2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ hL
  have cp : C ≤ C*L := Nat.le_mul_of_pos_right _ hL
  have csp : C ≤ C*L^2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hL)
  have ini : C+2*L+7 ≤ (C+9)*L^2 := by rw [Nat.add_mul]; omega
  have cp' : e₀ ≤ (C+3)*L := by dsimp [e₀]; rw [Nat.add_mul]; omega
  have mult : (L+2)*e₀ ≤ (3*(C+3))*L^2 := calc
    _ ≤ (3*L)*((C+3)*L) := Nat.mul_le_mul (by omega) cp'
    _ = _ := by rw [Nat.pow_two]; ac_rfl
  have pp : 2*((L+2)*p) ≤ s := calc
    _ = (2*(L+2))*p := by ac_rfl
    _ ≤ (8*L)*p := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by simpa only [Nat.mul_comm] using frac
  rw [Nat.mul_assoc, Nat.add_mul] at poly
  change C+L+(e₀+p+3+(L+1)*(e₀+p))+(4+L) ≤ s
  rw [Nat.mul_add, Nat.add_one_mul, Nat.add_one_mul]
  rw [Nat.add_mul] at mult pp
  omega

/-- All sufficiently large widths, explicit 2^(sqrt(n)/O(log n)) sharing
and Tal alone. The full b/n⁶ statement above uses a more efficient sampler. -/
theorem seedSharing_conjunction_of_tal (tal : TalDyadicExpectedShrinkage) (c : Nat) :
    ∃ cutoff, ∀ n ≥ cutoff, ∀ D : Circuit (2^n), D.operandSharedCount ≤ conjunctionSharing n →
      D.size^2 ≤ c^2*(2^n)^3 → ¬ D.decidesGap (seedLow n) (seedHigh n) := by
  obtain ⟨C, n₀, hC, transfer⟩ := seedSharing_of_priced_bits tal c
  obtain ⟨n₁, room⟩ := log_square_room (2*((C+9)+3*(C+3)))
  refine ⟨max 1 (max n₀ n₁), ?_⟩
  intro n hn
  obtain ⟨np, early⟩ := Nat.max_le.mp hn
  obtain ⟨large, h₁⟩ := Nat.max_le.mp early
  let v := n+1
  let L := v.log2+1
  let p := n.sqrt/(8*L)
  let e := C+2*L+1+p
  let r := 2^p
  let k := C*v*(n+r+1)
  let u := 1+(2*e+5)*(2*n+1)^e
  have lp : 0<L := Nat.zero_lt_succ _
  have width : v ≤ 2^L := Nat.le_of_lt Nat.lt_log2_self
  have plus : v+r ≤ 2^(L+1+p) := by
    have left := Nat.le_trans width (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_right L p))
    have right : r ≤ 2^(L+p) := Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)
    rw [show L+1+p = (L+p)+1 by omega, Nat.pow_succ]
    omega
  have order : k ≤ 2^e := calc
    _ ≤ (2^C*2^L)*2^(L+1+p) := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) width)
      (by simpa only [v, Nat.add_right_comm n r 1] using plus)
    _ = _ := by simp only [← Nat.pow_add]; congr 1; dsimp [e]; omega
  have width2 : 2*n+1 ≤ 2^(L+1) := by rw [Nat.pow_succ]; dsimp [v] at width; omega
  have elems : 0 < (2*n+1)^e := Nat.pow_pos (by omega)
  have per : 2*e+6 ≤ 2^(e+3) := by
    have := Nat.lt_two_pow_self (n:=e)
    rw [Nat.pow_add]; omega
  have word : u ≤ 2^(e+3+(L+1)*e) := calc
    _ ≤ (2*e+6)*(2*n+1)^e := by
      rw [show 2*e+6 = (2*e+5)+1 by omega, Nat.add_one_mul]; dsimp [u]; omega
    _ ≤ 2^(e+3)*(2^(L+1))^e := Nat.mul_le_mul per (Nat.pow_le_pow_left width2 _)
    _ = _ := by rw [← Nat.pow_mul, ← Nat.pow_add]
  have paid : C*v*u ≤ seedLow n := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 10*n)).mpr
    change C*v*u*(10*n) ≤ 2^n.sqrt
    have charge := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_two_pow_self (n:=C))) width) word)
      (Nat.mul_le_mul (show 10≤2^4 by decide) (Nat.le_trans (Nat.le_succ n) width))
    rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add] at charge
    exact Nat.le_trans charge (Nat.pow_le_pow_right (by decide)
      (exponent_budget C L p n.sqrt lp (room n h₁) (Nat.div_mul_le_self ..)))
  have ku : k ≤ u := calc
    _ ≤ 2^e := order
    _ ≤ (2*n+1)^e := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by
      have plenty := Nat.le_mul_of_pos_left ((2*n+1)^e) (show 0<2*e+5 by omega)
      dsimp [u]; omega
  have cpos : 0<C*v := Nat.mul_pos hC (Nat.zero_lt_succ _)
  have bound := Nat.le_trans ku (Nat.le_trans (Nat.le_mul_of_pos_left u cpos) (Nat.le_trans paid (Nat.div_le_self ..)))
  apply transfer n large r u (by dsimp [u]; omega) bound paid
  refine ⟨ConjunctionSampler.sampler n e, ConjunctionSampler.sampler_length_pos .., ?_, ?_⟩
  · exact fun ps nd len => ConjunctionSampler.sampler_kwise n e ps nd (Nat.le_trans len order)
  · intro x hx
    simpa only [u,Nat.mul_comm] using ConjunctionSampler.sampler_hasCircuitSize hx

/-- The explicit sharing allowance eventually exceeds each fixed power of
the address width. -/
theorem conjunctionSharing_dominates_polynomial (d : Nat) :
    ∃ cutoff, ∀ n ≥ cutoff, (n+1)^d ≤ conjunctionSharing n := by
  obtain ⟨cutoff, bound⟩ := log_square_room (8*d)
  refine ⟨cutoff, ?_⟩
  intro n hn
  let L := (n+1).log2+1
  have lp : 0 < 8*L := Nat.mul_pos (by decide) (Nat.zero_lt_succ _)
  have exp : L*d ≤ n.sqrt/(8*L) := by
    apply (Nat.le_div_iff_mul_le lp).mpr
    apply Nat.le_trans _ (bound n hn)
    change L*d*(8*L) ≤ (8*d)*L^2
    rw [Nat.pow_two]
    exact Nat.le_of_eq (by ac_rfl)
  calc
    _ ≤ (2^L)^d := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) _
    _ = 2^(L*d) := (Nat.pow_mul ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) exp

theorem seedSharing_polynomial_of_tal (tal : TalDyadicExpectedShrinkage) (c d : Nat) :
    ∃ cutoff, ∀ n ≥ cutoff, ∀ D : Circuit (2^n),
      D.operandSharedCount ≤ (n+1)^d → D.size^2 ≤ c^2*(2^n)^3 →
        ¬ D.decidesGap (seedLow n) (seedHigh n) := by
  obtain ⟨n₀, hard⟩ := seedSharing_conjunction_of_tal tal c
  obtain ⟨n₁, bound⟩ := conjunctionSharing_dominates_polynomial d
  exact ⟨max n₀ n₁, fun n hn D forks => hard n (Nat.max_le.mp hn).1 D
    (Nat.le_trans forks (bound n (Nat.max_le.mp hn).2))⟩

end PnpResearch.SharingLadderAudit
