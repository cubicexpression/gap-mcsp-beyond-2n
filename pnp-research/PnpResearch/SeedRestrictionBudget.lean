import PnpResearch.PairPacking

/-! Integer budgets for the low-error restriction proof. The cheap sampler,
tree depth, and polynomial factor in the leaf count can use a common fixed
polynomial in the address width. -/

namespace PnpResearch

private theorem sqrt_lower {t n : Nat} (h : t^2 ≤ n) : t ≤ n.sqrt := by
  apply Nat.le_of_not_gt
  intro small
  have bound := Nat.mul_le_mul (show n.sqrt + 1 ≤ t by omega) (show n.sqrt + 1 ≤ t by omega)
  have upper : n < (n.sqrt+1)*(n.sqrt+1) := Nat.lt_succ_sqrt n
  rw [Nat.pow_two] at h
  omega

/-- Every fixed polynomial in the address width fits the literal seed YES
budget at all sufficiently large lengths, including its floor and divisor. -/
theorem seed_eventually_polynomial_cheap (C d : Nat) :
    ∃ cutoff, ∀ n ≥ cutoff, C*(n+1)^d ≤ seedLow n := by
  let K := 2*(d+2)
  let J := 16+C+K
  refine ⟨(J*K)^2, ?_⟩
  intro n large
  let s := n.sqrt
  let j := s/K
  have pos : 0 < K := by dsimp [K]; omega
  have hs : J*K ≤ s := sqrt_lower large
  have hj : J ≤ j := (Nat.le_div_iff_mul_le pos).mpr hs
  have above : s < (j+1)*K := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self j)
  have below : j*K ≤ s := Nat.div_mul_le_self s K
  have half := eight_blocks (j/2) (by dsimp [J] at hj; omega)
  have bound : (j+1)*K ≤ 2^j := calc
    _ ≤ 2^(j/2)*2^(j/2) := Nat.mul_le_mul (by omega) (by dsimp [J] at hj; omega)
    _ ≤ 2^j := by rw [← Nat.pow_add]; apply Nat.pow_le_pow_right (by decide); omega
  have nw : n+1 ≤ 2^(2*j) := calc
    _ ≤ (s+1)*(s+1) := Nat.lt_succ_sqrt n
    _ ≤ 2^j*2^j := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by rw [← Nat.pow_add, Nat.two_mul]
  have npos : 0 < n := by
    have hJ : 1 ≤ J := by dsimp [J]; omega
    have : 1 ≤ J*K := Nat.mul_pos hJ pos
    have := Nat.pow_pos this (n := 2)
    omega
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 10*n)).mpr
  change (C*(n+1)^d)*(10*n) ≤ 2^s
  calc
    _ ≤ ((2^C)*(2^(2*j))^d)*((2^4)*2^(2*j)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left nw _))
        (Nat.mul_le_mul (by decide) (by omega))
    _ = 2^(C+(2*j)*d + (4+2*j)) := by simp only [Nat.pow_add, Nat.pow_mul]
    _ ≤ 2^s := by
      apply Nat.pow_le_pow_right (by decide)
      have e : j*K = (2*j)*d + 4*j := by
        change j*(2*(d+2)) = _
        rw [show j*(2*(d+2)) = (2*j)*(d+2) by ac_rfl, Nat.mul_add]
        change _ + (2*j)*2 = _ + (2*2)*j
        ac_rfl
      dsimp [J] at hj
      omega

/-- Quasipolynomial-size address circuits also fit the seed YES threshold.
This includes evaluation of a polynomial over all monomials through a fixed
multiple of the logarithm of the address width. -/
theorem seed_eventually_quasipolynomial_cheap (C d : Nat) :
    ∃ cutoff, ∀ n ≥ cutoff,
      C*(n+1)^(d*((n+1).log2+1)+d) ≤ seedLow n := by
  let A := (C+4)+(2*d+1)
  obtain ⟨r₀, eventual⟩ := seed_eventually_polynomial_cheap A 2
  refine ⟨2^(max r₀ 256), ?_⟩
  intro n hn
  let r := (n+1).log2
  have hr : max r₀ 256 ≤ r := (Nat.le_log2 (by omega : n+1 ≠ 0)).mpr (by omega)
  obtain ⟨hr₀, large⟩ := Nat.max_le.mp hr
  have rbound : A*(r+1)^2 ≤ 2^r.sqrt :=
    Nat.le_trans (eventual r hr₀) (Nat.div_le_self _ _)
  have sr : 16 ≤ r.sqrt := sqrt_lower (by simpa using large)
  have linear := Nat.mul_le_mul_right r.sqrt sr
  have srSquare := Nat.sqrt_le r
  have srSmall : r.sqrt*2 < r := by omega
  have scale : 2^r.sqrt ≤ n.sqrt := by
    apply sqrt_lower
    rw [← Nat.pow_mul]
    have upper : 2^r ≤ n+1 := Nat.log2_self_le (by omega)
    exact Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) srSmall) upper)
  let e := d*(r+1)+d
  have deg : e+1 ≤ (2*d+1)*(r+1) := by
    have h : d+1 ≤ (d+1)*(r+1) := Nat.le_mul_of_pos_right _ (by omega)
    change d*(r+1)+d+1 ≤ _
    rw [show 2*d+1=d+(d+1) by omega, Nat.add_mul]
    omega
  have epoly : (r+1)*(e+1) ≤ (2*d+1)*(r+1)^2 := calc
    _ ≤ (r+1)*((2*d+1)*(r+1)) := Nat.mul_le_mul_left _ deg
    _ = _ := by rw [Nat.pow_two]; ac_rfl
  have cpoly : C+4 ≤ (C+4)*(r+1)^2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have exp : C+(r+1)*e+4+(r+1) ≤ n.sqrt := by
    have cap := Nat.le_trans rbound scale
    dsimp [A] at cap
    rw [Nat.add_mul] at cap
    rw [Nat.mul_add, Nat.mul_one] at epoly
    omega
  have width : n+1 ≤ 2^(r+1) := Nat.le_of_lt Nat.lt_log2_self
  have npos : 0 < n := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hn
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 10*n)).mpr
  change (C*(n+1)^e)*(10*n) ≤ 2^n.sqrt
  calc
    _ ≤ ((2^C)*(2^(r+1))^e)*((2^4)*2^(r+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left width _))
        (Nat.mul_le_mul (by decide) (by omega))
    _ = 2^(C+(r+1)*e+4+(r+1)) := by simp only [Nat.pow_add, Nat.pow_mul]; ac_rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) exp

/-- Price the concrete bank of (2n+1)^e signed conjunctions, its XOR gates,
a fixed number of copies per round, and up to n rounds. The chosen degree
supplies at least K(n+1)^3 independent rows. -/
theorem seed_eventually_conjunction_budget (K C : Nat) :
    ∃ cutoff, ∀ n ≥ cutoff,
      let e := K+3*((n+1).log2+1)
      K*(n+1)^3 ≤ 2^e ∧
        C*(n+1)*(1+(2*e+5)*(2*n+1)^e) ≤ seedLow n := by
  let d := 2*K+8
  let coef := C*(2*K+18)
  obtain ⟨cutoff, eventual⟩ := seed_eventually_quasipolynomial_cheap coef d
  refine ⟨cutoff, ?_⟩
  intro n hn
  let u := n+1
  let L := u.log2+1
  let e := K+3*L
  change K*u^3 ≤ 2^e ∧ C*u*(1+(2*e+5)*(2*n+1)^e) ≤ seedLow n
  have pos : 0 < u := Nat.zero_lt_succ _
  have width : u ≤ 2^L := Nat.le_of_lt Nat.lt_log2_self
  constructor
  · calc
      _ ≤ 2^K*(2^L)^3 := Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left width _)
      _ = 2^e := by rw [← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm L 3]
  · have qbase : 2*n+1 ≤ u^2 := by
      simp only [u, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    have terms : (2*n+1)^e ≤ u^(2*e) := by
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left qbase _
    have termPos : 0 < (2*n+1)^e := Nat.pow_pos (by omega)
    have logCap : L ≤ u+1 := Nat.succ_le_succ (Nat.log2_le_self u)
    have kcap : K ≤ K*u := Nat.le_mul_of_pos_right _ pos
    have literalCost : 2*e+6 ≤ (2*K+18)*u := by
      rw [Nat.add_mul, Nat.mul_assoc]
      dsimp [e]
      omega
    have exponent : 2*e+2 ≤ d*L+d := by
      dsimp [d,e]
      rw [Nat.add_mul]
      omega
    have priced : 1+(2*e+5)*(2*n+1)^e ≤ ((2*K+18)*u)*u^(2*e) := calc
      _ ≤ (2*e+6)*(2*n+1)^e := by
        rw [show 2*e+6=(2*e+5)+1 by omega, Nat.add_one_mul (2*e+5) _]
        omega
      _ ≤ _ := Nat.mul_le_mul literalCost terms
    calc
      _ ≤ (C*u)*(((2*K+18)*u)*u^(2*e)) := Nat.mul_le_mul_left _ priced
      _ = coef*u^(2*e+2) := by simp only [coef, Nat.pow_add, Nat.pow_two]; ac_rfl
      _ ≤ coef*u^(d*L+d) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos exponent)
      _ ≤ seedLow n := eventual n hn

/-- The same fixed polynomial can price the sampler and depth, and
multiply the residual leaf envelope. Half the live-row budget still
covers all three charges, including the strict seed counting threshold. -/
theorem seed_eventually_restriction_budgets (C d : Nat) :
    ∃ cutoff, ∀ n ≥ cutoff, 256 ≤ n ∧ C*(n+1)^d ≤ seedLow n ∧
      2*(C*(n+1)^d + C*(n+1)^d*2^(n/4) + (seedHigh n)^2) ≤ 2^(n/3) := by
  obtain ⟨n₁, eventual⟩ := seed_eventually_polynomial_cheap C d
  refine ⟨max n₁ 4096, ?_⟩
  intro n hn
  obtain ⟨hn₁, large⟩ := Nat.max_le.mp hn
  have cheap := eventual n hn₁
  refine ⟨by omega, cheap, ?_⟩
  let s := n.sqrt
  let p := C*(n+1)^d
  have hs : 64 ≤ s := sqrt_lower (by simpa using large)
  have sq : s*s ≤ n := Nat.sqrt_le n
  have linear := Nat.mul_le_mul_right s hs
  have ratio : s + n/4 + 3 ≤ n/3 := by omega
  have pb : p ≤ 2^s := Nat.le_trans cheap (Nat.div_le_self _ _)
  have leaf := Nat.mul_le_mul_right (2^(n/4)) pb
  rw [← Nat.pow_add] at leaf
  have depth : p ≤ 2^(s+n/4) := Nat.le_trans pb (Nat.pow_le_pow_right (by decide) (by omega))
  have count : (seedHigh n)^2 ≤ 2^(s+n/4) := by
    change (2^s)^2 ≤ _
    rw [← Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    omega
  have room := Nat.pow_le_pow_right (by decide : 0 < 2) ratio
  rw [Nat.pow_add 2 (s+n/4) 3] at room
  change 2*(p+p*2^(n/4)+(seedHigh n)^2) ≤ _
  omega

/-- Cross-multiplied room for all transcript failures and the pinned rows.
The total live count needs only an average lower bound across histories. -/
theorem seed_restriction_room {n r m H live depth leaves : Nat}
    (hn : 256 ≤ n) (hr : r ≤ n^2) (hm : m ≤ n) (nonempty : 0 < H)
    (budget : 2*(depth + leaves + (seedHigh n)^2) ≤ 2^(n/3))
    (average : H*2^(n/3) ≤ live) :
    H*(depth + leaves + (seedHigh n)^2)*2^(2*n^2) + 2^r*(H*m)*2^n <
      live*2^(2*n^2) := by
  let cutoff := depth + leaves + (seedHigh n)^2
  let scale := 2^(2*n^2)
  let rows := 2^(n/3)
  let loss := 2^r*m*2^n
  have ms : m ≤ 2^n := Nat.le_trans hm (Nat.le_of_lt Nat.lt_two_pow_self)
  have lossBound : 2*loss < scale := calc
    _ ≤ 2*(2^(n^2)*2^n*2^n) := Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hr) ms))
    _ = 2^(n^2+n+n+1) := by simp only [Nat.pow_succ, Nat.pow_add]; ac_rfl
    _ < _ := by
      apply Nat.pow_lt_pow_right (by decide)
      have sq := Nat.mul_le_mul_right n (show 3 ≤ n by omega)
      rw [Nat.pow_two]
      omega
  have charged : 2*(cutoff*scale) ≤ rows*scale := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ budget
  have lower : scale ≤ rows*scale := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have room : cutoff*scale + loss < rows*scale := by omega
  calc
    _ = H*(cutoff*scale + loss) := by
      rw [Nat.mul_add H (cutoff*scale) loss]
      dsimp [cutoff, scale, loss]
      ac_rfl
    _ < H*(rows*scale) := Nat.mul_lt_mul_of_pos_left room nonempty
    _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ average

/-- At even lengths the squared outer size premise gives the exact integer
initial leaf budget for every guessed transcript. -/
theorem seed_initial_transcript_budget {n c S r : Nat} (even : n % 2 = 0)
    (size : S^2 ≤ c^2 * (2^n)^3) (sharing : r ≤ n^2) :
    2*(S+r+1) ≤ (2*(c+n^2+1))*2^(3*n/2) := by
  let e := 3*n/2
  have expEq : n*3 = e*2 := by dsimp [e]; omega
  have cap : S ≤ c*2^e := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [Nat.mul_pow, ← Nat.pow_mul]
    simpa only [← Nat.pow_mul, expEq] using size
  have hr := Nat.le_mul_of_pos_right (n^2+1) (Nat.two_pow_pos e)
  change _ ≤ (2*(c+n^2+1))*2^e
  rw [Nat.mul_assoc, Nat.add_right_comm c (n^2) 1]
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul, Nat.add_mul]
  rw [Nat.add_mul] at hr
  omega

/-- A dyadic leaf schedule for address width n=96*t*j, m=8*j rounds and
one-row survival probability 1/2^(8*t). The integer envelope divides
exactly by 2^(15*t) each round. -/
def dyadicLeafBudget (t j B i : Nat) : Nat :=
  B*2^(24*t*j + (15*t)*(8*j-i))

/-- The schedule starts at B*N^(3/2), ends at B*N^(1/4), has expected live
count N^(1/3), and absorbs any one-round shrinkage constant A≤2^t. -/
theorem seed_dyadic_schedule {t j B A : Nat} (ht : 0 < t) (hj : 0 < j)
    (hb : 0 < B) (ha : A ≤ 2^t) :
    let n := 96*t*j
    let m := 8*j
    m ≤ n ∧ (2^(8*t))^m * 2^(n/3) = 2^n ∧
    dyadicLeafBudget t j B 0 = B*2^(3*n/2) ∧
    dyadicLeafBudget t j B m = B*2^(n/4) ∧
    ∀ i < m, 2^(16*t) ≤ dyadicLeafBudget t j B i ∧
      A*dyadicLeafBudget t j B i ≤ 2^(16*t)*dyadicLeafBudget t j B (i+1) := by
  dsimp only
  have norm (u : Nat) : u*t*j = u*(t*j) := Nat.mul_assoc ..
  have jm : j ≤ t*j := Nat.le_mul_of_pos_left j ht
  have tj : t ≤ t*j := Nat.le_mul_of_pos_right t hj
  have prod (u : Nat) : (u*t)*(8*j) = (u*8)*(t*j) := by ac_rfl
  refine ⟨by rw [norm]; omega, ?_, ?_, ?_, ?_⟩
  · rw [← Nat.pow_mul, ← Nat.pow_add, prod, norm]
    congr 1
    omega
  · unfold dyadicLeafBudget
    rw [Nat.sub_zero, prod, norm, norm]
    congr 2
    omega
  · simp only [dyadicLeafBudget, Nat.sub_self, Nat.mul_zero, Nat.add_zero, norm]
    congr 2
    omega
  · intro i hi
    have ratio : 8*j-i = (8*j-(i+1))+1 := by omega
    have step : dyadicLeafBudget t j B i = 2^(15*t)*dyadicLeafBudget t j B (i+1) := by
      simp only [dyadicLeafBudget, ratio, Nat.mul_add, Nat.mul_one, Nat.pow_add]; ac_rfl
    constructor
    · apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 16*t ≤ 24*t*j+(15*t)*(8*j-i) by rw [norm]; omega))
      exact Nat.le_mul_of_pos_left _ hb
    · rw [step, ← Nat.mul_assoc]
      apply Nat.mul_le_mul_right
      have small := Nat.mul_le_mul_right (2^(15*t)) ha
      rwa [← Nat.pow_add, show t+15*t = 16*t by omega] at small

theorem dyadicLeafBudget_le_initial (t j B i : Nat) :
    dyadicLeafBudget t j B i ≤ dyadicLeafBudget t j B 0 := by
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  simp

/-- A dyadic bound on s/η prices the per-round depth increase and the
independence order, including the cost of evaluating all the Horner circuits.
The fixed coefficient K absorbs the one-round constants and q^(-6). -/
theorem seed_dyadic_depth_budget {n m c K s : Nat} (rounds : m ≤ n)
    (size : s ≤ (2*(c+n^2+1))*2^(3*n/2)) :
    let E := 2*(c+n^2+1) + 3*n/2 + 2*n^2
    let k := (m+1)*(K*E)
    s * 2^(2*n^2) ≤ 2^E ∧
      k ≤ (K*(2*c+8))*(n+1)^3 ∧
      (m+1)*k*n^2 ≤ (K*(2*c+8))*(n+1)^6 := by
  let B := 2*(c+n^2+1)
  let E := B+3*n/2+2*n^2
  let k := (m+1)*(K*E)
  let C := K*(2*c+8)
  change s*2^(2*n^2) ≤ 2^E ∧ k ≤ C*(n+1)^3 ∧ (m+1)*k*n^2 ≤ C*(n+1)^6
  have nSq : n ≤ (n+1)^2 := by
    have h : n ≤ n+1 := by omega
    exact Nat.le_trans h (by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega))
  have nn : n^2 ≤ (n+1)^2 := Nat.pow_le_pow_left (by omega) _
  have const : 2*c ≤ (2*c)*(n+1)^2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have ecap : E ≤ (2*c+8)*(n+1)^2 := by
    have squarePos : 0 < (n+1)^2 := Nat.pow_pos (by omega)
    rw [Nat.add_mul]
    dsimp [E, B]
    omega
  have depth : k ≤ C*(n+1)^3 := calc
    _ ≤ (n+1)*(K*((2*c+8)*(n+1)^2)) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left K ecap)
    _ = _ := by dsimp [C]; rw [Nat.pow_succ (n+1) 2]; ac_rfl
  refine ⟨?_, depth, ?_⟩
  · calc
      _ ≤ ((2^B)*2^(3*n/2))*2^(2*n^2) :=
        Nat.mul_le_mul_right _ (Nat.le_trans size
          (Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)))
      _ = 2^E := by simp only [E, Nat.pow_add]
  · calc
      _ ≤ (n+1)*(C*(n+1)^3)*(n+1)^2 := Nat.mul_le_mul (Nat.mul_le_mul (by omega) depth) nn
      _ = _ := by rw [show 6 = 3+1+2 by decide, Nat.pow_add, Nat.pow_add, Nat.pow_one]; ac_rfl

end PnpResearch
