import Std

/-!
# Explicit cyclotomic trinomial fields `GF(2^{2 * 3^r})` over `F_2[X]`

Polynomials in `F_2[X]` are represented canonically by `Nat` bitmasks (bit `i` is
the coefficient of `X^i`, addition is `Nat.xor`). We prove:
1. Carryless polynomial arithmetic (`clMul`, `polyDivMod`, `polyEgcd`) forms a
   Euclidean domain over `F_2`.
2. For every irreducible `Q` of degree `d ≥ 1`, `F_2[X]/(Q)` is a finite field
   satisfying Fermat's Little Theorem `a^(2^d - 1) ≡ 1 (mod Q)` for `0 < a < 2^d`.
3. Lifting-the-exponent: `3^(r + 1) ∣ (2^d - 1)` implies `2 * 3^r ∣ d`.
4. The explicit cyclotomic trinomial `P_r(X) = X^(2 * 3^r) + X^(3^r) + 1` is
   irreducible over `F_2` for every `r : Nat`.
5. Explicit Lagrange interpolation over `F_2[X]/(P_r)` produces a degree `< K`
   polynomial isolating any point `z₀` from any `< K` other points, together with
   its exact `F_2`-linear decomposition into basis columns `(j, l)`.
-/

namespace PnpResearch.TrinomialField

/-! ### Section 1: Bit-level helpers on `Nat` -/

def bitLen (a : Nat) : Nat :=
  if a = 0 then 0 else a.log2 + 1

theorem bitLen_zero : bitLen 0 = 0 := rfl

theorem bitLen_pos {a : Nat} (ha : a ≠ 0) : 0 < bitLen a := by
  simp [bitLen, ha]

theorem lt_two_pow_bitLen (a : Nat) : a < 2 ^ bitLen a := by
  by_cases ha : a = 0
  · simp [ha, bitLen]
  · simp only [bitLen, ha, ↓reduceIte]
    exact Nat.lt_log2_self

theorem bitLen_le_of_lt_two_pow {a d : Nat} (h : a < 2 ^ d) : bitLen a ≤ d := by
  by_cases ha : a = 0
  · simp [ha, bitLen]
  · simp only [bitLen, ha, ↓reduceIte]
    have hlog : a.log2 < d := (Nat.log2_lt ha).mpr h
    omega

theorem testBit_false_of_lt_two_pow {a d i : Nat} (ha : a < 2 ^ d) (hi : d ≤ i) :
    a.testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) hi)

theorem testBit_bitLen_ge {a i : Nat} (hi : bitLen a ≤ i) : a.testBit i = false :=
  testBit_false_of_lt_two_pow (lt_two_pow_bitLen a) hi

theorem testBit_log2 {a : Nat} (ha : a ≠ 0) : a.testBit a.log2 = true := by
  have h1 : 2 ^ a.log2 ≤ a := Nat.log2_self_le ha
  have h2 : a < 2 ^ (a.log2 + 1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at h2
  have hdiv : a / 2 ^ a.log2 = 1 := by
    have hpos : 0 < 2 ^ a.log2 := Nat.two_pow_pos _
    have hge : 1 ≤ a / 2 ^ a.log2 := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
    have hlt : a / 2 ^ a.log2 < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
    omega
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]

theorem testBit_gt_log2 {a i : Nat} (ha : a ≠ 0) (hi : a.log2 < i) : a.testBit i = false := by
  apply testBit_bitLen_ge
  simp only [bitLen, ha, ↓reduceIte]
  omega

theorem lt_two_pow_of_testBit {a d : Nat} (h : ∀ i, d ≤ i → a.testBit i = false) :
    a < 2 ^ d := by
  by_cases ha : a = 0
  · rw [ha]; exact Nat.two_pow_pos d
  · have hlt : a.log2 < d := by
      apply Classical.byContradiction
      intro hge
      have h1 := h a.log2 (by omega)
      have h2 := testBit_log2 ha
      simp [h1] at h2
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide : 0 < 2) hlt)

theorem xor_lt_two_pow {a b d : Nat} (ha : a < 2 ^ d) (hb : b < 2 ^ d) :
    (a ^^^ b) < 2 ^ d := by
  apply lt_two_pow_of_testBit
  intro i hi
  rw [Nat.testBit_xor, testBit_false_of_lt_two_pow ha hi, testBit_false_of_lt_two_pow hb hi]
  rfl

theorem testBit_shiftLeft_nat (a k i : Nat) :
    (a <<< k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) :=
  Nat.testBit_shiftLeft a

theorem xor_eq_zero_iff {a b : Nat} : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have hi := congrArg (fun x => x.testBit i) h
    simp only [Nat.testBit_xor, Nat.zero_testBit] at hi
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
  · intro h; subst h; exact Nat.xor_self a

theorem log2_shiftLeft {a : Nat} (ha : a ≠ 0) (k : Nat) :
    (a <<< k).log2 = a.log2 + k := by
  have hne : a <<< k ≠ 0 := by
    rw [Nat.shiftLeft_eq]
    exact Nat.mul_ne_zero ha (Nat.ne_of_gt (Nat.two_pow_pos k))
  have hge : a.log2 + k ≤ (a <<< k).log2 := by
    apply (Nat.le_log2 hne).mpr
    rw [Nat.shiftLeft_eq, Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le ha)
  have hlt : (a <<< k).log2 < a.log2 + k + 1 := by
    apply (Nat.log2_lt hne).mpr
    rw [Nat.shiftLeft_eq, Nat.add_right_comm, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.two_pow_pos k)
  omega

theorem log2_eq_of_testBit {a d : Nat} (hd : a.testBit d = true)
    (hhi : ∀ i, d < i → a.testBit i = false) : a ≠ 0 ∧ a.log2 = d := by
  have hne : a ≠ 0 := by
    intro h0
    simp [h0] at hd
  refine ⟨hne, ?_⟩
  have hlt : a < 2 ^ (d + 1) := lt_two_pow_of_testBit (fun i hi => hhi i (by omega))
  have hge : d ≤ a.log2 := by
    apply Classical.byContradiction
    intro hgt
    have := testBit_gt_log2 hne (by omega : a.log2 < d)
    simp [this] at hd
  have hle : a.log2 < d + 1 := (Nat.log2_lt hne).mpr hlt
  omega

theorem testBit_two_pow_eq (k i : Nat) : (2 ^ k).testBit i = decide (k = i) := by
  rw [Nat.testBit_two_pow]

/-! ### Section 2: Carryless polynomial multiplication in `F_2[X]` -/

def xorBoolRange (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => xorBoolRange f n ^^ f n

theorem xorBoolRange_congr {f g : Nat → Bool} {n : Nat} (h : ∀ i < n, f i = g i) :
    xorBoolRange f n = xorBoolRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorBoolRange]
    rw [ih (fun i hi => h i (by omega)), h n (Nat.lt_succ_self n)]

theorem xorBoolRange_false (n : Nat) : xorBoolRange (fun _ => false) n = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [xorBoolRange, ih]

theorem xorBoolRange_extend {f : Nat → Bool} {m n : Nat} (hmn : m ≤ n)
    (hzero : ∀ i, m ≤ i → i < n → f i = false) :
    xorBoolRange f n = xorBoolRange f m := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; rfl
  | succ n ih =>
    by_cases h : m ≤ n
    · simp only [xorBoolRange, hzero n h (Nat.lt_succ_self n), Bool.xor_false]
      exact ih h (fun i hi1 hi2 => hzero i hi1 (by omega))
    · have : m = n + 1 := by omega
      subst this; rfl

theorem xorBoolRange_xor (f g : Nat → Bool) (n : Nat) :
    xorBoolRange (fun i => f i ^^ g i) n = (xorBoolRange f n ^^ xorBoolRange g n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorBoolRange, ih]
    cases xorBoolRange f n <;> cases xorBoolRange g n <;> cases f n <;> cases g n <;> rfl

theorem xorBoolRange_and_left (c : Bool) (f : Nat → Bool) (n : Nat) :
    xorBoolRange (fun i => c && f i) n = (c && xorBoolRange f n) := by
  induction n with
  | zero => cases c <;> rfl
  | succ n ih =>
    simp only [xorBoolRange, ih]
    cases c <;> cases xorBoolRange f n <;> cases f n <;> rfl

theorem xorBoolRange_and_right (f : Nat → Bool) (c : Bool) (n : Nat) :
    xorBoolRange (fun i => f i && c) n = (xorBoolRange f n && c) := by
  induction n with
  | zero => cases c <;> rfl
  | succ n ih =>
    simp only [xorBoolRange, ih]
    cases c <;> cases xorBoolRange f n <;> cases f n <;> rfl

theorem xorBoolRange_single {f : Nat → Bool} {n k : Nat} (hk : k < n)
    (hzero : ∀ i < n, i ≠ k → f i = false) :
    xorBoolRange f n = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [xorBoolRange]
    by_cases heq : n = k
    · subst heq
      have hprev : xorBoolRange f n = false := by
        rw [xorBoolRange_congr (g := fun _ => false) (fun i hi => hzero i (by omega) (by omega)),
          xorBoolRange_false]
      rw [hprev, Bool.false_xor]
    · rw [hzero n (Nat.lt_succ_self n) heq, Bool.xor_false]
      exact ih (by omega) (fun i hi hne => hzero i (by omega) hne)

theorem xorBoolRange_swap (f : Nat → Nat → Bool) (m n : Nat) :
    xorBoolRange (fun i => xorBoolRange (fun j => f i j) n) m =
    xorBoolRange (fun j => xorBoolRange (fun i => f i j) m) n := by
  induction m with
  | zero =>
    simp only [xorBoolRange]
    rw [xorBoolRange_congr (g := fun _ => false) (fun _ _ => rfl), xorBoolRange_false]
  | succ m ih =>
    simp only [xorBoolRange]
    rw [ih, ← xorBoolRange_xor]

theorem xorBoolRange_rev (f : Nat → Bool) (n : Nat) :
    xorBoolRange (fun i => f (n - 1 - i)) n = xorBoolRange f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hshift : ∀ m (g : Nat → Bool),
        xorBoolRange g (m + 1) = (g 0 ^^ xorBoolRange (fun i => g (i + 1)) m) := by
      intro m g
      induction m with
      | zero => simp [xorBoolRange]
      | succ m ih2 =>
        simp only [xorBoolRange] at ih2 ⊢
        rw [ih2]
        cases g 0 <;> cases xorBoolRange (fun i => g (i + 1)) m <;> cases g (m + 1) <;> rfl
    have h0 : (fun i => f (n + 1 - 1 - i)) = (fun i => f (n - i)) := rfl
    rw [h0, hshift n (fun i => f (n - i))]
    have hsub : n - 0 = n := Nat.sub_zero n
    rw [hsub]
    have heq : (fun i => f (n - (i + 1))) = (fun i => f (n - 1 - i)) := by
      funext i; congr 1; omega
    rw [heq, ih]
    simp only [xorBoolRange]
    exact Bool.xor_comm ..

def clMulAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b => clMulAux k a b ^^^ (if a.testBit k then b <<< k else 0)

def clMul (a b : Nat) : Nat :=
  clMulAux (bitLen a) a b

theorem clMulAux_testBit (k a b t : Nat) :
    (clMulAux k a b).testBit t =
      xorBoolRange (fun i => a.testBit i && (decide (i ≤ t) && b.testBit (t - i))) k := by
  induction k with
  | zero => simp [clMulAux, xorBoolRange]
  | succ k ih =>
    simp only [clMulAux, Nat.testBit_xor, ih, xorBoolRange]
    congr 1
    cases ha : a.testBit k
    · simp
    · simp

theorem clMul_testBit (a b t : Nat) :
    (clMul a b).testBit t =
      xorBoolRange (fun i => a.testBit i && b.testBit (t - i)) (t + 1) := by
  unfold clMul
  rw [clMulAux_testBit]
  let N := max (bitLen a) (t + 1)
  have h1 : xorBoolRange (fun i => a.testBit i && (decide (i ≤ t) && b.testBit (t - i))) N =
      xorBoolRange (fun i => a.testBit i && (decide (i ≤ t) && b.testBit (t - i))) (bitLen a) := by
    apply xorBoolRange_extend (Nat.le_max_left ..)
    intro i hi _
    rw [testBit_bitLen_ge hi]; rfl
  have h2 : xorBoolRange (fun i => a.testBit i && (decide (i ≤ t) && b.testBit (t - i))) N =
      xorBoolRange (fun i => a.testBit i && (decide (i ≤ t) && b.testBit (t - i))) (t + 1) := by
    apply xorBoolRange_extend (Nat.le_max_right ..)
    intro i hi _
    have hnot : ¬ (i ≤ t) := by omega
    simp [hnot]
  rw [← h1, h2]
  apply xorBoolRange_congr
  intro i hi
  have hle : i ≤ t := by omega
  simp [hle]

theorem clMul_zero_left (b : Nat) : clMul 0 b = 0 := rfl

theorem clMul_zero_right (a : Nat) : clMul a 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [clMul_testBit, Nat.zero_testBit]
  rw [xorBoolRange_congr (g := fun _ => false) (fun i _ => by simp), xorBoolRange_false]

theorem clMul_one_left (b : Nat) : clMul 1 b = b := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [clMul_testBit]
  have hsingle := xorBoolRange_single (f := fun i => (1 : Nat).testBit i && b.testBit (t - i))
    (n := t + 1) (k := 0) (Nat.zero_lt_succ t) (fun i _ hi => by
      have : (1 : Nat).testBit i = false := by
        rw [show (1 : Nat) = 2 ^ 0 by rfl, testBit_two_pow_eq]
        simp [Ne.symm hi]
      simp [this])
  rw [hsingle]
  simp

theorem clMul_comm (a b : Nat) : clMul a b = clMul b a := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [clMul_testBit, clMul_testBit]
  rw [← xorBoolRange_rev (fun i => b.testBit i && a.testBit (t - i)) (t + 1)]
  apply xorBoolRange_congr
  intro i hi
  have hsub1 : t + 1 - 1 - i = t - i := by omega
  have hsub2 : t - (t - i) = i := by omega
  rw [hsub1, hsub2, Bool.and_comm]

theorem clMul_one_right (a : Nat) : clMul a 1 = a := by
  rw [clMul_comm, clMul_one_left]

theorem clMul_xor_left (a b c : Nat) : clMul (a ^^^ b) c = clMul a c ^^^ clMul b c := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_xor, clMul_testBit, clMul_testBit, clMul_testBit, ← xorBoolRange_xor]
  apply xorBoolRange_congr
  intro i _
  rw [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit (t - i) <;> rfl

theorem clMul_xor_right (a b c : Nat) : clMul a (b ^^^ c) = clMul a b ^^^ clMul a c := by
  rw [clMul_comm, clMul_xor_left, clMul_comm b a, clMul_comm c a]

theorem clMul_two_pow_left (k b : Nat) : clMul (2 ^ k) b = b <<< k := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [clMul_testBit, testBit_shiftLeft_nat]
  by_cases hk : k ≤ t
  · have hsingle := xorBoolRange_single (f := fun i => (2 ^ k).testBit i && b.testBit (t - i))
      (n := t + 1) (k := k) (by omega) (fun i _ hi => by
        rw [testBit_two_pow_eq]; simp [Ne.symm hi])
    rw [hsingle, testBit_two_pow_eq]
    simp [hk]
  · rw [xorBoolRange_congr (g := fun _ => false) (fun i hi => by
      rw [testBit_two_pow_eq]
      have : k ≠ i := by omega
      simp [this]), xorBoolRange_false]
    simp [hk]

theorem clMul_two_pow_right (a k : Nat) : clMul a (2 ^ k) = a <<< k := by
  rw [clMul_comm, clMul_two_pow_left]

theorem clMul_assoc (a b c : Nat) : clMul (clMul a b) c = clMul a (clMul b c) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [clMul_testBit, clMul_testBit]
  have hL : xorBoolRange (fun u => (clMul a b).testBit u && c.testBit (t - u)) (t + 1) =
      xorBoolRange (fun u => xorBoolRange (fun i =>
        decide (i ≤ u) && (a.testBit i && b.testBit (u - i) && c.testBit (t - u))) (t + 1)) (t + 1) := by
    apply xorBoolRange_congr
    intro u hu
    rw [clMul_testBit, ← xorBoolRange_and_right]
    have hext := xorBoolRange_extend (m := u + 1) (n := t + 1) (by omega)
      (f := fun i => decide (i ≤ u) && (a.testBit i && b.testBit (u - i) && c.testBit (t - u)))
      (fun i hi _ => by
        have hnot : ¬ (i ≤ u) := by omega
        simp [hnot])
    rw [hext]
    apply xorBoolRange_congr
    intro i hi
    have hle : i ≤ u := by omega
    simp [hle]
  have hR : xorBoolRange (fun i => a.testBit i && (clMul b c).testBit (t - i)) (t + 1) =
      xorBoolRange (fun i => xorBoolRange (fun u =>
        decide (i ≤ u) && (a.testBit i && b.testBit (u - i) && c.testBit (t - u))) (t + 1)) (t + 1) := by
    apply xorBoolRange_congr
    intro i hi
    rw [clMul_testBit, ← xorBoolRange_and_left]
    have hpad : ∀ (m : Nat) (g : Nat → Bool),
        xorBoolRange (fun u => decide (i ≤ u) && g (u - i)) (i + m) = xorBoolRange g m := by
      intro m g
      induction m with
      | zero =>
        rw [Nat.add_zero]
        rw [xorBoolRange_congr (g := fun _ => false) (fun u hu => by
          have : ¬ (i ≤ u) := by omega
          simp [this]), xorBoolRange_false]; rfl
      | succ m ih =>
        rw [← Nat.add_assoc]
        simp only [xorBoolRange]
        rw [ih]
        have hle : i ≤ i + m := Nat.le_add_right i m
        have hsub : i + m - i = m := Nat.add_sub_cancel_left i m
        simp [hle, hsub]
    have hsplit : t + 1 = i + (t - i + 1) := by omega
    have hrhs : xorBoolRange (fun u =>
          decide (i ≤ u) && (a.testBit i && b.testBit (u - i) && c.testBit (t - u))) (t + 1) =
        xorBoolRange (fun u => decide (i ≤ u) &&
          (a.testBit i && b.testBit (u - i) && c.testBit (t - (i + (u - i))))) (i + (t - i + 1)) := by
      rw [← hsplit]
      apply xorBoolRange_congr
      intro u _
      by_cases hle : i ≤ u
      · have hsub : i + (u - i) = u := by omega
        simp [hle, hsub]
      · simp [hle]
    rw [hrhs, hpad (t - i + 1) (fun j => a.testBit i && b.testBit j && c.testBit (t - (i + j)))]
    apply xorBoolRange_congr
    intro j _
    have hsub : t - i - j = t - (i + j) := by omega
    rw [hsub, Bool.and_assoc]
  rw [hL, hR, xorBoolRange_swap]

theorem clMul_ne_zero_and_log2 {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) :
    clMul a b ≠ 0 ∧ (clMul a b).log2 = a.log2 + b.log2 := by
  apply log2_eq_of_testBit
  · rw [clMul_testBit]
    have hsingle := xorBoolRange_single
      (f := fun i => a.testBit i && b.testBit (a.log2 + b.log2 - i))
      (n := a.log2 + b.log2 + 1) (k := a.log2) (by omega)
      (fun i hi hne => by
        by_cases hgt : a.log2 < i
        · rw [testBit_gt_log2 ha hgt]; rfl
        · have hlt : b.log2 < a.log2 + b.log2 - i := by omega
          rw [testBit_gt_log2 hb hlt, Bool.and_false])
    rw [hsingle, Nat.add_sub_cancel_left, testBit_log2 ha, testBit_log2 hb]
    rfl
  · intro t ht
    rw [clMul_testBit]
    rw [xorBoolRange_congr (g := fun _ => false) (fun i _ => by
      by_cases hgt : a.log2 < i
      · rw [testBit_gt_log2 ha hgt]; rfl
      · have hlt : b.log2 < t - i := by omega
        rw [testBit_gt_log2 hb hlt, Bool.and_false]), xorBoolRange_false]

theorem clMul_ne_zero {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) : clMul a b ≠ 0 :=
  (clMul_ne_zero_and_log2 ha hb).1

theorem log2_clMul {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) :
    (clMul a b).log2 = a.log2 + b.log2 :=
  (clMul_ne_zero_and_log2 ha hb).2

theorem clMul_lt_two_pow {a b da db : Nat} (ha : a < 2 ^ da) (hb : b < 2 ^ db) :
    clMul a b < 2 ^ (da + db) := by
  by_cases ha0 : a = 0
  · subst ha0; rw [clMul_zero_left]; exact Nat.two_pow_pos _
  by_cases hb0 : b = 0
  · subst hb0; rw [clMul_zero_right]; exact Nat.two_pow_pos _
  have hla : a.log2 < da := (Nat.log2_lt ha0).mpr ha
  have hlb : b.log2 < db := (Nat.log2_lt hb0).mpr hb
  have hlc := log2_clMul ha0 hb0
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

/-! ### Section 3: Euclidean division, modular arithmetic, and extended GCD -/

theorem xor_shift_lt {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) (hle : b.log2 ≤ a.log2) :
    a ^^^ (b <<< (a.log2 - b.log2)) < a := by
  let k := a.log2 - b.log2
  let s := b <<< k
  have hlogs : s.log2 = a.log2 := by
    dsimp [s, k]
    rw [log2_shiftLeft hb (a.log2 - b.log2)]
    omega
  have hsne : s ≠ 0 := by
    rw [show s = b <<< k from rfl, Nat.shiftLeft_eq]
    exact Nat.mul_ne_zero hb (Nat.ne_of_gt (Nat.two_pow_pos k))
  have hlt : (a ^^^ s) < 2 ^ a.log2 := by
    apply lt_two_pow_of_testBit
    intro i hi
    rw [Nat.testBit_xor]
    by_cases heq : i = a.log2
    · subst heq
      rw [testBit_log2 ha, ← hlogs, testBit_log2 hsne]; rfl
    · have hgt : a.log2 < i := by omega
      rw [testBit_gt_log2 ha hgt, testBit_gt_log2 hsne (by omega)]; rfl
  exact Nat.lt_of_lt_of_le hlt (Nat.log2_self_le ha)

def polyDivMod (a b : Nat) : Nat × Nat :=
  if hb : b = 0 then (0, a)
  else if ha : a = 0 then (0, 0)
  else if hle : b.log2 ≤ a.log2 then
    let k := a.log2 - b.log2
    let a' := a ^^^ (b <<< k)
    let qr := polyDivMod a' b
    (qr.1 ^^^ (2 ^ k), qr.2)
  else
    (0, a)
termination_by a
decreasing_by
  exact xor_shift_lt ha hb hle

def polyDiv (a b : Nat) : Nat := (polyDivMod a b).1
def polyMod (a b : Nat) : Nat := (polyDivMod a b).2

theorem polyDivMod_spec (a b : Nat) (hb : b ≠ 0) :
    a = clMul (polyDivMod a b).1 b ^^^ (polyDivMod a b).2 ∧
    (polyDivMod a b).2 < 2 ^ b.log2 := by
  unfold polyDivMod
  rw [dite_eq_right hb]
  by_cases ha : a = 0
  · rw [dite_eq_left ha]
    refine ⟨by simp [ha, clMul_zero_left], Nat.two_pow_pos _⟩
  · rw [dite_eq_right ha]
    by_cases hle : b.log2 ≤ a.log2
    · rw [dite_eq_left hle]
      have hdec : a ^^^ (b <<< (a.log2 - b.log2)) < a := xor_shift_lt ha hb hle
      have ⟨heq, hrem⟩ := polyDivMod_spec (a ^^^ (b <<< (a.log2 - b.log2))) b hb
      refine ⟨?_, hrem⟩
      dsimp only
      rw [clMul_xor_left, clMul_two_pow_left]
      have h1 : (clMul (polyDivMod (a ^^^ (b <<< (a.log2 - b.log2))) b).1 b ^^^
          (b <<< (a.log2 - b.log2))) ^^^ (polyDivMod (a ^^^ (b <<< (a.log2 - b.log2))) b).2 =
          (clMul (polyDivMod (a ^^^ (b <<< (a.log2 - b.log2))) b).1 b ^^^
          (polyDivMod (a ^^^ (b <<< (a.log2 - b.log2))) b).2) ^^^ (b <<< (a.log2 - b.log2)) := by
        rw [Nat.xor_assoc, Nat.xor_comm (b <<< (a.log2 - b.log2)), ← Nat.xor_assoc]
      rw [h1, ← heq, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · rw [dite_eq_right hle]
      refine ⟨by simp [clMul_zero_left], ?_⟩
      have hlt : a.log2 + 1 ≤ b.log2 := by omega
      exact Nat.lt_of_lt_of_le Nat.lt_log2_self
        (Nat.pow_le_pow_right (by decide : 0 < 2) hlt)
termination_by a
decreasing_by
  exact xor_shift_lt ha hb hle

theorem polyMod_lt (a b : Nat) (hb : b ≠ 0) : polyMod a b < 2 ^ b.log2 :=
  (polyDivMod_spec a b hb).2

theorem polyDiv_add_mod (a b : Nat) (hb : b ≠ 0) :
    clMul (polyDiv a b) b ^^^ polyMod a b = a :=
  (polyDivMod_spec a b hb).1.symm

theorem polyDivMod_unique {a b q₁ r₁ q₂ r₂ : Nat} (hb : b ≠ 0)
    (h1 : a = clMul q₁ b ^^^ r₁) (hr1 : r₁ < 2 ^ b.log2)
    (h2 : a = clMul q₂ b ^^^ r₂) (hr2 : r₂ < 2 ^ b.log2) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  have hmul : clMul (q₁ ^^^ q₂) b = r₁ ^^^ r₂ := by
    rw [clMul_xor_left]
    have hEq : clMul q₁ b ^^^ r₁ = clMul q₂ b ^^^ r₂ := h1.symm.trans h2
    apply Nat.eq_of_testBit_eq
    intro i
    have hi := congrArg (fun x => x.testBit i) hEq
    simp only [Nat.testBit_xor] at hi ⊢
    cases h1i : (clMul q₁ b).testBit i <;> cases h2i : r₁.testBit i <;>
      cases h3i : (clMul q₂ b).testBit i <;> cases h4i : r₂.testBit i <;> simp_all
  have hq : q₁ ^^^ q₂ = 0 := by
    apply Classical.byContradiction
    intro hne
    have hlog := log2_clMul hne hb
    have hge : 2 ^ b.log2 ≤ clMul (q₁ ^^^ q₂) b := by
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
        (Nat.log2_self_le (clMul_ne_zero hne hb))
    have hlt := xor_lt_two_pow hr1 hr2
    omega
  have hqeq : q₁ = q₂ := xor_eq_zero_iff.mp hq
  subst hqeq
  rw [Nat.xor_self, clMul_zero_left] at hmul
  have hreq : r₁ = r₂ := xor_eq_zero_iff.mp hmul.symm
  exact ⟨rfl, hreq⟩

theorem polyMod_eq_of_eq {a b q r : Nat} (hb : b ≠ 0)
    (heq : a = clMul q b ^^^ r) (hr : r < 2 ^ b.log2) :
    polyMod a b = r := by
  have ⟨h1, h2⟩ := polyDivMod_spec a b hb
  exact (polyDivMod_unique hb h1 h2 heq hr).2

theorem polyMod_eq_self {a b : Nat} (hb : b ≠ 0) (ha : a < 2 ^ b.log2) :
    polyMod a b = a :=
  polyMod_eq_of_eq (q := 0) hb (by simp [clMul_zero_left]) ha

theorem polyMod_zero (b : Nat) (hb : b ≠ 0) : polyMod 0 b = 0 :=
  polyMod_eq_self hb (Nat.two_pow_pos _)

theorem polyMod_self (b : Nat) (hb : b ≠ 0) : polyMod b b = 0 :=
  polyMod_eq_of_eq (q := 1) hb (by simp [clMul_one_left]) (Nat.two_pow_pos _)

theorem polyMod_xor (a c b : Nat) (hb : b ≠ 0) :
    polyMod (a ^^^ c) b = polyMod a b ^^^ polyMod c b := by
  have ⟨ha1, ha2⟩ := polyDivMod_spec a b hb
  have ⟨hc1, hc2⟩ := polyDivMod_spec c b hb
  apply polyMod_eq_of_eq hb (q := polyDiv a b ^^^ polyDiv c b) _ (xor_lt_two_pow ha2 hc2)
  rw [clMul_xor_left]
  change a ^^^ c = (clMul (polyDivMod a b).1 b ^^^ clMul (polyDivMod c b).1 b) ^^^
    ((polyDivMod a b).2 ^^^ (polyDivMod c b).2)
  have hlhs : a ^^^ c = (clMul (polyDivMod a b).1 b ^^^ (polyDivMod a b).2) ^^^
      (clMul (polyDivMod c b).1 b ^^^ (polyDivMod c b).2) := by
    rw [← ha1, ← hc1]
  rw [hlhs]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases (clMul (polyDivMod a b).1 b).testBit i <;> cases (polyDivMod a b).2.testBit i <;>
    cases (clMul (polyDivMod c b).1 b).testBit i <;> cases (polyDivMod c b).2.testBit i <;> rfl

theorem polyMod_polyMod (a b : Nat) (hb : b ≠ 0) :
    polyMod (polyMod a b) b = polyMod a b :=
  polyMod_eq_self hb (polyMod_lt a b hb)

theorem polyMod_clMul_left (a c b : Nat) (hb : b ≠ 0) :
    polyMod (clMul (polyMod a b) c) b = polyMod (clMul a c) b := by
  have ⟨ha1, _⟩ := polyDivMod_spec a b hb
  have ⟨hr1, hr2⟩ := polyDivMod_spec (clMul (polyMod a b) c) b hb
  apply (polyMod_eq_of_eq hb (q := clMul (polyDiv a b) c ^^^ polyDiv (clMul (polyMod a b) c) b)
    (r := polyMod (clMul (polyMod a b) c) b) _ hr2).symm
  have hmul : clMul a c = clMul (clMul (polyDiv a b) b) c ^^^ clMul (polyMod a b) c := by
    calc clMul a c = clMul (clMul (polyDiv a b) b ^^^ polyMod a b) c := congrArg (fun x => clMul x c) ha1
      _ = clMul (clMul (polyDiv a b) b) c ^^^ clMul (polyMod a b) c := clMul_xor_left ..
  have hassoc : clMul (clMul (polyDiv a b) b) c = clMul (clMul (polyDiv a b) c) b := by
    rw [clMul_assoc, clMul_comm b c, ← clMul_assoc]
  calc clMul a c
      = clMul (clMul (polyDiv a b) c) b ^^^ clMul (polyMod a b) c := by rw [hmul, hassoc]
    _ = clMul (clMul (polyDiv a b) c) b ^^^
          (clMul (polyDiv (clMul (polyMod a b) c) b) b ^^^ polyMod (clMul (polyMod a b) c) b) :=
        congrArg (fun x => clMul (clMul (polyDiv a b) c) b ^^^ x) hr1
    _ = (clMul (clMul (polyDiv a b) c) b ^^^ clMul (polyDiv (clMul (polyMod a b) c) b) b) ^^^
          polyMod (clMul (polyMod a b) c) b := (Nat.xor_assoc ..).symm
    _ = clMul (clMul (polyDiv a b) c ^^^ polyDiv (clMul (polyMod a b) c) b) b ^^^
          polyMod (clMul (polyMod a b) c) b := by rw [clMul_xor_left]

theorem polyMod_clMul_right (a c b : Nat) (hb : b ≠ 0) :
    polyMod (clMul a (polyMod c b)) b = polyMod (clMul a c) b := by
  rw [clMul_comm, polyMod_clMul_left _ _ _ hb, clMul_comm]

theorem polyMod_clMul_self (q b : Nat) (hb : b ≠ 0) :
    polyMod (clMul q b) b = 0 :=
  polyMod_eq_of_eq (q := q) hb (by simp) (Nat.two_pow_pos _)

def polyDivides (d a : Nat) : Prop := ∃ q, a = clMul q d

theorem polyDivides_iff_mod_zero {d a : Nat} (hd : d ≠ 0) :
    polyDivides d a ↔ polyMod a d = 0 := by
  constructor
  · rintro ⟨q, rfl⟩
    exact polyMod_clMul_self q d hd
  · intro h0
    refine ⟨polyDiv a d, ?_⟩
    have h := polyDiv_add_mod a d hd
    rw [h0, Nat.xor_zero] at h
    exact h.symm

theorem polyDivides_refl (a : Nat) : polyDivides a a :=
  ⟨1, (clMul_one_left a).symm⟩

theorem polyDivides_zero (a : Nat) : polyDivides a 0 :=
  ⟨0, rfl⟩

theorem polyDivides_trans {a b c : Nat} (h1 : polyDivides a b) (h2 : polyDivides b c) :
    polyDivides a c := by
  obtain ⟨q1, rfl⟩ := h1
  obtain ⟨q2, rfl⟩ := h2
  exact ⟨clMul q2 q1, (clMul_assoc q2 q1 a).symm⟩

theorem polyDivides_xor {d a b : Nat} (ha : polyDivides d a) (hb : polyDivides d b) :
    polyDivides d (a ^^^ b) := by
  obtain ⟨qa, rfl⟩ := ha
  obtain ⟨qb, rfl⟩ := hb
  exact ⟨qa ^^^ qb, (clMul_xor_left qa qb d).symm⟩

theorem polyDivides_clMul_left {d a : Nat} (c : Nat) (h : polyDivides d a) :
    polyDivides d (clMul c a) := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨clMul c q, (clMul_assoc c q d).symm⟩

theorem polyDivides_clMul_right {d a : Nat} (c : Nat) (h : polyDivides d a) :
    polyDivides d (clMul a c) := by
  rw [clMul_comm]; exact polyDivides_clMul_left c h

theorem polyMod_lt_self {a b : Nat} (hb : b ≠ 0) : polyMod a b < b :=
  Nat.lt_of_lt_of_le (polyMod_lt a b hb) (Nat.log2_self_le hb)

/-- Extended Euclidean algorithm in `F_2[X]`: returns `(g, u, v)` with
`clMul u a ^^^ clMul v b = g` and `g ∣ a`, `g ∣ b`. -/
def polyEgcd (a b : Nat) : Nat × Nat × Nat :=
  if b = 0 then (a, 1, 0)
  else
    let q := polyDiv a b
    let r := polyMod a b
    let res := polyEgcd b r
    (res.1, res.2.2, res.2.1 ^^^ clMul q res.2.2)
termination_by b
decreasing_by
  exact polyMod_lt_self (by assumption)

theorem polyEgcd_spec (a b : Nat) :
    let (g, u, v) := polyEgcd a b
    clMul u a ^^^ clMul v b = g ∧ polyDivides g a ∧ polyDivides g b := by
  unfold polyEgcd
  by_cases hb : b = 0
  · rw [ite_eq_left hb]
    simp [hb, clMul_one_left, clMul_zero_left, polyDivides_refl, polyDivides_zero]
  · rw [ite_eq_right hb]
    have hdec : polyMod a b < b := polyMod_lt_self hb
    have ih := polyEgcd_spec b (polyMod a b)
    dsimp only at ih ⊢
    obtain ⟨hbez, hdb, hdr⟩ := ih
    have hdiv := polyDiv_add_mod a b hb
    refine ⟨?_, ?_, hdb⟩
    · -- Verify Bezout identity
      have h1 : clMul (polyEgcd b (polyMod a b)).2.2 a ^^^
          clMul ((polyEgcd b (polyMod a b)).2.1 ^^^ clMul (polyDiv a b) (polyEgcd b (polyMod a b)).2.2) b =
          clMul (polyEgcd b (polyMod a b)).2.1 b ^^^
          clMul (polyEgcd b (polyMod a b)).2.2 (polyMod a b) := by
        rw [clMul_xor_left, clMul_assoc]
        have ha_exp : clMul (polyEgcd b (polyMod a b)).2.2 a =
            clMul (polyEgcd b (polyMod a b)).2.2 (clMul (polyDiv a b) b) ^^^
            clMul (polyEgcd b (polyMod a b)).2.2 (polyMod a b) := by
          calc clMul (polyEgcd b (polyMod a b)).2.2 a
              = clMul (polyEgcd b (polyMod a b)).2.2 (clMul (polyDiv a b) b ^^^ polyMod a b) :=
                congrArg (clMul (polyEgcd b (polyMod a b)).2.2) hdiv.symm
            _ = _ := clMul_xor_right ..
        rw [ha_exp]
        have hswap : clMul (polyEgcd b (polyMod a b)).2.2 (clMul (polyDiv a b) b) =
            clMul (polyDiv a b) (clMul (polyEgcd b (polyMod a b)).2.2 b) := by
          rw [← clMul_assoc, clMul_comm (polyEgcd b (polyMod a b)).2.2 (polyDiv a b), clMul_assoc]
        rw [hswap]
        apply Nat.eq_of_testBit_eq
        intro i
        simp only [Nat.testBit_xor]
        cases (clMul (polyDiv a b) (clMul (polyEgcd b (polyMod a b)).2.2 b)).testBit i <;>
          cases (clMul (polyEgcd b (polyMod a b)).2.2 (polyMod a b)).testBit i <;>
          cases (clMul (polyEgcd b (polyMod a b)).2.1 b).testBit i <;> rfl
      rw [h1, hbez]
    · have hcomb : polyDivides (polyEgcd b (polyMod a b)).1 (clMul (polyDiv a b) b ^^^ polyMod a b) :=
        polyDivides_xor (polyDivides_clMul_left (polyDiv a b) hdb) hdr
      rwa [hdiv] at hcomb
termination_by b
decreasing_by
  exact polyMod_lt_self hb

/-! ### Section 4: Quotient field `F_2[X]/(Q)` and Fermat's Little Theorem -/

def Irreducible (Q : Nat) : Prop :=
  1 ≤ Q.log2 ∧ ∀ d, polyDivides d Q → d = 1 ∨ d = Q

theorem irreducible_ne_zero {Q : Nat} (hQ : Irreducible Q) : Q ≠ 0 := by
  intro h0
  have := hQ.1
  simp [h0] at this

theorem one_lt_two_pow_log2 {Q : Nat} (hQ : 1 ≤ Q.log2) : 1 < 2 ^ Q.log2 := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hQ
  omega

def mulMod (Q a b : Nat) : Nat := polyMod (clMul a b) Q

def powMod (Q a : Nat) : Nat → Nat
  | 0 => polyMod 1 Q
  | k + 1 => mulMod Q a (powMod Q a k)

theorem mulMod_lt (Q a b : Nat) (hQ : Q ≠ 0) : mulMod Q a b < 2 ^ Q.log2 :=
  polyMod_lt _ Q hQ

theorem mulMod_comm (Q a b : Nat) : mulMod Q a b = mulMod Q b a := by
  simp [mulMod, clMul_comm]

theorem mulMod_assoc (Q a b c : Nat) (hQ : Q ≠ 0) :
    mulMod Q (mulMod Q a b) c = mulMod Q a (mulMod Q b c) := by
  simp only [mulMod]
  rw [polyMod_clMul_left _ _ Q hQ, polyMod_clMul_right _ _ Q hQ, clMul_assoc]

theorem mulMod_one_left {Q a : Nat} (hQ : Q ≠ 0) (ha : a < 2 ^ Q.log2) :
    mulMod Q 1 a = a := by
  simp only [mulMod, clMul_one_left]
  exact polyMod_eq_self hQ ha

theorem mulMod_one_right {Q a : Nat} (hQ : Q ≠ 0) (ha : a < 2 ^ Q.log2) :
    mulMod Q a 1 = a := by
  rw [mulMod_comm, mulMod_one_left hQ ha]

theorem mulMod_zero_left (Q a : Nat) (hQ : Q ≠ 0) : mulMod Q 0 a = 0 := by
  simp [mulMod, clMul_zero_left, polyMod_zero Q hQ]

theorem mulMod_zero_right (Q a : Nat) (hQ : Q ≠ 0) : mulMod Q a 0 = 0 := by
  rw [mulMod_comm, mulMod_zero_left Q a hQ]

theorem mulMod_xor_left (Q a b c : Nat) (hQ : Q ≠ 0) :
    mulMod Q (a ^^^ b) c = mulMod Q a c ^^^ mulMod Q b c := by
  simp only [mulMod, clMul_xor_left, polyMod_xor _ _ Q hQ]

theorem mulMod_xor_right (Q a b c : Nat) (hQ : Q ≠ 0) :
    mulMod Q a (b ^^^ c) = mulMod Q a b ^^^ mulMod Q a c := by
  simp only [mulMod, clMul_xor_right, polyMod_xor _ _ Q hQ]

theorem powMod_zero_of_deg {Q a : Nat} (hQ : 1 ≤ Q.log2) : powMod Q a 0 = 1 :=
  polyMod_eq_self (by intro h0; simp [h0] at hQ) (one_lt_two_pow_log2 hQ)

theorem powMod_lt {Q a : Nat} (hQ : Q ≠ 0) (k : Nat) : powMod Q a k < 2 ^ Q.log2 := by
  cases k with
  | zero => exact polyMod_lt 1 Q hQ
  | succ k => exact mulMod_lt Q a _ hQ

theorem powMod_add {Q a : Nat} (hQ : 1 ≤ Q.log2) (m n : Nat) :
    powMod Q a (m + n) = mulMod Q (powMod Q a m) (powMod Q a n) := by
  have hne : Q ≠ 0 := by intro h0; simp [h0] at hQ
  induction m with
  | zero =>
    rw [Nat.zero_add, powMod_zero_of_deg hQ, mulMod_one_left hne (powMod_lt hne n)]
  | succ m ih =>
    rw [Nat.succ_add, powMod, powMod, ih, mulMod_assoc Q a _ _ hne]

theorem powMod_mul {Q a : Nat} (hQ : 1 ≤ Q.log2) (m n : Nat) :
    powMod Q a (m * n) = powMod Q (powMod Q a m) n := by
  induction n with
  | zero => simp [powMod_zero_of_deg hQ]
  | succ n ih =>
    rw [Nat.mul_succ, powMod_add hQ, ih, powMod, mulMod_comm]

theorem powMod_one_eq {Q : Nat} (hQ : 1 ≤ Q.log2) (n : Nat) : powMod Q 1 n = 1 := by
  have hne : Q ≠ 0 := by intro h0; simp [h0] at hQ
  induction n with
  | zero => exact powMod_zero_of_deg hQ
  | succ n ih => rw [powMod, ih, mulMod_one_left hne (one_lt_two_pow_log2 hQ)]

theorem powMod_two_eq_polyMod {Q : Nat} (hQ : 1 ≤ Q.log2) (k : Nat) :
    powMod Q 2 k = polyMod (2 ^ k) Q := by
  have hne : Q ≠ 0 := by intro h0; simp [h0] at hQ
  induction k with
  | zero => simp [powMod]
  | succ k ih =>
    rw [powMod, ih, mulMod, polyMod_clMul_right 2 (2 ^ k) Q hne]
    rw [show (2 : Nat) = 2 ^ 1 by rfl, clMul_two_pow_left, Nat.shiftLeft_eq]
    rw [← Nat.pow_succ]

/-- Multiplicative inverse in `F_2[X]/(Q)` for irreducible `Q`. -/
def invMod (Q a : Nat) : Nat := polyMod (polyEgcd a Q).2.1 Q

theorem invMod_lt {Q a : Nat} (hQ : Q ≠ 0) : invMod Q a < 2 ^ Q.log2 :=
  polyMod_lt _ Q hQ

theorem mulMod_invMod {Q a : Nat} (hQ : Irreducible Q) (ha0 : a ≠ 0) (halt : a < 2 ^ Q.log2) :
    mulMod Q (invMod Q a) a = 1 := by
  have hne : Q ≠ 0 := irreducible_ne_zero hQ
  have ⟨hbez, hda, hdQ⟩ := polyEgcd_spec a Q
  have hg_cases := hQ.2 (polyEgcd a Q).1 hdQ
  have hg_eq : (polyEgcd a Q).1 = 1 := by
    rcases hg_cases with h1 | hQeq
    · exact h1
    · exfalso
      obtain ⟨q, hqa⟩ := hda
      have hqne : q ≠ 0 := by
        intro h0; subst h0; rw [clMul_zero_left] at hqa; exact ha0 hqa
      have hlog : a.log2 = q.log2 + Q.log2 := by
        rw [hqa, hQeq]; exact log2_clMul hqne hne
      have halt_log : a.log2 < Q.log2 := (Nat.log2_lt ha0).mpr halt
      omega
  have hmod := congrArg (fun x => polyMod x Q) hbez
  rw [polyMod_xor _ _ Q hne, polyMod_clMul_self _ Q hne, Nat.xor_zero, hg_eq,
    polyMod_eq_self hne (one_lt_two_pow_log2 hQ.1)] at hmod
  simp only [mulMod, invMod]
  rw [polyMod_clMul_left _ _ Q hne]
  exact hmod

theorem mulMod_ne_zero {Q a b : Nat} (hQ : Irreducible Q)
    (ha0 : a ≠ 0) (halt : a < 2 ^ Q.log2) (hb0 : b ≠ 0) (hblt : b < 2 ^ Q.log2) :
    mulMod Q a b ≠ 0 := by
  have hne : Q ≠ 0 := irreducible_ne_zero hQ
  intro h0
  have h1 : mulMod Q (invMod Q a) (mulMod Q a b) = 0 := by
    rw [h0, mulMod_zero_right Q _ hne]
  rw [← mulMod_assoc Q _ a b hne, mulMod_invMod hQ ha0 halt, mulMod_one_left hne hblt] at h1
  exact hb0 h1

theorem mulMod_cancel_left {Q a x y : Nat} (hQ : Irreducible Q)
    (ha0 : a ≠ 0) (halt : a < 2 ^ Q.log2)
    (hx : x < 2 ^ Q.log2) (hy : y < 2 ^ Q.log2)
    (heq : mulMod Q a x = mulMod Q a y) : x = y := by
  have hne : Q ≠ 0 := irreducible_ne_zero hQ
  have h1 := congrArg (mulMod Q (invMod Q a)) heq
  rw [← mulMod_assoc Q _ a x hne, ← mulMod_assoc Q _ a y hne,
    mulMod_invMod hQ ha0 halt, mulMod_one_left hne hx, mulMod_one_left hne hy] at h1
  exact h1

private def prodMod (Q : Nat) : List Nat → Nat
  | [] => polyMod 1 Q
  | x :: xs => mulMod Q x (prodMod Q xs)

private theorem prodMod_lt (Q : Nat) (hQ : Q ≠ 0) (xs : List Nat) :
    prodMod Q xs < 2 ^ Q.log2 := by
  cases xs with
  | nil => exact polyMod_lt 1 Q hQ
  | cons x xs => exact mulMod_lt Q x _ hQ

private theorem prodMod_perm {Q : Nat} (hQ : Q ≠ 0) {xs ys : List Nat} (hp : xs.Perm ys) :
    prodMod Q xs = prodMod Q ys := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [prodMod, ih]
  | swap x y zs =>
    simp only [prodMod]
    rw [← mulMod_assoc Q y x _ hQ, mulMod_comm Q y x, mulMod_assoc Q x y _ hQ]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem prodMod_map_mul {Q a : Nat} (hQ : 1 ≤ Q.log2) (xs : List Nat) :
    prodMod Q (xs.map (mulMod Q a)) = mulMod Q (powMod Q a xs.length) (prodMod Q xs) := by
  have hne : Q ≠ 0 := by intro h0; simp [h0] at hQ
  induction xs with
  | nil =>
    simp only [List.map_nil, List.length_nil, powMod_zero_of_deg hQ, prodMod,
      polyMod_eq_self hne (one_lt_two_pow_log2 hQ)]
    exact (mulMod_one_left hne (one_lt_two_pow_log2 hQ)).symm
  | cons x xs ih =>
    simp only [List.map_cons, List.length_cons, prodMod, powMod]
    rw [ih]
    rw [← mulMod_assoc Q _ _ _ hne, mulMod_assoc Q a x _ hne, mulMod_comm Q x (powMod Q a xs.length),
      ← mulMod_assoc Q a (powMod Q a xs.length) x hne, mulMod_assoc Q (mulMod Q a (powMod Q a xs.length)) x _ hne]

private theorem prodMod_ne_zero {Q : Nat} (hQ : Irreducible Q) (xs : List Nat)
    (hmem : ∀ x ∈ xs, x ≠ 0 ∧ x < 2 ^ Q.log2) : prodMod Q xs ≠ 0 := by
  have hne : Q ≠ 0 := irreducible_ne_zero hQ
  induction xs with
  | nil =>
    simp only [prodMod, polyMod_eq_self hne (one_lt_two_pow_log2 hQ.1)]
    omega
  | cons x xs ih =>
    simp only [prodMod]
    have hx := hmem x (.head _)
    exact mulMod_ne_zero hQ hx.1 hx.2 (ih (fun y hy => hmem y (.tail _ hy))) (prodMod_lt Q hne xs)

private theorem perm_of_nodup_subset_same_len {α : Type} {xs ys : List α}
    (hndX : xs.Nodup) (hndY : ys.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) (hlen : xs.length = ys.length) :
    xs.Perm ys := by
  apply (List.perm_ext_iff_of_nodup hndX hndY).mpr
  intro z
  constructor
  · exact hsub z
  · intro hz
    apply Classical.byContradiction
    intro hnot
    have hsub2 : ∀ x ∈ z :: xs, x ∈ ys := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxm
      · exact hz
      · exact hsub x hxm
    have hndZ : (z :: xs).Nodup := List.nodup_cons.mpr ⟨hnot, hndX⟩
    have hle := hndZ.length_le_of_subset hsub2
    simp only [List.length_cons] at hle
    omega

private theorem nodup_map_of_inj_on {α β : Type} {xs : List α} {f : α → β}
    (hnd : xs.Nodup) (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hnd
    apply List.nodup_cons.mpr
    refine ⟨?_, ih htail (fun a ha b hb h => hinj a (.tail _ ha) b (.tail _ hb) h)⟩
    intro hmem
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
    have hxy := hinj x (.head _) y (.tail _ hy) hfy.symm
    exact hnot (hxy ▸ hy)

/-- Fermat's Little Theorem in `F_2[X]/(Q)` for irreducible `Q` of degree `d ≥ 1`. -/
theorem fermat_poly {Q a : Nat} (hQ : Irreducible Q) (ha0 : a ≠ 0) (halt : a < 2 ^ Q.log2) :
    powMod Q a (2 ^ Q.log2 - 1) = 1 := by
  have hne : Q ≠ 0 := irreducible_ne_zero hQ
  let units := (List.range (2 ^ Q.log2)).tail
  have hpow2 : 2 ≤ 2 ^ Q.log2 := Nat.pow_le_pow_right (by decide : 0 < 2) hQ.1
  have hrange_eq : List.range (2 ^ Q.log2) = 0 :: units := by
    have haux : ∀ k, 0 < k → List.range k = 0 :: (List.range k).tail := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => rfl
        | succ m' =>
          rw [List.range_succ, ih (Nat.zero_lt_succ m')]
          rfl
    exact haux (2 ^ Q.log2) (by omega)
  have hlen : units.length = 2 ^ Q.log2 - 1 := by
    have := congrArg List.length hrange_eq
    simp only [List.length_range, List.length_cons] at this
    omega
  have hndU : units.Nodup := by
    have hndR : (List.range (2 ^ Q.log2)).Nodup := List.nodup_range
    rw [hrange_eq] at hndR
    exact (List.nodup_cons.mp hndR).2
  have hmemU (x : Nat) : x ∈ units ↔ x ≠ 0 ∧ x < 2 ^ Q.log2 := by
    have hndR : (List.range (2 ^ Q.log2)).Nodup := List.nodup_range
    rw [hrange_eq] at hndR
    have hnot0 : 0 ∉ units := (List.nodup_cons.mp hndR).1
    constructor
    · intro hx
      have hne0 : x ≠ 0 := fun h0 => hnot0 (h0 ▸ hx)
      have hlt : x < 2 ^ Q.log2 := by
        have hmemR : x ∈ List.range (2 ^ Q.log2) := by
          rw [hrange_eq]; exact .tail _ hx
        exact List.mem_range.mp hmemR
      exact ⟨hne0, hlt⟩
    · rintro ⟨hne0, hlt⟩
      have hmemR : x ∈ List.range (2 ^ Q.log2) := List.mem_range.mpr hlt
      rw [hrange_eq] at hmemR
      rcases List.mem_cons.mp hmemR with rfl | hx
      · exact False.elim (hne0 rfl)
      · exact hx
  have hmap_sub : ∀ y ∈ units.map (mulMod Q a), y ∈ units := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hx0, hxlt⟩ := (hmemU x).mp hx
    exact (hmemU _).mpr ⟨mulMod_ne_zero hQ ha0 halt hx0 hxlt, mulMod_lt Q a x hne⟩
  have hmap_nd : (units.map (mulMod Q a)).Nodup :=
    nodup_map_of_inj_on hndU (fun x hx y hy h =>
      mulMod_cancel_left hQ ha0 halt ((hmemU x).mp hx).2 ((hmemU y).mp hy).2 h)
  have hperm : (units.map (mulMod Q a)).Perm units :=
    perm_of_nodup_subset_same_len hmap_nd hndU hmap_sub (List.length_map ..)
  have hprod_eq : prodMod Q (units.map (mulMod Q a)) = prodMod Q units :=
    prodMod_perm hne hperm
  rw [prodMod_map_mul hQ.1, hlen] at hprod_eq
  let P := prodMod Q units
  have hP0 : P ≠ 0 := prodMod_ne_zero hQ units (fun x hx => (hmemU x).mp hx)
  have hPlt : P < 2 ^ Q.log2 := prodMod_lt Q hne units
  have hcancel : mulMod Q (powMod Q a (2 ^ Q.log2 - 1)) P = mulMod Q 1 P := by
    rw [mulMod_one_left hne hPlt]
    exact hprod_eq
  rw [mulMod_comm Q _ P, mulMod_comm Q 1 P] at hcancel
  exact mulMod_cancel_left hQ hP0 hPlt (powMod_lt hne _) (one_lt_two_pow_log2 hQ.1) hcancel

theorem powMod_gcd {Q a : Nat} (hQ : Irreducible Q) (ha0 : a ≠ 0) (halt : a < 2 ^ Q.log2)
    (u v : Nat) (hu : powMod Q a u = 1) (hv : powMod Q a v = 1) :
    powMod Q a (Nat.gcd u v) = 1 := by
  have hne : Q ≠ 0 := irreducible_ne_zero hQ
  by_cases hv0 : v = 0
  · subst hv0; simpa using hu
  · have hrem : powMod Q a (u % v) = 1 := by
      have hsplit : u = v * (u / v) + u % v := (Nat.div_add_mod u v).symm
      have h1 : powMod Q a u = mulMod Q (powMod Q a (v * (u / v))) (powMod Q a (u % v)) := by
        calc powMod Q a u = powMod Q a (v * (u / v) + u % v) := congrArg (powMod Q a) hsplit
          _ = mulMod Q (powMod Q a (v * (u / v))) (powMod Q a (u % v)) := powMod_add hQ.1 _ _
      rw [hu, powMod_mul hQ.1, hv, powMod_one_eq hQ.1, mulMod_one_left hne (powMod_lt hne _)] at h1
      exact h1.symm
    have hgcd : Nat.gcd u v = Nat.gcd v (u % v) := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    rw [hgcd]
    exact powMod_gcd hQ ha0 halt v (u % v) hv hrem
termination_by v
decreasing_by
  exact Nat.mod_lt u (Nat.pos_of_ne_zero hv0)

/-! ### Section 5: Lifting-the-exponent for `2` modulo `3^(r + 1)` -/

theorem two_pow_two_mul_three_pow_mod (r : Nat) :
    ∃ c : Nat, 2 ^ (2 * 3 ^ r) = 1 + 3 ^ (r + 1) * c ∧ c % 3 ≠ 0 := by
  induction r with
  | zero =>
    exact ⟨1, by decide, by decide⟩
  | succ r ih =>
    obtain ⟨c, hpow, hmod⟩ := ih
    let B := 3 ^ (r + 1)
    let c' := c + B * c ^ 2 + 3 ^ (2 * r + 1) * c ^ 3
    have hexp : 2 ^ (2 * 3 ^ (r + 1)) = (2 ^ (2 * 3 ^ r)) ^ 3 := by
      rw [← Nat.pow_mul]
      congr 1
      rw [Nat.pow_succ]
      omega
    have hcube : (1 + B * c) ^ 3 = 1 + 3 * B * c + 3 * B ^ 2 * c ^ 2 + B ^ 3 * c ^ 3 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      have h1 : B * c * (B * c) = B * B * (c * c) := by ac_rfl
      have h2 : B * B * (c * c) * (B * c) = B * B * B * (c * c * c) := by ac_rfl
      have h3 : 3 * B * c = B * c + B * c + B * c := by
        rw [Nat.mul_assoc]; omega
      have h4 : 3 * (B * B) * (c * c) = B * B * (c * c) + B * B * (c * c) + B * B * (c * c) := by
        rw [Nat.mul_assoc]; omega
      rw [h1, h2, h3, h4]
      omega
    have h3B : 3 * B = 3 ^ (r + 2) := by
      change 3 * 3 ^ (r + 1) = 3 ^ (r + 2)
      rw [Nat.pow_succ 3 (r + 1), Nat.mul_comm]
    have hB2 : 3 * B ^ 2 = 3 ^ (r + 2) * B := by
      dsimp [B]; rw [Nat.pow_two, ← Nat.mul_assoc, h3B]
    have hB3 : B ^ 3 = 3 ^ (r + 2) * 3 ^ (2 * r + 1) := by
      dsimp [B]
      rw [← Nat.pow_mul, ← Nat.pow_add]
      congr 1; omega
    refine ⟨c', ?_, ?_⟩
    · rw [hexp, hpow, hcube, h3B, hB2, hB3]
      dsimp [c']
      grind
    · have hB_div3 : B % 3 = 0 := by
        dsimp [B]; rw [Nat.pow_succ]; omega
      have h2r_div3 : 3 ^ (2 * r + 1) % 3 = 0 := by
        rw [Nat.pow_succ]; omega
      have hterm1 : (B * c ^ 2) % 3 = 0 := by
        rw [Nat.mul_mod, hB_div3]; simp
      have hterm2 : (3 ^ (2 * r + 1) * c ^ 3) % 3 = 0 := by
        rw [Nat.mul_mod, h2r_div3]; simp
      dsimp [c']
      omega

private theorem one_add_mul_pow_mod (r c t : Nat) :
    (1 + 3 ^ (r + 1) * c) ^ t % 3 ^ (r + 2) = (1 + t * (3 ^ (r + 1) * c)) % 3 ^ (r + 2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih, ← Nat.mul_mod]
    have hexpand : (1 + t * (3 ^ (r + 1) * c)) * (1 + 3 ^ (r + 1) * c) =
        (1 + (t + 1) * (3 ^ (r + 1) * c)) + 3 ^ (r + 2) * (t * 3 ^ r * c * c) := by
      have hpow : 3 ^ (r + 1) * 3 ^ (r + 1) = 3 ^ (r + 2) * 3 ^ r := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have h1 : (t * (3 ^ (r + 1) * c)) * (3 ^ (r + 1) * c) =
          3 ^ (r + 2) * (t * 3 ^ r * c * c) := by
        calc (t * (3 ^ (r + 1) * c)) * (3 ^ (r + 1) * c)
            = t * (3 ^ (r + 1) * 3 ^ (r + 1)) * c * c := by ac_rfl
          _ = t * (3 ^ (r + 2) * 3 ^ r) * c * c := by rw [hpow]
          _ = 3 ^ (r + 2) * (t * 3 ^ r * c * c) := by ac_rfl
      grind
    rw [hexpand, Nat.add_mul_mod_self_left]

/-- Lifting-the-exponent: `3^(r + 1) ∣ (2^d - 1)` implies `2 * 3^r ∣ d`. -/
theorem three_pow_dvd_two_pow_sub_one (r d : Nat) (h : 3 ^ (r + 1) ∣ 2 ^ d - 1) :
    2 * 3 ^ r ∣ d := by
  induction r generalizing d with
  | zero =>
    have h3 : 3 ∣ 2 ^ d - 1 := by simpa using h
    have hpow : 2 ^ d % 3 = 1 := by
      have hpos : 1 ≤ 2 ^ d := Nat.two_pow_pos d
      omega
    have hmod_parity : ∀ k, 2 ^ k % 3 = if k % 2 = 0 then 1 else 2 := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
        rw [Nat.pow_succ, Nat.mul_mod, ih]
        by_cases hk : k % 2 = 0
        · simp [hk]; omega
        · have hk1 : (k + 1) % 2 = 0 := by omega
          simp [hk, hk1]
    have := hmod_parity d
    by_cases hd : d % 2 = 0
    · exact Nat.dvd_of_mod_eq_zero (by simpa using hd)
    · simp [hd] at this; omega
  | succ r ih =>
    have hsub : 3 ^ (r + 1) ∣ 2 ^ d - 1 := by
      apply Nat.dvd_trans _ h
      rw [Nat.pow_succ]
      exact Nat.dvd_mul_right ..
    obtain ⟨t, ht⟩ := ih d hsub
    obtain ⟨c, hpow, hmodc⟩ := two_pow_two_mul_three_pow_mod r
    have h2d : 2 ^ d = (1 + 3 ^ (r + 1) * c) ^ t := by
      rw [ht, Nat.pow_mul, hpow]
    have hgt1 : 1 < 3 ^ (r + 2) := by
      have h9 : 3 ^ 2 ≤ 3 ^ (r + 2) := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
      omega
    have hmod1 : 2 ^ d % 3 ^ (r + 2) = 1 := by
      have hpos : 1 ≤ 2 ^ d := Nat.two_pow_pos d
      obtain ⟨q, hq⟩ := h
      rw [show r + 1 + 1 = r + 2 from rfl] at hq
      have heq : 2 ^ d = 3 ^ (r + 2) * q + 1 := by omega
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hgt1]
    rw [h2d, one_add_mul_pow_mod] at hmod1
    have hdvd_term : 3 ^ (r + 2) ∣ t * (3 ^ (r + 1) * c) := by
      let X := t * (3 ^ (r + 1) * c)
      let M := 3 ^ (r + 2)
      have hX : (1 + X) % M = 1 := hmod1
      have hXmod : X % M = 0 := by
        have hlt := Nat.mod_lt X (show 0 < M by omega)
        rw [Nat.add_mod, Nat.mod_eq_of_lt hgt1] at hX
        by_cases h0 : X % M = 0
        · exact h0
        · by_cases htop : 1 + X % M < M
          · rw [Nat.mod_eq_of_lt htop] at hX; omega
          · have hwrap : 1 + X % M = M := by omega
            rw [hwrap, Nat.mod_self] at hX; omega
      exact Nat.dvd_of_mod_eq_zero hXmod
    have h3_dvd_tc : 3 ∣ t * c := by
      obtain ⟨q, hq⟩ := hdvd_term
      have heq : 3 ^ (r + 1) * (t * c) = 3 ^ (r + 1) * (3 * q) := by
        have hpow3 : 3 ^ (r + 2) = 3 ^ (r + 1) * 3 := Nat.pow_succ 3 (r + 1)
        rw [hpow3] at hq
        calc 3 ^ (r + 1) * (t * c) = t * (3 ^ (r + 1) * c) := by ac_rfl
          _ = 3 ^ (r + 1) * 3 * q := hq
          _ = 3 ^ (r + 1) * (3 * q) := by ac_rfl
      have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3)) heq
      exact ⟨q, hcancel⟩
    have h3_dvd_t : 3 ∣ t := by
      have hmod0 : (t * c) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3_dvd_tc
      rw [Nat.mul_mod] at hmod0
      have htm : t % 3 = 0 := by
        have ht3 : t % 3 < 3 := Nat.mod_lt t (by decide)
        have hc3 : c % 3 < 3 := Nat.mod_lt c (by decide)
        have hcasesT : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
        have hcasesC : c % 3 = 1 ∨ c % 3 = 2 := by omega
        rcases hcasesT with h | h | h
        · exact h
        · rcases hcasesC with hc | hc <;> simp [h, hc] at hmod0
        · rcases hcasesC with hc | hc <;> simp [h, hc] at hmod0
      exact Nat.dvd_of_mod_eq_zero htm
    obtain ⟨s, hs⟩ := h3_dvd_t
    refine ⟨s, ?_⟩
    rw [ht, hs, Nat.pow_succ]
    ac_rfl

/-! ### Section 6: Cyclotomic trinomial `P_r(X) = X^(2 * 3^r) + X^(3^r) + 1` -/

def trinomialDeg (r : Nat) : Nat := 2 * 3 ^ r

def trinomial (r : Nat) : Nat := 2 ^ (2 * 3 ^ r) ^^^ 2 ^ (3 ^ r) ^^^ 1

theorem trinomial_testBit (r i : Nat) :
    (trinomial r).testBit i =
      (decide (2 * 3 ^ r = i) ^^ decide (3 ^ r = i) ^^ decide (0 = i)) := by
  simp only [trinomial, Nat.testBit_xor, testBit_two_pow_eq]
  rw [show (1 : Nat) = 2 ^ 0 by rfl, testBit_two_pow_eq]

theorem trinomial_ne_zero_and_log2 (r : Nat) :
    trinomial r ≠ 0 ∧ (trinomial r).log2 = 2 * 3 ^ r := by
  have hpos : 0 < 3 ^ r := Nat.pow_pos (by decide : 0 < 3)
  apply log2_eq_of_testBit
  · rw [trinomial_testBit]
    have h1 : 3 ^ r ≠ 2 * 3 ^ r := by omega
    have h2 : 0 ≠ 2 * 3 ^ r := by omega
    simp [h1, h2]
  · intro i hi
    rw [trinomial_testBit]
    have h1 : 2 * 3 ^ r ≠ i := by omega
    have h2 : 3 ^ r ≠ i := by omega
    have h3 : 0 ≠ i := by omega
    simp [h1, h2, h3]

theorem trinomial_ne_zero (r : Nat) : trinomial r ≠ 0 :=
  (trinomial_ne_zero_and_log2 r).1

theorem log2_trinomial (r : Nat) : (trinomial r).log2 = 2 * 3 ^ r :=
  (trinomial_ne_zero_and_log2 r).2

theorem trinomial_mul_factor (r : Nat) :
    clMul (trinomial r) (2 ^ (3 ^ r) ^^^ 1) = 2 ^ (3 ^ (r + 1)) ^^^ 1 := by
  simp only [trinomial, clMul_xor_left, clMul_xor_right, clMul_two_pow_left,
    clMul_one_left, clMul_one_right, Nat.shiftLeft_eq]
  have h1 : 2 ^ (3 ^ r) * 2 ^ (2 * 3 ^ r) = 2 ^ (3 ^ (r + 1)) := by
    rw [← Nat.pow_add, Nat.pow_succ]; congr 1; omega
  have h2 : 2 ^ (3 ^ r) * 2 ^ (3 ^ r) = 2 ^ (2 * 3 ^ r) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [h1, h2]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases (2 ^ (3 ^ (r + 1))).testBit i <;> cases (2 ^ (2 * 3 ^ r)).testBit i <;>
    cases (2 ^ (3 ^ r)).testBit i <;> cases (1 : Nat).testBit i <;> rfl

/-- Every polynomial of degree `≥ 1` has an irreducible divisor. -/
theorem exists_irreducible_dvd (P : Nat) (hP : 1 ≤ P.log2) :
    ∃ Q, Irreducible Q ∧ polyDivides Q P := by
  suffices aux : ∀ d P, P.log2 ≤ d → 1 ≤ P.log2 → ∃ Q, Irreducible Q ∧ polyDivides Q P from
    aux P.log2 P (Nat.le_refl _) hP
  intro d
  induction d with
  | zero => intro P hle hge; omega
  | succ d ih =>
    intro P hle hge
    by_cases hirr : Irreducible P
    · exact ⟨P, hirr, polyDivides_refl P⟩
    · have hnot : ¬ (∀ Q, polyDivides Q P → Q = 1 ∨ Q = P) := by
        intro hall; exact hirr ⟨hge, hall⟩
      have hex : ∃ Q, polyDivides Q P ∧ Q ≠ 1 ∧ Q ≠ P := by
        apply Classical.byContradiction
        intro hno
        apply hnot
        intro Q hQ
        apply Classical.byContradiction
        intro hnor
        apply hno
        exact ⟨Q, hQ, fun h1 => hnor (.inl h1), fun h2 => hnor (.inr h2)⟩
      obtain ⟨Q, hQP, hQ1, hQPne⟩ := hex
      obtain ⟨R, hPR⟩ := hQP
      have hPne : P ≠ 0 := by intro h0; simp [h0] at hge
      have hQne : Q ≠ 0 := by
        intro h0; subst h0; rw [clMul_zero_right] at hPR; exact hPne hPR
      have hRne : R ≠ 0 := by
        intro h0; subst h0; rw [clMul_zero_left] at hPR; exact hPne hPR
      have hR1 : R ≠ 1 := by
        intro h1; subst h1; rw [clMul_one_left] at hPR; exact hQPne hPR.symm
      have hQlog_pos : 1 ≤ Q.log2 := by
        by_cases h0 : Q.log2 = 0
        · have hlt : Q < 2 ^ 1 := by
            have := Nat.lt_log2_self (n := Q)
            rw [h0] at this; exact this
          omega
        · omega
      have hRlog_pos : 1 ≤ R.log2 := by
        by_cases h0 : R.log2 = 0
        · have hlt : R < 2 ^ 1 := by
            have := Nat.lt_log2_self (n := R)
            rw [h0] at this; exact this
          omega
        · omega
      have hsum : P.log2 = R.log2 + Q.log2 := by
        rw [hPR]; exact log2_clMul hRne hQne
      obtain ⟨I, hIirr, hIQ⟩ := ih Q (by omega) hQlog_pos
      exact ⟨I, hIirr, polyDivides_trans hIQ ⟨R, hPR⟩⟩

private theorem dvd_three_pow_cases (r g : Nat) (hg : g ∣ 3 ^ (r + 1)) :
    g = 3 ^ (r + 1) ∨ g ∣ 3 ^ r := by
  induction r generalizing g with
  | zero =>
    have hle : g ≤ 3 := Nat.le_of_dvd (by decide) hg
    have hpos : 0 < g := Nat.pos_of_dvd_of_pos hg (by decide)
    have hcases : g = 1 ∨ g = 2 ∨ g = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact .inr (Nat.one_dvd _)
    · exfalso; obtain ⟨k, hk⟩ := hg; omega
    · exact .inl rfl
  | succ r ih =>
    by_cases h3 : 3 ∣ g
    · obtain ⟨g', rfl⟩ := h3
      have hsub : g' ∣ 3 ^ (r + 1) := by
        obtain ⟨k, hk⟩ := hg
        refine ⟨k, ?_⟩
        have hpow : 3 ^ (r + 2) = 3 * 3 ^ (r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow, Nat.mul_assoc] at hk
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hk
      rcases ih g' hsub with rfl | hdvd
      · left; rw [Nat.pow_succ 3 (r + 1), Nat.mul_comm]
      · right
        obtain ⟨k, hk⟩ := hdvd
        refine ⟨k, ?_⟩
        rw [Nat.pow_succ, Nat.mul_comm (3 ^ r), hk, Nat.mul_assoc]
    · -- `gcd(g, 3) = 1` and `g ∣ 3^(r+2)` implies `g = 1`
      right
      have h1 : g = 1 := by
        have hpos : 0 < g := Nat.pos_of_dvd_of_pos hg (Nat.pow_pos (by decide))
        have hcop : Nat.Coprime g 3 := by
          unfold Nat.Coprime
          have hdvd3 : Nat.gcd g 3 ∣ 3 := Nat.gcd_dvd_right g 3
          have hdvdg : Nat.gcd g 3 ∣ g := Nat.gcd_dvd_left g 3
          have hle : Nat.gcd g 3 ≤ 3 := Nat.le_of_dvd (by decide) hdvd3
          have hgpos : 0 < Nat.gcd g 3 := Nat.gcd_pos_of_pos_right g (by decide)
          have hcases : Nat.gcd g 3 = 1 ∨ Nat.gcd g 3 = 2 ∨ Nat.gcd g 3 = 3 := by omega
          rcases hcases with h | h | h
          · exact h
          · exfalso; rw [h] at hdvd3; obtain ⟨k, hk⟩ := hdvd3; omega
          · exfalso; rw [h] at hdvdg; exact h3 hdvdg
        have hcopPow : Nat.Coprime g (3 ^ (r + 2)) := hcop.pow_right (r + 2)
        have hdvd1 : g ∣ Nat.gcd g (3 ^ (r + 2)) := Nat.dvd_gcd (Nat.dvd_refl g) hg
        rw [hcopPow] at hdvd1
        exact Nat.eq_one_of_dvd_one hdvd1
      rw [h1]; exact Nat.one_dvd _

/-- Main irreducibility theorem: `P_r(X) = X^(2 * 3^r) + X^(3^r) + 1` is irreducible
over `F_2` for every `r : Nat`. -/
theorem trinomial_irreducible (r : Nat) : Irreducible (trinomial r) := by
  have hdeg : (trinomial r).log2 = 2 * 3 ^ r := log2_trinomial r
  have hpos3 : 0 < 3 ^ r := Nat.pow_pos (by decide : 0 < 3)
  have hdeg1 : 1 ≤ (trinomial r).log2 := by omega
  refine ⟨hdeg1, fun d hd => ?_⟩
  by_cases hd1 : d = 1
  · exact .inl hd1
  · right
    obtain ⟨q, hqd⟩ := hd
    have hPne : trinomial r ≠ 0 := trinomial_ne_zero r
    have hdne : d ≠ 0 := by
      intro h0; subst h0; rw [clMul_zero_right] at hqd; exact hPne hqd
    have hqne : q ≠ 0 := by
      intro h0; subst h0; rw [clMul_zero_left] at hqd; exact hPne hqd
    have hdlog1 : 1 ≤ d.log2 := by
      by_cases h0 : d.log2 = 0
      · have hlt : d < 2 ^ 1 := by
          have := Nat.lt_log2_self (n := d)
          rw [h0] at this; exact this
        omega
      · omega
    obtain ⟨Q, hQirr, hQd⟩ := exists_irreducible_dvd d hdlog1
    have hQP : polyDivides Q (trinomial r) := polyDivides_trans hQd ⟨q, hqd⟩
    have hQne : Q ≠ 0 := irreducible_ne_zero hQirr
    -- First show `Q.log2 ≥ 2 * 3^r`!
    -- Step 1: `X^(3^(r+1)) ≡ 1 (mod Q)`
    have hX_pow_big : powMod Q 2 (3 ^ (r + 1)) = 1 := by
      have hdvd_big : polyDivides Q (2 ^ (3 ^ (r + 1)) ^^^ 1) := by
        rw [← trinomial_mul_factor r]
        exact polyDivides_clMul_right _ hQP
      have hmod0 : polyMod (2 ^ (3 ^ (r + 1)) ^^^ 1) Q = 0 :=
        (polyDivides_iff_mod_zero hQne).mp hdvd_big
      rw [polyMod_xor _ _ Q hQne, polyMod_eq_self hQne (one_lt_two_pow_log2 hQirr.1)] at hmod0
      rw [powMod_two_eq_polyMod hQirr.1]
      exact xor_eq_zero_iff.mp hmod0
    -- Step 2: `X^(3^r) ≢ 1 (mod Q)`
    have hX_pow_small_ne : powMod Q 2 (3 ^ r) ≠ 1 := by
      intro heq
      have hmodP : polyMod (trinomial r) Q = 0 := (polyDivides_iff_mod_zero hQne).mp hQP
      have hmod2 : polyMod (2 ^ (3 ^ r)) Q = 1 := by
        rw [← powMod_two_eq_polyMod hQirr.1]; exact heq
      have hmod22 : polyMod (2 ^ (2 * 3 ^ r)) Q = 1 := by
        rw [← powMod_two_eq_polyMod hQirr.1, Nat.mul_comm, powMod_mul hQirr.1, heq, powMod_one_eq hQirr.1]
      have hcalc : polyMod (trinomial r) Q = 1 := by
        unfold trinomial
        rw [polyMod_xor _ _ Q hQne, polyMod_xor _ _ Q hQne, hmod22, hmod2,
          polyMod_eq_self hQne (one_lt_two_pow_log2 hQirr.1)]
        decide
      omega
    -- Step 3: `Q.log2 ≥ 2` (since if `Q.log2 = 1`, `2^1 - 1 = 1` so `2 ≡ 1` or `2 ≡ 0`)
    have h2lt : 2 < 2 ^ Q.log2 := by
      by_cases h1 : Q.log2 = 1
      · exfalso
        -- Only polynomials of degree 1 are `2` (`X`) and `3` (`X+1`).
        -- Neither divides `trinomial r` (which has bit 0 = 1 and odd weight 3).
        have hlt4 : Q < 4 := by
          have := Nat.lt_log2_self (n := Q)
          rw [h1] at this; exact this
        have hge2 : 2 ≤ Q := by
          have := Nat.log2_self_le hQne
          rw [h1] at this; exact this
        have hQ23 : Q = 2 ∨ Q = 3 := by omega
        rcases hQ23 with rfl | rfl
        · -- `Q = 2`: `powMod 2 2 (3^(r+1)) = 0 ≠ 1`
          have h0 : polyMod (2 ^ (3 ^ (r + 1))) 2 = 0 := by
            have hdvd : polyDivides 2 (2 ^ (3 ^ (r + 1))) := by
              have hpos' : 0 < 3 ^ (r + 1) := Nat.pow_pos (by decide)
              refine ⟨2 ^ (3 ^ (r + 1) - 1), ?_⟩
              rw [clMul_two_pow_left, Nat.shiftLeft_eq]
              rw [show (2 : Nat) = 2 ^ 1 by rfl, ← Nat.pow_add]
              congr 1; omega
            exact (polyDivides_iff_mod_zero (by decide)).mp hdvd
          rw [powMod_two_eq_polyMod hQirr.1, h0] at hX_pow_big
          omega
        · -- `Q = 3`: `2 ≡ 1 (mod 3)` so `powMod 3 2 (3^r) = 1`, contradicting `hX_pow_small_ne`
          have h21 : polyMod 2 3 = 1 :=
            polyMod_eq_of_eq (q := 1) (r := 1) (by decide) (by decide) (by decide)
          have hpow1 : ∀ k, powMod 3 2 k = 1 := by
            intro k
            induction k with
            | zero => exact powMod_zero_of_deg (by decide)
            | succ k ih =>
              rw [powMod, ih, mulMod, clMul_one_right, h21]
          exact hX_pow_small_ne (hpow1 (3 ^ r))
      · have hge2 : 2 ≤ Q.log2 := by have := hQirr.1; omega
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hge2
        omega
    -- Step 4: Fermat's Little Theorem gives `powMod Q 2 (2^Q.log2 - 1) = 1`
    have hferm : powMod Q 2 (2 ^ Q.log2 - 1) = 1 :=
      fermat_poly hQirr (by decide) h2lt
    -- Step 5: `powMod Q 2 g = 1` where `g = gcd(3^(r+1), 2^Q.log2 - 1)`
    let g := Nat.gcd (3 ^ (r + 1)) (2 ^ Q.log2 - 1)
    have hpow_g : powMod Q 2 g = 1 :=
      powMod_gcd hQirr (by decide) h2lt _ _ hX_pow_big hferm
    have hg_eq : g = 3 ^ (r + 1) := by
      rcases dvd_three_pow_cases r g (Nat.gcd_dvd_left ..) with h | hdvd
      · exact h
      · exfalso
        obtain ⟨k, hk⟩ := hdvd
        have h1 : powMod Q 2 (3 ^ r) = 1 := by
          rw [hk, powMod_mul hQirr.1, hpow_g, powMod_one_eq hQirr.1]
        exact hX_pow_small_ne h1
    have h3dvd : 3 ^ (r + 1) ∣ 2 ^ Q.log2 - 1 := by
      rw [← hg_eq]; exact Nat.gcd_dvd_right ..
    have h23dvd : 2 * 3 ^ r ∣ Q.log2 :=
      three_pow_dvd_two_pow_sub_one r Q.log2 h3dvd
    have hQge : 2 * 3 ^ r ≤ Q.log2 :=
      Nat.le_of_dvd (by have := hQirr.1; omega) h23dvd
    -- Step 6: Since `Q ∣ d ∣ trinomial r` and `Q.log2 ≥ (trinomial r).log2`, we get `d = trinomial r`!
    obtain ⟨u, hu⟩ := hQd
    have hune : u ≠ 0 := by
      intro h0; subst h0; rw [clMul_zero_left] at hu; exact hdne hu
    have hlog_d : d.log2 = u.log2 + Q.log2 := by rw [hu]; exact log2_clMul hune hQne
    have hlog_P : (trinomial r).log2 = q.log2 + d.log2 := by rw [hqd]; exact log2_clMul hqne hdne
    have hqlog0 : q.log2 = 0 := by omega
    have hqeq1 : q = 1 := by
      have hlt : q < 2 ^ 1 := by
        have := Nat.lt_log2_self (n := q)
        rw [hqlog0] at this; exact this
      omega
    rw [hqeq1, clMul_one_left] at hqd
    exact hqd.symm

/-! ### Section 7: Polynomial evaluation & explicit Lagrange isolation over `GF(2^{2 * 3^r})` -/

/-- Evaluate polynomial `cs = [a₀, a₁, ..., a_{K-1}]` at `z` in `GF(2^{2 * 3^r})`. -/
def evalPolyGF (r : Nat) (cs : List Nat) (z : Nat) : Nat :=
  match cs with
  | [] => 0
  | a :: rest => polyMod a (trinomial r) ^^^ mulMod (trinomial r) z (evalPolyGF r rest z)

theorem evalPolyGF_lt (r : Nat) (cs : List Nat) (z : Nat) :
    evalPolyGF r cs z < 2 ^ (2 * 3 ^ r) := by
  have hQne := trinomial_ne_zero r
  have hdeg := log2_trinomial r
  induction cs with
  | nil => exact Nat.two_pow_pos _
  | cons a rest ih =>
    simp only [evalPolyGF]
    apply xor_lt_two_pow
    · rw [← hdeg]; exact polyMod_lt a (trinomial r) hQne
    · rw [← hdeg]; exact mulMod_lt (trinomial r) z _ hQne

/-- Explicit sum formula: `evalPolyGF r cs z = XOR_{j < cs.length} mulMod P_r cs[j] (powMod P_r z j)`. -/
def evalPolySumAux (r z : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | j, a :: rest =>
      mulMod (trinomial r) a (powMod (trinomial r) z j) ^^^ evalPolySumAux r z (j + 1) rest

theorem evalPolyGF_eq_sum (r : Nat) (cs : List Nat) (z : Nat) :
    evalPolyGF r cs z = evalPolySumAux r z 0 cs := by
  have hQne := trinomial_ne_zero r
  have hdeg := log2_trinomial r
  have hdeg1 : 1 ≤ (trinomial r).log2 := by
    have := Nat.pow_pos (a := 3) (n := r) (by decide); omega
  have hshift : ∀ (j : Nat) (ds : List Nat),
      mulMod (trinomial r) (powMod (trinomial r) z j) (evalPolyGF r ds z) =
        evalPolySumAux r z j ds := by
    intro j ds
    induction ds generalizing j with
    | nil =>
      simp [evalPolyGF, evalPolySumAux, mulMod_zero_right _ _ hQne]
    | cons a rest ih =>
      simp only [evalPolyGF, evalPolySumAux, mulMod_xor_right _ _ _ _ hQne]
      congr 1
      · simp only [mulMod]
        rw [polyMod_clMul_right _ _ _ hQne, clMul_comm]
      · rw [← mulMod_assoc _ _ z _ hQne, mulMod_comm _ _ z]
        exact ih (j + 1)
  have h0 := hshift 0 cs
  rw [powMod_zero_of_deg hdeg1, mulMod_one_left hQne (by rw [hdeg]; exact evalPolyGF_lt r cs z)] at h0
  exact h0

/-- Multiply polynomial `cs` by `(c * Z + d)` in `GF(2^{2 * 3^r})[Z]`. -/
private def mulLinearAux (r c d prev : Nat) : List Nat → List Nat
  | [] => [mulMod (trinomial r) c prev]
  | a :: rest =>
      (mulMod (trinomial r) d a ^^^ mulMod (trinomial r) c prev) :: mulLinearAux r c d a rest

private def mulLinear (r c d : Nat) (cs : List Nat) : List Nat :=
  mulLinearAux r c d 0 cs

private theorem mulLinearAux_length (r c d prev : Nat) (cs : List Nat) :
    (mulLinearAux r c d prev cs).length = cs.length + 1 := by
  induction cs generalizing prev with
  | nil => rfl
  | cons a rest ih => simp [mulLinearAux, ih]

private theorem mulLinearAux_lt (r c d prev : Nat) (cs : List Nat) :
    ∀ x ∈ mulLinearAux r c d prev cs, x < 2 ^ (2 * 3 ^ r) := by
  have hQne := trinomial_ne_zero r
  have hdeg := log2_trinomial r
  induction cs generalizing prev with
  | nil =>
    intro x hx
    simp only [mulLinearAux, List.mem_singleton] at hx
    subst hx
    rw [← hdeg]; exact mulMod_lt _ _ _ hQne
  | cons a rest ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | htail
    · apply xor_lt_two_pow <;> (rw [← hdeg]; exact mulMod_lt _ _ _ hQne)
    · exact ih a x htail

private theorem evalPolyGF_mulLinearAux (r c d prev : Nat) (cs : List Nat) (z : Nat) :
    evalPolyGF r (mulLinearAux r c d prev cs) z =
      mulMod (trinomial r) c prev ^^^
      mulMod (trinomial r) (mulMod (trinomial r) c z ^^^ d) (evalPolyGF r cs z) := by
  have hQne := trinomial_ne_zero r
  have hdeg := log2_trinomial r
  induction cs generalizing prev with
  | nil =>
    simp only [mulLinearAux, evalPolyGF, mulMod_zero_right _ _ hQne, Nat.xor_zero]
    rw [polyMod_eq_self hQne (mulMod_lt _ _ _ hQne)]
  | cons a rest ih =>
    simp only [mulLinearAux, evalPolyGF]
    rw [ih a]
    have hpoly_eq : polyMod (mulMod (trinomial r) d a ^^^ mulMod (trinomial r) c prev) (trinomial r) =
        mulMod (trinomial r) d a ^^^ mulMod (trinomial r) c prev :=
      polyMod_eq_self hQne (xor_lt_two_pow (mulMod_lt _ _ _ hQne) (mulMod_lt _ _ _ hQne))
    rw [hpoly_eq]
    rw [mulMod_xor_right _ z _ _ hQne]
    have hterm1 : mulMod (trinomial r) (mulMod (trinomial r) c z ^^^ d) (polyMod a (trinomial r)) =
        mulMod (trinomial r) z (mulMod (trinomial r) c a) ^^^ mulMod (trinomial r) d a := by
      rw [mulMod_xor_left _ _ d _ hQne]
      congr 1
      · simp only [mulMod]
        rw [polyMod_clMul_right _ _ _ hQne, polyMod_clMul_left _ _ _ hQne, polyMod_clMul_right _ _ _ hQne]
        congr 1
        rw [clMul_comm c z, clMul_assoc]
      · simp only [mulMod, polyMod_clMul_right _ _ _ hQne]
    have hterm3 : mulMod (trinomial r) z (mulMod (trinomial r) (mulMod (trinomial r) c z ^^^ d) (evalPolyGF r rest z)) =
        mulMod (trinomial r) (mulMod (trinomial r) c z ^^^ d) (mulMod (trinomial r) z (evalPolyGF r rest z)) := by
      rw [← mulMod_assoc _ _ _ _ hQne, mulMod_comm _ z _, mulMod_assoc _ _ _ _ hQne]
    rw [mulMod_xor_right _ (mulMod (trinomial r) c z ^^^ d) _ _ hQne, hterm1, hterm3]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor]
    cases (mulMod (trinomial r) d a).testBit i <;>
      cases (mulMod (trinomial r) c prev).testBit i <;>
      cases (mulMod (trinomial r) z (mulMod (trinomial r) c a)).testBit i <;>
      cases (mulMod (trinomial r) (mulMod (trinomial r) c z ^^^ d)
        (mulMod (trinomial r) z (evalPolyGF r rest z))).testBit i <;> rfl

/-- Explicit Lagrange isolating polynomial in `GF(2^{2 * 3^r})[Z]`:
given `z₀ < 2^m` and a list `zs` of points `< 2^m` distinct from `z₀`, returns
a coefficient list `cs` of length `zs.length + 1` such that `evalPolyGF r cs z₀ = 1`
and `evalPolyGF r cs u = 0` for every `u ∈ zs`. -/
theorem exists_lagrange_isolating (r z₀ : Nat) (hz₀ : z₀ < 2 ^ (2 * 3 ^ r))
    (zs : List Nat) (hzs : ∀ u ∈ zs, u < 2 ^ (2 * 3 ^ r) ∧ u ≠ z₀) :
    ∃ cs : List Nat, cs.length = zs.length + 1 ∧
      (∀ c ∈ cs, c < 2 ^ (2 * 3 ^ r)) ∧
      evalPolyGF r cs z₀ = 1 ∧
      (∀ u ∈ zs, evalPolyGF r cs u = 0) := by
  have hIrr := trinomial_irreducible r
  have hQne := trinomial_ne_zero r
  have hdeg := log2_trinomial r
  have hdeg1 : 1 ≤ (trinomial r).log2 := hIrr.1
  induction zs with
  | nil =>
    refine ⟨[1], rfl, ?_, ?_, by simp⟩
    · intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      rw [← hdeg]; exact one_lt_two_pow_log2 hdeg1
    · simp only [evalPolyGF, mulMod_zero_right _ _ hQne, Nat.xor_zero]
      exact polyMod_eq_self hQne (one_lt_two_pow_log2 hdeg1)
  | cons u rest ih =>
    obtain ⟨hu_lt, hu_ne⟩ := hzs u (.head _)
    obtain ⟨cs, hlen, hlt, hhit, hzero⟩ := ih (fun v hv => hzs v (.tail _ hv))
    let diff := z₀ ^^^ u
    have hdiff_ne : diff ≠ 0 := by
      intro h0
      exact hu_ne (xor_eq_zero_iff.mp h0).symm
    have hdiff_lt : diff < 2 ^ (trinomial r).log2 := by
      rw [hdeg]; exact xor_lt_two_pow hz₀ hu_lt
    let c := invMod (trinomial r) diff
    let d := mulMod (trinomial r) c u
    let cs' := mulLinear r c d cs
    refine ⟨cs', ?_, ?_, ?_, ?_⟩
    · simp [cs', mulLinear, mulLinearAux_length, hlen]
    · exact mulLinearAux_lt r c d 0 cs
    · -- Evaluate at `z₀`
      simp only [cs', mulLinear, evalPolyGF_mulLinearAux, mulMod_zero_right _ _ hQne, Nat.zero_xor, hhit]
      rw [mulMod_one_right hQne (xor_lt_two_pow (mulMod_lt _ _ _ hQne) (mulMod_lt _ _ _ hQne))]
      have hlin : mulMod (trinomial r) c z₀ ^^^ d = mulMod (trinomial r) c diff := by
        dsimp [d, diff]
        rw [mulMod_xor_right _ c z₀ u hQne]
      rw [hlin]
      exact mulMod_invMod hIrr hdiff_ne hdiff_lt
    · -- Evaluate at any `v ∈ u :: rest`
      intro v hv
      simp only [cs', mulLinear, evalPolyGF_mulLinearAux, mulMod_zero_right _ _ hQne, Nat.zero_xor]
      rcases List.mem_cons.mp hv with rfl | hv_rest
      · -- `v = u`: linear factor `c * u ^^^ c * u = 0`
        dsimp [d]
        rw [Nat.xor_self, mulMod_zero_left _ _ hQne]
      · -- `v ∈ rest`: IH gives `evalPolyGF r cs v = 0`
        rw [hzero v hv_rest, mulMod_zero_right _ _ hQne]

/-- Bitwise expansion of `mulMod (trinomial r) a w` into basis powers `2^l`. -/
def xorBasisMulAux (r a w : Nat) : Nat → Nat
  | 0 => 0
  | l + 1 =>
      xorBasisMulAux r a w l ^^^
        (if a.testBit l then mulMod (trinomial r) (2 ^ l) w else 0)

theorem mulMod_eq_xorBasisMul (r a w m : Nat) (ha : a < 2 ^ m) :
    mulMod (trinomial r) a w = xorBasisMulAux r a w m := by
  have hQne := trinomial_ne_zero r
  have haux : ∀ k, xorBasisMulAux r a w k = mulMod (trinomial r) (a % 2 ^ k) w := by
    intro k
    induction k with
    | zero =>
      simp only [xorBasisMulAux, Nat.pow_zero, Nat.mod_one]
      exact (mulMod_zero_left _ _ hQne).symm
    | succ k ih =>
      simp only [xorBasisMulAux, ih]
      have hsplit : a % 2 ^ (k + 1) = (a % 2 ^ k) ^^^ (if a.testBit k then 2 ^ k else 0) := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
        by_cases hi : i < k
        · have hik : i < k + 1 := by omega
          have hne : k ≠ i := by omega
          cases a.testBit k <;> simp [hi, hik, hne]
        · by_cases heq : i = k
          · subst heq
            cases a.testBit i <;> simp
          · have hgt : ¬ (i < k + 1) := by omega
            have hne : k ≠ i := by omega
            cases a.testBit k <;> simp [hi, hgt, hne]
      rw [hsplit, mulMod_xor_left _ _ _ _ hQne]
      cases a.testBit k
      · simp [mulMod_zero_left _ _ hQne]
      · rfl
  rw [haux m, Nat.mod_eq_of_lt ha]

end PnpResearch.TrinomialField

