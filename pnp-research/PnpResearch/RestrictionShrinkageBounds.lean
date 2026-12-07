import Std

namespace PnpResearch

/-- Integer budgets for combining the read-once block decomposition,
the color-class tail bound and the union over nonempty colors. -/
theorem restriction_shrinkage_bounds (h e L s m t a : Nat)
    (_hp : 0 < h) (ep : 0 < e) (size : (2^h)^2 ≤ s)
    (logBudget : s*2^e ≤ 2^L) (blocks : m*(2^h)^2 ≤ 18*s) (readPos : 0 < t) :
    (8*L)*(2^h)^2 ≤ (128+36*a)*(2^h)^2*L ∧
    (2*(m*a)+((2^h)^2*(2*t)+1)*(2+(8*L)*(2^h)^2))*(2^h)^2 ≤
      (128+36*a)*(s+t*((2^h)^6*L)) ∧
    m*2^e ≤ 2^(8*L) := by
  let Q := 2^h
  let b := Q^2
  have bp : 0 < b := Nat.pow_pos (Nat.two_pow_pos _) (n := 2)
  have sp : 0 < s := Nat.lt_of_lt_of_le bp size
  have lp : 0 < L := by
    apply Classical.byContradiction
    intro zero
    have lz : L = 0 := by omega
    have enough := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ e by omega)
    have bigger := Nat.le_mul_of_pos_left (2^e) sp
    simp only [lz, Nat.pow_zero] at logBudget
    omega
  change 8*L*b ≤ (128+36*a)*b*L ∧
    (2*(m*a)+(b*(2*t)+1)*(2+8*L*b))*b ≤ (128+36*a)*(s+t*(Q^6*L)) ∧ _
  have c₁ : b*(2*t)+1 ≤ 3*t*b := by
    have pos := Nat.mul_pos readPos bp
    rw [show b*(2*t) = 2*(t*b) by ac_rfl, Nat.mul_assoc]
    omega
  have c₂ : 2+8*L*b ≤ 10*L*b := by
    have pos := Nat.mul_pos lp bp
    rw [Nat.mul_assoc, Nat.mul_assoc]
    omega
  have first : 2*(m*a)*b ≤ (36*a)*s := calc
    2*(m*a)*b = (2*a)*(m*b) := by ac_rfl
    _ ≤ (2*a)*(18*s) := Nat.mul_le_mul_left _ blocks
    _ = (36*a)*s := by rw [show 36=2*18 by decide]; ac_rfl
  have second : (b*(2*t)+1)*(2+8*L*b)*b ≤ 30*(t*(Q^6*L)) := calc
    _ ≤ (3*t*b)*(10*L*b)*b := Nat.mul_le_mul_right _ (Nat.mul_le_mul c₁ c₂)
    _ = 30*(t*(Q^6*L)) := by
      rw [show Q^6 = b*b*b by simp only [b, ← Nat.pow_add]]
      rw [show 30=3*10 by decide]
      ac_rfl
  refine ⟨?_, ?_, ?_⟩
  · calc
      8*L*b = 8*b*L := by ac_rfl
      _ ≤ (128+36*a)*b*L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  · rw [Nat.add_mul, Nat.mul_add (128+36*a)]
    exact Nat.add_le_add
      (Nat.le_trans first (Nat.mul_le_mul_right s (show 36*a ≤ 128+36*a by omega)))
      (Nat.le_trans second (Nat.mul_le_mul_right _ (show 30 ≤ 128+36*a by omega)))
  · have small : m ≤ 18*s := Nat.le_trans (Nat.le_mul_of_pos_right m bp) blocks
    calc
      m*2^e ≤ (18*s)*2^e := Nat.mul_le_mul_right _ small
      _ = 18*(s*2^e) := Nat.mul_assoc _ _ _
      _ ≤ 2^5*2^L := Nat.mul_le_mul (by decide) logBudget
      _ = 2^(5+L) := (Nat.pow_add _ _ _).symm
      _ ≤ 2^(8*L) := Nat.pow_le_pow_right (by decide) (by omega)

end PnpResearch
