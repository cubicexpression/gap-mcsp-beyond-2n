import Std

namespace PnpResearch.AnchorDescent

/-- A projection strips at least d - 10 q rows and loses at most 3 q
units of deficit. Under these two bounds a counterexample to the
squared two-anchor estimate is also a counterexample at the child. -/
theorem smaller_counterexample {m m' d d' q : Int}
    (qpos : 0 < q) (md : d ≤ 2*m) (dpos : 0 ≤ d) (child : 0 ≤ d')
    (bad : 100*m*q < d*d) (rows : m' + d ≤ m + 10*q)
    (loss : d ≤ d' + 3*q) :
    m' < m ∧ 100*m'*q < d'*d' := by
  have large : 50*q < d := by
    apply Int.lt_of_not_ge
    intro h
    have h₁ := Int.mul_le_mul_of_nonneg_right h dpos
    have h₂ := Int.mul_le_mul_of_nonneg_right md (show 0 ≤ 50*q by omega)
    grind
  have h₁ := Int.mul_le_mul_of_nonneg_right rows (show 0 ≤ 100*q by omega)
  have h₂ := Int.mul_le_mul_of_nonneg_right
    (show d-3*q ≤ d' by omega) (show 0 ≤ d-3*q by omega)
  have h₃ := Int.mul_le_mul_of_nonneg_left
    (show d-3*q ≤ d' by omega) child
  have h₄ := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt large) (show 0 ≤ q by omega)
  have h₅ := Int.mul_nonneg (Int.le_of_lt qpos) (Int.le_of_lt qpos)
  constructor
  · omega
  · grind

/-- Finite descent for any width and nonnegative gate deficit. The
projection hypothesis applies only above the threshold, so terminal
circuits of small width or small deficit need no artificial successor. -/
theorem squared_deficit_bound {Good : Nat → Nat → Prop} {q : Nat}
    (hq : 0 < q)
    (width : ∀ m d, Good m d → d ≤ 2*m)
    (project : ∀ m d, Good m d → 100*m*q < d*d → 50*q < d →
      ∃ m' d', Good m' d' ∧ m' + d ≤ m + 10*q ∧ d ≤ d' + 3*q)
    {M D : Nat} (start : Good M D) : D*D ≤ 100*M*q := by
  induction M using Nat.strongRecOn generalizing D with
  | ind M ih =>
    apply Nat.le_of_not_gt
    intro hbad
    have hwidth := width M D start
    have large : 50*q < D := by
      apply Nat.lt_of_not_ge
      intro h
      have h₁ := Nat.mul_le_mul_right D h
      have h₂ := Nat.mul_le_mul_right (50*q) hwidth
      grind
    obtain ⟨m, d, hg, rows, loss⟩ := project M D start hbad large
    have hbad' : (100:Int)*M*q < (D:Int)*D := by
      simpa using (Int.ofNat_lt.mpr hbad)
    have hw' : (D:Int) ≤ 2*(M:Int) := by
      simpa using (Int.ofNat_le.mpr hwidth)
    have hr' : (m:Int) + D ≤ M + 10*(q:Int) := by
      simpa using (Int.ofNat_le.mpr rows)
    have hl' : (D:Int) ≤ d + 3*(q:Int) := by
      simpa using (Int.ofNat_le.mpr loss)
    have result := smaller_counterexample (by omega : 0 < (q:Int)) hw'
      (by omega) (by omega : 0 ≤ (d:Int)) hbad' hr' hl'
    have smaller : m < M := by omega
    have hbound := ih m smaller hg
    have : (d:Int)*d ≤ 100*(m:Int)*q := by
      simpa using (Int.ofNat_le.mpr hbound)
    omega

end PnpResearch.AnchorDescent
