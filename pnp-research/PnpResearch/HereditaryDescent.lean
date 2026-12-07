import PnpResearch.HereditaryMenuAudit
import PnpResearch.TwoAnchorGap

namespace PnpResearch.HereditaryDescent

/-- At the terminal ratio, the actual two-anchor inequality gives a bound
on width. The multiplier is finite and independent of the circuit. -/
theorem terminal_width {m s D H : Nat} (Dpos : 0<D)
    (ratio : D*s + m ≤ D*(2*m))
    (two : (2*m-s)*(2*m-s) ≤ 100*m*(H+1)) : m ≤ 100*(D*D)*(H+1) := by
  by_cases empty : m=0
  · simp [empty]
  have sm : s≤2*m := Nat.le_of_mul_le_mul_left (by omega : D*s ≤ D*(2*m)) Dpos
  have msmall : m ≤ D*(2*m-s) := by rw [Nat.mul_sub]; omega
  have sizes := Nat.mul_le_mul msmall msmall
  have limit : m*m ≤ m*(100*(D*D)*(H+1)) := calc
    _ ≤ _ := sizes
    _ = (D*D)*((2*m-s)*(2*m-s)) := by ac_rfl
    _ ≤ (D*D)*(100*m*(H+1)) := Nat.mul_le_mul_left _ two
    _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_left limit (by omega)

/-- The sufficient one-step obligation is needed only above the cutoff B.
The inputs s and m in each step refer to the same remaining circuit. -/
private theorem stop_or_lower {Good : Nat → Nat → Nat → Prop} {D B : Nat} {ceiling : Int}
    (project : ∀ k m s (r : Int), B<m → Good (k+1) m s → r≤ceiling →
      (D:Int)*s ≤ r*m → ∃ m' s', Good k m' s' ∧ m≤2*m' ∧ (D:Int)*s' ≤ (r-1)*m')
    {k m s : Nat} {r : Int} (start : Good k m s) (cap : r≤ceiling)
    (cost : (D:Int)*s ≤ r*m) :
    m ≤ 2^k*B ∨ ∃ m' s', Good 0 m' s' ∧ m≤2^k*m' ∧ (D:Int)*s' ≤ (r-k)*m' := by
  induction k generalizing m s r with
  | zero => exact Or.inr ⟨m,s,start,by simp,by simpa using cost⟩
  | succ k ih =>
    by_cases can : B<m
    · obtain ⟨mid,t,good,half,step⟩ := project k m s r can start cap cost
      rcases ih good (by omega : r-1≤ceiling) step with small | ⟨m',s',endpt,kept,drop⟩
      · apply Or.inl
        rw [Nat.pow_succ,Nat.mul_right_comm,Nat.mul_comm _ 2]
        exact Nat.le_trans half (Nat.mul_le_mul_left 2 small)
      · refine Or.inr ⟨m',s',endpt,?_,?_⟩
        · rw [Nat.pow_succ,Nat.mul_right_comm,Nat.mul_comm _ 2]
          exact Nat.le_trans half (Nat.mul_le_mul_left 2 kept)
        · have eq : r-(k+1:Nat)=r-1-k := by omega
          rwa [eq]
    · apply Or.inl
      have positive : 1≤2^(k+1) := by have := Nat.two_pow_pos (k+1); omega
      exact Nat.le_trans (by omega : m≤B) (by simpa using Nat.mul_le_mul_right B positive)

/-- Uniform finite consequence of a hereditary size/width decrement. A
terminal sparse fiber must obey the formally proved two-anchor bound.
The project-specific remaining hypothesis is the actual improving move
above B on each reachable witness menu. -/
theorem width_from_moves {Good : Nat → Nat → Nat → Prop} {D B H N s depth : Nat} {r : Int}
    (Dpos : 0<D) (lowRatio : r-depth ≤ 2*(D:Int)-1)
    (project : ∀ k m s (z : Int), B<m → Good (k+1) m s → z≤r →
      (D:Int)*s ≤ z*m → ∃ m' s', Good k m' s' ∧ m≤2*m' ∧ (D:Int)*s' ≤ (z-1)*m')
    (terminal : ∀ m s, Good 0 m s → m≤B ∨
      ∃ c : AnchorProjection.Anchored m H, (GroupForest.internalUses c.circuit).length ≤ s)
    (start : Good depth N s) (cost : (D:Int)*s≤r*N) :
    N ≤ 2^depth * max B (100*(D*D)*(H+1)) := by
  rcases stop_or_lower project start (Int.le_refl _) cost with short | ⟨m,t,good,size,ratio⟩
  · exact Nat.le_trans short (Nat.mul_le_mul_left _ (Nat.le_max_left ..))
  · have scaled := Int.le_trans ratio (Int.mul_le_mul_of_nonneg_right lowRatio (Int.natCast_nonneg m))
    have rat : D*t+m ≤ D*(2*m) := by
      rw [Int.sub_mul,Int.one_mul] at scaled
      have h : (D:Int)*t+m ≤ (D:Int)*(2*m) := by rw [← Int.mul_assoc,Int.mul_comm (D:Int) 2]; omega
      exact_mod_cast h
    rcases terminal m t good with small | ⟨c,within⟩
    · exact Nat.le_trans size (Nat.mul_le_mul_left _ (Nat.le_trans small (Nat.le_max_left ..)))
    · have h := AnchorProjection.two_anchor_of_lowering AnchorProjection.physical_lowering c
      have defle := Nat.sub_le_sub_left within (2*m)
      have squared := Nat.le_trans (Nat.mul_le_mul defle defle) h
      exact Nat.le_trans size (Nat.mul_le_mul_left _ (Nat.le_trans (terminal_width Dpos rat squared)
        (Nat.le_max_right ..)))

end PnpResearch.HereditaryDescent
