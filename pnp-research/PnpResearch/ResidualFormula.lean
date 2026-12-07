import PnpResearch.BoundedReadShrinkage

namespace PnpResearch

open RestrictionIteration

namespace Formula

private def restrictRows (r : RowRestriction w) : Formula w → Formula w
  | .literal i p => match r i with
    | none => .literal i p
    | some v => .constant (if p then v else !v)
  | .constant b => .constant b
  | .conj f g => .conj (restrictRows r f) (restrictRows r g)
  | .disj f g => .disj (restrictRows r f) (restrictRows r g)

private theorem restrict_spec (f : Formula w) (r : RowRestriction w) :
    (restrictRows r f).leaves = f.leaves ∧
    ∀ x, (restrictRows r f).eval x = f.eval (fillRound r x) := by
  induction f with
  | literal i p => cases h : r i <;> simp [restrictRows, h, leaves, eval, fillRound]
  | constant => exact ⟨rfl, fun _ => rfl⟩
  | conj f g hf hg | disj f g hf hg =>
    simp [restrictRows, leaves, eval, hf.1, hg.1, hf.2, hg.2]

private theorem minimum_exists (f : Formula w) :
    ∃ m, (∃ g : Formula w, g.leaves = m ∧ g.eval = f.eval) ∧
      ∀ t, (∃ g : Formula w, g.leaves = t ∧ g.eval = f.eval) → m ≤ t :=
  exists_least_nat _ ⟨f.leaves, f, rfl, rfl⟩

/-- Least leaf count of a formula for the restricted Boolean function.
A constant costs one leaf under the project's conventions. -/
noncomputable def residualCost (f : Formula w) (r : RowRestriction w) : Nat :=
  Classical.choose (minimum_exists (restrictRows r f))

noncomputable def optimalResidual (f : Formula w) (r : RowRestriction w) : Formula w :=
  Classical.choose (Classical.choose_spec (minimum_exists (restrictRows r f))).1

theorem optimalResidual_spec (f : Formula w) (r : RowRestriction w) :
    (f.optimalResidual r).leaves = f.residualCost r ∧
    ∀ x, (f.optimalResidual r).eval x = f.eval (fillRound r x) := by
  obtain ⟨size, val⟩ := Classical.choose_spec
    (Classical.choose_spec (minimum_exists (restrictRows r f))).1
  exact ⟨size, fun x => (congrFun val x).trans ((restrict_spec f r).2 x)⟩

theorem residualCost_min (f : Formula w) (r : RowRestriction w) (g : Formula w)
    (correct : ∀ x, g.eval x = f.eval (fillRound r x)) : f.residualCost r ≤ g.leaves :=
  (Classical.choose_spec (minimum_exists (restrictRows r f))).2 g.leaves
    ⟨g, rfl, funext fun x => (correct x).trans ((restrict_spec f r).2 x).symm⟩

theorem residualCost_le (f : Formula w) (r : RowRestriction w) : f.residualCost r ≤ f.leaves := by
  rw [← (restrict_spec f r).1]
  exact f.residualCost_min r _ (restrict_spec f r).2

theorem residualCost_local (f : Formula w) (r z : RowRestriction w)
    (agree : ∀ i ∈ f.readRows, r i = z i) : f.residualCost r = f.residualCost z := by
  have same : restrictRows r f = restrictRows z f := by
    induction f with
    | literal i p => simp [restrictRows, agree i (by simp [readRows])]
    | constant => rfl
    | conj a b ha hb | disj a b ha hb =>
      simp only [restrictRows, ha (fun i hi => agree i (List.mem_append_left _ hi)),
        hb (fun i hi => agree i (List.mem_append_right _ hi))]
  simp only [residualCost, same]

theorem smallResidual_iff (f : Formula w) (r : RowRestriction w) (den bound : Nat) :
    SmallResidual r f den bound ↔ f.residualCost r * den ≤ bound := by
  constructor
  · rintro ⟨g, size, correct⟩
    exact Nat.le_trans (Nat.mul_le_mul_right _ (f.residualCost_min r g correct)) size
  · intro h
    obtain ⟨size, correct⟩ := f.optimalResidual_spec r
    exact ⟨f.optimalResidual r, size ▸ h, correct⟩

end Formula

namespace DyadicRestriction

/-- Fully independent true-random dyadic restrictions, with multiplicity. -/
def fullReference (w h : Nat) : List (RowRestriction w) := rounds (uniformFillings w) h

theorem fullReference_pos (w h : Nat) : 0 < (fullReference w h).length :=
  rounds_pos (by simp [uniformFillings, Nat.two_pow_pos]) h

theorem fullReference_law (w h : Nat) : DyadicCylinderLaw h w (fullReference w h) :=
  cylinder_law (uniformFillings_kwise w w) h

end DyadicRestriction
end PnpResearch
