import PnpResearch.ResidualFormula

namespace PnpResearch.Formula

open RestrictionIteration

/-- De Morgan formulas with literal leaves, together with the two
constant functions. The latter have size zero in the shrinkage theorem. -/
inductive NormalForm (w : Nat) where
  | constant (b : Bool)
  | tree (f : Formula w) (literal : f.LiteralOnly)

def NormalForm.toFormula : NormalForm w → Formula w
  | .constant b => .constant b
  | .tree f _ => f

def NormalForm.size : NormalForm w → Nat
  | .constant _ => 0
  | .tree f _ => f.leaves

private def combine (c : Bool) : NormalForm w → NormalForm w → NormalForm w
  | .constant b, y => if b = c then y else .constant b
  | .tree f hf, .constant b => if b = c then .tree f hf else .constant b
  | .tree f hf, .tree g hg =>
    if c then .tree (.conj f g) ⟨hf, hg⟩ else .tree (.disj f g) ⟨hf, hg⟩

private theorem combine_spec (c : Bool) (a b : NormalForm w) :
    (∀ x, (combine c a b).toFormula.eval x = if c then
      a.toFormula.eval x && b.toFormula.eval x else a.toFormula.eval x || b.toFormula.eval x) ∧
    (combine c a b).toFormula.leaves ≤ a.toFormula.leaves+b.toFormula.leaves ∧
    (combine c a b).toFormula.readRows.Sublist (a.toFormula.readRows ++ b.toFormula.readRows) := by
  cases a with
  | constant v => cases v <;> cases c <;> cases b <;>
      simp [combine, NormalForm.toFormula, eval, leaves, readRows]
  | tree f hf =>
    cases b with
    | constant v => cases v <;> cases c <;>
        simp [combine, NormalForm.toFormula, eval, leaves, readRows]
    | tree g hg => cases c <;> simp [combine, NormalForm.toFormula, eval, leaves, readRows]

/-- Propagate each constant to its parent and collapse that gate. -/
def normalize : Formula w → NormalForm w
  | .literal i p => .tree (.literal i p) True.intro
  | .constant b => .constant b
  | .conj a b => combine true a.normalize b.normalize
  | .disj a b => combine false a.normalize b.normalize

theorem normalize_spec (f : Formula w) :
    (∀ x, f.normalize.toFormula.eval x = f.eval x) ∧
    f.normalize.toFormula.leaves ≤ f.leaves ∧
    f.normalize.toFormula.readRows.Sublist f.readRows := by
  induction f with
  | literal i p | constant => exact ⟨fun _ => rfl, Nat.le_refl _, List.Sublist.refl _⟩
  | conj a b ha hb | disj a b ha hb =>
    first | let c := true; change (∀ _, (combine c _ _).toFormula.eval _ = _) ∧ _ ∧ _
          | let c := false; change (∀ _, (combine c _ _).toFormula.eval _ = _) ∧ _ ∧ _
    obtain ⟨he,hs,hr⟩ := combine_spec c a.normalize b.normalize
    exact ⟨fun x => by simp_all [c, eval],
      Nat.le_trans hs (Nat.add_le_add ha.2.1 hb.2.1), hr.trans (ha.2.2.append hb.2.2)⟩

private theorem size_compare (g : NormalForm w) : g.toFormula.leaves = max 1 g.size := by
  cases g with
  | constant => rfl
  | tree f _ => simp [NormalForm.toFormula, NormalForm.size, leaves_eq]

private theorem paperMinimum (f : Formula w) (r : RowRestriction w) :
    ∃ m, (∃ g : NormalForm w, g.size = m ∧ ∀ x, g.toFormula.eval x = f.eval (fillRound r x)) ∧
      ∀ t, (∃ g : NormalForm w, g.size = t ∧ ∀ x, g.toFormula.eval x = f.eval (fillRound r x)) → m ≤ t := by
  let g := (f.optimalResidual r).normalize
  exact exists_least_nat _ ⟨g.size, g, rfl, fun x =>
    ((normalize_spec _).1 x).trans ((f.optimalResidual_spec r).2 x)⟩

/-- Minimum size over actual literal-only trees and the two size-zero
constant functions representing this restricted function. -/
noncomputable def paperResidualSize (f : Formula w) (r : RowRestriction w) : Nat :=
  Classical.choose (paperMinimum f r)

theorem residualCost_eq_max_paper (f : Formula w) (r : RowRestriction w) :
    f.residualCost r = max 1 (f.paperResidualSize r) := by
  obtain ⟨⟨g,size,correct⟩, minimal⟩ := Classical.choose_spec (paperMinimum f r)
  apply Nat.le_antisymm
  · simpa only [size_compare, size, paperResidualSize] using f.residualCost_min r g.toFormula correct
  · obtain ⟨os,oc⟩ := f.optimalResidual_spec r
    have pos : 1 ≤ f.residualCost r := by rw [← os, leaves_eq]; omega
    let tree := (f.optimalResidual r).normalize
    have small := minimal tree.size ⟨tree,rfl,fun x => ((normalize_spec _).1 x).trans (oc x)⟩
    have bound := (normalize_spec (f.optimalResidual r)).2.1
    change tree.toFormula.leaves ≤ _ at bound
    rw [size_compare,os] at bound
    exact Nat.max_le.mpr ⟨pos, Nat.le_trans small (Nat.le_trans (Nat.le_max_right ..) bound)⟩

theorem paperResidualSize_zero_iff (f : Formula w) (r : RowRestriction w) :
    f.paperResidualSize r = 0 ↔ ∃ b, ∀ x, f.eval (fillRound r x) = b := by
  obtain ⟨⟨g,size,correct⟩,minimal⟩ := Classical.choose_spec (paperMinimum f r)
  constructor
  · intro zero
    change g.size = f.paperResidualSize r at size
    cases g with
    | constant b => exact ⟨b, fun x => (correct x).symm⟩
    | tree g _ => simp [NormalForm.size, leaves_eq, zero] at size
  · rintro ⟨b,hb⟩
    exact Nat.eq_zero_of_le_zero (minimal 0 ⟨.constant b, rfl, fun x => (hb x).symm⟩)

end PnpResearch.Formula
