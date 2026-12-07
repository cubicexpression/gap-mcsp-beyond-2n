import PnpResearch.RestrictionHeavy
import PnpResearch.RestrictionRegular
import PnpResearch.RestrictionFiller

namespace PnpResearch.RestrictionHeavyStep
open RestrictionIteration

abbrev Shrinker (w : Nat) := RowRestriction w → Formula w → Option (Formula w)
abbrev World (w : Nat) := RowRestriction w × Assignment w

private def leafOf {w : Nat} : Option (Formula w) → RestrictionTree w
  | none => .failure
  | some g => .leaf g

/-- Simulate fixed coordinates freely and query a live coordinate when needed.
Substitute every observed bit before shrinking the reached formula. -/
def prune (shrink : Shrinker w) (r : RowRestriction w) :
    RestrictionTree w → List (Fin w × Bool) → RestrictionTree w
  | .failure, _ => .failure
  | .leaf f, pins => leafOf (shrink r (f.pinAll pins))
  | .query i child, pins => match r i with
    | some b => prune shrink r (child b) ((i,b)::pins)
    | none => .query i (fun b => prune shrink r (child b) ((i,b)::pins))

theorem prune_spec (shrink : Shrinker w) (r : RowRestriction w) (s : Nat)
    (good : ∀ f g, shrink r f = some g →
      g.leaves ≤ s ∧ ∀ x, g.eval x = f.eval (fillRound r x))
    (t : RestrictionTree w) (pins : List (Fin w × Bool)) :
    (prune shrink r t pins).depth ≤ t.depth ∧ (prune shrink r t pins).maxLeaves ≤ s ∧
    ∀ x v, (∀ p ∈ pins, fillRound r x p.1 = p.2) →
      (prune shrink r t pins).eval x = some v → t.eval (fillRound r x) = some v := by
  induction t generalizing pins with
  | failure => exact ⟨Nat.le_refl _, Nat.zero_le _, fun _ _ _ e => e⟩
  | leaf f =>
    cases h : shrink r (f.pinAll pins) with
    | none => simp [prune, h, leafOf, RestrictionTree.depth, RestrictionTree.maxLeaves, RestrictionTree.eval]
    | some g =>
      obtain ⟨size, sound⟩ := good _ _ h
      refine ⟨by simp [prune, h, leafOf, RestrictionTree.depth], by simpa [prune, h, leafOf,
        RestrictionTree.maxLeaves] using size, ?_⟩
      intro x v hp hv
      simpa [prune, h, leafOf, RestrictionTree.eval, sound, (f.pinAll_spec pins).2.1 _ hp] using hv
  | query i child ih =>
    have branch (b : Bool) := ih b ((i,b)::pins)
    have nextPins (x : Assignment w) (hp : ∀ p ∈ pins, fillRound r x p.1 = p.2) :
        ∀ p ∈ (i,fillRound r x i)::pins, fillRound r x p.1 = p.2 := by
      intro p hm
      rcases List.mem_cons.mp hm with rfl | hm
      · rfl
      · exact hp _ hm
    cases h : r i with
    | none =>
      simp only [prune, h, RestrictionTree.depth, RestrictionTree.maxLeaves, RestrictionTree.eval]
      refine ⟨?_, Nat.max_le.mpr ⟨(branch false).2.1, (branch true).2.1⟩, ?_⟩
      · have := (branch false).1
        have := (branch true).1
        omega
      · intro x v hp hv
        have e : fillRound r x i = x i := by simp [fillRound, h]
        rw [e]
        exact (branch (x i)).2.2 x v (by simpa only [e] using nextPins x hp) hv
    | some b =>
      simp only [prune, h, RestrictionTree.depth, RestrictionTree.eval]
      refine ⟨?_, (branch b).2.1, ?_⟩
      · have hb := (branch b).1
        cases b <;> omega
      · intro x v hp hv
        have e : fillRound r x i = b := by simp [fillRound, h]
        rw [e]
        exact (branch b).2.2 x v (by simpa only [e] using nextPins x hp) hv

/-- Population of restriction/filler pairs producing the specified observed values. -/
def cell (sample : List (World w)) (pins : List (Fin w × Bool)) : List (World w) :=
  sample.filter (fun z => pins.all (fun p => fillRound z.1 z.2 p.1 == p.2))

private theorem cell_cons (sample : List (World w)) (pins : List (Fin w × Bool))
    (i : Fin w) (b : Bool) :
    cell sample ((i,b)::pins) = (cell sample pins).filter (fun z => fillRound z.1 z.2 i == b) := by
  simp [cell, List.filter_filter]

private theorem split_count (xs : List α) (bit : α → Bool) (f : Bool → α → Bool) :
    xs.countP (fun z => f (bit z) z) =
    (xs.filter (fun z => bit z == false)).countP (f false) +
    (xs.filter (fun z => bit z == true)).countP (f true) := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    cases h : bit z <;> simp [h, List.countP_cons, ih] <;> omega

private def fails (shrink : Shrinker w) (t : RestrictionTree w) (pins : List (Fin w × Bool))
    (z : World w) : Bool := ((prune shrink z.1 t pins).eval z.2).isNone

private def oldFails (t : RestrictionTree w) (z : World w) : Bool :=
  (t.eval (fillRound z.1 z.2)).isNone

private theorem fails_query (shrink : Shrinker w) (i : Fin w) (child : Bool → RestrictionTree w)
    (pins : List (Fin w × Bool)) (z : World w) :
    fails shrink (.query i child) pins z =
      fails shrink (child (fillRound z.1 z.2 i)) ((i,fillRound z.1 z.2 i)::pins) z := by
  cases h : z.1 i <;> simp [fails, prune, h, RestrictionTree.eval, fillRound]

/-- Average the shrink failure of a fixed bounded-read leaf in its own
conditional population. The old tree may have exponentially many leaves.
Their cell sizes sum to the original population size. -/
theorem prune_error (shrink : Shrinker w) (sample : List (World w)) (d cap s num den : Nat)
    (leafTail : ∀ pins : List (Fin w × Bool), pins.length ≤ d → ∀ f : Formula w,
      f.leaves ≤ s → (∀ i, f.readRows.count i ≤ cap) →
      (∀ i ∈ pins.map Prod.fst, f.readRows.count i = 0) →
      (cell sample pins).countP (fun z => (shrink z.1 f).isNone) * den ≤
        (cell sample pins).length * num)
    (t : RestrictionTree w) (hdepth : t.depth ≤ d) (hread : t.ReadBound cap)
    (hsize : t.maxLeaves ≤ s) :
    sample.countP (fun z => ((prune shrink z.1 t []).eval z.2).isNone) * den ≤
      sample.countP (fun z => (t.eval (fillRound z.1 z.2)).isNone) * den + sample.length * num := by
  suffices rec : ∀ pins : List (Fin w × Bool), pins.length + t.depth ≤ d →
      (cell sample pins).countP (fails shrink t pins) * den ≤
        (cell sample pins).countP (oldFails t) * den + (cell sample pins).length * num by
    have empty : cell sample [] = sample := List.filter_eq_self.mpr (fun _ _ => rfl)
    have result := rec [] (by simpa using hdepth)
    rw [empty] at result
    exact result
  clear hdepth
  induction t with
  | failure =>
    intro pins _
    exact Nat.le_add_right _ _
  | leaf f =>
    intro pins hd
    obtain ⟨size, _, after⟩ := f.pinAll_spec pins
    have result := leafTail pins (by simpa [RestrictionTree.depth] using hd) (f.pinAll pins)
      (size ▸ hsize) (fun i => by rw [after]; split <;> first | exact Nat.zero_le _ | exact hread i)
      (fun i hi => by rw [after, ite_eq_left hi])
    have fail_eq : fails shrink (.leaf f) pins = fun z => (shrink z.1 (f.pinAll pins)).isNone := by
      funext z
      cases h : shrink z.1 (f.pinAll pins) <;> simp [fails, prune, h, leafOf, RestrictionTree.eval]
    rw [fail_eq]
    omega
  | query i child ih =>
    intro pins hd
    let bit (z : World w) := fillRound z.1 z.2 i
    have capSize := Nat.max_le.mp hsize
    have hb (b : Bool) := ih b (hread b) (by cases b <;> first | exact capSize.1 | exact capSize.2)
      ((i,b)::pins) (by
        simp only [RestrictionTree.depth] at hd
        simp only [List.length_cons]
        cases b <;> omega)
    let xs := cell sample pins
    have newSplit := split_count xs bit (fun b => fails shrink (child b) ((i,b)::pins))
    have oldSplit := split_count xs bit (fun b => oldFails (child b))
    have lengthSplit := split_count xs bit (fun _ _ => true)
    change xs.countP (fails shrink (.query i child) pins) * den ≤
      xs.countP (oldFails (.query i child)) * den + xs.length * num
    have nEq : fails shrink (.query i child) pins = fun z => fails shrink (child (bit z)) ((i,bit z)::pins) z :=
      funext (fails_query shrink i child pins)
    rw [nEq, newSplit]
    change _ ≤ xs.countP (fun z => oldFails (child (bit z)) z) * den + xs.length * num
    rw [oldSplit, Nat.add_mul, Nat.add_mul]
    have h0 := hb false
    have h1 := hb true
    simp only [cell_cons] at h0 h1
    change (xs.filter _).countP _ * den ≤ (xs.filter _).countP _ * den + (xs.filter _).length * num at h0 h1
    simp only [List.countP_true] at lengthSplit
    rw [lengthSplit, Nat.add_mul]
    dsimp only [bit] at *
    exact Nat.le_trans (Nat.add_le_add h0 h1) (by omega)

/-- Draw the restriction and the reference filler independently. -/
def worlds (rounds : List σ) (row : σ → RowRestriction w) (fillers : List (Assignment w)) :=
  rounds.flatMap fun r => fillers.map (fun x => (row r,x))

private theorem length_worlds (rounds : List σ) (row : σ → RowRestriction w)
    (fillers : List (Assignment w)) : (worlds rounds row fillers).length = rounds.length * fillers.length := by
  simp [worlds, List.length_flatMap, List.map_const', List.sum_replicate_nat]

private theorem count_worlds (rounds : List σ) (row : σ → RowRestriction w)
    (fillers : List (Assignment w)) (p : World w → Bool) :
    (worlds rounds row fillers).countP p =
    (rounds.map (fun r => fillers.countP fun x => p (row r,x))).sum := by
  simp [worlds, List.countP_flatMap, List.countP_map, Function.comp_def]

/-- Check the three one-round conclusions from a single bounded-read leaf
tail bound on fresh variables, marginal agreement of each round's filled
bits up to the old depth, and the heavy-query depth budget. -/
theorem oneRound_of_boundedRead (rounds : List σ) (row : σ → RowRestriction w)
    (fillers : List (Assignment w)) (positive : 0 < fillers.length)
    (shrink : Nat → Shrinker w) (depthBudget leafBudget cap : Nat → Nat) (steps num den k : Nat)
    (full : MarginalsAgree k ((worlds rounds row fillers).map (fun z => fillRound z.1 z.2)) fillers)
    (independence : ∀ i, i < steps → depthBudget i ≤ k)
    (budget : ∀ i, i < steps → depthBudget i + leafBudget i / (cap i+1) ≤ depthBudget (i+1))
    (good : ∀ i, i < steps → ∀ r ∈ rounds, ∀ f g, shrink i (row r) f = some g →
      g.leaves ≤ leafBudget (i+1) ∧ ∀ x, g.eval x = f.eval (fillRound (row r) x))
    (tail : ∀ i, i < steps → ∀ pins : List (Fin w × Bool), pins.length ≤ depthBudget (i+1) →
      ∀ f : Formula w, f.leaves ≤ leafBudget i → (∀ j, f.readRows.count j ≤ cap i) →
      (∀ j ∈ pins.map Prod.fst, f.readRows.count j = 0) →
      (cell (worlds rounds row fillers) pins).countP (fun z => (shrink i z.1 f).isNone) * den ≤
        (cell (worlds rounds row fillers) pins).length * num) :
    OneRound rounds fillers (fun r => fillRound (row r))
      (fun i r t => prune (shrink i) (row r) (t.splitHeavy (cap i)) [])
      depthBudget leafBudget steps num den := by
  constructor
  · intro i hi t hd hl r hr
    have H := t.splitHeavy_spec (cap i) (leafBudget i) hl
    have P := prune_spec (shrink i) (row r) _ (good i hi r hr) (t.splitHeavy (cap i)) []
    exact ⟨Nat.le_trans P.1 (Nat.le_trans H.2.1 (Nat.le_trans (Nat.add_le_add_right hd _) (budget i hi))), P.2.1⟩
  · intro i hi t _ hl r hr x v hx
    have H := t.splitHeavy_spec (cap i) (leafBudget i) hl
    have P := prune_spec (shrink i) (row r) _ (good i hi r hr) (t.splitHeavy (cap i)) []
    exact (H.1 (fillRound (row r) x)) ▸ P.2.2 x v (by simp) hx
  · intro i hi t hd hl
    let pop := worlds rounds row fillers
    let tree := t.splitHeavy (cap i)
    have H := t.splitHeavy_spec (cap i) (leafBudget i) hl
    have pe := prune_error (shrink i) pop (depthBudget (i+1)) (cap i) (leafBudget i) num den
      (tail i hi) tree (Nat.le_trans H.2.1 (Nat.le_trans (Nat.add_le_add_right hd _) (budget i hi)))
      H.2.2.2 (Nat.le_trans H.2.2.1 hl)
    have changeTree : (fun z : World w => (tree.eval (fillRound z.1 z.2)).isNone) =
        (fun z => (t.eval (fillRound z.1 z.2)).isNone) := by
      funext z
      rw [show tree.eval (fillRound z.1 z.2) = t.eval (fillRound z.1 z.2) from H.1 _]
    rw [changeTree] at pe
    have replace := t.failureTree.count_eq_of_marginals full
      (t.depth_failureTree ▸ Nat.le_trans hd (independence i hi))
    rw [show t.failureTree.eval = fun x => (t.eval x).isNone from funext t.eval_failureTree,
      List.countP_map, List.length_map] at replace
    have old : pop.countP (fun z => (t.eval (fillRound z.1 z.2)).isNone) =
        rounds.length * failures fillers t := by
      apply Nat.eq_of_mul_eq_mul_right positive
      rw [length_worlds] at replace
      simpa only [pop, Function.comp_def, failures, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
        using replace
    rw [old] at pe
    change (worlds rounds row fillers).countP _ * den ≤ _ + (worlds rounds row fillers).length * num at pe
    rw [count_worlds, length_worlds] at pe
    simpa only [tree, failures, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using pe

end PnpResearch.RestrictionHeavyStep
