import PnpResearch.RestrictionTree

namespace PnpResearch

namespace Formula

/-- Fix one coordinate, charging a constant leaf for a replaced literal. -/
def pinRow {w : Nat} (i : Fin w) (v : Bool) : Formula w → Formula w
  | .literal j p => if i = j then .constant (if p then v else !v) else .literal j p
  | .constant b => .constant b
  | .conj f g => .conj (f.pinRow i v) (g.pinRow i v)
  | .disj f g => .disj (f.pinRow i v) (g.pinRow i v)

private theorem eval_pinRow {w : Nat} (f : Formula w) (i : Fin w) (x : Assignment w) :
    (f.pinRow i (x i)).eval x = f.eval x := by
  induction f with
  | literal j p => by_cases e : i = j <;> simp [pinRow, e, eval]
  | constant b => rfl
  | conj a b ha hb | disj a b ha hb => simp [pinRow, eval, ha, hb]

private theorem leaves_pinRow {w : Nat} (f : Formula w) (i : Fin w) (v : Bool) :
    (f.pinRow i v).leaves = f.leaves := by
  induction f with
  | literal j p => by_cases e : i = j <;> simp [pinRow, e, leaves]
  | constant b => rfl
  | conj a b ha hb | disj a b ha hb => simp [pinRow, leaves, ha, hb]

private theorem readRows_pinRow {w : Nat} (f : Formula w) (i : Fin w) (v : Bool) :
    (f.pinRow i v).readRows = f.readRows.filter (fun j => decide (j ≠ i)) := by
  induction f with
  | literal j p => by_cases e : i = j <;> simp [pinRow, e, Ne.symm, readRows]
  | constant b => rfl
  | conj a b ha hb | disj a b ha hb => simp [pinRow, readRows, ha, hb]

/-- Substitute the observed values into all occurrences on a reached leaf. -/
def pinAll {w : Nat} : List (Fin w × Bool) → Formula w → Formula w
  | [], f => f
  | (i,v) :: rest, f => pinAll rest (f.pinRow i v)

theorem pinAll_spec {w : Nat} (pins : List (Fin w × Bool)) (f : Formula w) :
    (f.pinAll pins).leaves = f.leaves ∧
    (∀ x : Assignment w, (∀ p ∈ pins, x p.1 = p.2) → (f.pinAll pins).eval x = f.eval x) ∧
    ∀ i, (f.pinAll pins).readRows.count i =
      if i ∈ pins.map Prod.fst then 0 else f.readRows.count i := by
  induction pins generalizing f with
  | nil => simp [pinAll]
  | cons p rest ih =>
    obtain ⟨i,v⟩ := p
    obtain ⟨size, ev, count⟩ := ih (f.pinRow i v)
    refine ⟨size.trans (leaves_pinRow f i v), ?_, ?_⟩
    · intro x hx
      have hv : x i = v := hx (i,v) (by simp)
      rw [pinAll, ev x (fun p hp => hx p (List.mem_cons_of_mem _ hp)), ← hv, eval_pinRow]
    · intro j
      rw [pinAll, count, readRows_pinRow]
      by_cases e : j = i
      · subst j
        have none : i ∉ f.readRows.filter (fun j => decide (j ≠ i)) := by simp
        rw [List.count_eq_zero.mpr none]
        simp
      · rw [List.count_filter (p := fun k => decide (k ≠ i)) (a := j) (by simp [e])]
        simp [e]

def heavyRows {w : Nat} (f : Formula w) (cap : Nat) : List (Fin w) :=
  (List.finRange w).filter (fun i => decide (cap < f.readRows.count i))

private theorem heavy_charge {w : Nat} (cap : Nat) (rows keys : List (Fin w)) (hd : keys.Nodup)
    (h : ∀ i ∈ keys, cap < rows.count i) : keys.length * (cap+1) ≤ rows.length := by
  induction keys generalizing rows with
  | nil => simp
  | cons i keys ih =>
    let rest := rows.filter (fun j => decide (j ≠ i))
    have hrest : keys.length * (cap+1) ≤ rest.length := by
      apply ih rest (List.nodup_cons.mp hd).2
      intro j hj
      have ne : i ≠ j := fun e => (List.nodup_cons.mp hd).1 (e ▸ hj)
      simp only [rest, List.count_filter (p := fun k => decide (k ≠ i)) (a := j) (by simp [Ne.symm ne])]
      exact h j (List.mem_cons_of_mem _ hj)
    have hi := h i (by simp)
    have size : rows.length = rows.count i + rest.length := by
      simpa [List.count_eq_countP, rest, List.countP_eq_length_filter] using
        List.length_eq_countP_add_countP (l := rows) (fun j => j == i)
    simp only [List.length_cons, Nat.succ_mul]
    omega

theorem heavyRows_length_le {w : Nat} (f : Formula w) (cap : Nat) :
    (f.heavyRows cap).length ≤ f.leaves / (cap+1) := by
  apply (Nat.le_div_iff_mul_le (Nat.zero_lt_succ _)).2
  apply Nat.le_trans _ f.readRows_length_le
  exact heavy_charge cap f.readRows (f.heavyRows cap)
    (List.Pairwise.filter _ (List.nodup_finRange _)) (fun _ hi => by simpa [heavyRows] using hi)

end Formula

namespace RestrictionTree

/-- Every successful leaf uses each coordinate at most cap times. -/
def ReadBound {w : Nat} (cap : Nat) : RestrictionTree w → Prop
  | .failure => True
  | .leaf f => ∀ i : Fin w, f.readRows.count i ≤ cap
  | .query _ child => ∀ b, (child b).ReadBound cap

private def askRows {w : Nat} : List (Fin w) → Formula w → RestrictionTree w
  | [], f => .leaf f
  | i :: rows, f => .query i (fun v => askRows rows (f.pinRow i v))

private theorem askRows_spec {w : Nat} (rows : List (Fin w)) (f : Formula w) (cap : Nat)
    (outside : ∀ i, i ∉ rows → f.readRows.count i ≤ cap) :
    (∀ x, (askRows rows f).eval x = some (f.eval x)) ∧
    (askRows rows f).depth ≤ rows.length ∧ (askRows rows f).maxLeaves ≤ f.leaves ∧
    (askRows rows f).ReadBound cap := by
  induction rows generalizing f with
  | nil => exact ⟨fun _ => rfl, Nat.le_refl _, Nat.le_refl _, fun i => outside i (by simp)⟩
  | cons i rows ih =>
    have child (v : Bool) := ih (f.pinRow i v) (by
      intro j hj
      rw [Formula.readRows_pinRow]
      by_cases ne : i = j
      · subst j
        have gone : i ∉ f.readRows.filter (fun j => decide (j ≠ i)) := by simp
        rw [List.count_eq_zero.mpr gone]
        exact Nat.zero_le _
      · rw [List.count_filter (p := fun k => decide (k ≠ i)) (a := j) (by simp [Ne.symm ne])]
        exact outside j (by simp [Ne.symm ne, hj]))
    refine ⟨?_, ?_, ?_, fun b => (child b).2.2.2⟩
    · intro x
      simp only [askRows, eval, (child (x i)).1, Formula.eval_pinRow]
    · exact Nat.add_le_add_right (Nat.max_le.mpr ⟨(child false).2.1, (child true).2.1⟩) 1
    · apply Nat.max_le.mpr
      exact ⟨(Formula.leaves_pinRow f i false) ▸ (child false).2.2.1,
        (Formula.leaves_pinRow f i true) ▸ (child true).2.2.1⟩

/-- Query the high-multiplicity coordinates of the formula actually reached.
The circuit can reuse a coordinate across branches. -/
def splitHeavy {w : Nat} (cap : Nat) : RestrictionTree w → RestrictionTree w
  | .failure => .failure
  | .leaf f => askRows (f.heavyRows cap) f
  | .query i child => .query i (fun b => (child b).splitHeavy cap)

/-- Deterministic heavy-query step from HHTT Lemma 5.6. It preserves the
partial function, including every failure, and leaves read-cap formulas
after at most floor(s/(cap+1)) extra queries on any path. -/
theorem splitHeavy_spec {w : Nat} (t : RestrictionTree w) (cap s : Nat)
    (hs : t.maxLeaves ≤ s) :
    (∀ x, (t.splitHeavy cap).eval x = t.eval x) ∧
    (t.splitHeavy cap).depth ≤ t.depth + s/(cap+1) ∧
    (t.splitHeavy cap).maxLeaves ≤ t.maxLeaves ∧ (t.splitHeavy cap).ReadBound cap := by
  induction t with
  | failure => exact ⟨fun _ => rfl, Nat.zero_le _, Nat.le_refl _, trivial⟩
  | leaf f =>
    obtain ⟨he, hd, hf, hr⟩ := askRows_spec (f.heavyRows cap) f cap (by
      intro i hi
      simpa [Formula.heavyRows] using hi)
    have hq := Nat.le_trans hd (f.heavyRows_length_le cap)
    exact ⟨he, by simpa [depth, splitHeavy] using Nat.le_trans hq (Nat.div_le_div_right hs), hf, hr⟩
  | query i child ih =>
    have caps := Nat.max_le.mp hs
    have branch (v : Bool) := ih v (by cases v <;> first | exact caps.1 | exact caps.2)
    refine ⟨fun x => (branch (x i)).1 x, ?_, ?_, fun b => (branch b).2.2.2⟩
    · have hf := (branch false).2.1
      have ht := (branch true).2.1
      simp only [splitHeavy, depth]
      omega
    · apply Nat.max_le.mpr
      exact ⟨Nat.le_trans (branch false).2.2.1 (Nat.le_max_left _ _),
        Nat.le_trans (branch true).2.2.1 (Nat.le_max_right _ _)⟩

end RestrictionTree
end PnpResearch
