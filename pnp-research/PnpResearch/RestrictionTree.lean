import PnpResearch.QueryTree
import PnpResearch.RestrictionBound

namespace PnpResearch

/-- Coordinate decisions leading to a residual formula or to failure. -/
inductive RestrictionTree (m : Nat) where
  | failure : RestrictionTree m
  | leaf : Formula m → RestrictionTree m
  | query : Fin m → (Bool → RestrictionTree m) → RestrictionTree m

/-- A physical table takes its live bits from the filler. -/
def fillRows {m : Nat} (free : List (Fin m)) (fixed filler : Assignment m) : Assignment m :=
  fun i => if i ∈ free then filler i else fixed i

namespace RestrictionTree

def eval {m : Nat} : RestrictionTree m → Assignment m → Option Bool
  | .failure, _ => none
  | .leaf f, x => some (f.eval x)
  | .query i child, x => (child (x i)).eval x

def depth {m : Nat} : RestrictionTree m → Nat
  | .failure | .leaf _ => 0
  | .query _ child => max (child false).depth (child true).depth + 1

def maxLeaves {m : Nat} : RestrictionTree m → Nat
  | .failure => 0
  | .leaf f => f.leaves
  | .query _ child => max (child false).maxLeaves (child true).maxLeaves

/-- The failure event is decided without evaluating the leaf formula. -/
def failureTree {m : Nat} : RestrictionTree m → RowQueryTree m
  | .failure => .leaf true
  | .leaf _ => .leaf false
  | .query i child => .query i (fun b => (child b).failureTree)

theorem depth_failureTree {m : Nat} (t : RestrictionTree m) :
    t.failureTree.depth = t.depth := by
  induction t <;> simp [failureTree, RowQueryTree.depth, depth, *]

theorem eval_failureTree {m : Nat} (t : RestrictionTree m) (x : Assignment m) :
    t.failureTree.eval x = (t.eval x).isNone := by
  induction t <;> simp [failureTree, RowQueryTree.eval, eval, *]

/-- Freeze the path followed by this filler and the inputs of its reached formula. -/
theorem exists_read_certificate {m : Nat} (t : RestrictionTree m) (x : Assignment m) :
    ∃ reads : List (Fin m), reads.length ≤ t.depth + t.maxLeaves ∧
      ∀ z : Assignment m, (∀ i ∈ reads, z i = x i) → t.eval z = t.eval x := by
  induction t with
  | failure => exact ⟨[], Nat.le_refl _, fun _ _ => rfl⟩
  | leaf f =>
    obtain ⟨reads, hlen, hstable⟩ := f.exists_read_certificate
    exact ⟨reads, by simpa [depth, maxLeaves] using hlen,
      fun z hz => congrArg some (hstable z x hz)⟩
  | query i child ih =>
    obtain ⟨reads, hlen, hstable⟩ := ih (x i)
    have hd : (child (x i)).depth ≤ max (child false).depth (child true).depth := by
      cases x i <;> first | exact Nat.le_max_left _ _ | exact Nat.le_max_right _ _
    have hs : (child (x i)).maxLeaves ≤ max (child false).maxLeaves (child true).maxLeaves := by
      cases x i <;> first | exact Nat.le_max_left _ _ | exact Nat.le_max_right _ _
    refine ⟨i :: reads, ?_, ?_⟩
    · simp only [List.length_cons, depth, maxLeaves]
      omega
    · intro z hz
      have hi := hz i (by simp)
      simp only [eval, hi]
      exact hstable z (fun j hj => hz j (List.mem_cons_of_mem _ hj))

/-- A sound accepting leaf gives an actual accepted NO table on the physical
face. Coordinates inspected by the tree outside that face can keep the
original filler bits, even when they disagree with the fixed table bits. -/
theorem exists_accepted_hard_completion {n b : Nat} (hb : 0 < b) (D : Circuit (2^n))
    (t : RestrictionTree (2^n)) (free : List (Fin (2^n))) (hd : free.Nodup)
    (fixed x : Assignment (2^n)) (haccept : t.eval x = some true)
    (hsound : ∀ z, t.eval z = some true → D.eval (fillRows free fixed z) = true)
    (hc : circuitCountBound n (b-1) < 2^(free.length - (t.depth + t.maxLeaves))) :
    ∃ no : BoolFunction n, GapNo b no ∧
      (∀ i, i ∉ free → encodeTruthTable no i = fixed i) ∧
      D.eval (encodeTruthTable no) = true := by
  obtain ⟨reads, hlen, hstable⟩ := t.exists_read_certificate x
  let live := free.filter (fun i => decide (i ∉ reads))
  have memLive (i) : i ∈ live ↔ i ∈ free ∧ i ∉ reads := by simp [live]
  have hcover : free.length ≤ live.length + reads.length := by
    rw [← List.length_append]
    apply hd.length_le_of_subset
    intro i hi
    by_cases hr : i ∈ reads
    · exact List.mem_append_right _ hr
    · exact List.mem_append_left _ ((memLive i).mpr ⟨hi, hr⟩)
  obtain ⟨no, hno, hagree⟩ := hard_completion_on_face hb (fillRows free fixed x)
    live (List.Pairwise.filter _ hd)
    (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega)))
  have hfixed (i) (hi : i ∉ free) : encodeTruthTable no i = fixed i := by
    simpa [fillRows, hi] using hagree i (fun h => hi ((memLive i).mp h).1)
  let z := fillRows free x (encodeTruthTable no)
  have hz : t.eval z = t.eval x := by
    apply hstable
    intro i hr
    by_cases hi : i ∈ free
    · simpa [z, fillRows, hi] using hagree i (fun h => ((memLive i).mp h).2 hr)
    · simp [z, fillRows, hi]
  have ht : fillRows free fixed z = encodeTruthTable no := by
    funext i
    by_cases hi : i ∈ free
    · simp [z, fillRows, hi]
    · simpa [fillRows, hi] using (hfixed i hi).symm
  exact ⟨no, hno, hfixed, ht ▸ hsound z (hz.trans haccept)⟩

theorem accepting_leaf_refutes_gap {n a b : Nat} (hb : 0 < b) (D : Circuit (2^n))
    (t : RestrictionTree (2^n)) (free : List (Fin (2^n))) (hd : free.Nodup)
    (fixed x : Assignment (2^n)) (haccept : t.eval x = some true)
    (hsound : ∀ z, t.eval z = some true → D.eval (fillRows free fixed z) = true)
    (hc : circuitCountBound n (b-1) < 2^(free.length - (t.depth + t.maxLeaves))) :
    ¬ D.decidesGap a b := by
  obtain ⟨no, hno, _, htrue⟩ :=
    t.exists_accepted_hard_completion hb D free hd fixed x haccept hsound hc
  intro hD
  exact Bool.noConfusion (htrue.symm.trans (hD.2 no hno))

end RestrictionTree
end PnpResearch
