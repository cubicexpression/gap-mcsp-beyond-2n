import PnpResearch.AffineCompletion
import PnpResearch.AffineCardinality

/-! An adaptive tree may inspect any parity of the outer truth-table entries
at one query. Only the masks actually asked on the cheap base's path matter. -/

namespace PnpResearch

/-- Read the parity of the coordinates selected by a Boolean mask. -/
def tableParity {m : Nat} (mask table : Assignment m) : Bool :=
  columnSum (fun i (_ : Fin 1) => mask i) (List.finRange m) table 0

inductive AffineQueryTree (m : Nat) where
  | leaf : Bool → AffineQueryTree m
  | query : Assignment m → Bool → (Bool → AffineQueryTree m) → AffineQueryTree m

def AffineQueryTree.eval {m : Nat} : AffineQueryTree m → Assignment m → Bool
  | .leaf value, _ => value
  | .query mask offset child, table => (child (offset ^^ tableParity mask table)).eval table

def AffineQueryTree.depth {m : Nat} : AffineQueryTree m → Nat
  | .leaf _ => 0
  | .query _ _ child => max (child false).depth (child true).depth + 1

def AffineQueryTree.pathMasks {m : Nat} : AffineQueryTree m → Assignment m → List (Assignment m)
  | .leaf _, _ => []
  | .query mask offset child, table =>
    mask :: (child (offset ^^ tableParity mask table)).pathMasks table

theorem AffineQueryTree.pathMasks_length_le {m : Nat} (tree : AffineQueryTree m)
    (table : Assignment m) : (tree.pathMasks table).length ≤ tree.depth := by
  induction tree with
  | leaf v => exact Nat.le_refl _
  | query mask offset child ih =>
    simp only [pathMasks, depth, List.length_cons]
    apply Nat.succ_le_succ
    cases offset ^^ tableParity mask table
    · exact Nat.le_trans (ih false) (Nat.le_max_left _ _)
    · exact Nat.le_trans (ih true) (Nat.le_max_right _ _)

private theorem eval_of_agree_on_path {m : Nat} (tree : AffineQueryTree m)
    (base other : Assignment m)
    (h : ∀ mask ∈ tree.pathMasks base, tableParity mask other = tableParity mask base) :
    tree.eval other = tree.eval base := by
  induction tree with
  | leaf v => rfl
  | query mask offset child ih =>
    have ha := h mask (List.mem_cons_self)
    simp only [AffineQueryTree.eval, ha]
    exact ih _ (fun t ht => h t (List.mem_cons_of_mem _ ht))

private theorem sums_agree_on_full_table {m k : Nat} (col : Fin m → Assignment k)
    (free : List (Fin m)) (hd : free.Nodup) {u v : Assignment m}
    (hfixed : ∀ i, i ∉ free → u i = v i)
    (hfree : columnSum col free u = columnSum col free v) :
    columnSum col (List.finRange m) u = columnSum col (List.finRange m) v := by
  let fixed := (List.finRange m).filter (fun i => decide (i ∉ free))
  have hmem (i : Fin m) : i ∈ fixed ↔ i ∉ free := by simp [fixed, List.mem_finRange]
  have hnd : (free ++ fixed).Nodup := List.nodup_append.mpr
    ⟨hd, List.Pairwise.filter _ (List.nodup_finRange _),
      fun i hi j hj h => ((hmem j).mp hj) (h ▸ hi)⟩
  have hp : (List.finRange m).Perm (free ++ fixed) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) hnd).mpr
    intro i
    by_cases hi : i ∈ free <;> simp [List.mem_finRange, hmem, hi]
  have htail := columnSum_congr col fixed (fun i hi => hfixed i ((hmem i).mp hi))
  rw [columnSum_perm col hp, columnSum_perm col hp, columnSum_append, columnSum_append,
    hfree, htail]

private theorem sum_component {m k : Nat} (col : Fin m → Assignment k) (j : Fin k)
    (rows : List (Fin m)) (table : Assignment m) :
    columnSum col rows table j = columnSum (fun i (_ : Fin 1) => col i j) rows table 0 := by
  induction rows with
  | nil => rfl
  | cons i rows ih => simp only [columnSum, ih]

/-- The restricted column rank of the masks encountered on this input. -/
noncomputable def AffineQueryTree.pathRank {m : Nat} (tree : AffineQueryTree m) (base : Assignment m)
    (free : List (Fin m)) : Nat :=
  columnRank (fun i j => (tree.pathMasks base).get j i) free

/-- A reachable path through a cheap table needs sufficiently large rank on
the free coordinates to distinguish the two inclusive promise classes. -/
theorem affine_query_path_collision {n a b : Nat} (hgap : a < b)
    (tree : AffineQueryTree (2 ^ n)) (base : BoolFunction n) (hyes : GapYes a base)
    (free : List (Fin (2 ^ n))) (hd : free.Nodup)
    (hc : circuitCountBound n (b - 1) <
      2 ^ (free.length - tree.pathRank (encodeTruthTable base) free)) :
    ∃ no : BoolFunction n, GapNo b no ∧
      (∀ i, i ∉ free → encodeTruthTable no i = encodeTruthTable base i) ∧
      tree.eval (encodeTruthTable no) = tree.eval (encodeTruthTable base) ∧
      ¬ DecidesGap a b (fun f => tree.eval (encodeTruthTable f)) := by
  let masks := tree.pathMasks (encodeTruthTable base)
  let col : Fin (2 ^ n) → Assignment masks.length := fun i j => masks.get j i
  obtain ⟨no, _, hno, fixed, same⟩ := affine_completion_at_base hgap base hyes free hd
    col (fun _ => false) hc
  have hfree : columnSum col free (encodeTruthTable no) =
      columnSum col free (encodeTruthTable base) := by
    funext j
    exact Bool.xor_right_inj.mp (congrFun same j)
  have hall := sums_agree_on_full_table col free hd fixed hfree
  have heval := eval_of_agree_on_path tree (encodeTruthTable base) (encodeTruthTable no) (by
    intro mask hm
    obtain ⟨idx, hi, heq⟩ := List.mem_iff_getElem.mp hm
    let j : Fin masks.length := ⟨idx, hi⟩
    have hmask : masks.get j = mask := heq
    rw [← hmask]
    exact (sum_component col j _ _).symm.trans ((congrFun hall j).trans (sum_component col j _ _)))
  exact ⟨no, hno, fixed, heval, gap_collision_refutes hyes hno heval.symm⟩

/-- Each observed parity adds at most one to the path's restricted rank.
This gives a lower bound even when the tree chooses its queries adaptively. -/
theorem bounded_affine_query_tree_collision {n a b : Nat} (hgap : a < b)
    (tree : AffineQueryTree (2 ^ n)) (base : BoolFunction n) (hyes : GapYes a base)
    (free : List (Fin (2 ^ n))) (hd : free.Nodup)
    (hc : circuitCountBound n (b - 1) < 2 ^ (free.length - tree.depth)) :
    ∃ no : BoolFunction n, GapNo b no ∧
      (∀ i, i ∉ free → encodeTruthTable no i = encodeTruthTable base i) ∧
      tree.eval (encodeTruthTable no) = tree.eval (encodeTruthTable base) ∧
      ¬ DecidesGap a b (fun f => tree.eval (encodeTruthTable f)) := by
  apply affine_query_path_collision hgap tree base hyes free hd
  have hr : tree.pathRank (encodeTruthTable base) free ≤ tree.depth :=
    Nat.le_trans (columnRank_le_outputs _ free hd) (tree.pathMasks_length_le _)
  exact Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega))

end PnpResearch
