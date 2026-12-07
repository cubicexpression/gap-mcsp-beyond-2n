import PnpResearch.Completion

namespace PnpResearch

/-- A deterministic adaptive tree. A query is a read of one truth-table row. -/
inductive RowQueryTree (m : Nat) where
  | leaf : Bool → RowQueryTree m
  | query : Fin m → (Bool → RowQueryTree m) → RowQueryTree m

def RowQueryTree.eval {m : Nat} : RowQueryTree m → Assignment m → Bool
  | .leaf value, _ => value
  | .query i child, table => (child (table i)).eval table

def RowQueryTree.depth {m : Nat} : RowQueryTree m → Nat
  | .leaf _ => 0
  | .query _ child => max (child false).depth (child true).depth + 1

def RowQueryTree.trace {m : Nat} : RowQueryTree m → Assignment m → List (Fin m × Bool)
  | .leaf _, _ => []
  | .query i child, table => (i, table i) :: (child (table i)).trace table

/-- On the path taken by a fixed table, at most one previously free row is
lost per query. Repeated reads and reads of already fixed rows are allowed. -/
private theorem untouched_on_path {m : Nat} (tree : RowQueryTree m) (table : Assignment m)
    (free : List (Fin m)) (hd : free.Nodup) :
    ∃ live : List (Fin m), live.Nodup ∧ live ⊆ free ∧
      free.length ≤ live.length + tree.depth ∧
      ∀ other : Assignment m, (∀ i, i ∉ live → other i = table i) →
        tree.eval other = tree.eval table ∧ tree.trace other = tree.trace table := by
  induction tree generalizing free with
  | leaf v => exact ⟨free, hd, fun _ hi => hi, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩⟩
  | query i child ih =>
    obtain ⟨live, hl, hsub, hlen, heval⟩ :=
      ih (table i) (free.erase i) (hd.erase i)
    have hremaining := List.le_length_erase (l := free) (a := i)
    have hdepth : (child (table i)).depth ≤ max (child false).depth (child true).depth := by
      cases table i
      · exact Nat.le_max_left _ _
      · exact Nat.le_max_right _ _
    refine ⟨live, hl, fun _ hi => List.mem_of_mem_erase (hsub hi), ?_, ?_⟩
    · simp only [RowQueryTree.depth]
      omega
    · intro other hagree
      have hi : other i = table i :=
        hagree i (fun h => hd.not_mem_erase (hsub h))
      obtain ⟨he, ht⟩ := heval other hagree
      simp only [RowQueryTree.eval, RowQueryTree.trace, hi, he, ht, and_self]

/-- On the branch taken by a cheap base, counting alone provides a NO
completion with the same answer. The base need not be zero on the free rows. -/
theorem bounded_query_tree_collision {n a b : Nat} (hgap : a < b)
    (tree : RowQueryTree (2 ^ n)) (base : BoolFunction n) (hyes : GapYes a base)
    (free : List (Fin (2 ^ n))) (hd : free.Nodup)
    (hc : circuitCountBound n (b - 1) < 2 ^ (free.length - tree.depth)) :
    ∃ no : BoolFunction n, GapNo b no ∧
      (∀ i, i ∉ free → encodeTruthTable no i = encodeTruthTable base i) ∧
      tree.eval (encodeTruthTable no) = tree.eval (encodeTruthTable base) ∧
      ¬ DecidesGap a b (fun f => tree.eval (encodeTruthTable f)) := by
  obtain ⟨live, hl, hsub, hlen, heval⟩ := untouched_on_path tree (encodeTruthTable base) free hd
  have hcount : circuitCountBound n (b - 1) < 2 ^ live.length :=
    Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨no, hno, hagree⟩ :=
    hard_completion_on_face (by omega) (encodeTruthTable base) live hl hcount
  have same := (heval (encodeTruthTable no) hagree).1
  exact ⟨no, hno, fun i hi => hagree i (fun hm => hi (hsub hm)), same,
    gap_collision_refutes hyes hno same.symm⟩

/-- Every reachable leaf in the original face admits both promise classes
under the two budget inequalities, even with adaptive or repeated reads. -/
theorem query_tree_leaf_completions {n a b s₀ : Nat} (hn : 0 < n) (hgap : a < b)
    (tree : RowQueryTree (2 ^ n)) (base : BoolFunction n) (hbase : HasCircuitSize base s₀)
    (free : List (Fin (2 ^ n))) (hd : free.Nodup)
    (hzero : ∀ i ∈ free, encodeTruthTable base i = false)
    (observed : Assignment (2 ^ n))
    (hfixed : ∀ i, i ∉ free → observed i = encodeTruthTable base i)
    (hp : s₀ + 2*n*tree.depth ≤ a)
    (hc : circuitCountBound n (b-1) < 2^(free.length - tree.depth)) :
    ∃ yes no : BoolFunction n, GapYes a yes ∧ GapNo b no ∧
      (∀ f ∈ [yes, no], (∀ i, i ∉ free → encodeTruthTable f i = observed i) ∧
        tree.trace (encodeTruthTable f) = tree.trace observed ∧
        tree.eval (encodeTruthTable f) = tree.eval observed) := by
  obtain ⟨live, hl, hsub, hlen, hleaf⟩ := untouched_on_path tree observed free hd
  let asked := free.filter (fun i => decide (i ∉ live))
  have memAsked (i) : i ∈ asked ↔ i ∈ free ∧ i ∉ live := by simp [asked]
  have hnodup : (asked ++ live).Nodup := List.nodup_append.mpr
    ⟨List.Pairwise.filter _ hd, hl, fun i hi j hj e => (memAsked i |>.mp hi).2 (e ▸ hj)⟩
  have hbound : asked.length + live.length ≤ free.length := by
    rw [← List.length_append]
    apply hnodup.length_le_of_subset
    intro i hi
    exact (List.mem_append.mp hi).elim (fun h => ((memAsked i).mp h).1) (fun h => hsub h)
  have hcost := Nat.mul_le_mul_left (2*n) (show asked.length ≤ tree.depth by omega)
  obtain ⟨yes, no, hy, hn', ey, en⟩ := coordinate_completion_dichotomy hn hgap base hbase
    asked live observed hl (fun i hi => ((memAsked i).mp hi).2)
    (fun i hi => hzero i ((memAsked i).mp hi).1) (by omega)
    (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega)))
  refine ⟨yes, no, hy, hn', ?_⟩
  intro f hf
  have he : ExtendsRows base asked live observed f := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ey
    · exact en
  have agrees (i) (hi : i ∉ live) : encodeTruthTable f i = observed i := by
    by_cases h : i ∈ free
    · exact he.1 i ((memAsked i).mpr ⟨h, hi⟩)
    · exact (he.2 i (fun hm => h ((memAsked i).mp hm).1) hi).trans (hfixed i h).symm
  have result := hleaf (encodeTruthTable f) agrees
  exact ⟨fun i hi => agrees i (fun hm => hi (hsub hm)), result.2, result.1⟩

end PnpResearch
