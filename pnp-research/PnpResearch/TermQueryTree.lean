import PnpResearch.QueryTree

/-! A query is a width-bounded DNF of truth-table literals or its complement.
There is no bound on the number of terms. A favorable transcript is forced
by fixing at most one term per query. -/

namespace PnpResearch

structure TermQuery (m w : Nat) where
  negated : Bool
  terms : List (List (Fin m × Bool))
  bounded : ∀ term ∈ terms, term.length ≤ w

private def termHolds {m : Nat} (term : List (Fin m × Bool)) (x : Assignment m) : Bool :=
  term.all (fun literal => x literal.1 == literal.2)

def TermQuery.eval {m w : Nat} (q : TermQuery m w) (x : Assignment m) : Bool :=
  q.negated ^^ q.terms.any (fun term => termHolds term x)

inductive TermQueryTree (m w : Nat) where
  | leaf : Bool → TermQueryTree m w
  | query : TermQuery m w → (Bool → TermQueryTree m w) → TermQueryTree m w

def TermQueryTree.eval {m w : Nat} : TermQueryTree m w → Assignment m → Bool
  | .leaf v, _ => v
  | .query q child, x => (child (q.eval x)).eval x

def TermQueryTree.trace {m w : Nat} : TermQueryTree m w → Assignment m → List Bool
  | .leaf _, _ => []
  | .query q child, x => q.eval x :: (child (q.eval x)).trace x

def TermQueryTree.depth {m w : Nat} : TermQueryTree m w → Nat
  | .leaf _ => 0
  | .query _ child => max (child false).depth (child true).depth + 1

private theorem query_certificate {m w : Nat} (q : TermQuery m w)
    (allowed : Assignment m → Prop) (nonempty : ∃ x, allowed x) :
    ∃ x, allowed x ∧ ∃ rows : List (Fin m), rows.length ≤ w ∧
      ∀ y, allowed y → (∀ i ∈ rows, y i = x i) → q.eval y = q.eval x := by
  by_cases feasible : ∃ x, allowed x ∧ ∃ t ∈ q.terms, termHolds t x = true
  · obtain ⟨x, hx, term, ht, htrue⟩ := feasible
    refine ⟨x, hx, term.map Prod.fst, by simpa using q.bounded term ht, ?_⟩
    intro y _ agree
    have hy : termHolds term y = true := by
      apply List.all_eq_true.mpr
      intro literal hmem
      have he := agree literal.1 (List.mem_map_of_mem hmem)
      simpa only [he] using (List.all_eq_true.mp htrue literal hmem)
    have yes (s : Assignment m) (hs : termHolds term s = true) :
        q.terms.any (fun t => termHolds t s) = true := List.any_eq_true.mpr ⟨term, ht, hs⟩
    simp only [TermQuery.eval, yes y hy, yes x htrue]
  · obtain ⟨x, hx⟩ := nonempty
    have noTerm (y) (hy : allowed y) : q.terms.any (fun t => termHolds t y) = false := by
      cases hv : q.terms.any (fun t => termHolds t y) with
      | false => rfl
      | true => exact False.elim (feasible ⟨y, hy, List.any_eq_true.mp hv⟩)
    exact ⟨x, hx, [], Nat.zero_le w, fun y hy _ => by simp only [TermQuery.eval, noTerm y hy, noTerm x hx]⟩

/-- Some reachable branch on any nonempty domain has a coordinate
certificate of length at most depth × width. -/
theorem TermQueryTree.favorable_certificate {m w : Nat} (tree : TermQueryTree m w)
    (allowed : Assignment m → Prop) (nonempty : ∃ x, allowed x) :
    ∃ x, allowed x ∧ ∃ rows : List (Fin m), rows.length ≤ tree.depth * w ∧
      ∀ y, allowed y → (∀ i ∈ rows, y i = x i) →
        tree.trace y = tree.trace x ∧ tree.eval y = tree.eval x := by
  induction tree generalizing allowed with
  | leaf v =>
    obtain ⟨x, hx⟩ := nonempty
    exact ⟨x, hx, [], Nat.zero_le _, fun _ _ _ => ⟨rfl, rfl⟩⟩
  | query q child ih =>
    obtain ⟨anchor, hallowed, here, hlen, hquery⟩ := query_certificate q allowed nonempty
    let branch := q.eval anchor
    let onFace (x : Assignment m) := allowed x ∧ ∀ i ∈ here, x i = anchor i
    obtain ⟨x, hx, later, htail, hchild⟩ := ih branch onFace ⟨anchor, hallowed, fun _ _ => rfl⟩
    have hdepth : (child branch).depth ≤ max (child false).depth (child true).depth := by
      cases branch
      · exact Nat.le_max_left _ _
      · exact Nat.le_max_right _ _
    refine ⟨x, hx.1, here ++ later, ?_, ?_⟩
    · have hmul := Nat.mul_le_mul_right w hdepth
      simp only [List.length_append, TermQueryTree.depth, Nat.add_mul, Nat.one_mul]
      omega
    · intro y hy agree
      have hyFace : onFace y := ⟨hy, fun i hi =>
        (agree i (List.mem_append_left _ hi)).trans (hx.2 i hi)⟩
      have hqy : q.eval y = branch := hquery y hyFace.1 hyFace.2
      have hqx : q.eval x = branch := hquery x hx.1 hx.2
      obtain ⟨ht, he⟩ := hchild y hyFace (fun i hi => agree i (List.mem_append_right _ hi))
      simp only [TermQueryTree.trace, TermQueryTree.eval, hqy, hqx, ht, he, and_self]

private def readRows {m : Nat} : List (Fin m) → RowQueryTree m
  | [] => .leaf false
  | i :: rows => .query i (fun _ => readRows rows)

private theorem readRows_depth {m : Nat} (rows : List (Fin m)) :
    (readRows rows).depth = rows.length := by
  induction rows with
  | nil => rfl
  | cons i rows ih => simp [readRows, RowQueryTree.depth, ih]

private theorem readRows_agree {m : Nat} (rows : List (Fin m)) (x y : Assignment m)
    (ht : (readRows rows).trace x = (readRows rows).trace y) : ∀ i ∈ rows, x i = y i := by
  induction rows with
  | nil => simp
  | cons i rows ih =>
    simp only [readRows, RowQueryTree.trace, List.cons.injEq, Prod.mk.injEq, true_and] at ht
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact ht.1
    · exact ih ht.2 j h

/-- Even with arbitrarily many DNF terms, under these budgets some branch
contains an agreeing YES/NO pair. This includes CNFs through negation. -/
theorem term_query_tree_collision {n a b s₀ w : Nat} (hn : 0 < n) (hgap : a < b)
    (tree : TermQueryTree (2 ^ n) w) (base : BoolFunction n) (hbase : HasCircuitSize base s₀)
    (free : List (Fin (2 ^ n))) (hd : free.Nodup)
    (hzero : ∀ i ∈ free, encodeTruthTable base i = false)
    (hp : s₀ + 2*n*(tree.depth*w) ≤ a)
    (hc : circuitCountBound n (b-1) < 2^(free.length - tree.depth*w)) :
    ∃ yes no : BoolFunction n, GapYes a yes ∧ GapNo b no ∧
      (∀ i, i ∉ free → encodeTruthTable yes i = encodeTruthTable base i ∧
        encodeTruthTable no i = encodeTruthTable base i) ∧
      tree.trace (encodeTruthTable yes) = tree.trace (encodeTruthTable no) ∧
      tree.eval (encodeTruthTable yes) = tree.eval (encodeTruthTable no) ∧
      ¬ DecidesGap a b (fun f => tree.eval (encodeTruthTable f)) := by
  let allowed (x : Assignment (2^n)) := ∀ i, i ∉ free → x i = encodeTruthTable base i
  obtain ⟨x, hx, rows, hlen, hcert⟩ := tree.favorable_certificate allowed
    ⟨encodeTruthTable base, fun _ _ => rfl⟩
  have patch := Nat.mul_le_mul_left (2*n) hlen
  have count := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show free.length - tree.depth*w ≤ free.length - rows.length by omega)
  obtain ⟨yes, no, hy, hno, hleaf⟩ := query_tree_leaf_completions hn hgap (readRows rows)
    base hbase free hd hzero x hx (by rw [readRows_depth]; omega)
    (by rw [readRows_depth]; exact Nat.lt_of_lt_of_le hc count)
  have lift (f) (hf : f ∈ [yes, no]) :
      allowed (encodeTruthTable f) ∧ tree.trace (encodeTruthTable f) = tree.trace x ∧
      tree.eval (encodeTruthTable f) = tree.eval x := by
    obtain ⟨off, ht, _⟩ := hleaf f hf
    have ok : allowed (encodeTruthTable f) := fun i hi => (off i hi).trans (hx i hi)
    exact ⟨ok, hcert _ ok (readRows_agree rows _ _ ht)⟩
  obtain ⟨hyoff, hyt, hye⟩ := lift yes (by simp)
  obtain ⟨hnoff, hnt, hne⟩ := lift no (by simp)
  have same := hye.trans hne.symm
  exact ⟨yes, no, hy, hno, fun i hi => ⟨hyoff i hi, hnoff i hi⟩,
    hyt.trans hnt.symm, same, gap_collision_refutes hy hno same⟩

end PnpResearch
