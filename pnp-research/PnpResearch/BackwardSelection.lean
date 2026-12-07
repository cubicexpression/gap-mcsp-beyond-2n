import PnpResearch.BackwardCollision

/-! Select the first minimum-cost cheap base before computing any promise labels. -/

namespace PnpResearch

inductive BackwardBase (n : Nat) where
  | projection (i : Fin n)
  | constant (b : Bool)
  deriving DecidableEq

def BackwardBase.eval {n : Nat} : BackwardBase n → BoolFunction n
  | .projection i => fun x => x i
  | .constant b => fun _ => b

/-- Projections in coordinate order, followed by zero and one when their
one-gate witnesses fit the inclusive YES cap. -/
def backwardCatalog (n low : Nat) : List (BackwardBase n) :=
  (List.finRange n).map .projection ++ (if 1 ≤ low then [.constant false, .constant true] else [])

theorem gapYes_of_mem_backwardCatalog {n low : Nat} {b : BackwardBase n}
    (hb : b ∈ backwardCatalog n low) : GapYes low b.eval := by
  apply circuitComplexity_le_iff.mpr
  cases b with
  | projection i => exact ⟨.output i, Nat.zero_le _, fun _ => rfl⟩
  | constant v =>
    by_cases hc : 1 ≤ low
    · exact ⟨.constant v, hc, fun _ => rfl⟩
    · simp [backwardCatalog, hc] at hb

namespace Circuit

/-- Lexicographic counts of distinct expanded rows, direct rows and cut wires. -/
def backwardScore {n : Nat} (D : Circuit (2^n)) (b : BackwardBase n) : List Nat :=
  let t := encodeTruthTable b.eval
  let (fixed, cuts) := D.backward t
  [(D.forcingRows (fun j => decide (j ∈ cuts)) t).eraseDups.length,
    fixed.eraseDups.length, cuts.eraseDups.length]

/-- `List.minOn` keeps the earlier entry on equal scores. -/
def chooseBackwardBase {n : Nat} (D : Circuit (2^n)) (low : Nat) (hn : 0 < n) : BackwardBase n :=
  (backwardCatalog n low).minOn D.backwardScore (by
    apply List.ne_nil_of_mem (a := BackwardBase.projection ⟨0, hn⟩)
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩))

theorem chooseBackwardBase_mem {n : Nat} (D : Circuit (2^n)) (low : Nat) (hn : 0 < n) :
    D.chooseBackwardBase low hn ∈ backwardCatalog n low :=
  List.minOn_mem

theorem chooseBackwardBase_yes {n : Nat} (D : Circuit (2^n)) (low : Nat) (hn : 0 < n) :
    GapYes low (D.chooseBackwardBase low hn).eval :=
  gapYes_of_mem_backwardCatalog (D.chooseBackwardBase_mem low hn)

theorem chooseBackwardBase_score_le {n : Nat} (D : Circuit (2^n)) {low : Nat} (hn : 0 < n)
    {b : BackwardBase n} (hb : b ∈ backwardCatalog n low) :
    D.backwardScore (D.chooseBackwardBase low hn) ≤ D.backwardScore b :=
  List.apply_minOn_le_of_mem hb

theorem chooseBackwardBase_expanded_le {n : Nat} (D : Circuit (2^n)) {low : Nat} (hn : 0 < n)
    {b : BackwardBase n} (hb : b ∈ backwardCatalog n low) :
    let t := encodeTruthTable (D.chooseBackwardBase low hn).eval
    let u := encodeTruthTable b.eval
    (D.forcingRows (D.backwardKeep t) t).eraseDups.length ≤
      (D.forcingRows (D.backwardKeep u) u).eraseDups.length :=
  List.left_le_left_of_cons_le_cons (D.chooseBackwardBase_score_le hn hb)

private theorem distinct_rows_nodup {m : Nat} (rows : List (Fin m)) : rows.eraseDups.Nodup := by
  have loop (xs acc : List (Fin m)) (hd : acc.Nodup) :
      (List.eraseDupsBy.loop (· == ·) xs acc).Nodup := by
    induction xs generalizing acc with
    | nil => exact hd.perm (List.reverse_perm acc).symm
    | cons x xs ih =>
      unfold List.eraseDupsBy.loop
      split
      · exact ih _ hd
      · next h =>
        have fresh : x ∉ acc := by
          intro hx
          have hit := List.any_eq_true.mpr ⟨x, hx, beq_self_eq_true x⟩
          simp_all
        exact ih _ (List.nodup_cons.mpr ⟨fresh, hd⟩)
  exact loop rows [] (by simp)

/-- The sparse certificate count used by the executable equals the formal
number of independent free rows, even if the trace visits a row repeatedly. -/
theorem certificateFree_length {m : Nat} (D : Circuit m) (t : Assignment m) :
    (D.certificateFree t).length = m - (D.forcingRows (D.backwardKeep t) t).eraseDups.length := by
  let rows := D.forcingRows (D.backwardKeep t) t
  let allRows := List.finRange m
  let inside := allRows.filter (fun i => decide (i ∈ rows))
  have same : inside.Perm rows.eraseDups := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange m).filter _) (distinct_rows_nodup rows)).mpr
    intro i
    simp [List.mem_finRange]
  have split := (List.filter_append_perm (fun i => decide (i ∈ rows)) allRows).length_eq
  change (allRows.filter (fun i => decide (i ∉ rows))).length = m - rows.eraseDups.length
  have parts : inside.length + (allRows.filter (fun i => decide (i ∉ rows))).length = m := by
    simpa [inside, allRows] using split
  rw [same.length_eq] at parts
  omega

theorem chooseBackwardBase_free_ge {n : Nat} (D : Circuit (2^n)) {low : Nat} (hn : 0 < n)
    {b : BackwardBase n} (hb : b ∈ backwardCatalog n low) :
    (D.certificateFree (encodeTruthTable b.eval)).length ≤
      (D.certificateFree (encodeTruthTable (D.chooseBackwardBase low hn).eval)).length := by
  rw [certificateFree_length, certificateFree_length]
  exact Nat.sub_le_sub_left (D.chooseBackwardBase_expanded_le hn hb) _

/-- A passing catalog member suffices to produce a collision on the branch
of the base that the algorithm actually chooses. -/
theorem chooseBackwardBase_count_collision {n low high : Nat} (D : Circuit (2^n))
    (hn : 0 < n) (hg : low < high) {b : BackwardBase n} (hb : b ∈ backwardCatalog n low)
    (hc : let t := encodeTruthTable b.eval
          circuitCountBound n (high-1) < 2^(2^n - (D.forcingRows (D.backwardKeep t) t).eraseDups.length)) :
    let t := encodeTruthTable (D.chooseBackwardBase low hn).eval
    ∃ no : BoolFunction n, GapNo high no ∧
      (∀ i ∈ (D.backward t).1, encodeTruthTable no i = t i) ∧
      D.selectedBranch (D.backwardKeep t) (encodeTruthTable no) = D.selectedBranch (D.backwardKeep t) t ∧
      ¬ D.decidesGap low high := by
  apply D.backward_count_collision hg _ (D.chooseBackwardBase_yes low hn)
  dsimp only at hc
  rw [← D.certificateFree_length] at hc
  exact Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (D.chooseBackwardBase_free_ge hn hb))

/-- At seed lengths a catalog member leaving at least b² free rows suffices. -/
theorem chooseBackwardBase_seed_collision {n : Nat} (D : Circuit (2^n)) (hn : 256 ≤ n)
    {b : BackwardBase n} (hb : b ∈ backwardCatalog n (seedLow n))
    (hfree : let u := encodeTruthTable b.eval
      seedHigh n ^ 2 ≤ 2^n - (D.forcingRows (D.backwardKeep u) u).eraseDups.length) :
    let t := encodeTruthTable (D.chooseBackwardBase (seedLow n) (by omega)).eval
    ∃ no : BoolFunction n, GapNo (seedHigh n) no ∧
      (∀ i ∈ (D.backward t).1, encodeTruthTable no i = t i) ∧
      D.selectedBranch (D.backwardKeep t) (encodeTruthTable no) = D.selectedBranch (D.backwardKeep t) t ∧
      ¬ D.decidesGap (seedLow n) (seedHigh n) :=
  D.chooseBackwardBase_count_collision (by omega) (seed_strict_gap hn) hb
    (Nat.lt_of_lt_of_le (seed_circuit_count_lt hn) (Nat.pow_le_pow_right (by decide) hfree))

end Circuit
end PnpResearch
