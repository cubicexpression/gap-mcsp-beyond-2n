import PnpResearch.BackwardRestriction

/-! Count completions on the face found by tracing the actual output at an
explicit cheap table. Expanding every selected wire supplies a second,
structural certificate when computing the transcript degree is impractical. -/

namespace PnpResearch
namespace Circuit

def backwardKeep {m : Nat} (D : Circuit m) (base : Assignment m) (j : Nat) : Bool :=
  decide (j ∈ (D.backward base).2)

private def outside {m : Nat} (rows : List (Fin m)) :=
  (List.finRange m).filter fun i => decide (i ∉ rows)

/-- Free rows of the chosen face. Selected shared values are additional constraints. -/
def backwardFree {m : Nat} (D : Circuit m) (base : Assignment m) :=
  outside (D.backward base).1

/-- These rows vary independently while keeping the face, selected values and output. -/
def certificateFree {m : Nat} (D : Circuit m) (base : Assignment m) :=
  outside (D.forcingRows (D.backwardKeep base) base)

private theorem outside_nodup {m : Nat} (rows : List (Fin m)) : (outside rows).Nodup :=
  (List.nodup_finRange m).filter _

private theorem write_base {m : Nat} (rows : List (Fin m)) (hd : rows.Nodup)
    (base : Assignment m) : writePattern rows (base ∘ rows.get) base = base := by
  funext i
  by_cases hi : i ∈ rows
  · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hi
    exact writePattern_get rows hd _ base j
  · simp [writePattern, hi]

/-- On the chosen face the selected transcript already forces the output.
Its exact degree pays the entire joint branch degree. -/
theorem backward_indicator_eq {m : Nat} (D : Circuit m) (base : Assignment m) :
    let rows := D.backwardFree base
    let w := base ∘ rows.get
    D.selectedBranchIndicator (D.backwardKeep base) base rows w =
      D.transcriptIndicator (D.backwardKeep base) base rows w := by
  dsimp only
  have same := write_base (D.backwardFree base) (outside_nodup _) base
  apply congrArg ANF.ofFunction
  funext z
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, selectedBranch, Prod.mk.injEq, same]
  refine ⟨And.left, fun obs => ⟨obs, ?_⟩⟩
  apply D.backward_sound base _ _ obs
  intro i hi
  have h : i ∉ D.backwardFree base := by simp [backwardFree, outside, hi]
  simp [writePattern, h]

theorem backward_transcript_collision {n a b : Nat} (hg : a < b)
    (D : Circuit (2^n)) (base : BoolFunction n) (hy : GapYes a base)
    (hc : let t := encodeTruthTable base
          let rows := D.backwardFree t
          circuitCountBound n (b-1) <
            2^(rows.length - (D.transcriptIndicator (D.backwardKeep t) t rows (t ∘ rows.get)).degree)) :
    ∃ no : BoolFunction n, GapNo b no ∧
      (∀ i, i ∉ D.backwardFree (encodeTruthTable base) →
        encodeTruthTable no i = encodeTruthTable base i) ∧
      D.selectedBranch (D.backwardKeep (encodeTruthTable base)) (encodeTruthTable no) =
        D.selectedBranch (D.backwardKeep (encodeTruthTable base)) (encodeTruthTable base) ∧
      ¬ D.decidesGap a b := by
  exact D.selected_degree_at_base hg _ base hy _ (outside_nodup _)
    (Nat.le_of_eq (congrArg ANF.degree (D.backward_indicator_eq _))) hc

/-- The number of rows outside the fully expanded certificate gives a
second collision test using only the DAG and the cheap table. -/
theorem backward_count_collision {n a b : Nat} (hg : a < b)
    (D : Circuit (2^n)) (base : BoolFunction n) (hy : GapYes a base)
    (hc : circuitCountBound n (b-1) < 2^(D.certificateFree (encodeTruthTable base)).length) :
    ∃ no : BoolFunction n, GapNo b no ∧
      (∀ i ∈ (D.backward (encodeTruthTable base)).1, encodeTruthTable no i = encodeTruthTable base i) ∧
      D.selectedBranch (D.backwardKeep (encodeTruthTable base)) (encodeTruthTable no) =
        D.selectedBranch (D.backwardKeep (encodeTruthTable base)) (encodeTruthTable base) ∧
      ¬ D.decidesGap a b := by
  let t := encodeTruthTable base
  let keep := D.backwardKeep t
  obtain ⟨no, hno, fixed⟩ := hard_completion_on_face (by omega : 0 < b) t
    (D.certificateFree t) (outside_nodup _) hc
  have matchRows (i) (hi : i ∈ D.forcingRows keep t) : encodeTruthTable no i = t i :=
    fixed i (by simp [certificateFree, outside, keep] at hi ⊢; simp_all)
  have eq := D.forcingRows_sound keep t (encodeTruthTable no) matchRows
  exact ⟨no, hno, fun i hi => matchRows i (D.backward_rows_subset keep t hi),
    eq, gap_collision_refutes hy hno (congrArg Prod.snd eq.symm)⟩

theorem seed_backward_free_bound {n : Nat} (hn : 256 ≤ n) (D : Circuit (2^n))
    (correct : D.decidesGap (seedLow n) (seedHigh n)) (base : BoolFunction n)
    (hy : GapYes (seedLow n) base) :
    (D.certificateFree (encodeTruthTable base)).length < seedHigh n ^ 2 := by
  apply Nat.lt_of_not_ge
  intro le
  have hc := Nat.lt_of_lt_of_le (seed_circuit_count_lt hn) (Nat.pow_le_pow_right (by decide) le)
  obtain ⟨_, _, _, _, bad⟩ := D.backward_count_collision (seed_strict_gap hn) base hy hc
  exact bad correct

end Circuit
end PnpResearch
