import PnpResearch.AffineBasis
import PnpResearch.Completion

/-!
# Completions with a prescribed affine transcript

Column `i` lists the parity tests that read table row `i`. The offset includes
the contribution of the fixed rows. All sizes refer to the inner Boolean DAG.
-/

namespace PnpResearch

def affineTranscript {m k : Nat} (col : Fin m → Assignment k)
    (rows : List (Fin m)) (offset : Assignment k) (table : Assignment m) :
    Assignment k := fun j => offset j ^^ columnSum col rows table j

private theorem transcript_of_sum_eq {m k : Nat} (col : Fin m → Assignment k)
    (rows : List (Fin m)) (offset : Assignment k) {x y : Assignment m}
    (h : columnSum col rows x = columnSum col rows y) :
    affineTranscript col rows offset x = affineTranscript col rows offset y := by
  unfold affineTranscript
  rw [h]

/-- Fixing the affine answers leaves every nonpivot assignment attainable,
including a pattern missed by all circuits of size strictly below `b`. -/
theorem hard_completion_on_affine_fiber {n k b : Nat} (hb : 0 < b)
    (base reachable : Assignment (2 ^ n)) (rows : List (Fin (2 ^ n))) (hd : rows.Nodup)
    (col : Fin (2 ^ n) → Assignment k) (offset : Assignment k)
    (hc : circuitCountBound n (b - 1) < 2 ^ (rows.length - columnRank col rows)) :
    ∃ f : BoolFunction n, GapNo b f ∧
      (∀ i, i ∉ rows → encodeTruthTable f i = base i) ∧
      affineTranscript col rows offset (encodeTruthTable f) =
        affineTranscript col rows offset reachable := by
  let pivots := (splitColumns col rows).1
  let live := (splitColumns col rows).2
  have hp : rows.Perm (pivots ++ live) := splitColumns_perm col rows
  have hnd := List.nodup_append.mp (hp.nodup hd)
  have hl : rows.length - columnRank col rows = live.length := by
    have hsize : rows.length = pivots.length + live.length := by simpa using hp.length_eq
    change rows.length - pivots.length = live.length
    omega
  let candidates := (smallFunctions n (b - 1)).map encodeTruthTable
  have hlen : candidates.length < 2 ^ live.length := by
    rw [hl] at hc
    simpa [candidates] using Nat.lt_of_le_of_lt (smallFunctions_length_le n (b - 1)) hc
  obtain ⟨pattern, missed⟩ := exists_missing_pattern live hnd.2.1 candidates hlen
  let other : Assignment (2 ^ n) := fun i => if i ∈ live then pattern i else base i
  obtain ⟨v, hsum, unchanged⟩ := realize_columnSum col rows hd reachable other
  refine ⟨decodeTruthTable v, ?_, ?_, ?_⟩
  · unfold GapNo
    apply Nat.le_of_not_gt
    intro hsmall
    have hs : circuitComplexity (decodeTruthTable v) ≤ b - 1 := by omega
    have hv : v ∈ candidates := List.mem_map.mpr ⟨decodeTruthTable v,
      mem_smallFunctions (circuitComplexity_le_iff.mp hs), encode_decode_truthTable v⟩
    obtain ⟨i, hi, diff⟩ := missed v hv
    have hi' : i ∉ pivots := fun h => hnd.2.2 i h i hi rfl
    exact diff (by simpa [other, hi] using unchanged i hi')
  · rw [encode_decode_truthTable]
    intro i hi
    have neither : i ∉ pivots ++ live := fun h => hi (hp.mem_iff.mpr h)
    have hpiv : i ∉ pivots := fun h => neither (List.mem_append_left _ h)
    have hlive : i ∉ live := fun h => neither (List.mem_append_right _ h)
    simpa [other, hlive] using unchanged i hpiv
  · rw [encode_decode_truthTable]
    exact transcript_of_sum_eq col rows offset hsum

/-- Every reachable affine transcript admits both promise classes under the
rank budgets. A cheap witness patches at most one table row per pivot. -/
theorem affine_completion_dichotomy {n k a b s₀ : Nat} (hn : 0 < n) (hgap : a < b)
    (base : BoolFunction n) (hbase : HasCircuitSize base s₀)
    (rows : List (Fin (2 ^ n))) (hd : rows.Nodup)
    (hzero : ∀ i ∈ rows, encodeTruthTable base i = false)
    (col : Fin (2 ^ n) → Assignment k) (offset : Assignment k) (reachable : Assignment (2 ^ n))
    (hpatch : s₀ + 2 * n * columnRank col rows ≤ a)
    (hc : circuitCountBound n (b - 1) < 2 ^ (rows.length - columnRank col rows)) :
    ∃ yes no : BoolFunction n, GapYes a yes ∧ GapNo b no ∧
      (∀ f ∈ [yes, no], (∀ i, i ∉ rows → encodeTruthTable f i = encodeTruthTable base i) ∧
        affineTranscript col rows offset (encodeTruthTable f) =
          affineTranscript col rows offset reachable) := by
  let pivots := (splitColumns col rows).1
  have hp := splitColumns_perm col rows
  have hpiv : ∀ i ∈ pivots, i ∈ rows :=
    fun _ hi => hp.mem_iff.mpr (List.mem_append_left _ hi)
  obtain ⟨v, hsum, unchanged⟩ := realize_columnSum col rows hd reachable (encodeTruthTable base)
  let ones := pivots.filter v
  let yes : BoolFunction n := fun x => base x || decide (assignmentIndex x ∈ ones)
  have he : encodeTruthTable yes = v := by
    funext i
    change (encodeTruthTable base i || decide (assignmentIndex (indexAssignment n i) ∈ ones)) = v i
    rw [assignmentIndex_indexAssignment]
    by_cases hi : i ∈ pivots
    · cases hv : v i <;> simp [hzero i (hpiv i hi), ones, hi, hv]
    · simpa [ones, hi] using (unchanged i hi).symm
  have hyes : GapYes a yes := by
    apply circuitComplexity_le_iff.mpr
    apply hasCircuitSize_mono _ (hasCircuitSize_patchRows hn hbase ones)
    exact Nat.le_trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (List.length_filter_le v pivots)) s₀) hpatch
  obtain ⟨no, hno, fixed, obs⟩ :=
    hard_completion_on_affine_fiber (by omega) (encodeTruthTable base) reachable rows hd col offset hc
  refine ⟨yes, no, hyes, hno, ?_⟩
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · rw [he]
    exact ⟨fun i hi => unchanged i (fun hp => hi (hpiv i hp)),
      transcript_of_sum_eq col rows offset hsum⟩
  · exact ⟨fixed, obs⟩

/-- On the transcript taken by a cheap base, the YES witness is the base
itself and the rank is charged only against the counting bound. -/
theorem affine_completion_at_base {n k a b : Nat} (hgap : a < b)
    (base : BoolFunction n) (hbase : GapYes a base)
    (rows : List (Fin (2 ^ n))) (hd : rows.Nodup)
    (col : Fin (2 ^ n) → Assignment k) (offset : Assignment k)
    (hc : circuitCountBound n (b - 1) < 2 ^ (rows.length - columnRank col rows)) :
    ∃ no : BoolFunction n, GapYes a base ∧ GapNo b no ∧
      (∀ i, i ∉ rows → encodeTruthTable no i = encodeTruthTable base i) ∧
      affineTranscript col rows offset (encodeTruthTable no) =
        affineTranscript col rows offset (encodeTruthTable base) := by
  obtain ⟨no, hno, fixed, obs⟩ := hard_completion_on_affine_fiber (by omega)
    (encodeTruthTable base) (encodeTruthTable base) rows hd col offset hc
  exact ⟨no, hbase, hno, fixed, obs⟩

end PnpResearch
