import PnpResearch.CircuitCount
import PnpResearch.RowPatch

/-!
# Both promise classes survive coordinate prescriptions

The original free rows are partitioned into the prescribed rows and the
still-live rows. The data are row indices in the outer truth table.
-/

namespace PnpResearch

private theorem filter_bit_lengths {α : Type} (xs : List α) (bit : α → Bool) :
    (xs.filter (fun x => bit x == false)).length +
      (xs.filter (fun x => bit x == true)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : bit x <;> simp [h] at * <;> omega

/-- Fewer than 2^k candidate tables miss a whole pattern on k distinct rows.
At each split, continue in the smaller half of the candidate list. -/
theorem exists_missing_pattern {m : Nat} (live : List (Fin m))
    (hd : live.Nodup) (candidates : List (Assignment m))
    (hc : candidates.length < 2 ^ live.length) :
    ∃ pattern : Assignment m, ∀ candidate ∈ candidates,
      ∃ i ∈ live, candidate i ≠ pattern i := by
  induction live generalizing candidates with
  | nil =>
    have hz : candidates.length = 0 := by simpa using hc
    refine ⟨fun _ => false, ?_⟩
    simp [List.length_eq_zero_iff.mp hz]
  | cons row rest ih =>
    obtain ⟨hfresh, hrest⟩ := List.nodup_cons.mp hd
    let bucket (v : Bool) := candidates.filter (fun t => t row == v)
    have hs : (bucket false).length + (bucket true).length = candidates.length :=
      filter_bit_lengths candidates (fun t => t row)
    have hsum : candidates.length < 2 ^ rest.length * 2 := by
      simpa only [List.length_cons, Nat.pow_succ] using hc
    obtain ⟨v, hv⟩ : ∃ v, (bucket v).length < 2 ^ rest.length := by
      by_cases h : (bucket false).length < 2 ^ rest.length
      · exact ⟨false, h⟩
      · exact ⟨true, by omega⟩
    obtain ⟨tail, hmiss⟩ := ih hrest (bucket v) hv
    refine ⟨fun i => if i = row then v else tail i, ?_⟩
    intro candidate hmem
    by_cases h : candidate row = v
    · have hb : candidate ∈ bucket v := List.mem_filter.mpr ⟨hmem, by simp [h]⟩
      obtain ⟨i, hi, hdiff⟩ := hmiss candidate hb
      have hne : i ≠ row := fun e => hfresh (e ▸ hi)
      exact ⟨i, List.mem_cons_of_mem _ hi, by simpa [hne] using hdiff⟩
    · exact ⟨row, by simp, by simpa using h⟩

/-- Outside a list of distinct free rows the expensive completion agrees
with an arbitrary target table. The strict counting inequality handles
the inclusive NO threshold by counting programs through size `b-1`. -/
theorem hard_completion_on_face {n b : Nat} (hb : 0 < b)
    (target : Assignment (2 ^ n)) (live : List (Fin (2 ^ n))) (hd : live.Nodup)
    (hc : circuitCountBound n (b - 1) < 2 ^ live.length) :
    ∃ f : BoolFunction n, GapNo b f ∧
      ∀ i, i ∉ live → encodeTruthTable f i = target i := by
  let candidates := (smallFunctions n (b - 1)).map encodeTruthTable
  have hlen : candidates.length < 2 ^ live.length := by
    simpa [candidates] using Nat.lt_of_le_of_lt (smallFunctions_length_le n (b - 1)) hc
  obtain ⟨pattern, hmiss⟩ := exists_missing_pattern live hd candidates hlen
  let table : Assignment (2 ^ n) := fun i => if i ∈ live then pattern i else target i
  have hagree (i) (hi : i ∉ live) : table i = target i := by simp [table, hi]
  refine ⟨decodeTruthTable table, ?_, by simpa only [encode_decode_truthTable] using hagree⟩
  unfold GapNo
  apply Nat.le_of_not_gt
  intro hsmall
  have hs : circuitComplexity (decodeTruthTable table) ≤ b - 1 := by omega
  have hm : table ∈ candidates := List.mem_map.mpr ⟨decodeTruthTable table,
    mem_smallFunctions (circuitComplexity_le_iff.mp hs), encode_decode_truthTable table⟩
  obtain ⟨i, hi, hdiff⟩ := hmiss table hm
  exact hdiff (by simp [table, hi])

/-- An extension respects each prescribed bit and every originally fixed row.
The union of `asked` and `live` is the original free region. -/
def ExtendsRows {n : Nat} (base : BoolFunction n)
    (asked live : List (Fin (2 ^ n))) (answers : Assignment (2 ^ n))
    (f : BoolFunction n) : Prop :=
  (∀ i ∈ asked, encodeTruthTable f i = answers i) ∧
  (∀ i, i ∉ asked → i ∉ live → encodeTruthTable f i = encodeTruthTable base i)

/-- The completion dichotomy. With L initial free rows and q distinct
prescriptions, `live.length = L - q`. Each prescribed one costs at most
2n gates. Repeated entries in `asked` merely weaken the stated budget. -/
theorem coordinate_completion_dichotomy {n a b s₀ : Nat} (hn : 0 < n) (hgap : a < b)
    (base : BoolFunction n) (hbase : HasCircuitSize base s₀)
    (asked live : List (Fin (2 ^ n))) (answers : Assignment (2 ^ n))
    (hd : live.Nodup) (hdisj : ∀ i ∈ asked, i ∉ live)
    (hzero : ∀ i ∈ asked, encodeTruthTable base i = false)
    (hpatch : s₀ + 2 * n * asked.length ≤ a)
    (hcount : circuitCountBound n (b - 1) < 2 ^ live.length) :
    ∃ yes no : BoolFunction n, GapYes a yes ∧ GapNo b no ∧
      ExtendsRows base asked live answers yes ∧ ExtendsRows base asked live answers no := by
  let ones := asked.filter answers
  let yes : BoolFunction n := fun x => base x || decide (assignmentIndex x ∈ ones)
  have hyes : GapYes a yes := by
    apply circuitComplexity_le_iff.mpr
    apply hasCircuitSize_mono _ (hasCircuitSize_patchRows hn hbase ones)
    exact Nat.le_trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (List.length_filter_le answers asked)) s₀) hpatch
  have row (i : Fin (2 ^ n)) :
      encodeTruthTable yes i = (encodeTruthTable base i || decide (i ∈ ones)) := by
    simp only [encodeTruthTable, yes, assignmentIndex_indexAssignment]
  have hext : ExtendsRows base asked live answers yes := by
    constructor
    · intro i hi
      cases ha : answers i <;> simp [row, hzero i hi, ones, hi, ha]
    · intro i hi _
      simp [row, ones, hi]
  obtain ⟨no, hno, hagree⟩ :=
    hard_completion_on_face (by omega) (encodeTruthTable yes) live hd hcount
  exact ⟨yes, no, hyes, hno, hext,
    fun i hi => (hagree i (hdisj i hi)).trans (hext.1 i hi),
    fun i hi hl => (hagree i hl).trans (hext.2 i hi hl)⟩

end PnpResearch
