import PnpResearch.AffineCompletion

/-! # Exact size of a reachable affine transcript

List every admissible completion once by coding the assignment to the
nonpivot rows. Rows outside the original free region keep their base bits.
-/

namespace PnpResearch

/-- Fill the listed rows in order and retain the base table everywhere else. -/
def writePattern {m : Nat} (rows : List (Fin m)) (bits : Assignment rows.length)
    (base : Assignment m) (i : Fin m) : Bool :=
  if h : i ∈ rows then bits ⟨rows.idxOf i, List.idxOf_lt_length_of_mem h⟩ else base i

theorem writePattern_get {m : Nat} (rows : List (Fin m)) (hd : rows.Nodup)
    (bits : Assignment rows.length) (base : Assignment m) (j : Fin rows.length) :
    writePattern rows bits base (rows.get j) = bits j := by
  have hm : rows.get j ∈ rows := List.getElem_mem j.isLt
  simp only [writePattern, dite_eq_left hm]
  exact congrArg bits (Fin.ext (hd.idxOf_getElem j.val j.isLt))

/-- Enumerate a fiber once each of its elements is uniquely determined by
the bits at the listed positions and every such bit pattern is attained. -/
private theorem count_from_coordinates {m : Nat} (rows : List (Fin m))
    (inFiber : Assignment m → Prop)
    (realize : ∀ bits : Assignment rows.length, ∃ v : Assignment m,
      inFiber v ∧ ∀ j, v (rows.get j) = bits j)
    (unique : ∀ x y, inFiber x → inFiber y →
      (∀ j, x (rows.get j) = y (rows.get j)) → x = y) :
    ∃ tables : List (Assignment m), tables.Nodup ∧ tables.length = 2 ^ rows.length ∧
      ∀ v, v ∈ tables ↔ inFiber v := by
  classical
  let table (i : Fin (2 ^ rows.length)) :=
    Classical.choose (realize (indexAssignment rows.length i))
  have spec i : inFiber (table i) ∧
      ∀ j, table i (rows.get j) = indexAssignment rows.length i j :=
    Classical.choose_spec (realize (indexAssignment rows.length i))
  have hinj : Function.Injective table := by
    intro i j heq
    have same : indexAssignment rows.length i = indexAssignment rows.length j := by
      funext k
      exact ((spec i).2 k).symm.trans ((congrFun heq _).trans ((spec j).2 k))
    simpa only [assignmentIndex_indexAssignment] using congrArg assignmentIndex same
  refine ⟨(List.finRange _).map table, ?_, by simp, ?_⟩
  · exact List.Pairwise.map table (fun i j hij h => hij (hinj h)) (List.nodup_finRange _)
  · intro v
    constructor
    · intro hv
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
      exact (spec i).1
    · intro hv
      let bits : Assignment rows.length := fun j => v (rows.get j)
      let i := assignmentIndex bits
      refine List.mem_map.mpr ⟨i, List.mem_finRange i, unique _ _ (spec i).1 hv ?_⟩
      intro j
      simpa only [i, indexAssignment_assignmentIndex] using (spec i).2 j

/-- A reachable transcript on L distinct free rows of column rank d has
exactly 2^(L−d) completions, enumerated here by a list without duplicates. -/
theorem affine_fiber_cardinality {m k : Nat} (col : Fin m → Assignment k)
    (rows : List (Fin m)) (hd : rows.Nodup) (offset : Assignment k)
    (base reachable : Assignment m) :
    ∃ tables : List (Assignment m), tables.Nodup ∧
      tables.length = 2 ^ (rows.length - columnRank col rows) ∧
      ∀ v, v ∈ tables ↔ (∀ i, i ∉ rows → v i = base i) ∧
        affineTranscript col rows offset v = affineTranscript col rows offset reachable := by
  let piv := (splitColumns col rows).1
  let live := (splitColumns col rows).2
  have hp : rows.Perm (piv ++ live) := splitColumns_perm col rows
  have hnd := List.nodup_append.mp (hp.nodup hd)
  have hl : rows.length - columnRank col rows = live.length := by
    have hsize : rows.length = piv.length + live.length := by simpa using hp.length_eq
    change rows.length - piv.length = live.length
    omega
  rw [hl]
  apply count_from_coordinates live
  · intro bits
    obtain ⟨v, hsum, hfix⟩ :=
      realize_columnSum col rows hd reachable (writePattern live bits base)
    refine ⟨v, ⟨?_, ?_⟩, ?_⟩
    · intro i hi
      have hnp : i ∉ piv := fun h => hi (hp.mem_iff.mpr (List.mem_append_left _ h))
      have hnl : i ∉ live := fun h => hi (hp.mem_iff.mpr (List.mem_append_right _ h))
      simpa [writePattern, hnl] using hfix i hnp
    · unfold affineTranscript
      rw [hsum]
    · intro j
      have hmem := List.get_mem live j
      have hnp : live.get j ∉ piv := fun h => hnd.2.2 _ h _ hmem rfl
      exact (hfix _ hnp).trans (writePattern_get live hnd.2.1 bits base j)
  · rintro x y ⟨xoff, xsyn⟩ ⟨yoff, ysyn⟩ same
    have hlive : ∀ i ∈ live, x i = y i := by
      intro i hi
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hi
      exact same j
    have hsum : columnSum col rows x = columnSum col rows y := by
      funext j
      exact Bool.xor_right_inj.mp (congrFun (xsyn.trans ysyn.symm) j)
    rw [columnSum_perm col hp x, columnSum_perm col hp y, columnSum_append, columnSum_append,
      columnSum_congr col live hlive] at hsum
    have hpiv : columnSum col piv x = columnSum col piv y :=
      funext fun j => Bool.xor_left_inj.mp (congrFun hsum j)
    have hz : columnSum col piv (fun i => x i ^^ y i) = (fun _ => false) := by
      rw [columnSum_xor, hpiv]
      simp
    have hzero := splitColumns_independent col rows hd _ hz
    funext i
    by_cases hi : i ∈ rows
    · rcases List.mem_append.mp (hp.mem_iff.mp hi) with h | h
      · simpa using hzero i h
      · exact hlive i h
    · exact (xoff i hi).trans (yoff i hi).symm

/-- Independent pivot assignments give distinct k-bit syndromes. -/
theorem columnRank_le_outputs {m k : Nat} (col : Fin m → Assignment k)
    (rows : List (Fin m)) (hd : rows.Nodup) : columnRank col rows ≤ k := by
  let piv := (splitColumns col rows).1
  have hpiv : piv.Nodup := (List.nodup_append.mp ((splitColumns_perm col rows).nodup hd)).1
  let pattern (i : Fin (2 ^ piv.length)) :=
    writePattern piv (indexAssignment piv.length i) (fun _ => false)
  let code (i : Fin (2 ^ piv.length)) := assignmentIndex (columnSum col piv (pattern i))
  have hinj : Function.Injective code := by
    intro i j heq
    have same : columnSum col piv (pattern i) = columnSum col piv (pattern j) := by
      simpa only [code, indexAssignment_assignmentIndex] using congrArg (indexAssignment k) heq
    have hz : columnSum col piv (fun r => pattern i r ^^ pattern j r) = (fun _ => false) := by
      rw [columnSum_xor, same]
      simp
    have hzero := splitColumns_independent col rows hd _ hz
    have hbits : indexAssignment piv.length i = indexAssignment piv.length j := by
      funext r
      have h := hzero _ (List.get_mem piv r)
      have he : pattern i (piv.get r) = pattern j (piv.get r) := by simpa using h
      exact ((writePattern_get piv hpiv _ _ r).symm.trans he).trans
        (writePattern_get piv hpiv _ _ r)
    simpa only [assignmentIndex_indexAssignment] using congrArg assignmentIndex hbits
  have hnodup : ((List.finRange _).map code).Nodup :=
    List.Pairwise.map code (fun i j hij h => hij (hinj h)) (List.nodup_finRange _)
  have hle := hnodup.length_le_of_subset (l₂ := List.finRange (2 ^ k))
    (fun x _ => List.mem_finRange x)
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  simpa [columnRank, piv] using hle

end PnpResearch
