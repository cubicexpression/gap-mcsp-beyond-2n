import PnpResearch.BackwardSelection

/-! A DNF may use arbitrarily wide signed terms. Search on tables supported
by one or two row addresses. A term with fewer than q free rows can cover
at most (q+1)^2 ordered address pairs, even with repeated literals. -/

namespace PnpResearch

abbrev RowTerm (m : Nat) := List (Fin m × Bool)

def RowTerm.holds {m : Nat} (t : RowTerm m) (x : Assignment m) : Prop :=
  ∀ l ∈ t, x l.1 = l.2

def RowTerm.freeRows {m : Nat} (t : RowTerm m) : List (Fin m) :=
  (List.finRange m).filter fun i => decide (i ∉ t.map Prod.fst)

def pairTable {m : Nat} (p : Fin m × Fin m) (i : Fin m) : Bool :=
  decide (i = p.1 ∨ i = p.2)

private def grid (xs ys : List α) : List (α × α) :=
  xs.flatMap fun x => ys.map (Prod.mk x)

private theorem grid_mem {xs ys : List α} {p : α × α} :
    p ∈ grid xs ys ↔ p.1 ∈ xs ∧ p.2 ∈ ys := by
  cases p
  simp [grid]

private theorem grid_length (xs ys : List α) : (grid xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [grid]
  | cons x xs ih =>
    change ((ys.map (Prod.mk x)) ++ grid xs ys).length = (xs.length + 1) * ys.length
    simp [ih, Nat.add_mul, Nat.add_comm]

private theorem grid_nodup {xs ys : List α} (hx : xs.Nodup) (hy : ys.Nodup) :
    (grid xs ys).Nodup := by
  induction xs with
  | nil => simp [grid]
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp hx
    apply List.nodup_append.mpr
    refine ⟨hy.map (Prod.mk x) (fun a b hab e => hab (congrArg Prod.snd e)), ih tail, ?_⟩
    intro a ha b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    intro eq
    subst b
    exact fresh (grid_mem.mp hb).1

/-- A family of small address sets cannot cover the grid by their squares. -/
theorem pair_outside_pools {m bound : Nat} (pools : List (List (Fin m)))
    (small : ∀ u ∈ pools, u.length ≤ bound) (room : pools.length * bound^2 < m^2) :
    ∃ p : Fin m × Fin m, ∀ u ∈ pools, ¬ (p.1 ∈ u ∧ p.2 ∈ u) := by
  classical
  let cover := pools.flatMap fun u => grid u u
  have cap : cover.length ≤ pools.length * bound^2 := by
    unfold cover
    induction pools with
    | nil => simp
    | cons u us ih =>
      have row := small u (by simp)
      have tail := ih (fun v hv => small v (List.mem_cons_of_mem _ hv)) (by
        apply Nat.lt_of_le_of_lt _ room
        exact Nat.mul_le_mul_right _ (by simp))
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, grid_length]
      rw [Nat.pow_two] at tail ⊢
      have := Nat.mul_le_mul row row
      omega
  apply Classical.byContradiction
  intro no
  have sub : grid (List.finRange m) (List.finRange m) ⊆ cover := by
    intro p _
    apply Classical.byContradiction
    intro outside
    apply no
    exact ⟨p, fun u hu h => outside (List.mem_flatMap.mpr ⟨u, hu, grid_mem.mpr h⟩)⟩
  have lower := (grid_nodup (List.nodup_finRange m) (List.nodup_finRange m)).length_le_of_subset sub
  rw [grid_length, List.length_finRange, ← Nat.pow_two] at lower
  omega

/-- Count arbitrary finite lists covering ordered address pairs; their shapes
may be squares, off-diagonal grids, or stars. Overlaps only increase the sum. -/
theorem pair_grid_cover_bound {m cap : Nat} (cases : List α)
    (cover : α → List (Fin m × Fin m))
    (size : ∀ c ∈ cases, (cover c).length ≤ cap)
    (hit : ∀ p, ∃ c ∈ cases, p ∈ cover c) : m^2 ≤ cases.length * cap := by
  have included : grid (List.finRange m) (List.finRange m) ⊆ cases.flatMap cover :=
    fun p _ => List.mem_flatMap.mpr (hit p)
  have bound := (grid_nodup (List.nodup_finRange m) (List.nodup_finRange m)).length_le_of_subset included
  rw [grid_length, List.length_finRange, ← Nat.pow_two] at bound
  apply Nat.le_trans bound
  clear hit bound included
  induction cases with
  | nil => simp
  | cons c rest ih =>
    have head := size c (by simp)
    have tail := ih (fun d hd => size d (List.mem_cons_of_mem _ hd))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

private theorem term_pair_cover {m q : Nat} (t : RowTerm m)
    (small : ∀ p, t.holds (pairTable p) → t.freeRows.length < q) :
    ∃ covered : List (Fin m × Fin m), covered.length ≤ (q+1)^2 ∧
      ∀ p, t.holds (pairTable p) → p ∈ covered := by
  classical
  by_cases hit : ∃ u, t.holds (pairTable u)
  · obtain ⟨u, hu⟩ := hit
    let pool := u.1 :: u.2 :: t.freeRows
    have len : pool.length ≤ q+1 := by
      have := small u hu
      simp [pool]; omega
    refine ⟨grid pool pool, ?_, ?_⟩
    · rw [grid_length, Nat.pow_two]; exact Nat.mul_le_mul len len
    · intro p hp
      have possible (i : Fin m) (h : pairTable p i = true) : i ∈ pool := by
        by_cases touched : i ∈ t.map Prod.fst
        · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp touched
          have h' : pairTable u l.1 = true := (hu l hl).trans ((hp l hl).symm.trans h)
          have alternatives := of_decide_eq_true h'
          simpa [pool] using alternatives.elim (fun h => Or.inl h)
            (fun h => Or.inr (Or.inl h))
        · have free : i ∈ t.freeRows := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true touched⟩
          simp [pool, free]
      exact grid_mem.mpr ⟨possible _ (by simp [pairTable]), possible _ (by simp [pairTable])⟩
  · exact ⟨[], Nat.zero_le _, fun p hp => (hit ⟨p, hp⟩).elim⟩

private theorem terms_pair_cover {m q : Nat} (ts : List (RowTerm m))
    (small : ∀ t ∈ ts, ∀ p, t.holds (pairTable p) → t.freeRows.length < q) :
    ∃ covered : List (Fin m × Fin m), covered.length ≤ ts.length * (q+1)^2 ∧
      ∀ t ∈ ts, ∀ p, t.holds (pairTable p) → p ∈ covered := by
  induction ts with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons t ts ih =>
    obtain ⟨head, hl, hs⟩ := term_pair_cover t (small _ (by simp))
    obtain ⟨tail, tl, tspec⟩ := ih (fun s h => small s (List.mem_cons_of_mem _ h))
    refine ⟨head ++ tail, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, Nat.succ_mul]
      omega
    · intro s h p hp
      rcases List.mem_cons.mp h with rfl | hm
      · exact List.mem_append_left _ (hs p hp)
      · exact List.mem_append_right _ (tspec _ hm p hp)

/-- The pair and term can be found using just the signed row tests.
There is no reference to a YES or NO classification in the selection. -/
theorem pair_dnf_witness {m q : Nat} (ts : List (RowTerm m))
    (room : ts.length * (q+1)^2 < m^2) :
    ∃ p : Fin m × Fin m, (∀ t ∈ ts, ¬ t.holds (pairTable p)) ∨
      ∃ t ∈ ts, t.holds (pairTable p) ∧ q ≤ t.freeRows.length := by
  classical
  apply Classical.byContradiction
  intro none
  have h (p : Fin m × Fin m) := fun x => none (Exists.intro p x)
  have narrow t (ht : t ∈ ts) p (hp : t.holds (pairTable p)) : t.freeRows.length < q := by
    apply Nat.lt_of_not_ge
    intro large
    exact h p (Or.inr ⟨t, ht, hp, large⟩)
  obtain ⟨cover, hlen, hcov⟩ := terms_pair_cover ts narrow
  let allRows := List.finRange m
  have sub : grid allRows allRows ⊆ cover := by
    intro p _
    apply Classical.byContradiction
    intro absent
    exact h p (Or.inl (fun t ht hp => absent (hcov t ht p hp)))
  have tooMany := (grid_nodup (List.nodup_finRange m) (List.nodup_finRange m)).length_le_of_subset sub
  rw [grid_length, List.length_finRange, ← Nat.pow_two] at tooMany
  omega


private instance {m : Nat} (t : RowTerm m) (x : Assignment m) : Decidable (t.holds x) :=
  inferInstanceAs (Decidable (∀ l ∈ t, x l.1 = l.2))

private def pairOutcome {m : Nat} (ts : List (RowTerm m)) (q : Nat) (p : Fin m × Fin m) :=
  (∀ t ∈ ts, ¬ t.holds (pairTable p)) ∨ ∃ t ∈ ts, t.holds (pairTable p) ∧ q ≤ t.freeRows.length

private instance {m : Nat} (ts : List (RowTerm m)) (q : Nat) (p : Fin m × Fin m) :
    Decidable (pairOutcome ts q p) := by unfold pairOutcome; infer_instance

/-- Search the ordered address pairs using the term tests and their free-row
counts. No classification oracle is used. This exhaustive scan costs N² trials. -/
def findPairDnfWitness {m : Nat} (ts : List (RowTerm m)) (q : Nat) : Option (Fin m × Fin m) :=
  (grid (List.finRange m) (List.finRange m)).find? fun p => decide (pairOutcome ts q p)

theorem findPairDnfWitness_spec {m q : Nat} (ts : List (RowTerm m))
    (room : ts.length * (q+1)^2 < m^2) :
    ∃ p, findPairDnfWitness ts q = some p ∧
      ((∀ t ∈ ts, ¬ t.holds (pairTable p)) ∨ ∃ t ∈ ts, t.holds (pairTable p) ∧ q ≤ t.freeRows.length) := by
  obtain ⟨u, hu⟩ := pair_dnf_witness ts room
  cases e : findPairDnfWitness ts q with
  | some p =>
    have yes : decide (pairOutcome ts q p) = true :=
      List.find?_some (p := fun r => decide (pairOutcome ts q r)) e
    exact ⟨p, rfl, of_decide_eq_true yes⟩
  | none =>
    have allFail := List.find?_eq_none.mp e u (grid_mem.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩)
    exact (allFail (decide_eq_true hu)).elim

theorem pairTable_cheap {n : Nat} (hn : 0 < n) (p : Fin (2^n) × Fin (2^n)) :
    GapYes (4*n-1) (decodeTruthTable (pairTable p)) := by
  obtain ⟨c, hs, hc⟩ := hasCircuitSize_rowIndicator hn p.1
  obtain ⟨d, ht, hd⟩ := hasCircuitSize_rowIndicator hn p.2
  apply circuitComplexity_le_iff.mpr
  refine ⟨c.orCircuit d, by rw [Circuit.size_orCircuit]; omega, ?_⟩
  intro x
  simp [Circuit.eval_orCircuit, hc, hd, decodeTruthTable, pairTable, Bool.decide_or]


private theorem miss_on_projection {n : Nat} (hn : 3 ≤ n) (p : Fin (2^n) × Fin (2^n))
    (j : Fin n) : ∃ x : Assignment n, x j = true ∧ pairTable p (assignmentIndex x) = false := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have d01 : i0 ≠ i1 := fun h => (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val h)
  have d02 : i0 ≠ i2 := fun h => (by decide : (0 : Nat) ≠ 2) (congrArg Fin.val h)
  have d12 : i1 ≠ i2 := fun h => (by decide : (1 : Nat) ≠ 2) (congrArg Fin.val h)
  have others : ∃ u v : Fin n, u ≠ j ∧ v ≠ j ∧ u ≠ v := by
    by_cases first : j = i0
    · exact ⟨i1, i2, first ▸ d01.symm, first ▸ d02.symm, d12⟩
    · by_cases second : j = i1
      · exact ⟨i0, i2, Ne.symm first, second ▸ d12.symm, d02⟩
      · exact ⟨i0, i1, Ne.symm first, Ne.symm second, d01⟩
  obtain ⟨u, v, uj, vj, uv⟩ := others
  let a : Assignment n := fun _ => true
  let b : Assignment n := fun i => decide (i ≠ u)
  let c : Assignment n := fun i => decide (i ≠ v)
  have ab : a ≠ b := fun e => by simpa [a, b] using congrFun e u
  have ac : a ≠ c := fun e => by simpa [a, c] using congrFun e v
  have bc : b ≠ c := fun e => by simpa [b, c, uv] using congrFun e u
  have inj {x y : Assignment n} (e : assignmentIndex x = assignmentIndex y) : x = y := by
    simpa only [indexAssignment_assignmentIndex] using congrArg (indexAssignment n) e
  have distinct : [assignmentIndex a, assignmentIndex b, assignmentIndex c].Nodup := by
    simp
    exact ⟨⟨fun e => ab (inj e), fun e => ac (inj e)⟩, fun e => bc (inj e)⟩
  apply Classical.byContradiction
  intro no
  have sub : [assignmentIndex a, assignmentIndex b, assignmentIndex c] ⊆ [p.1, p.2] := by
    intro row hr
    have present (x : Assignment n) (hj : x j = true) : assignmentIndex x ∈ [p.1, p.2] := by
      by_cases member : assignmentIndex x = p.1 ∨ assignmentIndex x = p.2
      · simpa only [List.mem_cons, List.not_mem_nil, or_false] using member
      · exact (no ⟨x, hj, by simp [pairTable, member]⟩).elim
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ha | hb | hc
    · exact ha ▸ present a rfl
    · exact hb ▸ present b (by simp [b, Ne.symm uj])
    · exact hc ▸ present c (by simp [c, Ne.symm vj])
  have le := distinct.length_le_of_subset sub
  contradiction

/-- At n≥3 every pair anchor differs from every projection and both constants.
This also covers repeated addresses, which give singleton tables. -/
theorem pairTable_outside_backwardBase {n : Nat} (hn : 3 ≤ n) (p : Fin (2^n) × Fin (2^n))
    (base : BackwardBase n) : decodeTruthTable (pairTable p) ≠ base.eval := by
  intro eq
  cases base with
  | projection j =>
    obtain ⟨x, hx, hm⟩ := miss_on_projection hn p j
    have h := congrFun eq x
    simp [decodeTruthTable, BackwardBase.eval, hx, hm] at h
  | constant v =>
    cases v with
    | false =>
      have h := congrFun (congrArg encodeTruthTable eq) p.1
      rw [encode_decode_truthTable] at h
      simp [pairTable, encodeTruthTable, BackwardBase.eval] at h
    | true =>
      obtain ⟨x, _, hm⟩ := miss_on_projection hn p ⟨0, by omega⟩
      have h := congrFun eq x
      simp [decodeTruthTable, BackwardBase.eval, hm] at h

/-- A concrete circuit whose accepting set is described by T signed terms
either rejects a cheap pair table or accepts a hard completion of one such
table on a common term. Term widths and shared gate counts are unrestricted. -/
theorem pair_dnf_collision_or_rejection {n a b q : Nat} (hn : 0 < n) (hg : a < b)
    (cheap : 4*n-1 ≤ a) (count : circuitCountBound n (b-1) < 2^q)
    (D : Circuit (2^n)) (ts : List (RowTerm (2^n)))
    (repr : ∀ x, D.eval x = true ↔ ∃ t ∈ ts, t.holds x)
    (room : ts.length * (q+1)^2 < (2^n)^2) :
    ∃ p : Fin (2^n) × Fin (2^n), findPairDnfWitness ts q = some p ∧
      GapYes a (decodeTruthTable (pairTable p)) ∧
      (D.eval (pairTable p) = false ∨
        ∃ t ∈ ts, t.holds (pairTable p) ∧ ∃ no, GapNo b no ∧ t.holds (encodeTruthTable no)) ∧
      ¬ D.decidesGap a b := by
  obtain ⟨p, found, outcome⟩ := findPairDnfWitness_spec ts room
  have hy : GapYes a (decodeTruthTable (pairTable p)) := Nat.le_trans (pairTable_cheap hn p) cheap
  refine ⟨p, found, hy, ?_⟩
  rcases outcome with rejects | ⟨t, ht, hp, large⟩
  · have falseOut : D.eval (pairTable p) = false := by
      cases e : D.eval (pairTable p) with
      | false => rfl
      | true => obtain ⟨s, hs, hh⟩ := (repr _).mp e; exact (rejects s hs hh).elim
    refine ⟨Or.inl falseOut, fun correct => ?_⟩
    have yesOut := correct.1 _ hy
    simp [encode_decode_truthTable, falseOut] at yesOut
  · obtain ⟨no, hno, agree⟩ := hard_completion_on_face (by omega : 0 < b) (pairTable p)
      t.freeRows ((List.nodup_finRange _).filter _)
      (Nat.lt_of_lt_of_le count (Nat.pow_le_pow_right (by decide) large))
    have holdsNo : t.holds (encodeTruthTable no) := by
      intro l hl
      apply (agree l.1 ?_).trans (hp l hl)
      have seen : l.1 ∈ t.map Prod.fst := List.mem_map_of_mem hl
      exact fun h => (of_decide_eq_true (List.mem_filter.mp h).2) seen
    refine ⟨Or.inr ⟨t, ht, hp, no, hno, holdsNo⟩, gap_collision_refutes hy hno ?_⟩
    change D.eval (encodeTruthTable (decodeTruthTable (pairTable p))) = D.eval (encodeTruthTable no)
    rw [encode_decode_truthTable, (repr _).mpr ⟨t, ht, hp⟩, (repr _).mpr ⟨t, ht, holdsNo⟩]



private def blockingRows {m : Nat} (ts : List (RowTerm m)) (x : Assignment m) :=
  ts.filterMap fun t => (t.find? (fun l => decide (x l.1 ≠ l.2))).map Prod.fst

private theorem blockingRows_force {m : Nat} (ts : List (RowTerm m)) (x y : Assignment m)
    (miss : ∀ t ∈ ts, ¬ t.holds x) (agree : ∀ i ∈ blockingRows ts x, y i = x i) :
    ∀ t ∈ ts, ¬ t.holds y := by
  intro t ht holds
  cases chosen : t.find? (fun l => decide (x l.1 ≠ l.2)) with
  | none =>
    apply miss t ht
    intro l hl
    apply Classical.byContradiction
    intro bad
    exact (List.find?_eq_none.mp chosen l hl) (decide_eq_true bad)
  | some l =>
    have bad : x l.1 ≠ l.2 := of_decide_eq_true
      (List.find?_some (p := fun r : Fin m × Bool => decide (x r.1 ≠ r.2)) chosen)
    have mem : l.1 ∈ blockingRows ts x := List.mem_filterMap.mpr
      ⟨t, ht, congrArg (fun v : Option (Fin m × Bool) => v.map Prod.fst) chosen⟩
    exact bad ((agree l.1 mem).symm.trans (holds l (List.mem_of_find?_eq_some chosen)))

/-- If one blocking literal per term also leaves q free rows, both outcomes
of the pair search yield an actual equal-output YES/NO pair. -/
theorem pair_dnf_unconditional_collision {n a b q : Nat} (hn : 0 < n) (hg : a < b)
    (cheap : 4*n-1 ≤ a) (count : circuitCountBound n (b-1) < 2^q)
    (D : Circuit (2^n)) (ts : List (RowTerm (2^n)))
    (repr : ∀ x, D.eval x = true ↔ ∃ t ∈ ts, t.holds x)
    (room : ts.length * (q+1)^2 < (2^n)^2) (blocking : ts.length + q ≤ 2^n) :
    ∃ p : Fin (2^n) × Fin (2^n), findPairDnfWitness ts q = some p ∧
      GapYes a (decodeTruthTable (pairTable p)) ∧ ∃ no, GapNo b no ∧
      D.eval (pairTable p) = D.eval (encodeTruthTable no) ∧ ¬ D.decidesGap a b := by
  obtain ⟨p, found, hy, outcome, bad⟩ := pair_dnf_collision_or_rejection hn hg cheap count D ts repr room
  refine ⟨p, found, hy, ?_⟩
  rcases outcome with rejected | ⟨t, ht, hp, no, hno, hits⟩
  · let blocked := blockingRows ts (pairTable p)
    let live := (List.finRange (2^n)).filter fun i => decide (i ∉ blocked)
    have total : 2^n ≤ live.length + blocked.length := by
      rw [← List.length_append]
      have sub : List.finRange (2^n) ⊆ live ++ blocked := by
        intro i hi
        by_cases fixed : i ∈ blocked
        · exact List.mem_append_right _ fixed
        · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hi, decide_eq_true fixed⟩)
      simpa only [List.length_finRange] using (List.nodup_finRange _).length_le_of_subset sub
    have used : blocked.length ≤ ts.length := List.length_filterMap_le ..
    have big : q ≤ live.length := by omega
    obtain ⟨no, hno, fixed⟩ := hard_completion_on_face (by omega : 0 < b) (pairTable p)
      live ((List.nodup_finRange _).filter _) (Nat.lt_of_lt_of_le count (Nat.pow_le_pow_right (by decide) big))
    have misses (t) (ht : t ∈ ts) (h : t.holds (pairTable p)) : False := by
      have hit := (repr _).mpr ⟨t, ht, h⟩
      simp [rejected] at hit
    have none := blockingRows_force ts (pairTable p) (encodeTruthTable no) misses
      (fun i hi => fixed i (fun free => (of_decide_eq_true (List.mem_filter.mp free).2) hi))
    refine ⟨no, hno, ?_, bad⟩
    rw [rejected]
    cases e : D.eval (encodeTruthTable no) with
    | false => rfl
    | true => obtain ⟨s, hs, h⟩ := (repr _).mp e; exact (none s hs h).elim
  · exact ⟨no, hno, ((repr _).mpr ⟨t, ht, hp⟩).trans ((repr _).mpr ⟨t, ht, hits⟩).symm, bad⟩

theorem eight_blocks (j : Nat) (large : 8 ≤ j) : 8*(j+1) ≤ 2^j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj : 8 ≤ j
    · have := ih hj
      rw [Nat.pow_succ]
      omega
    · have h : j = 7 := by omega
      subst j
      decide

/-- Seed margins for pair packing with up to one further seed count budget of guard costs. -/
theorem guarded_seed_budgets (n c : Nat) (large : (c+64)^2 ≤ n) :
    256 ≤ n ∧ 4*n-1 ≤ seedLow n ∧
      c^2 * ((2*(seedHigh n ^ 2)+1)^2)^2 < 2^n := by
  let k := Nat.sqrt n
  let j := k / 8
  have under : k*k ≤ n := Nat.sqrt_le n
  have over : n < (k+1)*(k+1) := Nat.lt_succ_sqrt n
  have base : c+64 ≤ k := by
    apply Nat.le_of_not_gt
    intro h
    have bound := Nat.mul_le_mul (show k+1 ≤ c+64 by omega) (show k+1 ≤ c+64 by omega)
    rw [Nat.pow_two] at large
    omega
  have linear := Nat.mul_le_mul_right k (show 64 ≤ k by omega)
  have big : 256 ≤ n := by omega
  have jlarge : 8 ≤ j := by dsimp [j]; omega
  have kblock : k+1 ≤ 8*(j+1) := by dsimp [j]; omega
  have kp := Nat.le_trans kblock (eight_blocks j jlarge)
  have nblock : n ≤ 2^(j+j) := by
    rw [Nat.pow_add]
    exact Nat.le_trans (Nat.le_of_lt over) (Nat.mul_le_mul kp kp)
  have patch : 4*n ≤ seedLow n := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 10*n)).mpr
    change (4*n)*(10*n) ≤ 2^k
    calc
      _ = 40*(n*n) := by change (4*n)*(10*n) = (4*10)*(n*n); ac_rfl
      _ ≤ 2^6 * (2^(j+j) * 2^(j+j)) := Nat.mul_le_mul (by decide) (Nat.mul_le_mul nblock nblock)
      _ = 2^(6+((j+j)+(j+j))) := by simp only [Nat.pow_add]
      _ ≤ 2^k := Nat.pow_le_pow_right (by decide) (by dsimp [j]; omega)
  have power : 2*(seedHigh n ^ 2) + 1 ≤ 2^(k+k+2) := by
    change 2*((2^k)^2) + 1 ≤ _
    rw [Nat.pow_two, ← Nat.pow_add, Nat.pow_succ, Nat.pow_succ]
    have := Nat.one_le_two_pow (n := k+k)
    omega
  have cp : c^2 ≤ 2^(c*2) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) 2
  have qp : ((2*(seedHigh n ^ 2)+1)^2)^2 ≤ 2^((k+k+2)*2*2) := by
    rw [Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left power 2) 2
  refine ⟨big, by omega, ?_⟩
  calc
    _ ≤ 2^(c*2) * 2^((k+k+2)*2*2) := Nat.mul_le_mul cp qp
    _ = 2^(c*2+((k+k+2)*2*2)) := (Nat.pow_add ..).symm
    _ < 2^n := Nat.pow_lt_pow_right (by decide) (by omega)

/-- Convert the squared size inequality to room in the ordered pair grid. -/
theorem guarded_packing_room {N T c r : Nat} (pos : 0 < N) (size : T^2 ≤ c^2 * N^3)
    (coeff : c^2 * ((r+1)^2)^2 < N) : T*(r+1)^2 < N^2 := by
  let R := (r+1)^2
  have sq : (T*R)^2 < (N^2)^2 := calc
    _ = T^2 * R^2 := Nat.mul_pow ..
    _ ≤ (c^2 * N^3)*R^2 := Nat.mul_le_mul_right _ size
    _ = (c^2 * R^2)*N^3 := by ac_rfl
    _ < N*N^3 := Nat.mul_lt_mul_of_pos_right coeff (Nat.pow_pos pos)
    _ = (N^2)^2 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  apply Nat.lt_of_not_ge
  intro rev
  exact (Nat.not_le_of_lt sq) (Nat.pow_le_pow_left rev 2)

/-- A finite seed length can use its own two-row patch and coefficient budgets. -/
theorem seed_pair_dnf_of_budgets {n c : Nat} (hn : 256 ≤ n) (patch : 4*n-1 ≤ seedLow n)
    (coeff : c^2 * ((seedHigh n ^ 2+1)^2)^2 < 2^n) (D : Circuit (2^n))
    (ts : List (RowTerm (2^n))) (repr : ∀ x, D.eval x = true ↔ ∃ t ∈ ts, t.holds x)
    (size : ts.length^2 ≤ c^2 * (2^n)^3) : ¬ D.decidesGap (seedLow n) (seedHigh n) := by
  have room := guarded_packing_room (Nat.two_pow_pos n) size coeff
  obtain ⟨_, _, _, _, bad⟩ := pair_dnf_collision_or_rejection (by omega) (seed_strict_gap hn)
    patch (seed_circuit_count_lt hn) D ts repr room
  exact bad


/-- Every sufficiently large seed length excludes unrestricted-width signed
DNFs with at most c N^(3/2) terms, irrespective of the representing circuit's
reuse or size. The proof counts literal terms in the given representation. -/
theorem seed_pair_dnf_lower_bound {n c : Nat} (large : (c+64)^2 ≤ n) (D : Circuit (2^n))
    (ts : List (RowTerm (2^n))) (repr : ∀ x, D.eval x = true ↔ ∃ t ∈ ts, t.holds x)
    (size : ts.length^2 ≤ c^2 * (2^n)^3) : ¬ D.decidesGap (seedLow n) (seedHigh n) := by
  obtain ⟨hn, patch, coeff⟩ := guarded_seed_budgets n c large
  have le : seedHigh n ^ 2 + 1 ≤ 2*(seedHigh n ^ 2) + 1 := by omega
  exact seed_pair_dnf_of_budgets hn patch (Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left le 2) 2)) coeff) D ts repr size

end PnpResearch
