import PnpResearch.AffineCardinality
import PnpResearch.SeedQueryBound
import PnpResearch.BranchPath

namespace PnpResearch

private theorem pattern_injective {m : Nat} (rows : List (Fin m)) (hd : rows.Nodup)
    (base : Assignment m) : Function.Injective (fun bits => writePattern rows bits base) := by
  intro u v h
  funext j
  exact (writePattern_get rows hd u base j).symm.trans
    ((congrFun h (rows.get j)).trans (writePattern_get rows hd v base j))

/-- Choose one satisfying assignment for every pattern off the designated rows.
The chosen assignments are distinct even when a pattern has several extensions. -/
private theorem support_section {L : Nat} (P : BoolFunction L)
    (T : List (Fin L)) (hd : T.Nodup)
    (extendible : ∀ outside : Assignment L, ∃ z, P z = true ∧
      ∀ i, i ∉ T → z i = outside i) :
    ∃ zs : List (Assignment L), zs.Nodup ∧ zs.length = 2^(L - T.length) ∧
      ∀ z ∈ zs, P z = true := by
  classical
  let rest := (List.finRange L).filter (fun i => decide (i ∉ T))
  have memRest (i) : i ∈ rest ↔ i ∉ T := by simp [rest]
  have hr : rest.Nodup := (List.nodup_finRange _).filter _
  have hboth : (T ++ rest).Nodup := List.nodup_append.mpr
    ⟨hd, hr, fun i hi _ hj e => (memRest i).mp (e ▸ hj) hi⟩
  have hperm : (T ++ rest).Perm (List.finRange L) := by
    apply (List.perm_ext_iff_of_nodup hboth (List.nodup_finRange _)).mpr
    intro i
    simp [memRest, Classical.em]
  have lengthRest : rest.length = L - T.length := by
    have h := hperm.length_eq
    simp only [List.length_append, List.length_finRange] at h
    omega
  let bits (i : Fin (2^rest.length)) := indexAssignment rest.length i
  let outside i := writePattern rest (bits i) (fun _ => false)
  let z i := Classical.choose (extendible (outside i))
  have spec i := Classical.choose_spec (extendible (outside i))
  have get (i) (j : Fin rest.length) : z i (rest.get j) = bits i j :=
    ((spec i).2 _ ((memRest _).mp (List.get_mem _ _))).trans
      (writePattern_get rest hr _ _ j)
  have inj : Function.Injective z := by
    intro i j h
    have same : bits i = bits j := funext fun k =>
      (get i k).symm.trans ((congrFun h _).trans (get j k))
    simpa only [bits, assignmentIndex_indexAssignment] using congrArg assignmentIndex same
  refine ⟨(List.finRange _).map z,
    List.Pairwise.map z (fun _ _ ne h => ne (inj h)) (List.nodup_finRange _),
    by simp [lengthRest], ?_⟩
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact (spec i).1

private theorem hard_on_support {n b L : Nat} (hb : 0 < b)
    (f : Assignment L → BoolFunction n) (inj : Function.Injective f) (P : BoolFunction L)
    (zs : List (Assignment L)) (hdz : zs.Nodup) (hz : ∀ z ∈ zs, P z = true)
    (hc : circuitCountBound n (b-1) < zs.length) :
    ∃ z, P z = true ∧ GapNo b (f z) := by
  have hnd : (zs.map f).Nodup := List.Pairwise.map f (fun _ _ ne h => ne (inj h)) hdz
  have outside : ∃ z ∈ zs, GapNo b (f z) := by
    apply Classical.byContradiction
    intro none
    have sub : zs.map f ⊆ smallFunctions n (b-1) := by
      intro g hg
      obtain ⟨z, hz', rfl⟩ := List.mem_map.mp hg
      have h : ¬ b ≤ circuitComplexity (f z) := fun h => none ⟨z, hz', h⟩
      exact mem_smallFunctions (circuitComplexity_le_iff.mp (by omega))
    have le := hnd.length_le_of_subset sub
    have count := smallFunctions_length_le n (b-1)
    simp only [List.length_map] at le
    omega
  obtain ⟨z, hmem, hno⟩ := outside
  exact ⟨z, hz _ hmem, hno⟩

private theorem cheap_on_support {n a s₀ : Nat} (hn : 0 < n)
    (base : BoolFunction n) (hbase : HasCircuitSize base s₀) (rows : List (Fin (2^n)))
    (hd : rows.Nodup) (hzero : ∀ i ∈ rows, encodeTruthTable base i = false)
    (T : List (Fin rows.length)) (z : Assignment rows.length)
    (hsparse : ∀ i, i ∉ T → z i = false) (hp : s₀ + 2*n*T.length ≤ a) :
    ∃ yes : BoolFunction n, GapYes a yes ∧
      encodeTruthTable yes = writePattern rows z (encodeTruthTable base) := by
  let ones := (T.filter z).map rows.get
  let yes : BoolFunction n := fun x => base x || decide (assignmentIndex x ∈ ones)
  have hlen : ones.length ≤ T.length := by simpa [ones] using List.length_filter_le z T
  refine ⟨yes, circuitComplexity_le_iff.mpr (hasCircuitSize_mono
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hlen) s₀) hp)
    (hasCircuitSize_patchRows hn hbase ones)), ?_⟩
  funext i
  change (encodeTruthTable base i || decide (assignmentIndex (indexAssignment n i) ∈ ones)) = _
  rw [assignmentIndex_indexAssignment]
  by_cases hi : i ∈ rows
  · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hi
    rw [writePattern_get rows hd, hzero _ (List.get_mem _ _), Bool.false_or]
    have hmem : rows.get j ∈ ones ↔ z j = true := by
      constructor
      · intro h
        obtain ⟨k, hk, he⟩ := List.mem_map.mp h
        have eq : k = j := Fin.ext (hd.getElem_inj.mp he)
        exact eq ▸ (List.mem_filter.mp hk).2
      · intro hz
        have hj : j ∈ T := Classical.byContradiction fun h => by simp [hsparse _ h] at hz
        exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨hj, hz⟩, rfl⟩
    apply Bool.eq_iff_iff.mpr
    exact (decide_eq_true_iff).trans hmem
  · have h : i ∉ ones := by
      intro h
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      exact hi (List.get_mem _ _)
    simp [writePattern, hi, h]

/-- At least this many distinct inputs satisfy every nonempty branch indicator. -/
theorem ANF.support_lower_bound {L : Nat} (p : ANF L) (reach : ∃ z, p.eval z = true) :
    ∃ zs : List (Assignment L), zs.Nodup ∧ zs.length = 2^(L - p.degree) ∧
      ∀ z ∈ zs, p.eval z = true := by
  obtain ⟨T, hd, hlen, ext⟩ := p.exists_top_extension reach
  simpa only [← hlen] using support_section p.eval T hd ext

/-- A nonempty branch on the indicated face contains a hard inner function
when its degree bound leaves more tables than all small inner programs. -/
theorem branch_degree_hard_completion {n b : Nat} (hb : 0 < b)
    (base : Assignment (2^n)) (rows : List (Fin (2^n))) (hd : rows.Nodup)
    (p : ANF rows.length) (reach : ∃ z, p.eval z = true)
    (hc : circuitCountBound n (b-1) < 2^(rows.length-p.degree)) :
    ∃ no : BoolFunction n, GapNo b no ∧ ∃ z, p.eval z = true ∧
      encodeTruthTable no = writePattern rows z base := by
  obtain ⟨zs, hnd, hlen, hmem⟩ := p.support_lower_bound reach
  let f (z) := decodeTruthTable (writePattern rows z base)
  have inj : Function.Injective f := by
    intro u v h
    apply pattern_injective rows hd base
    simpa only [f, encode_decode_truthTable] using congrArg encodeTruthTable h
  obtain ⟨z, hz, hno⟩ := hard_on_support hb f inj p.eval zs hnd hmem (hlen ▸ hc)
  exact ⟨f z, hno, z, hz, encode_decode_truthTable _⟩

/-- On a face with a cheap zero completion, every reachable degree-d branch
has both promise classes under the sparse-patch and strict count bounds. -/
theorem branch_degree_completion_dichotomy {n a b s₀ : Nat} (hn : 0 < n) (hg : a < b)
    (base : BoolFunction n) (hb : HasCircuitSize base s₀) (rows : List (Fin (2^n)))
    (hd : rows.Nodup) (hzero : ∀ i ∈ rows, encodeTruthTable base i = false)
    (p : ANF rows.length) (reach : ∃ z, p.eval z = true)
    (hp : s₀ + 2*n*p.degree ≤ a) (hc : circuitCountBound n (b-1) < 2^(rows.length-p.degree)) :
    ∃ yes no : BoolFunction n, GapYes a yes ∧ GapNo b no ∧
      ∀ f ∈ [yes, no], ∃ z, p.eval z = true ∧
        encodeTruthTable f = writePattern rows z (encodeTruthTable base) := by
  obtain ⟨T, _, ht, ext⟩ := p.exists_top_extension reach
  obtain ⟨z, hz, hsparse⟩ := ext (fun _ => false)
  obtain ⟨yes, hy, ey⟩ := cheap_on_support hn base hb rows hd hzero T z hsparse (ht ▸ hp)
  obtain ⟨no, hno, en⟩ := branch_degree_hard_completion (by omega) _ rows hd p reach hc
  refine ⟨yes, no, hy, hno, fun f hf => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨z, hz, ey⟩
  · exact en

/-- Conditional descriptions of the queries on one adaptive path suffice.
The sum of their degrees is an upper bound on both the patch charge and
the loss in the exponent of the support bound. -/
theorem DegreeQueryTree.degree_sum_collision {n a b s₀ : Nat} (hn : 0 < n) (hg : a < b)
    (base : BoolFunction n) (hb : HasCircuitSize base s₀) (rows : List (Fin (2^n)))
    (hd : rows.Nodup) (hzero : ∀ i ∈ rows, encodeTruthTable base i = false)
    (t : DegreeQueryTree rows.length) (w : Assignment rows.length)
    (hm : t.modelsPath w (fun _ => True))
    (hp : s₀ + 2*n*t.pathDegreeSum w ≤ a)
    (hc : circuitCountBound n (b-1) < 2^(rows.length-t.pathDegreeSum w)) :
    ∃ yes no : BoolFunction n, GapYes a yes ∧ GapNo b no ∧
      ∀ f ∈ [yes, no], ∃ z, encodeTruthTable f = writePattern rows z (encodeTruthTable base) ∧
        t.trace z = t.trace w ∧ t.eval z = t.eval w := by
  have le := t.pathIndicator_degree_le w
  obtain ⟨yes, no, hy, hno, both⟩ := branch_degree_completion_dichotomy hn hg base hb rows hd
    hzero (t.pathIndicator w) ⟨w, (t.pathIndicator_spec w _ hm w True.intro).mpr ⟨rfl, rfl⟩⟩
    (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) s₀) hp)
    (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left le rows.length)))
  refine ⟨yes, no, hy, hno, fun f hf => ?_⟩
  obtain ⟨z, hz, he⟩ := both _ hf
  exact ⟨z, he, (t.pathIndicator_spec w _ hm z True.intro).mp hz⟩

/-- In gate order, record exactly the internal wires counted as shared.
Duplicate input ports and the final output use are included in the use count. -/
def Circuit.sharedAnswers {m : Nat} (D : Circuit m) (x : Assignment m) : List Bool :=
  match D with
  | .output _ => []
  | .gate g rest =>
    let v := g.eval x
    let tail := rest.sharedAnswers (extend v x)
    if 1 < rest.uses 0 then v :: tail else tail

/-- The joint fiber used by the finite checker includes the final answer,
which can read fresh inputs after the last shared wire. -/
def Circuit.branch {m : Nat} (D : Circuit m) (x : Assignment m) : List Bool × Bool :=
  (D.sharedAnswers x, D.eval x)

def Circuit.branchIndicator {m : Nat} (D : Circuit m) (base : Assignment m)
    (rows : List (Fin m)) (witness : Assignment rows.length) : ANF rows.length :=
  ANF.ofFunction fun z => decide
    (D.branch (writePattern rows z base) = D.branch (writePattern rows witness base))

theorem Circuit.branchIndicator_spec {m : Nat} (D : Circuit m) (base : Assignment m)
    (rows : List (Fin m)) (w z : Assignment rows.length) :
    (D.branchIndicator base rows w).eval z = true ↔
      D.branch (writePattern rows z base) = D.branch (writePattern rows w base) := by
  simp [branchIndicator, ANF.eval_ofFunction]

theorem Circuit.branch_degree_collision {n a b s₀ : Nat} (hn : 0 < n) (hg : a < b)
    (D : Circuit (2^n)) (base : BoolFunction n) (hb : HasCircuitSize base s₀)
    (rows : List (Fin (2^n))) (hd : rows.Nodup) (hzero : ∀ i ∈ rows, encodeTruthTable base i = false)
    (w : Assignment rows.length)
    (hp : s₀ + 2*n*(D.branchIndicator (encodeTruthTable base) rows w).degree ≤ a)
    (hc : circuitCountBound n (b-1) <
      2^(rows.length - (D.branchIndicator (encodeTruthTable base) rows w).degree)) :
    ∃ yes no : BoolFunction n, GapYes a yes ∧ GapNo b no ∧
      (∀ f ∈ [yes, no], (∀ i, i ∉ rows → encodeTruthTable f i = encodeTruthTable base i) ∧
        D.branch (encodeTruthTable f) = D.branch (writePattern rows w (encodeTruthTable base))) ∧
      ¬ D.decidesGap a b := by
  let p := D.branchIndicator (encodeTruthTable base) rows w
  obtain ⟨yes, no, hy, hno, both⟩ := branch_degree_completion_dichotomy hn hg
    base hb rows hd hzero p ⟨w, (D.branchIndicator_spec _ _ _ _).mpr rfl⟩ hp hc
  have spec (f) (hf : f ∈ [yes, no]) :
      (∀ i, i ∉ rows → encodeTruthTable f i = encodeTruthTable base i) ∧
      D.branch (encodeTruthTable f) = D.branch (writePattern rows w (encodeTruthTable base)) := by
    obtain ⟨z, hz, he⟩ := both f hf
    rw [he]
    exact ⟨fun i hi => by simp [writePattern, hi], (D.branchIndicator_spec _ _ w z).mp hz⟩
  exact ⟨yes, no, hy, hno, spec, gap_collision_refutes hy hno
    (congrArg Prod.snd ((spec yes (by simp)).2.trans (spec no (by simp)).2.symm))⟩

/-- On the branch of an already cheap table, only the strict count is needed.
The base can have ones on free rows and can spend the entire YES budget. -/
theorem Circuit.branch_degree_at_base {n a b : Nat} (hg : a < b)
    (D : Circuit (2^n)) (base : BoolFunction n) (hb : GapYes a base)
    (rows : List (Fin (2^n))) (hd : rows.Nodup)
    (hc : circuitCountBound n (b-1) < 2^(rows.length -
      (D.branchIndicator (encodeTruthTable base) rows (encodeTruthTable base ∘ rows.get)).degree)) :
    ∃ no : BoolFunction n, GapNo b no ∧
      (∀ i, i ∉ rows → encodeTruthTable no i = encodeTruthTable base i) ∧
      D.branch (encodeTruthTable no) = D.branch (encodeTruthTable base) ∧ ¬ D.decidesGap a b := by
  let table := encodeTruthTable base
  let w := table ∘ rows.get
  let p := D.branchIndicator table rows w
  have same : writePattern rows w table = table := by
    funext i
    by_cases hi : i ∈ rows
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hi
      exact writePattern_get rows hd w table j
    · simp [writePattern, hi]
  obtain ⟨no, hno, z, hz, he⟩ := branch_degree_hard_completion (by omega) table
    rows hd p ⟨w, (D.branchIndicator_spec _ _ _ _).mpr rfl⟩ hc
  have eq : D.branch (encodeTruthTable no) = D.branch table := by
    simpa only [he, same] using (D.branchIndicator_spec table rows w z).mp hz
  exact ⟨no, hno, fun i hi => by simp [he, writePattern, hi, table], eq,
    gap_collision_refutes hb hno (congrArg Prod.snd eq.symm)⟩

/-- On the full cube a separator's accepting indicator alone already has
near-full GF(2) degree. The conclusion concerns degree for any total
extension of the promise, including its arbitrary off-promise values. -/
theorem seed_separator_degree {n : Nat} (hn : 256 ≤ n) (outer : BoolFunction (2^n))
    (correct : DecidesGap (seedLow n) (seedHigh n) (fun f => outer (encodeTruthTable f))) :
    2^n < (ANF.ofFunction outer).degree + seedHigh n ^ 2 := by
  apply Nat.lt_of_not_ge
  intro hsmall
  let p := ANF.ofFunction outer
  let zero : BoolFunction n := fun _ => false
  have hy := correct.1 zero (seed_zero_yes hn)
  have reach : ∃ x, p.eval x = true :=
    ⟨encodeTruthTable zero, (ANF.eval_ofFunction _ _).trans hy⟩
  obtain ⟨zs, hd, hl, hz⟩ := p.support_lower_bound reach
  have hc : circuitCountBound n (seedHigh n-1) < zs.length := by
    rw [hl]
    exact Nat.lt_of_lt_of_le (seed_circuit_count_lt hn) (Nat.pow_le_pow_right (by decide)
      (show seedHigh n^2 ≤ 2^n - p.degree by dsimp [p]; omega))
  have inj : Function.Injective (@decodeTruthTable n) := by
    intro u v h
    simpa only [encode_decode_truthTable] using congrArg encodeTruthTable h
  obtain ⟨z, hhit, hno⟩ := hard_on_support (Nat.two_pow_pos _) _ inj p.eval zs hd hz hc
  have fail : outer z = false := by simpa only [encode_decode_truthTable] using correct.2 _ hno
  simp [p, ANF.eval_ofFunction, fail] at hhit

end PnpResearch
