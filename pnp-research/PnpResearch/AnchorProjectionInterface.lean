import PnpResearch.AnchorFailureAudit
import PnpResearch.ExitIncidence
import PnpResearch.AnchorDescentAudit
import PnpResearch.NormalizeBinaryDAG
import PnpResearch.AffineCardinality

namespace PnpResearch.AnchorProjection

open GroupForest PrivateProjection

theorem agreement_on_reads (d : CutSchedule w) (x y : Assignment w)
    (same : ∀ i, 0 < uses d i → x i = y i) : (d.observe x).2 = (d.observe y).2 := by
  induction d with
  | outputs outs =>
    apply List.map_congr_left
    intro i hi
    exact same i (List.count_pos_iff.mpr hi)
  | gate f l r cut rest ih =>
    have hl := same l (by simp [uses]; omega)
    have hr := same r (by simp [uses]; omega)
    have eq := ih (extend (f (x l) (x r)) x) (extend (f (y l) (y r)) y)
      (fun k => Fin.cases (by simp [extend,hl,hr]) (fun i h => same i (by simp only [uses]; omega)) k)
    cases cut <;> exact eq

private theorem free_count (k : Fin w → Nat) :
    ((List.finRange w).filter (fun i => k i == 0)).length +
      sumFin w (fun i => if 0 < k i then 1 else 0) = w := by
  rw [← List.countP_eq_length_filter]
  induction w with
  | zero => rfl
  | succ w ih =>
    have h := ih (fun i => k i.succ)
    rw [List.finRange_succ,sumFin]
    simp only [List.countP_cons,List.countP_map]
    cases b : k 0 with
    | zero => simp [Function.comp_def]; omega
    | succ n => simp [Function.comp_def]; omega

/-- Every unused row doubles the actual accepting fiber of an accepted
input, independently of other unused rows. The catalog can be a superset. -/
theorem unused_bound (d : CutSchedule w) (base : Assignment w) (accepts : List Bool → Prop)
    (accepted : accepts (d.observe base).2) (catalog : List (Assignment w))
    (covers : ∀ x, accepts (d.observe x).2 → x ∈ catalog) :
    w ≤ sumFin w (fun i => if 0 < uses d i then 1 else 0) + catalog.length.log2 := by
  let rows := (List.finRange w).filter (fun i => uses d i == 0)
  have nd : rows.Nodup := (List.nodup_finRange _).filter _
  let f (i : Fin (2^rows.length)) := writePattern rows (indexAssignment _ i) base
  have inj : Function.Injective f := by
    intro i j same
    have h : indexAssignment rows.length i = indexAssignment rows.length j := by
      funext bit
      exact (writePattern_get rows nd _ _ bit).symm.trans ((congrFun same _).trans
        (writePattern_get rows nd _ _ bit))
    simpa only [assignmentIndex_indexAssignment] using congrArg assignmentIndex h
  have diff : ((List.finRange _).map f).Nodup := List.Pairwise.map f (fun i j ne eq => ne (inj eq)) (List.nodup_finRange _)
  have sub : (List.finRange _).map f ⊆ catalog := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    apply covers
    have eq := agreement_on_reads d (f i) base (fun j used => by
      have outside : j ∉ rows := by simp [rows,show uses d j ≠ 0 by omega]
      simp [f,writePattern,outside])
    rwa [eq]
  have p : 2^rows.length ≤ catalog.length := by simpa using List.Nodup.length_le_of_subset diff sub
  have lim : rows.length ≤ catalog.length.log2 := (Nat.le_log2 (by
    have := Nat.two_pow_pos rows.length; omega)).mpr p
  have n := free_count (uses d)
  change rows.length + _ = w at n
  omega

/-- Both counts concern the same actual cuts of the same physical DAG.
The last conjunct supplies the outgoing operand budget for every
subfamily of the selected multiraw exits, with the final selector removed. -/
theorem actual_projection_counts (d : CutSchedule w) (one : selectors d = 1)
    (trim : ∀ k ∈ internalUses d, 0 < k) (x : Fin L → Assignment w) (nonempty : 0 < L)
    (accepts : List Bool → Prop) (accepted : ∀ i, accepts (d.observe (x i)).2)
    (catalog : List (Assignment w)) (covers : ∀ z, accepts (d.observe z).2 → z ∈ catalog) :
    ∃ as : Fin L → Nat → Bool, ∃ deg : Nat → Nat,
      (∀ i j, as i j.val = x i j) ∧ (∀ i, equations d w Fin.val (as i)) ∧
      (∀ i : Fin w, deg i.val = uses d i) ∧ ExitIncidence.calibrated d w deg ∧
      let pieces := (many d).flatMap (refined as)
      let K := ((many d).map (fun t => (Group.cut as t).failures)).sum
      K ≤ L*catalog.length.log2 ∧
      2*w ≤ (internalUses d).length + Group.selectedWidth pieces + 2 +
        2*catalog.length.log2 + 4*K ∧
      ∀ (mark : Group Nat → Bool), (∀ t, mark t = true → 2 ≤ t.width) → ∀ out : Nat,
        let ids := ((pieces.filter mark).map Group.wire)
        ids.Nodup ∧ 2*ids.length ≤ (ids.map (fun i => deg i - (if i=out then 1 else 0))).sum + 3*K+2 := by
  obtain ⟨as,raw,eqs,paid⟩ := AnchorFailure.physical_failure_bound d x accepts accepted catalog covers
  obtain ⟨deg,rows,cal⟩ := ExitIncidence.actual_degrees d
  have a := unused_bound d (x ⟨0,nonempty⟩) accepts (accepted _) catalog covers
  have b := selected_after_cuts as d one trim
  exact ⟨as,deg,raw,eqs,rows,cal,paid,by omega,fun mark multi out =>
    ⟨ExitIncidence.selected_exits_distinct as d mark multi,
      ExitIncidence.outgoing_operand_bound as d one trim deg rows cal mark multi out⟩⟩

/-- Physical single-output instance for a list of anchors varying in each row.
A free output sign can be absorbed in accept. A separate terminal check
handles a constant core without a selected wire. -/
structure Anchored (w H : Nat) (L : Nat := 2) where
  circuit : CutSchedule w
  one : selectors circuit = 1
  essential : NormalizeBinaryDAG.Essential circuit
  trimmed : ∀ k ∈ internalUses circuit, 0 < k
  accept : List Bool → Prop
  first : Fin L
  anchors : Fin L → Assignment w
  varies : ∀ j, ∃ i k, anchors i j ≠ anchors k j
  accepted : ∀ i, accept (circuit.observe (anchors i)).2
  catalog : List (Assignment w)
  covers : ∀ z, accept (circuit.observe z).2 → z ∈ catalog
  logBound : catalog.length.log2 ≤ H
  failureBudget : L*catalog.length.log2 ≤ 2*H

/-- The unassembled physical projection. T and K must be the counts from
one specified trace of the actual parent DAG. A caller may take a
same-or-smaller normalized implementation of the child. Terminal children
are allowed by supplying the squared bound for their actual deficit. -/
def LowersLarge (H : Nat) (L : Nat := 2) : Prop :=
  ∀ w (c : Anchored w H L), 50*(H+1) < 2*w-(internalUses c.circuit).length →
    ∀ as : Fin L → Nat → Bool,
      (∀ i j, as i j.val = c.anchors i j) → (∀ i, equations c.circuit w Fin.val (as i)) →
      let K := ((many c.circuit).map (fun t => (Group.cut as t).failures)).sum
      let T := Group.selectedWidth ((many c.circuit).flatMap (refined as))
      ∃ m s, m+T=w ∧ 2*s+4*T ≤ 2*(internalUses c.circuit).length+3*K+2 ∧
        ((2*m-s)*(2*m-s) ≤ 100*m*(H+1) ∨ ∃ child : Anchored m H L, (internalUses child.circuit).length ≤ s)

private theorem step_numbers {m d s h H k t m' s' : Nat} (large : 50*(H+1) < d)
    (deficit : d ≤ 2*m-s) (cap : h ≤ H) (fails : k ≤ 2*H)
    (removed : 2*m ≤ s+t+2+2*h+4*k) (width : m'+t=m)
    (size : 2*s'+4*t ≤ 2*s+3*k+2) :
    m'+d ≤ m+10*(H+1) ∧ d ≤ (2*m'-s')+3*(H+1) := by omega

/-- The finite circuit theorem conditional only on a projection with the
stated size, width, anchors and accepting catalog on high-deficit parents.
All row-count, failure-count and deficit-iteration hypotheses are derived. -/
theorem two_anchor_of_lowering (lower : LowersLarge H L) (c : Anchored M H L) :
    let d := 2*M-(internalUses c.circuit).length
    d*d ≤ 100*M*(H+1) := by
  let Good (m d : Nat) := d ≤ 2*m ∧
    (d*d ≤ 100*m*(H+1) ∨ ∃ a : Anchored m H L, d ≤ 2*m-(internalUses a.circuit).length)
  apply AnchorDescent.squared_deficit_bound (Good := Good) (by omega) (fun _ _ hg => hg.1) _ (by
    exact ⟨Nat.sub_le _ _,Or.inr ⟨c,Nat.le_refl _⟩⟩)
  intro m d hg bad large
  rcases hg.2 with terminal | ⟨a,hdef⟩
  · omega
  · obtain ⟨as,deg,raw,eqs,_,_,paid,removed,_⟩ :=
      actual_projection_counts a.circuit a.one a.trimmed a.anchors (by have := a.first.isLt; omega)
        a.accept a.accepted a.catalog a.covers
    obtain ⟨m',s',width,sz,next⟩ := lower m a (by omega) as raw eqs
    have credit := step_numbers large hdef a.logBound (Nat.le_trans paid a.failureBudget) removed width sz
    let d' := 2*m'-s'
    refine ⟨m',d',⟨Nat.sub_le _ _,?_⟩,credit.1,credit.2⟩
    · rcases next with h | ⟨ch,cost⟩
      · exact Or.inl h
      · exact Or.inr ⟨ch,by dsimp [d']; omega⟩

end PnpResearch.AnchorProjection
