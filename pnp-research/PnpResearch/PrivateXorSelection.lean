import PnpResearch.PrivateXorProjection

namespace PnpResearch.PrivateXorProjection

open GroupForest PinMatchingAudit

/-- Test the physical gate, the original menu and the names on its two
operand slots. A doubly private gate still contributes a single deletion. -/
def Candidate (f : Bool → Bool → Bool) (l r : Fin w) (names : Fin w → List (Fin n))
    (menu : Fin L → Assignment w) (eligible : Fin n → Prop) : Prop :=
  (∀ x y, f x y = (x ^^ (y ^^ f false false))) ∧
  (∃ a b, f (menu a l) (menu a r) ≠ f (menu b l) (menu b r)) ∧
  ∃ i, eligible i ∧ (names l = [i] ∨ names r = [i])

noncomputable def candidateCount (d : CutSchedule w) (names : Fin w → List (Fin n))
    (menu : Fin L → Assignment w) (eligible : Fin n → Prop) : Nat := by
  classical
  exact match d with
    | .outputs _ => 0
    | .gate f l r _ tail =>
      (if Candidate f l r names menu eligible then 1 else 0) +
      candidateCount tail (Fin.cases [] names) (fun a => extend (f (menu a l) (menu a r)) (menu a)) eligible

private structure Selection (d : CutSchedule w) (names : Fin w → List (Fin n))
    (menu : Fin L → Assignment w) (eligible : Fin n → Prop) where
  chart : Chart n w
  sizeEq : gates chart.original = gates d
  outEq : selectors chart.original = selectors d
  portEq : ∀ i, uses chart.original i = uses d i
  evalEq : ∀ x, chart.original.observe x = d.observe x
  bound : chart.bound names
  named : ∀ i ∈ chart.pivots, eligible i
  varies : chart.varying menu
  countEq : chart.pivots.length = candidateCount d names menu eligible

private noncomputable def select (d : CutSchedule w) (names : Fin w → List (Fin n))
    (menu : Fin L → Assignment w) (eligible : Fin n → Prop) : Selection d names menu eligible := by
  classical
  induction d with
  | outputs ls => exact ⟨.out ls,rfl,rfl,fun _ => rfl,fun _ => rfl,trivial,
      fun _ e => False.elim (List.not_mem_nil e),trivial,rfl⟩
  | gate f l r cut tail ih =>
    let m a := extend (f (menu a l) (menu a r)) (menu a)
    let q := ih (Fin.cases [] names) m
    by_cases can : Candidate f l r names menu eligible
    · have op := can.1
      have ne := can.2.1
      let i := Classical.choose can.2.2
      obtain ⟨elig,loc⟩ := Classical.choose_spec can.2.2
      have count : (i :: q.chart.pivots).length = candidateCount (.gate f l r cut tail) names menu eligible := by
        simp [candidateCount,can,q.countEq,q,m,Nat.add_comm]
      let s := f false false
      have assemble (raw side : Fin _) (name : names raw=[i])
          (opEq : ∀ x : Assignment _, (x raw ^^ (x side ^^ s)) = f (x l) (x r))
          (slots : ∀ j : Fin _, (if raw=j then 1 else 0) + (if side=j then 1 else 0) =
            (if l=j then 1 else 0) + (if r=j then 1 else 0)) :
          Selection (.gate f l r cut tail) names menu eligible := by
        refine ⟨.swap i raw side s cut q.chart, congrArg (·+1) q.sizeEq,q.outEq,?_,?_,
          ⟨name,q.bound⟩,?_,?_,count⟩
        · intro j
          simp only [Chart.original,uses,slots,q.portEq]
        · intro x
          cases cut <;> simp [Chart.original,CutSchedule.observe,opEq,q.evalEq]
        · intro j hj
          obtain eq | mem := List.mem_cons.mp hj
          · exact eq ▸ elig
          · exact q.named j mem
        · change (∃ a b, (menu a raw ^^ (menu a side ^^ s)) ≠ (menu b raw ^^ (menu b side ^^ s))) ∧ _
          simp only [opEq]
          exact ⟨ne,q.varies⟩
      by_cases left : names l = [i]
      · exact assemble l r left (fun x => (op _ _).symm) (fun _ => rfl)
      · refine assemble r l (loc.resolve_left left) ?_ ?_
        · intro x
          rw [op]
          change (x r ^^ (x l ^^ s)) = (x l ^^ (x r ^^ s))
          cases x r <;> cases x l <;> cases s <;> rfl
        · intro j; omega
    · refine ⟨.keep f l r cut q.chart,congrArg (·+1) q.sizeEq,q.outEq,?_,?_,q.bound,
        q.named,q.varies,?_⟩
      · intro j; simp only [Chart.original,uses,q.portEq]
      · intro x; cases cut <;> simp [Chart.original,CutSchedule.observe,q.evalEq]
      · simp [Chart.pivots,candidateCount,can,q.countEq,q,m]

/-- Scan arbitrary physical gates, including both operand orders and both
signs. The chart differs from the source only by orienting the exchanged
XOR slots. Its roots and cut transcripts have exactly their old semantics. -/
theorem physical_selection (d : CutSchedule n) (menu : Fin L → Assignment n) :
    ∃ p : Chart n n, p.Private ∧ p.varying menu ∧ gates p.original = gates d ∧
      selectors p.original = selectors d ∧ (∀ x, p.original.observe x = d.observe x) ∧
      p.pivots.length = candidateCount d Chart.roots menu (fun i => uses d i = 1) := by
  let q := select d Chart.roots menu (fun i => uses d i = 1)
  exact ⟨q.chart,⟨q.bound,fun i hi => (q.portEq i).trans (q.named i hi)⟩,
    q.varies,q.sizeEq,q.outEq,q.evalEq,q.countEq⟩

/-- Exact finite cost of simultaneously eliminating every eligible private
XOR from one input circuit, with all transformed menu coordinates varying. -/
theorem physical_deleted_gate_bound (d : CutSchedule n) (one : selectors d = 1)
    (accept : List Bool → Prop) (base : Fin L → Assignment n) (nonempty : 0 < L)
    (raws : ∀ j, ∃ a b, base a j ≠ base b j) (yes : ∀ a, accept (d.observe (base a)).2)
    (cat : List (Assignment n)) (covers : ∀ x, accept (d.observe x).2 → x ∈ cat)
    (cap : cat.length.log2 ≤ H) :
    let deleted := candidateCount d Chart.roots base (fun i => uses d i = 1)
    let deficit := 2*n+deleted-gates d
    deficit*deficit ≤ 100*n*(L*H+1) := by
  obtain ⟨p,priv,var,sz,sel,obs,count⟩ := physical_selection d base
  have z := p.deleted_gate_bound priv (sel.trans one) accept base nonempty raws var
    (fun a => by rw [obs]; exact yes a) cat (fun x h => covers x (obs x ▸ h)) cap
  simpa only [sz,count] using z

/-- The number of private raw inputs. -/
def privateRows (d : CutSchedule n) := sumFin n fun i => if uses d i=1 then 1 else 0

private theorem rowCount (n : Nat) (f : Fin n → Nat) :
    ((List.finRange n).filter (fun i => f i == 1)).length =
    sumFin n (fun i => if f i=1 then 1 else 0) := by
  rw [← List.countP_eq_length_filter]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ,sumFin,List.countP_cons,List.countP_map]
    simpa [Function.comp_def,Nat.add_comm] using (ih (fun j => f j.succ))

theorem candidates_le_private (d : CutSchedule n) (menu : Fin L → Assignment n) :
    candidateCount d Chart.roots menu (fun i => uses d i=1) ≤ privateRows d := by
  let q := select d Chart.roots menu (fun i => uses d i=1)
  have h : q.chart.Private := ⟨q.bound,fun i hi => (q.portEq i).trans (q.named i hi)⟩
  have nd := q.chart.distinct_pivots h
  have sub : q.chart.pivots ⊆ (List.finRange n).filter (fun i => uses d i == 1) :=
    fun _ hi => List.mem_filter.mpr ⟨List.mem_finRange _,by simp [q.named _ hi]⟩
  simpa only [q.countEq,rowCount,privateRows] using nd.length_le_of_subset sub

private theorem used_twice (n : Nat) (f : Fin n → Nat) :
    2*sumFin n (fun i => if 0<f i then 1 else 0) ≤
    sumFin n f + sumFin n (fun i => if f i=1 then 1 else 0) := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have t := ih (fun j => f j.succ)
    have head : 2*(if 0<f 0 then 1 else 0) ≤ f 0 + (if f 0=1 then 1 else 0) := by
      split <;> split <;> omega
    simp only [sumFin]; omega

/-- Reuse on the same trimmed circuit. The explicit remainder counts
degree-one rows in excess of the number of deleted physical XOR gates. -/
theorem physical_excess_bound (d : CutSchedule n) (one : selectors d = 1)
    (trim : SameRawNormalization.Trimmed d) (accept : List Bool → Prop)
    (base : Fin L → Assignment n) (nonempty : 0 < L)
    (raws : ∀ j, ∃ a b, base a j ≠ base b j) (yes : ∀ a, accept (d.observe (base a)).2)
    (cat : List (Assignment n)) (covers : ∀ x, accept (d.observe x).2 → x ∈ cat)
    (cap : cat.length.log2 ≤ H) :
    let deleted := candidateCount d Chart.roots base (fun i => uses d i = 1)
    ∃ e, e*e ≤ 100*n*(L*H+1) ∧ SameRawNormalization.excess d + 4*n ≤
      2*gates d + (privateRows d-deleted) + 2*H + 1 + e := by
  let deleted := candidateCount d Chart.roots base (fun i => uses d i = 1)
  have sq := physical_deleted_gate_bound d one accept base nonempty raws yes cat covers cap
  refine ⟨2*n+deleted-gates d,sq,?_⟩
  have z := AnchorProjection.unused_bound d (base ⟨0,nonempty⟩) accept (yes _) cat covers
  have port := SameRawNormalization.raw_excess_identity d trim
  rw [one] at port
  have degree := used_twice n (uses d)
  change _ ≤ 2*gates d + (privateRows d-deleted) + 2*H + 1 + (2*n+deleted-gates d)
  unfold privateRows
  omega

end PnpResearch.PrivateXorProjection
