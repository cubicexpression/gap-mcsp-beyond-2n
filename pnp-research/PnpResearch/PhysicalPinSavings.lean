import PnpResearch.PhysicalPinCredit
import PnpResearch.PhysicalPinReduction

namespace PnpResearch.PhysicalPinSavings

open PhysicalPinCredit PhysicalPinReduction

/-- Source of an actual gate port, before restrictions. -/
inductive Port where
  | raw (row : Nat)
  | gate (id : Nat)
  deriving DecidableEq

structure Node where
  id : Nat
  op : Bool → Bool → Bool
  left : Port
  right : Port

def rows : Port → List Nat
  | .raw x => [x]
  | .gate _ => []

def predecessors : Port → List Nat
  | .raw _ => []
  | .gate g => [g]

def Node.raw (v : Node) := rows v.left ++ rows v.right
def Node.pred (v : Node) := predecessors v.left ++ predecessors v.right

/-- The named address and bit force a constant by one of the two
actual input ports of this binary truth table. -/
def Node.forces (v : Node) (e : Event) : Prop :=
  (v.left = .raw e.1 ∧ ∃ b, ∀ y, v.op e.2 y = b) ∨
  (v.right = .raw e.1 ∧ ∃ b, ∀ y, v.op y e.2 = b)

instance (v : Node) (e : Event) : Decidable (v.forces e) := inferInstanceAs
  (Decidable ((_ ∧ ∃ b : Bool, ∀ y : Bool, v.op e.2 y = b) ∨
              (_ ∧ ∃ b : Bool, ∀ y : Bool, v.op y e.2 = b)))

/-- Full physical gate list, in topological order, with reverse position
IDs shared by the Hall construction. The final selector has ID zero. -/
def trace (s : CutSchedule m) (ports : Fin m → Port) : List Node :=
  match s with
  | .outputs _ => []
  | .gate f i j _ rest =>
    let id := PinMatchingAudit.gates rest+1
    ⟨id, f, ports i, ports j⟩ :: trace rest (Fin.cases (.gate id) ports)

theorem trace_ids (s : CutSchedule m) (ports : Fin m → Port) :
    (trace s ports).map Node.id = ((List.range (PinMatchingAudit.gates s)).map (·+1)).reverse := by
  induction s with
  | outputs => rfl
  | gate f i j cut s ih => simp [trace, PinMatchingAudit.gates, List.range_succ, ih]

/-- All label/ID alignment conditions are local and finite: inspect raw
and computed operand IDs and the four bits of the original gate table. -/
def Fits (net : Incidence) (ns : List Node) : Prop :=
  ∀ v ∈ ns, (net.raw v.id).Perm v.raw ∧ (net.pred v.id).Perm v.pred ∧ ∀ e ∈ net.keys v.id, v.forces e

private def Known (net : Incidence) (z : Mask) (p : Port) (k : Option Bool) : Prop :=
  match p with
  | .raw x => k = z x
  | .gate g => ∀ e ∈ net.keys g, fires z e = true → k.isSome = true

private theorem force_step (net : Incidence) (z : Mask) (v : Node) (l r : Option Bool)
    (hl : Known net z v.left l) (hr : Known net z v.right r)
    (admissible : ∀ e ∈ net.keys v.id, v.forces e) :
    Known net z (.gate v.id) (nextKnown v.op l r) := by
  intro e he fire
  have yes : z e.1 = some e.2 := beq_iff_eq.mp fire
  rcases admissible e he with ⟨p,b,h⟩ | ⟨p,b,h⟩
  · rw [p] at hl
    change l = z e.1 at hl
    rw [hl, yes, forcing_known v.op _ b r h]
    rfl
  · rw [p] at hr
    change r = z e.1 at hr
    rw [hr, yes, forcing_known_right v.op _ b l h]
    rfl

private theorem row_pinned (net : Incidence) (z : Mask) (p : Port) (k : Option Bool)
    (ok : Known net z p k) (x : Nat) (hx : x ∈ rows p) (pin : pinned z x = true) :
    k.isSome = true := by
  cases p with
  | gate => simp [rows] at hx
  | raw y =>
    have e : x = y := by simpa [rows] using hx
    subst x; exact ok ▸ pin

private theorem parent_pinned (net : Incidence) (z : Mask) (p : Port) (k : Option Bool)
    (ok : Known net z p k) {o : Origin} (parent : o.1 ∈ predecessors p)
    (key : o.2 ∈ net.keys o.1) (hit : fires z o.2 = true) : k.isSome = true := by
  cases p with
  | raw => simp [predecessors] at parent
  | gate g =>
    have e : o.1 = g := by simpa [predecessors] using parent
    exact ok o.2 (e ▸ key) hit

private theorem local_credit (d : PhysicalPinCredit.Assignment net) (v : Node) (z : Mask)
    (l r : Option Bool) (hl : Known net z v.left l) (hr : Known net z v.right r)
    (raw : net.raw v.id ⊆ v.raw) (pred : net.pred v.id ⊆ v.pred)
    (del : d.removed v.id z = true) : (l.isSome || r.isSome) = true := by
  rcases Bool.or_eq_true_iff.mp del with direct | indirect
  · obtain ⟨x,hx,pin⟩ := List.any_eq_true.mp direct
    rcases List.mem_append.mp (raw hx) with h | h
    · simp [row_pinned net z _ l hl x h pin]
    · simp [row_pinned net z _ r hr x h pin]
  · obtain ⟨e,he,fire⟩ := List.any_eq_true.mp indirect
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp he
    have selected : o ∈ d.origins ∧ d.send o = v.id := by simpa [PhysicalPinCredit.Assignment.atGate] using ho
    have incident := pred (selected.2 ▸ d.physical _ selected.1)
    rcases List.mem_append.mp incident with h | h
    · simp [parent_pinned net z _ l hl h (d.valid _ selected.1) fire]
    · simp [parent_pinned net z _ r hr h (d.valid _ selected.1) fire]

private theorem deletions_aux (d : PhysicalPinCredit.Assignment net) (s : CutSchedule m)
    (ports : Fin m → Port) (z : Mask) (env : Fin m → Option Bool)
    (valid : ∀ i, Known net z (ports i) (env i)) (fits : Fits net (trace s ports)) :
    (trace s ports).countP (fun v => d.removed v.id z) ≤ eliminated s env := by
  induction s with
  | outputs => simp [trace, eliminated]
  | gate f i j cut s ih =>
    let id := PinMatchingAudit.gates s + 1
    let v : Node := ⟨id,f,ports i,ports j⟩
    let next (t : Fin (_+1)) : Port := Fin.cases (.gate id) ports t
    have ⟨raw,pred,labels⟩ := fits v (by simp [v,id,trace])
    have agreed : ∀ t, Known net z (next t) (Fin.cases (nextKnown f (env i) (env j)) env t) := by
      intro t
      exact Fin.cases (force_step net z v _ _ (valid i) (valid j) labels) valid t
    have tail := ih next (Fin.cases (nextKnown f (env i) (env j)) env) agreed
      (fun _ h => fits _ (List.mem_cons_of_mem _ h))
    have head := local_credit d v z _ _ (valid i) (valid j) raw.subset pred.subset
    change ((v :: trace s next).countP (fun g => d.removed g.id z)) ≤
      eliminated s (Fin.cases (nextKnown f (env i) (env j)) env) + _
    rw [List.countP_cons]
    cases h : d.removed v.id z <;> cases k : ((env i).isSome || (env j).isSome) <;>
      simp_all <;> omega

/-- Every charged gate really disappears in the one physical propagation
on this mask. No trial distribution or minimum-size assumption is needed. -/
theorem debit_le_eliminated (d : PhysicalPinCredit.Assignment net) (s : CutSchedule m)
    (fits : Fits net (trace s (fun i => .raw i.val))) (z : Mask) :
    ((trace s (fun i => .raw i.val)).map Node.id).countP (fun g => d.removed g z) ≤
      eliminated s (fun i => z i.val) := by
  simpa only [List.countP_map, Function.comp_def] using
    deletions_aux d s (fun i => .raw i.val) z (fun i => z i.val) (fun _ => rfl) fits

def freeRows (m : Nat) (z : Mask) := (List.finRange m).filter fun i => (z i.val).isNone

/-- Exactly one residual input for each physical raw left free by the mask. -/
def inputAt (z : Mask) (i : Fin m) : Literal (freeRows m z).length :=
  match h : z i.val with
  | some b => .fixed b
  | none => .wire ⟨(freeRows m z).idxOf i, List.idxOf_lt_length_of_mem
      (by simp [freeRows, List.mem_finRange, h])⟩ false

private theorem inputAt_known (z : Mask) (i : Fin m) : (inputAt z i).known = z i.val := by
  unfold inputAt; split <;> simp_all [Literal.known]

def gateIDs (s : CutSchedule m) := (trace s (fun i => .raw i.val)).map Node.id

/-- A full binary gate is nonlinear exactly when its four truth values
have odd parity, the coefficient of its quadratic monomial. -/
def nonlinearAt (s : CutSchedule m) (g : Nat) : Bool :=
  (trace s (fun i => .raw i.val)).any fun v => (v.id == g) &&
    (v.op false false ^^ v.op false true ^^ v.op true false ^^ v.op true true)

theorem ids_distinct (s : CutSchedule m) : (gateIDs s).Nodup := by
  rw [gateIDs, trace_ids]
  apply List.pairwise_reverse.mpr
  exact List.Pairwise.map _ (fun _ _ h e => h (by omega)) List.nodup_range

private theorem ids_length (s : CutSchedule m) : (gateIDs s).length = PinMatchingAudit.gates s := by
  simp [gateIDs, trace_ids]

private theorem sum_budget (zs : List Mask) (saved used : Mask → Nat) (s : Nat)
    (localBound : ∀ z, saved z + used z ≤ s) : total zs saved + total zs used ≤ zs.length*s := by
  induction zs with
  | nil => simp [total]
  | cons z zs ih =>
    have here := localBound z
    change (saved z + total zs saved) + (used z + total zs used) ≤ (zs.length+1)*s
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- The empirical pin inequality for actual residual sizes of the same
original DAG, with correct evaluations on every assignment of every face.
The `Fits` hypotheses inspect only the physical ports and truth tables. -/
theorem summed_restricted_sizes (d : PhysicalPinCredit.Assignment net) (s : CutSchedule m)
    (fits : Fits net (trace s (fun i => .raw i.val)))
    (within : ∀ o ∈ d.origins, d.send o ∈ gateIDs s)
    (trials : List Mask) (law : Frequencies net.width trials pinLow bothPin fireLow bothFire) :
    ∃ c : (z : Mask) → Residual (freeRows m z).length,
      (∀ z x, (c z).eval x = (s.observe (fun i => (inputAt z i).value x)).2) ∧
      total trials (fun z => (c z).size) + total (gateIDs s) (fun g => (net.raw g).length)*pinLow +
        d.origins.length*fireLow ≤ trials.length*PinMatchingAudit.gates s +
        (gateIDs s).countP (fun g => (net.raw g).length == 2)*bothPin +
        PinMatchingAudit.gates s*(6*bothFire) := by
  let c (z : Mask) := Classical.choose (simultaneous_deletions s (inputAt z))
  have spec (z : Mask) := Classical.choose_spec (simultaneous_deletions s (inputAt z))
  refine ⟨c, fun z => (spec z).2, ?_⟩
  have localBound (z : Mask) : (c z).size + (gateIDs s).countP (fun g => d.removed g z) ≤
      PinMatchingAudit.gates s := by
    have spent := (spec z).1
    change (c z).size + eliminated s (fun i => (inputAt z i).known) = _ at spent
    simp only [inputAt_known] at spent
    have realDebit := debit_le_eliminated d s fits z
    change (gateIDs s).countP (fun g => d.removed g z) ≤ _ at realDebit
    omega
  have budget := sum_budget trials _ _ _ localBound
  have credits := d.physical_pin_credit (gateIDs s) (ids_distinct s) within trials law
  rw [ids_length] at credits
  omega

/-- Finite inequality (2) with the actual nonlinear gate count G, nonlinear
raw-pair count Q, and at most two excluded output ports. Frequency units
are counts in the trial multiset. Division by its length gives means. -/
theorem inequality_two (d : PhysicalPinCredit.Assignment net) (s : CutSchedule m)
    (fits : Fits net (trace s (fun i => .raw i.val)))
    (within : ∀ o ∈ d.origins, d.send o ∈ gateIDs s)
    (complete : d.origins = net.origins (gateIDs s)) (out : Nat)
    (records : ∀ g ∈ gateIDs s, (net.keys g).length =
      (if g = out then 0 else if nonlinearAt s g then (net.raw g).length else 0))
    (trials : List Mask) (law : Frequencies net.width trials pinLow bothPin fireLow bothFire) :
    let gs := gateIDs s
    let G := gs.countP (fun g => nonlinearAt s g && !(net.raw g).isEmpty)
    let Q := gs.countP (fun g => nonlinearAt s g && ((net.raw g).length == 2))
    ∃ c : (z : Mask) → Residual (freeRows m z).length,
      (∀ z x, (c z).eval x = (s.observe (fun i => (inputAt z i).value x)).2) ∧
      total trials (fun z => (c z).size) + total gs (fun g => (net.raw g).length)*pinLow +
        (G+Q-2)*fireLow ≤ trials.length*PinMatchingAudit.gates s +
        gs.countP (fun g => (net.raw g).length == 2)*bothPin + PinMatchingAudit.gates s*(6*bothFire) := by
  obtain ⟨c, val, bound⟩ := summed_restricted_sizes d s fits within trials law
  refine ⟨c, val, Nat.le_trans ?_ bound⟩
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_right
  have cnt := net.origin_census (gateIDs s) (ids_distinct s) (nonlinearAt s) out records
  rw [← complete] at cnt
  exact Nat.sub_le_of_le_add cnt

/-- The matching-free form. The raw-port annotations for each forcing
group refer to the same minimum physical circuit. The representative
functions used by (2) are constructed internally by finite Hall. -/
theorem inequality_two_of_minimum (s : CutSchedule m) (net : Incidence)
    (minimum : ∀ c : CutSchedule m, (∀ x, (c.observe x).2 = (s.observe x).2) →
      PinMatchingAudit.gates s ≤ PinMatchingAudit.gates c)
    (fits : Fits net (trace s (fun i => .raw i.val)))
    (onGraph : ∀ g i, i ∈ net.pred g → g ∈ gateIDs s)
    (view : Event → PinMatchingAudit.MarkedDAG m) (raw : Event → Fin m)
    (size : ∀ e, PinMatchingAudit.gates ((view e).physical (raw e) e.2) = PinMatchingAudit.gates s)
    (eval : ∀ e x, (((view e).physical (raw e) e.2).observe x).2 = (s.observe x).2)
    (eligible : ∀ o ∈ net.origins (gateIDs s), o.1 ∈ (view o.2).eligible)
    (nonoutput : ∀ e i, i ∈ (view e).eligible → (view e).edge i 0 = false)
    (incidence : ∀ e i j, i ∈ (view e).eligible → 0 < j → (view e).edge i j = true → i ∈ net.pred j)
    (out : Nat)
    (records : ∀ g ∈ gateIDs s, (net.keys g).length =
      (if g = out then 0 else if nonlinearAt s g then (net.raw g).length else 0))
    (trials : List Mask) (law : Frequencies net.width trials pinLow bothPin fireLow bothFire) :
    let gs := gateIDs s
    let G := gs.countP (fun g => nonlinearAt s g && !(net.raw g).isEmpty)
    let Q := gs.countP (fun g => nonlinearAt s g && ((net.raw g).length == 2))
    ∃ c : (z : Mask) → Residual (freeRows m z).length,
      (∀ z x, (c z).eval x = (s.observe (fun i => (inputAt z i).value x)).2) ∧
      total trials (fun z => (c z).size) + total gs (fun g => (net.raw g).length)*pinLow +
        (G+Q-2)*fireLow ≤ trials.length*PinMatchingAudit.gates s +
        gs.countP (fun g => (net.raw g).length == 2)*bothPin + PinMatchingAudit.gates s*(6*bothFire) := by
  let d := PhysicalPinCredit.Assignment.fromMinimalGroups net (gateIDs s) (ids_distinct s) s
    minimum view raw size eval eligible nonoutput incidence
  exact inequality_two d s fits (fun o ho => onGraph _ _ (d.physical o ho)) rfl
    out records trials law

end PnpResearch.PhysicalPinSavings
