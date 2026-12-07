import PnpResearch.SuffixPrimaryPartition
import PnpResearch.SixPrimaryAffineSuffix
import PnpResearch.SameRawNormalization

/-! Parametric m-label suffix partition (threshold m ≥ 2, all k inputs marked),
conversion from single-selector `CutSchedule` to `OwnedDAG`, physical piece
ownership retagging, and the semantic bridge from piece records to
`SixPrimaryAffineSuffix.incident`. -/

namespace PnpResearch.ParametricSuffixPartition

open PrivateProjection SuffixPrimaryPartition
open scoped Classical

def closePieceAt (m : Nat) (mark : ι → Bool) (t : Group ι) (cs : List (Group ι)) : Pieces ι :=
  if m ≤ mass mark t then ⟨.port t.wire, t :: cs⟩ else ⟨t, cs⟩

def cutAt (m : Nat) (mark : ι → Bool) : Group ι → Pieces ι
  | .raw i => ⟨.raw i, []⟩
  | .port i => ⟨.port i, []⟩
  | .gate i op l r =>
      let a := cutAt m mark l
      let b := cutAt m mark r
      closePieceAt m mark (.gate i op a.rest b.rest) (a.closed ++ b.closed)

def piecesAt (m : Nat) (mark : ι → Bool) (t : Group ι) : List (Group ι) :=
  (cutAt m mark t).rest :: (cutAt m mark t).closed

theorem rest_wire_at (m : Nat) (mark : ι → Bool) (t : Group ι) :
    (cutAt m mark t).rest.wire = t.wire := by
  cases t with
  | raw | port => rfl
  | gate i op l r => simp only [cutAt, closePieceAt]; split <;> rfl

theorem cut_bill_at (m : Nat) (mark : ι → Bool) (f : Node ι → Nat) (b : ι → Nat) (t : Group ι) :
    bill f b (cutAt m mark t).rest + ((cutAt m mark t).closed.map (bill f b)).sum =
      bill f b t + ((cutAt m mark t).closed.map (fun p => b p.wire)).sum := by
  induction t with
  | raw i => simp [cutAt]
  | port i => simp [cutAt]
  | gate i op l r hl hr =>
    simp only [cutAt, closePieceAt]
    split <;>
      simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, bill, rest_wire_at] <;>
      omega

theorem cut_sizes_at (m : Nat) (hm : 2 ≤ m) (mark : ι → Bool) (t : Group ι) :
    mass mark (cutAt m mark t).rest ≤ m - 1 ∧
      ∀ p ∈ (cutAt m mark t).closed, m ≤ mass mark p ∧ mass mark p ≤ 2 * m - 2 := by
  induction t with
  | raw i => simp [cutAt, mass, bill, primary]; split <;> omega
  | port i => simp [cutAt, mass, bill]
  | gate i op l r hl hr =>
    have merge : mass mark (.gate i op (cutAt m mark l).rest (cutAt m mark r).rest) =
        mass mark (cutAt m mark l).rest + mass mark (cutAt m mark r).rest := by
      simp [mass, bill, primary]
    simp only [cutAt, closePieceAt]
    split
    · rename_i closed
      refine ⟨by simp [mass, bill], ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with h | h
      · subst p; exact ⟨closed, by omega⟩
      · rcases List.mem_append.mp h with h | h
        · exact hl.2 p h
        · exact hr.2 p h
    · rename_i small
      refine ⟨?_, ?_⟩
      · change mass mark (.gate i op (cutAt m mark l).rest (cutAt m mark r).rest) ≤ m - 1
        omega
      · intro p hp
        rcases List.mem_append.mp hp with h | h
        · exact hl.2 p h
        · exact hr.2 p h

private theorem closed_min_at (m : Nat) (mark : ι → Bool) (ps : List (Group ι))
    (h : ∀ p ∈ ps, m ≤ mass mark p) : m * ps.length ≤ (ps.map (mass mark)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have head := h p (.head _)
    have tail := ih (fun z hz => h z (.tail _ hz))
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]
    omega

theorem primary_budget_at (m : Nat) (hm : 2 ≤ m) (mark : ι → Bool) (t : Group ι) :
    (cutAt m mark t).closed.length ≤ mass mark t / m ∧
      ∀ p ∈ piecesAt m mark t, mass mark p ≤ 2 * m - 2 := by
  obtain ⟨rem, hr⟩ := cut_sizes_at m hm mark t
  have bound := closed_min_at m mark _ (fun p hp => (hr p hp).1)
  have conserved := cut_bill_at m mark (primary mark) (fun _ => 0) t
  change mass mark (cutAt m mark t).rest + ((cutAt m mark t).closed.map (mass mark)).sum =
    mass mark t + ((cutAt m mark t).closed.map (fun _ => 0)).sum at conserved
  simp only [List.map_const', List.sum_replicate_nat, Nat.mul_zero, Nat.add_zero] at conserved
  have hdiv : (cutAt m mark t).closed.length ≤ mass mark t / m :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; omega)
  refine ⟨hdiv, ?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | h
  · omega
  · exact (hr p h).2

private theorem bill_lists (f : Node ι → Nat) (b : ι → Nat) (t : Group ι) :
    bill f b t = ((nodes t).map f).sum + ((refs t).map b).sum := by
  induction t with
  | raw i => simp [bill, nodes, refs]
  | port i => simp [bill, nodes, refs]
  | gate i op l r hl hr =>
    simp only [bill, nodes, refs, List.map_cons, List.sum_cons, List.map_append, List.sum_append, hl, hr]
    omega

private theorem bill_nodes (f : Node ι → Nat) (t : Group ι) :
    bill f (fun _ => 0) t = ((nodes t).map f).sum := by
  simp [bill_lists, List.map_const', List.sum_replicate_nat]

private theorem request_length (ps : List (Group ι)) :
    (requests ps).length = (ps.map (bill (fun _ => 0) (fun _ => 1))).sum := by
  induction ps with
  | nil => rfl
  | cons t ps ih =>
    simp only [requests, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons] at *
    rw [ih, bill_lists]
    simp [List.map_const', List.sum_replicate_nat]

private def rawCost : Node ι → Nat
  | .raw _ => 1
  | .gate .. => 0

private def gateCost : Node ι → Nat
  | .raw _ => 0
  | .gate .. => 1

private theorem placeholder_balance (t : Group ι) :
    bill (fun _ => 0) (fun _ => 1) t + bill rawCost (fun _ => 0) t =
      bill gateCost (fun _ => 0) t + 1 := by
  induction t with
  | raw | port => rfl
  | gate i op l r hl hr => simp only [bill, rawCost, gateCost]; omega

private theorem compare_sum (xs : List α) (f g : α → Nat) (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (.head _)) (ih (fun z hz => h z (.tail _ hz)))

private theorem sum_map_add (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem counted_requests (names rs : List Nat) (hd : names.Nodup) :
    (names.map (fun i => rs.count i)).sum ≤ rs.length := by
  have indicators (q : Nat) (xs : List Nat) :
      (xs.map (fun j => if q = j then 1 else 0)).sum = xs.count q := by
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      by_cases h : q = j
      · subst j; simp [ih, Nat.add_comm]
      · simp [ih, h, Ne.symm]
  induction rs with
  | nil => simp [List.map_const', List.sum_replicate_nat]
  | cons q rs ih =>
    have eqn (j : Nat) : (q :: rs).count j = rs.count j + (if q = j then 1 else 0) := by
      by_cases h : q = j <;> simp [h]
    simp only [eqn, sum_map_add, indicators, List.length_cons]
    have cap := List.nodup_iff_count.mp hd q
    omega

private theorem gate_names (d : OwnedDAG ρ k) (name : Fin k → Nat) :
    (gateNodes d name).map Node.id = List.range' k (size d) := by
  induction d with
  | output => rfl
  | gate g op l r tail ih => simp only [size, gateNodes, List.map_cons, Node.id, ih, List.range'_succ]

private theorem all_node_names (d : OwnedDAG ρ k) :
    (physicalNodes d).map Node.id = List.range (k + size d) := by
  simp only [physicalNodes, List.map_append, List.map_map, Function.comp_def, Node.id,
    gate_names, List.range_add, List.range'_eq_map_range]
  simp

private theorem constant_gate_cost (d : OwnedDAG ρ k) (nm : Fin k → Nat) (f : Node Nat → Nat)
    (c : Nat) (hg : ∀ i l r, f (.gate i l r) = c) :
    ((gateNodes d nm).map f).sum = size d * c := by
  induction d with
  | output => simp [size, gateNodes]
  | gate g op l r t ih =>
    simp only [gateNodes, size, List.map_cons, List.sum_cons, hg, ih, Nat.add_mul]
    omega

theorem physical_inventory_at (m : Nat) (d : OwnedDAG ρ k) (hg : liveGates d)
    (hi : ∀ i, 0 < uses d i) (mark : Nat → Bool) (f : Node Nat → Nat) :
    ((piecesAt m mark (tree d)).map (bill f (fun _ => 0))).sum = ((physicalNodes d).map f).sum := by
  have h := cut_bill_at m mark f (fun _ => 0) (tree d)
  simp only [List.map_const', List.sum_replicate_nat, Nat.mul_zero, Nat.add_zero] at h
  simp only [piecesAt, List.map_cons, List.sum_cons]
  rw [h]
  have h4 := physical_inventory d hg hi mark f
  have h4c := cut_bill mark f (fun _ => 0) (tree d)
  simp only [pieces, List.map_cons, List.sum_cons] at h4
  simp only [List.map_const', List.sum_replicate_nat, Nat.mul_zero, Nat.add_zero] at h4c
  omega

private theorem front_price_at (d : OwnedDAG ρ k) (hg : liveGates d) (hi : ∀ i, 0 < uses d i)
    (f : Node Nat → Nat) (c : Nat) (allg : ∀ i l r, f (.gate i l r) = c) :
    bill f (fun _ => 0) (tree d) =
      ((List.range k).map (fun i => f (.raw i))).sum + size d * c := by
  have hinv := physical_inventory_at 2 d hg hi (fun _ => false) f
  have hcut := cut_bill_at 2 (fun _ => false) f (fun _ => 0) (tree d)
  simp only [piecesAt, List.map_cons, List.sum_cons] at hinv
  simp only [List.map_const', List.sum_replicate_nat, Nat.mul_zero, Nat.add_zero] at hcut
  rw [← hcut, hinv]
  simp only [physicalNodes, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    constant_gate_cost d Fin.val f c allg]

theorem physical_ownership_at (m : Nat) (d : OwnedDAG ρ k) (hg : liveGates d)
    (hi : ∀ i, 0 < uses d i) (mark : Nat → Bool) (v : Nat) (hv : v < k + size d) :
    ((piecesAt m mark (tree d)).flatMap (fun p => (nodes p).map Node.id)).count v = 1 := by
  let f := fun (n : Node Nat) => if v = n.id then 1 else 0
  have ctr (xs : List (Node Nat)) : ((xs.map Node.id).count v) = (xs.map f).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : v = x.id
      · have h₁ : (x.id == v) = true := by simp [h]
        have h₂ : f x = 1 := by simp [f, h]
        simp [List.count_cons, h₁, h₂, ih, Nat.add_comm]
      · have h₁ : (x.id == v) = false := by simp [Ne.symm h]
        have h₂ : f x = 0 := by simp [f, h]
        simp [List.count_cons, h₁, h₂, ih, Nat.add_comm]
  have flat (ls : List (Group Nat)) :
      (ls.flatMap (fun p => (nodes p).map Node.id)).count v =
        (ls.map (bill f (fun _ => 0))).sum := by
    induction ls with
    | nil => rfl
    | cons p ls ih =>
      simp only [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons, ih, ctr, bill_nodes]
  rw [flat, physical_inventory_at m d hg hi, ← ctr, all_node_names]
  exact Nat.le_antisymm (List.nodup_iff_count.mp List.nodup_range v)
    (List.count_pos_iff.mpr (List.mem_range.mpr hv))

/-- Parametric all-inputs-marked physical partition bound for any `m ≥ 2`. -/
theorem physical_bound_all (m : Nat) (hm : 2 ≤ m) (d : OwnedDAG ρ k)
    (hg : liveGates d) (hi : ∀ i, 0 < uses d i) :
    let ps := piecesAt m (fun _ => true) (tree d)
    let W := (needed ps).length
    ps.length ≤ k / m + 1 ∧
      (∀ p ∈ ps, mass (fun _ => true) p ≤ 2 * m - 2) ∧
      (ps.map (mass (fun _ => true))).sum = k ∧
      k ≤ size d + 1 ∧
      W ≤ size d + 1 - k + k / m ∧
      (ps.map (fun p => (record (fun _ => true) (selector d Fin.val :: needed ps) p).length)).sum ≤
        2 * W + 1 := by
  let mark : Nat → Bool := fun _ => true
  let t := tree d
  let ps := piecesAt m mark t
  let req := needed ps
  let ex := selector d Fin.val :: req
  have prim : mass mark t = k := by
    have h := front_price_at d hg hi (primary mark) 0 (by intros; rfl)
    simp [primary, mark, List.map_const', List.sum_replicate_nat] at h
    exact h
  have cap := primary_budget_at m hm mark t
  rw [prim] at cap
  have hsumMass : (ps.map (mass mark)).sum = k := by
    have h := physical_inventory_at m d hg hi mark (primary mark)
    simp only [mass] at h ⊢
    rw [h]
    simp [physicalNodes, List.map_map, Function.comp_def, primary, mark,
      constant_gate_cost d Fin.val (primary mark) 0 (by intros; rfl),
      List.map_const', List.sum_replicate_nat]
  have slots := placeholder_balance t
  have rows := front_price_at d hg hi rawCost 0 (by intros; rfl)
  have gates := front_price_at d hg hi gateCost 1 (by intros; rfl)
  simp only [List.map_const', List.sum_replicate_nat, List.length_range, Nat.mul_zero, Nat.mul_one,
    Nat.add_zero, Nat.zero_add, rawCost, gateCost] at rows gates
  have hk_le : k ≤ size d + 1 := by
    change bill (fun _ => 0) (fun _ => 1) t + bill rawCost (fun _ => 0) t =
      bill gateCost (fun _ => 0) t + 1 at slots
    rw [rows, gates] at slots
    omega
  refine ⟨by change ((cutAt m mark t).rest :: (cutAt m mark t).closed).length ≤ k / m + 1
             simp only [List.length_cons]; exact Nat.succ_le_succ cap.1,
    cap.2, hsumMass, hk_le, ?_, ?_⟩
  · have counted : req.length ≤ (requests ps).length := by
      change (List.flatMap incoming ps).length ≤ (List.flatMap refs ps).length
      simp only [List.length_flatMap]
      exact compare_sum ps _ _ (fun p _ => by simpa only [incoming_length] using crossings_le_requests p)
    have cost := cut_bill_at m mark (fun _ => 0) (fun _ => 1) t
    change (ps.map (bill (fun _ => 0) (fun _ => 1))).sum =
      bill (fun _ => 0) (fun _ => 1) t + ((cutAt m mark t).closed.map (fun _ => 1)).sum at cost
    rw [← request_length] at cost
    simp only [List.map_const', List.sum_replicate_nat, Nat.mul_one] at cost
    change bill (fun _ => 0) (fun _ => 1) t + bill rawCost (fun _ => 0) t =
      bill gateCost (fun _ => 0) t + 1 at slots
    rw [rows, gates] at slots
    have hcap1 := cap.1
    change req.length ≤ size d + 1 - k + k / m
    omega
  · have reg := physical_inventory_at m d hg hi mark (fun n => redundant mark n + ex.count n.id)
    have redZero : ((physicalNodes d).map (redundant mark)).sum = 0 := by
      simp [physicalNodes, List.map_map, Function.comp_def, redundant, mark,
        constant_gate_cost d Fin.val (redundant mark) 0 (by intros; rfl),
        List.map_const', List.sum_replicate_nat]
    have unique : ((physicalNodes d).map Node.id).Nodup := all_node_names d ▸ List.nodup_range
    have used := counted_requests _ ex unique
    simp only [List.map_map, Function.comp_def] at used
    rw [sum_map_add, redZero, Nat.zero_add] at reg
    change (ps.map (bill (fun n => redundant mark n + ex.count n.id) (fun _ => 0))).sum = _ at reg
    have eqn : (ps.map (fun p => (record mark ex p).length)).sum =
        req.length + ((physicalNodes d).map (fun n => ex.count n.id)).sum := by
      simp only [record_length, sum_map_add]
      change (ps.map (fun p => (incoming p).length)).sum + _ = (ps.flatMap incoming).length + _
      simp only [List.length_flatMap, reg]
    change (ps.map (fun p => (record mark ex p).length)).sum ≤ 2 * req.length + 1
    rw [eqn]
    have len : ex.length = req.length + 1 := rfl
    omega

/-- Convert a single-selector `CutSchedule` to `OwnedDAG Unit`. -/
def toOwnedDAG : {w : Nat} → (d : CutSchedule w) → GroupForest.selectors d = 1 → OwnedDAG Unit w
  | _, .outputs [o], _ => .output o
  | _, .outputs [], h => by simp [GroupForest.selectors] at h
  | _, .outputs (_ :: _ :: _), h => by simp [GroupForest.selectors] at h
  | _, .gate f l r _ rest, h => .gate () f l r (toOwnedDAG rest h)

theorem toOwnedDAG_eval {w : Nat} (d : CutSchedule w) (one : GroupForest.selectors d = 1)
    (x : Assignment w) : [(toOwnedDAG d one).eval x] = (d.observe x).2 := by
  induction d with
  | outputs ls =>
    obtain ⟨o, rfl⟩ := List.length_eq_one_iff.mp one
    rfl
  | gate f l r cut rest ih =>
    cases cut <;> exact ih one _

theorem toOwnedDAG_size {w : Nat} (d : CutSchedule w) (one : GroupForest.selectors d = 1) :
    SuffixPrimaryPartition.size (toOwnedDAG d one) = PinMatchingAudit.gates d := by
  induction d with
  | outputs ls =>
    obtain ⟨o, rfl⟩ := List.length_eq_one_iff.mp one
    rfl
  | gate f l r cut rest ih =>
    exact congrArg (· + 1) (ih one)

theorem toOwnedDAG_uses {w : Nat} (d : CutSchedule w) (one : GroupForest.selectors d = 1) (i : Fin w) :
    SuffixPrimaryPartition.uses (toOwnedDAG d one) i = GroupForest.uses d i := by
  induction d with
  | outputs ls =>
    obtain ⟨o, rfl⟩ := List.length_eq_one_iff.mp one
    by_cases h : o = i
    · subst h; simp [toOwnedDAG, SuffixPrimaryPartition.uses, GroupForest.uses]
    · simp [toOwnedDAG, SuffixPrimaryPartition.uses, GroupForest.uses, h]
  | gate f l r cut rest ih =>
    simp only [toOwnedDAG, SuffixPrimaryPartition.uses, GroupForest.uses, ih one i.succ]

theorem toOwnedDAG_liveGates {w : Nat} (d : CutSchedule w) (one : GroupForest.selectors d = 1)
    (tr : SameRawNormalization.Trimmed d) : liveGates (toOwnedDAG d one) := by
  induction d with
  | outputs ls =>
    obtain ⟨o, rfl⟩ := List.length_eq_one_iff.mp one
    trivial
  | gate f l r cut rest ih =>
    refine ⟨?_, ih one (fun k hk => tr k (.tail _ hk))⟩
    rw [toOwnedDAG_uses rest one 0]
    exact tr _ (.head _)

/-- Retag every gate of an `OwnedDAG` with an explicit owner chosen by gate ID. -/
def retag {ρ σ : Type} : {w : Nat} → OwnedDAG ρ w → (Nat → σ) → OwnedDAG σ w
  | _, .output o, _ => .output o
  | w, .gate _ op l r tail, tag => .gate (tag w) op l r (retag tail tag)

theorem retag_eval {ρ σ : Type} {w : Nat} (d : OwnedDAG ρ w) (tag : Nat → σ) (x : Assignment w) :
    (retag d tag).eval x = d.eval x := by
  induction d with
  | output => rfl
  | gate _ _ _ _ _ ih => exact ih _

theorem retag_size {ρ σ : Type} {w : Nat} (d : OwnedDAG ρ w) (tag : Nat → σ) :
    size (retag d tag) = size d := by
  induction d with
  | output => rfl
  | gate _ _ _ _ _ ih => exact congrArg (· + 1) ih

/-- Wire values in topological ID order (`0..w-1` are inputs, `w..w+size-1` are gates). -/
def wireValAux {ρ : Type} : {w : Nat} → OwnedDAG ρ w → Assignment w → (Nat → Bool) → Nat → Bool
  | _, .output _, _, env => env
  | w, .gate _ op l r tail, x, env =>
      let b := op (x l) (x r)
      wireValAux tail (extend b x) (fun v => if v = w then b else env v)

def wireVal {ρ : Type} {k : Nat} (d : OwnedDAG ρ k) (x : Assignment k) : Nat → Bool :=
  wireValAux d x (fun v => if h : v < k then x ⟨v, h⟩ else false)

private theorem wireValAux_lt {ρ : Type} {w : Nat} (d : OwnedDAG ρ w) (x : Assignment w)
    (env : Nat → Bool) {v : Nat} (hv : v < w) :
    wireValAux d x env v = env v := by
  induction d generalizing env with
  | output => rfl
  | @gate u _ op l r tail ih =>
    have hlt : v < u + 1 := Nat.lt_succ_of_lt hv
    have hne : v ≠ u := Nat.ne_of_lt hv
    simpa [wireValAux, hne] using ih (extend (op (x l) (x r)) x) (fun j => if j = u then op (x l) (x r) else env j) hlt

private theorem wireValAux_agree {ρ : Type} {w : Nat} (d : OwnedDAG ρ w) (x : Assignment w)
    (env : Nat → Bool) (h : ∀ i : Fin w, env i.val = x i) :
    ∀ i : Fin w, wireValAux d x env i.val = x i := by
  intro i
  rw [wireValAux_lt d x env i.isLt, h i]

/-- Find the unique piece index owning wire `v`, defaulting to `0` if absent. -/
def ownerOf (ps : List (Group Nat)) (hpos : 0 < ps.length) (v : Nat) : Fin ps.length :=
  match h : (List.finRange ps.length).find? (fun idx => owned ps[idx] v) with
  | some idx => idx
  | none => ⟨0, hpos⟩

theorem ownerOf_spec (m : Nat) (d : OwnedDAG ρ k) (hg : liveGates d) (hi : ∀ i, 0 < uses d i)
    (v : Nat) (hv : v < k + size d) :
    let ps := piecesAt m (fun _ => true) (tree d)
    have hpos : 0 < ps.length := by simp [ps, piecesAt]
    let idx := ownerOf ps hpos v
    v ∈ (nodes ps[idx]).map Node.id ∧
      ∀ idx' : Fin ps.length, v ∈ (nodes ps[idx']).map Node.id → idx' = idx := by
  let ps := piecesAt m (fun _ => true) (tree d)
  have hpos : 0 < ps.length := by simp [ps, piecesAt]
  have hcount := physical_ownership_at m d hg hi (fun _ => true) v hv
  change (ps.flatMap (fun p => (nodes p).map Node.id)).count v = 1 at hcount
  have hex : ∃ idx : Fin ps.length, owned ps[idx] v = true := by
    have hmem : v ∈ ps.flatMap (fun p => (nodes p).map Node.id) :=
      List.count_pos_iff.mp (by omega)
    obtain ⟨p, hp, hvmem⟩ := List.mem_flatMap.mp hmem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    exact ⟨⟨j, hj⟩, by simp [owned, hvmem]⟩
  have huniq : ∀ a b : Fin ps.length,
      v ∈ (nodes ps[a]).map Node.id → v ∈ (nodes ps[b]).map Node.id → a = b := by
    intro a b ha hb
    apply Classical.byContradiction
    intro hne
    have hge2 : ∀ (ls : List (Group Nat)) (i j : Nat) (hi : i < ls.length) (hj : j < ls.length),
        i ≠ j → v ∈ (nodes ls[i]).map Node.id → v ∈ (nodes ls[j]).map Node.id →
        2 ≤ (ls.flatMap (fun p => (nodes p).map Node.id)).count v := by
      intro ls
      induction ls with
      | nil => intro i j hi; simp at hi
      | cons p ls ih =>
        intro i j hi hj hij hvi hvj
        cases i with
        | zero =>
          cases j with
          | zero => exact False.elim (hij rfl)
          | succ j =>
            simp only [List.flatMap_cons, List.count_append]
            have h1 : 1 ≤ ((nodes p).map Node.id).count v := List.count_pos_iff.mpr hvi
            have hj' : j < ls.length := by simpa using hj
            have h2 : 1 ≤ (ls.flatMap (fun q => (nodes q).map Node.id)).count v :=
              List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨ls[j]'hj', List.getElem_mem hj', hvj⟩)
            omega
        | succ i =>
          cases j with
          | zero =>
            simp only [List.flatMap_cons, List.count_append]
            have h1 : 1 ≤ ((nodes p).map Node.id).count v := List.count_pos_iff.mpr hvj
            have hi' : i < ls.length := by simpa using hi
            have h2 : 1 ≤ (ls.flatMap (fun q => (nodes q).map Node.id)).count v :=
              List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨ls[i]'hi', List.getElem_mem hi', hvi⟩)
            omega
          | succ j =>
            simp only [List.flatMap_cons, List.count_append]
            have h2 := ih i j (by simpa using hi) (by simpa using hj) (by omega) hvi hvj
            omega
    have h2 := hge2 ps a.val b.val a.isLt b.isLt (fun h => hne (Fin.ext h)) ha hb
    omega
  have hfind : ∃ idx, (List.finRange ps.length).find? (fun j => owned ps[j] v) = some idx := by
    obtain ⟨idx, hidx⟩ := hex
    cases hf : (List.finRange ps.length).find? (fun j => owned ps[j] v) with
    | some j => exact ⟨j, rfl⟩
    | none =>
      have hnone := List.find?_eq_none.mp hf idx (List.mem_finRange idx)
      exact False.elim (by rw [hidx] at hnone; exact hnone rfl)
  obtain ⟨j, hj⟩ := hfind
  have hmemj : v ∈ (nodes ps[j]).map Node.id := by
    have h1 := List.find?_some hj
    simpa [owned] using h1
  have hidx_eq : ownerOf ps hpos v = j := by
    unfold ownerOf
    split
    · rename_i k hk; rw [hj] at hk; exact Option.some.inj hk.symm
    · rename_i hk; rw [hj] at hk; contradiction
  dsimp only
  exact ⟨hidx_eq.symm ▸ hmemj, fun idx' h' => (huniq idx' j h' hmemj).trans hidx_eq.symm⟩

/-- Physical record bits observed by piece `idx` on input `x : Assignment k`. -/
def pieceRecord {ρ : Type} {k : Nat} (d : OwnedDAG ρ k) (ps : List (Group Nat))
    (idx : Fin ps.length) (x : Assignment k) : List Bool :=
  (record (fun _ => true) (selector d Fin.val :: needed ps) ps[idx]).map (wireVal d x)

theorem pieceRecord_length {ρ : Type} {k : Nat} (d : OwnedDAG ρ k) (ps : List (Group Nat))
    (idx : Fin ps.length) (x : Assignment k) :
    (pieceRecord d ps idx x).length =
      (record (fun _ => true) (selector d Fin.val :: needed ps) ps[idx]).length :=
  List.length_map _

/-- Every physical gate of `d` is stored as a `Node.gate` inside its owner piece. -/
private theorem gate_in_owner (m : Nat) (d : OwnedDAG ρ k) (hg : liveGates d)
    (hi : ∀ i, 0 < uses d i) :
    let ps := piecesAt m (fun _ => true) (tree d)
    have hpos : 0 < ps.length := by simp [ps, piecesAt]
    ∀ g l r, Node.gate g l r ∈ gateNodes d Fin.val →
      g < k + size d ∧ Node.gate g l r ∈ nodes ps[ownerOf ps hpos g] := by
  intro ps hpos g l r hmem
  have hg_lt : g < k + size d := by
    have h1 : g ∈ (physicalNodes d).map Node.id :=
      List.mem_map.mpr ⟨.gate g l r, List.mem_append_right _ hmem, rfl⟩
    rw [all_node_names] at h1
    exact List.mem_range.mp h1
  refine ⟨hg_lt, ?_⟩
  let f : Node Nat → Nat := fun n => if n = .gate g l r then 1 else 0
  have hinv := physical_inventory_at m d hg hi (fun _ => true) f
  have hposSum : 0 < ((physicalNodes d).map f).sum := by
    have hmemAll : Node.gate g l r ∈ physicalNodes d := List.mem_append_right _ hmem
    have h1 : f (.gate g l r) = 1 := by simp [f]
    have hle : ∀ (xs : List (Node Nat)), Node.gate g l r ∈ xs → 1 ≤ (xs.map f).sum := by
      intro xs hxs
      induction xs with
      | nil => contradiction
      | cons a xs ih =>
        rcases List.mem_cons.mp hxs with rfl | htail
        · simp [f]
        · have := ih htail; simp; omega
    have := hle (physicalNodes d) hmemAll
    omega
  rw [← hinv] at hposSum
  have hex : ∃ idx : Fin ps.length, Node.gate g l r ∈ nodes ps[idx] := by
    apply Classical.byContradiction
    intro hnone
    have hzero : ∀ p ∈ ps, bill f (fun _ => 0) p = 0 := by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      rw [bill_nodes]
      have hnot : Node.gate g l r ∉ nodes ps[j] := fun hm => hnone ⟨⟨j, hj⟩, hm⟩
      have h0 : ∀ (xs : List (Node Nat)), Node.gate g l r ∉ xs → (xs.map f).sum = 0 := by
        intro xs hxs
        induction xs with
        | nil => rfl
        | cons a xs ih =>
          have hne : a ≠ .gate g l r := fun e => hxs (e ▸ .head _)
          simp [f, hne, ih (fun hm => hxs (.tail _ hm))]
      exact h0 _ hnot
    have hsum0 : (ps.map (bill f (fun _ => 0))).sum = 0 := by
      have : ∀ (ls : List (Group Nat)), (∀ p ∈ ls, bill f (fun _ => 0) p = 0) →
          (ls.map (bill f (fun _ => 0))).sum = 0 := by
        intro ls hls
        induction ls with
        | nil => rfl
        | cons a ls ih => simp [hls a (.head _), ih (fun b hb => hls b (.tail _ hb))]
      exact this ps hzero
    rw [hsum0] at hposSum
    exact Nat.lt_irrefl 0 hposSum
  obtain ⟨idx, hidx⟩ := hex
  have hid : g ∈ (nodes ps[idx]).map Node.id := List.mem_map.mpr ⟨.gate g l r, hidx, rfl⟩
  have heq := (ownerOf_spec m d hg hi g hg_lt).2 idx hid
  exact heq ▸ hidx

private theorem selector_lt {ρ : Type} {w : Nat} (d : OwnedDAG ρ w) (name : Fin w → Nat)
    (hname : ∀ i, name i < w) : selector d name < w + size d := by
  induction d with
  | output o => simp only [selector, size, Nat.add_zero]; exact hname o
  | @gate u _ _ _ _ tail ih =>
    have hnext : ∀ i : Fin (u + 1), Fin.cases u name i < u + 1 :=
      fun i => Fin.cases (Nat.lt_succ_self u) (fun j => Nat.lt_succ_of_lt (hname j)) i
    have h := ih (Fin.cases u name) hnext
    simp only [selector, size]
    omega

/-- Semantic bridge: matching a piece's observed record bits forces
`SixPrimaryAffineSuffix.incident` on the retagged physical DAG. -/
theorem record_eq_implies_incident (m : Nat) (d : OwnedDAG Unit k)
    (hg : liveGates d) (hi : ∀ i, 0 < uses d i) :
    let ps := piecesAt m (fun _ => true) (tree d)
    have hpos : 0 < ps.length := by simp [ps, piecesAt]
    let tag := ownerOf ps hpos
    let od := retag d tag
    let owner : Fin k → Fin ps.length := fun i => tag i.val
    ∀ (idx : Fin ps.length) (w a : Assignment k),
      pieceRecord d ps idx w = pieceRecord d ps idx a →
      SixPrimaryAffineSuffix.incident od owner idx w a := by
  intro ps hpos tag od owner idx w a hrec
  have hval : ∀ v ∈ record (fun _ => true) (selector d Fin.val :: needed ps) ps[idx],
      wireVal d w v = wireVal d a v := by
    intro v hv
    have hmap : ∀ (ls : List Nat) (f g : Nat → Bool), ls.map f = ls.map g → ∀ u ∈ ls, f u = g u := by
      intro ls f g heq u hu
      induction ls with
      | nil => contradiction
      | cons x xs ih =>
        simp only [List.map_cons, List.cons.injEq] at heq
        rcases List.mem_cons.mp hu with rfl | htail
        · exact heq.1
        · exact ih heq.2 htail
    exact hmap _ _ _ hrec v hv
  let out := selector d Fin.val
  have hmain : ∀ {u : Nat} (sub : OwnedDAG Unit u) (name : Fin u → Nat)
      (hname_lt : ∀ i, name i < k + size d)
      (hgate_sub : ∀ g l r, Node.gate g l r ∈ gateNodes sub name → Node.gate g l r ∈ gateNodes d Fin.val)
      (hsel : selector sub name = out)
      (ew ea : Assignment u) (envW envA : Nat → Bool)
      (hew : ∀ i : Fin u, envW (name i) = ew i)
      (hea : ∀ i : Fin u, envA (name i) = ea i)
      (hmatchW : ∀ v, v < k + size d → wireValAux sub ew envW v = wireVal d w v)
      (hmatchA : ∀ v, v < k + size d → wireValAux sub ea envA v = wireVal d a v)
      (hname_u : ∀ i, name i < u)
      (hretag_id : ∀ v, u ≤ v → v < u + size sub → v = v),
      SixPrimaryAffineSuffix.incident (retag sub tag) (fun i => tag (name i)) idx ew ea := by
    intro u sub
    induction sub with
    | output o =>
      intro name hname_lt _ hsel ew ea envW envA hew hea hmatchW hmatchA _ _
      intro hown
      have hout_eq : name o = out := hsel
      have hout_lt : out < k + size d := hout_eq ▸ hname_lt o
      have hspec := ownerOf_spec m d hg hi out hout_lt
      have hmem : out ∈ (nodes ps[idx]).map Node.id := by
        have h1 : tag out = idx := hout_eq ▸ hown
        exact h1 ▸ hspec.1
      have hinRec : out ∈ record (fun _ => true) (out :: needed ps) ps[idx] :=
        (fixed_observed (fun _ => true) out (needed ps) ps[idx]).2 hmem
      have hv := hval out hinRec
      have hw1 : wireValAux (OwnedDAG.output (ρ := Unit) o) ew envW out = ew o := by
        simp only [wireValAux, ← hout_eq, hew o]
      have ha1 : wireValAux (OwnedDAG.output (ρ := Unit) o) ea envA out = ea o := by
        simp only [wireValAux, ← hout_eq, hea o]
      rw [← hmatchW out hout_lt, ← hmatchA out hout_lt] at hv
      rw [← hw1, ← ha1]
      exact hv
    | @gate u _ op l r tail ih =>
      intro name hname_lt hgate_sub hsel ew ea envW envA hew hea hmatchW hmatchA hname_u _
      have hg_in : Node.gate u (name l) (name r) ∈ gateNodes d Fin.val :=
        hgate_sub u (name l) (name r) (.head _)
      have ⟨hu_lt, hg_node⟩ := gate_in_owner m d hg hi u (name l) (name r) hg_in
      have hport (p : Fin u) (hdiff : tag (name p) ≠ tag u)
          (hside : tag (name p) = idx ∨ tag u = idx)
          (hor : name p = name l ∨ name p = name r) : ew p = ea p := by
        have hp_lt : name p < k + size d := hname_lt p
        have hp_own := (ownerOf_spec m d hg hi (name p) hp_lt).1
        have hp_not_in_u : name p ∉ (nodes ps[tag u]).map Node.id := by
          intro hmem
          have heq := (ownerOf_spec m d hg hi (name p) hp_lt).2 (tag u) hmem
          exact hdiff heq.symm
        have hobs := crossing_observed (fun _ => true) out ps ps[tag (name p)] ps[tag u]
          (List.getElem_mem _) hg_node hor hp_not_in_u hp_own
        have hinRec : name p ∈ record (fun _ => true) (out :: needed ps) ps[idx] := by
          rcases hside with rfl | rfl
          · exact hobs.1
          · exact hobs.2
        have hv := hval (name p) hinRec
        have hw1 : wireVal d w (name p) = ew p := by
          rw [← hmatchW (name p) hp_lt, wireValAux_lt _ _ _ (hname_u p), hew p]
        have ha1 : wireVal d a (name p) = ea p := by
          rw [← hmatchA (name p) hp_lt, wireValAux_lt _ _ _ (hname_u p), hea p]
        rw [hw1, ha1] at hv
        exact hv
      refine ⟨fun h1 h2 => hport l h1 h2 (.inl rfl), fun h1 h2 => hport r h1 h2 (.inr rfl), ?_⟩
      let name' : Fin (u + 1) → Nat := Fin.cases u name
      have hown_eq : Fin.cases (tag u) (fun i => tag (name i)) = fun i => tag (name' i) := by
        funext i; exact Fin.cases rfl (fun _ => rfl) i
      rw [hown_eq]
      exact ih name'
        (fun i => Fin.cases hu_lt hname_lt i)
        (fun g' l' r' hmem => hgate_sub g' l' r' (.tail _ hmem))
        hsel
        (extend (op (ew l) (ew r)) ew)
        (extend (op (ea l) (ea r)) ea)
        (fun v => if v = u then op (ew l) (ew r) else envW v)
        (fun v => if v = u then op (ea l) (ea r) else envA v)
        (fun i => Fin.cases (by simp [name', extend]) (fun j => by
          have hne : name j ≠ u := Nat.ne_of_lt (hname_u j)
          simp [name', extend, hne, hew j]) i)
        (fun i => Fin.cases (by simp [name', extend]) (fun j => by
          have hne : name j ≠ u := Nat.ne_of_lt (hname_u j)
          simp [name', extend, hne, hea j]) i)
        hmatchW hmatchA
        (fun i => Fin.cases (Nat.lt_succ_self u) (fun j => Nat.lt_succ_of_lt (hname_u j)) i)
        (fun _ _ _ => rfl)
  exact hmain d Fin.val (fun i => Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k (size d)))
    (fun _ _ _ h => h) rfl w a
    (fun v => if h : v < k then w ⟨v, h⟩ else false)
    (fun v => if h : v < k then a ⟨v, h⟩ else false)
    (fun i => by simp [i.isLt])
    (fun i => by simp [i.isLt])
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun i => i.isLt) (fun _ _ _ => rfl)

/-- The list of suffix input indices `i : Fin k` owned by piece `p`. -/
def ownedInputs (k : Nat) (p : Group Nat) : List (Fin k) :=
  (List.finRange k).filter (fun i => owned p i.val)

theorem ownedInputs_nodup (k : Nat) (p : Group Nat) : (ownedInputs k p).Nodup :=
  (List.nodup_finRange k).filter _

theorem mem_ownedInputs_iff (m : Nat) (d : OwnedDAG Unit k) (hg : liveGates d)
    (hi : ∀ i, 0 < uses d i) :
    let ps := piecesAt m (fun _ => true) (tree d)
    have hpos : 0 < ps.length := by simp [ps, piecesAt]
    ∀ (idx : Fin ps.length) (i : Fin k),
      i ∈ ownedInputs k ps[idx] ↔ ownerOf ps hpos i.val = idx := by
  intro ps hpos idx i
  have hi_lt : i.val < k + size d := Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
  have hspec := ownerOf_spec m d hg hi i.val hi_lt
  constructor
  · intro hm
    have hown : i.val ∈ (nodes ps[idx]).map Node.id := by
      simpa [ownedInputs, owned] using (List.mem_filter.mp hm).2
    exact (hspec.2 idx hown).symm
  · intro heq
    rw [ownedInputs, List.mem_filter]
    refine ⟨List.mem_finRange i, ?_⟩
    subst heq
    simpa [owned] using hspec.1

theorem ownedInputs_length_le_mass (m : Nat) (d : OwnedDAG Unit k) (hg : liveGates d)
    (hi : ∀ i, 0 < uses d i) :
    let ps := piecesAt m (fun _ => true) (tree d)
    ∀ idx : Fin ps.length, (ownedInputs k ps[idx]).length = mass (fun _ => true) ps[idx] := by
  intro ps idx
  let p := ps[idx]
  -- Every node in `nodes p` is a node of `physicalNodes d`, so its raw nodes have id < k and are unique
  have hall : ∀ n ∈ nodes p, n ∈ physicalNodes d := by
    intro n hn
    let f : Node Nat → Nat := fun x => if x = n then 1 else 0
    have hinv := physical_inventory_at m d hg hi (fun _ => true) f
    have hposP : 1 ≤ (ps.map (bill f (fun _ => 0))).sum := by
      have hp : p ∈ ps := List.getElem_mem idx.isLt
      have h1 : 1 ≤ bill f (fun _ => 0) p := by
        rw [bill_nodes]
        have : ∀ xs : List (Node Nat), n ∈ xs → 1 ≤ (xs.map f).sum := by
          intro xs hxs
          induction xs with
          | nil => contradiction
          | cons a xs ih =>
            rcases List.mem_cons.mp hxs with rfl | htail
            · simp [f]
            · have := ih htail; simp; omega
        exact this _ hn
      have : ∀ ls : List (Group Nat), p ∈ ls → bill f (fun _ => 0) p ≤ (ls.map (bill f (fun _ => 0))).sum := by
        intro ls hls
        induction ls with
        | nil => contradiction
        | cons a ls ih =>
          rcases List.mem_cons.mp hls with rfl | htail
          · simp
          · have := ih htail; simp; omega
      exact Nat.le_trans h1 (this ps hp)
    rw [hinv] at hposP
    apply Classical.byContradiction
    intro hnot
    have h0 : ∀ xs : List (Node Nat), n ∉ xs → (xs.map f).sum = 0 := by
      intro xs hxs
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        have hne : a ≠ n := fun e => hxs (e ▸ .head _)
        simp [f, hne, ih (fun hm => hxs (.tail _ hm))]
    rw [h0 (physicalNodes d) hnot] at hposP
    omega
  have hraw_lt : ∀ i, Node.raw i ∈ nodes p → i < k := by
    intro i hi
    rcases List.mem_append.mp (hall _ hi) with hr | hgt
    · obtain ⟨j, hj, eq⟩ := List.mem_map.mp hr
      cases eq
      exact List.mem_range.mp hj
    · exfalso
      have h1 : ∀ {w : Nat} (q : OwnedDAG Unit w) (nm : Fin w → Nat),
          Node.raw i ∉ gateNodes q nm := by
        intro w q nm
        induction q with
        | output => simp [gateNodes]
        | gate _ _ _ _ _ ih =>
          intro hm
          rcases List.mem_cons.mp hm with h | h
          · cases h
          · exact ih _ h
      exact h1 d Fin.val hgt
  have hgate_ge : ∀ g l r, Node.gate g l r ∈ nodes p → k ≤ g := by
    intro g l r hg'
    have h1 : Node.gate g l r ∈ gateNodes d Fin.val := by
      rcases List.mem_append.mp (hall _ hg') with hr | hgt
      · obtain ⟨j, _, eq⟩ := List.mem_map.mp hr; cases eq
      · exact hgt
    have h2 : g ∈ (gateNodes d Fin.val).map Node.id := List.mem_map.mpr ⟨_, h1, rfl⟩
    rw [gate_names] at h2
    exact (List.mem_range'_1.mp h2).1
  have hnd : ((nodes p).map Node.id).Nodup := by
    have hflat_count : ∀ v, ((nodes p).map Node.id).count v ≤ 1 := by
      intro v
      by_cases hv : v < k + size d
      · have htot := physical_ownership_at m d hg hi (fun _ => true) v hv
        have hp : p ∈ ps := List.getElem_mem idx.isLt
        have hle : ∀ ls : List (Group Nat), p ∈ ls →
            ((nodes p).map Node.id).count v ≤ (ls.flatMap (fun q => (nodes q).map Node.id)).count v := by
          intro ls hls
          induction ls with
          | nil => contradiction
          | cons a ls ih =>
            rcases List.mem_cons.mp hls with rfl | htail
            · simp [List.flatMap_cons, List.count_append]
            · simp only [List.flatMap_cons, List.count_append]; have := ih htail; omega
        exact Nat.le_trans (hle ps hp) (Nat.le_of_eq htot)
      · have hnot : v ∉ (nodes p).map Node.id := by
          intro hm
          obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hm
          have h1 : n.id ∈ (physicalNodes d).map Node.id := List.mem_map.mpr ⟨n, hall n hn, rfl⟩
          rw [all_node_names] at h1
          exact hv (List.mem_range.mp h1)
        simp [List.count_eq_zero.mpr hnot]
    exact List.nodup_iff_count.mpr hflat_count
  -- Count elements of `ownedInputs k p` = count of `raw` nodes in `nodes p`
  let rawIds := (nodes p).filterMap (fun n => match n with | .raw i => some i | .gate .. => none)
  have hmass : mass (fun _ => true) p = rawIds.length := by
    rw [mass, bill_nodes]
    change ((nodes p).map (primary (fun _ => true))).sum = rawIds.length
    dsimp [rawIds]
    induction (nodes p) with
    | nil => rfl
    | cons n ns ih =>
      cases n <;> simp [primary, ih, Nat.add_comm]
  rw [hmass]
  have hsub1 : (ownedInputs k p).map Fin.val ⊆ rawIds := by
    intro v hv
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hv
    have hmem : i.val ∈ (nodes p).map Node.id := by
      simpa [ownedInputs, owned] using (List.mem_filter.mp hi').2
    obtain ⟨n, hn, hid⟩ := List.mem_map.mp hmem
    cases n with
    | raw j =>
      simp only [Node.id] at hid
      exact List.mem_filterMap.mpr ⟨.raw j, hn, by simp [hid]⟩
    | gate g l r =>
      have := hgate_ge g l r hn
      simp only [Node.id] at hid
      have := i.isLt
      omega
  have hsub2 : rawIds ⊆ (ownedInputs k p).map Fin.val := by
    intro v hv
    obtain ⟨n, hn, hopt⟩ := List.mem_filterMap.mp hv
    cases n with
    | gate _ _ _ => simp at hopt
    | raw j =>
      simp only [Option.some.injEq] at hopt
      subst hopt
      have hj : j < k := hraw_lt j hn
      refine List.mem_map.mpr ⟨⟨j, hj⟩, ?_, rfl⟩
      rw [ownedInputs, List.mem_filter]
      refine ⟨List.mem_finRange _, ?_⟩
      simp only [owned, List.contains_iff_mem]
      exact List.mem_map.mpr ⟨.raw j, hn, rfl⟩
  have hnd1 : ((ownedInputs k p).map Fin.val).Nodup :=
    List.Pairwise.map _ (fun a b h e => h (Fin.ext e)) (ownedInputs_nodup k p)
  have hnd2 : rawIds.Nodup := by
    have hsublist : rawIds.Sublist ((nodes p).map Node.id) := by
      dsimp [rawIds]
      induction (nodes p) with
      | nil => exact .slnil
      | cons n ns ih =>
        cases n with
        | raw j => exact ih.cons_cons j
        | gate g l r => exact ih.cons g
    exact hsublist.nodup hnd
  have hlen1 := hnd1.length_le_of_subset hsub1
  have hlen2 := hnd2.length_le_of_subset hsub2
  simp only [List.length_map] at hlen1 hlen2
  change (ownedInputs k p).length = rawIds.length
  omega

end PnpResearch.ParametricSuffixPartition
