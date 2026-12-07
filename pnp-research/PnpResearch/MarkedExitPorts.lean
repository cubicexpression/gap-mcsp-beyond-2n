import PnpResearch.RefinedScheduleAudit
import PnpResearch.ExitIncidence

namespace PnpResearch.MarkedExitPorts

open PrivateProjection GroupForest RefinedSchedule

/-- Counts both original gate operands, including repeated operands. -/
def edges (q : Nat → Nat) : Group Nat → Nat
  | .raw _ | .port _ => 0
  | .gate _ _ l r => q l.wire + q r.wire + edges q l + edges q r

def actionEdges (q : Nat → Nat) : Action → Nat
  | .raw _ => 0
  | .gate _ _ l r => q l + q r
  | .block t => edges q t

def operands (q : Nat → Nat) (d : CutSchedule w) (id : Nat) (name : Fin w → Nat) : Nat :=
  match d with
  | .outputs _ => 0
  | .gate _ l r _ rest => q (name l) + q (name r) + operands q rest (id+1) (Fin.cases id name)

private theorem compile_edges (q : Nat → Nat) (d : CutSchedule w) (id : Nat) (env : Fin w → Group Nat) :
    ((GroupForest.compile d id env).map (edges q)).sum =
      operands q d id (fun i => (env i).wire) + potential d (fun i => edges q (env i)) := by
  induction d generalizing id with
  | outputs outs => simp [GroupForest.compile,operands,outputs_potential,List.map_map,Function.comp_def]
  | gate op l r cut rest ih =>
    have names (u : Group Nat) (h : u.wire = id) :
        (fun i => (Fin.cases (motive := fun _ => Group Nat) u env i).wire) = Fin.cases (motive := fun _ => Nat) id (fun i => (env i).wire) := by
      funext i; exact Fin.cases h (fun _ => rfl) i
    simp only [GroupForest.compile,operands,gate_potential]
    split
    next h =>
      rw [ih, names (.gate id op (env l) (env r)) rfl]
      simp only [potential,sumFin,Fin.cases_zero,Fin.cases_succ,h,Nat.one_mul,edges]
      ac_rfl
    next =>
      simp only [List.map_cons,List.sum_cons,ih,names (.port id) rfl,potential,sumFin,
        Fin.cases_zero,Fin.cases_succ,edges,Nat.mul_zero,Nat.zero_add]
      ac_rfl

private theorem zeros (w : Nat) : sumFin w (fun _ => 0) = 0 := by induction w <;> simp [sumFin, *]

private theorem forest_edges (d : CutSchedule w) (q : Nat → Nat) :
    ((forest d).map (edges q)).sum = operands q d w Fin.val := by
  have raw : ∀ (n : Nat) (f : Fin n → List (Group Nat)),
      (∀ i t, t ∈ f i → edges q t = 0) → (((raws n f).flatten).map (edges q)).sum = 0 := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro f hz
      simp only [raws,List.flatten_cons,List.map_append,List.sum_append_nat]
      have sumZ (ts : List (Group Nat)) (zero : ∀ t ∈ ts, edges q t = 0) :
          (ts.map (edges q)).sum = 0 := by
        induction ts with
        | nil => rfl
        | cons a ts p => simp [zero a (.head _),p (fun _ h => zero _ (.tail _ h))]
      have z := sumZ (f 0) (hz 0)
      exact Nat.add_eq_zero_iff.mpr ⟨z, ih _ (fun i => hz i.succ)⟩
  have each (i : Fin w) : edges q (inputTrees d i) = 0 ∧ (inputTrees d i).wire = i.val := by
    unfold inputTrees; split <;> exact ⟨rfl,rfl⟩
  simp only [forest,List.map_append,List.sum_append_nat,compile_edges,potential,fun i => (each i).1,
    fun i => (each i).2,Nat.mul_zero,zeros,Nat.add_zero]
  rw [raw]
  · simp
  · intro i t h; split at h <;> simp_all [edges]

private theorem flat_sum (xs : List α) (f : α → List β) (g : β → Nat) (v : α → Nat)
    (each : ∀ x, ((f x).map g).sum = v x) : ((xs.flatMap f).map g).sum = (xs.map v).sum := by
  induction xs <;> simp_all

private theorem plain_edges (t : Group Nat) (q : Nat → Nat) :
    ((plain t).map (actionEdges q)).sum = edges q t := by
  induction t <;> simp_all [plain,actionEdges,edges] <;> omega

private theorem side_edges (t : Group Nat) (q : Nat → Nat) :
    ((sideActions t).map (actionEdges q)).sum + edges q (core t) = edges q t := by
  induction t with
  | raw | port => rfl
  | gate i op l r hl hr =>
    simp only [sideActions,core]
    split <;> simp [plain_edges,edges] <;> omega

private theorem emit_edges (t : Group Nat) (q : Nat → Nat) :
    ((emit t).map (actionEdges q)).sum = edges q t := by
  unfold emit; split
  · simpa [actionEdges] using side_edges t q
  · exact plain_edges ..

private theorem cut_edges {ι : Type} (as : ι → Nat → Bool) (t : Group Nat) (q : Nat → Nat) :
    ((Group.cut as t).closed.map (edges q)).sum + edges q (Group.cut as t).openTree = edges q t := by
  induction t with
  | raw | port => rfl
  | gate n op l r hl hr =>
    unfold Group.cut; dsimp only; split <;>
      simp only [edges,show ∀ i, (Group.port i : Group Nat).wire = i from fun _ => rfl,Group.cut_open_wire,List.map_cons,List.sum_cons,List.map_append,
        List.sum_append_nat] <;> omega

private theorem group_edges {ι : Type} (as : ι → Nat → Bool) (t : Group Nat) (q : Nat → Nat) :
    ((emitGroup as t).map (actionEdges q)).sum = edges q t := by
  unfold emitGroup; split
  · rw [List.map_append,List.sum_append_nat,flat_sum _ _ _ _ (fun a => emit_edges a q),emit_edges]
    simpa using cut_edges as t q
  · exact plain_edges ..

theorem program_edges {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w) (q : Nat → Nat) :
    ((program as d).map (actionEdges q)).sum = operands q d w Fin.val :=
  (flat_sum _ _ _ _ (fun a => group_edges as a q)).trans (forest_edges d q)

private theorem tree_balance (q : Nat → Nat) (t : Group Nat) :
    ((ports t).map q).sum + weight q q t = edges q t + q t.wire := by
  induction t <;> simp_all [ports,edges,weight,Group.wire] <;> omega

private theorem action_balance (q : Nat → Nat) (a : Action) :
    (a.reads.map q).sum + a.weight q q = actionEdges q a + q a.out := by
  cases a <;> simp [Action.reads,Action.weight,Action.out,actionEdges,tree_balance]

private theorem program_balance (q : Nat → Nat) (steps : List Action) :
    ((steps.flatMap Action.reads).map q).sum + (steps.map (Action.weight q q)).sum =
    (steps.map (actionEdges q)).sum + ((steps.map Action.out).map q).sum := by
  induction steps with
  | nil => rfl
  | cons a as ih =>
    have h := action_balance q a
    simp only [List.flatMap_cons,List.map_append,List.sum_append_nat,List.map_cons,List.sum_cons]
    omega

private theorem operand_degree (d : CutSchedule w) (id : Nat) (name : Fin w → Nat) (q deg : Nat → Nat)
    (cal : ExitIncidence.calibrated d id deg) :
    operands q d id name + ((AnchorFailure.outputNames d id name).map q).sum =
      gateWeight (fun j => deg j * q j) d id + potential d (fun i => q (name i)) := by
  induction d generalizing id with
  | outputs outs => simp [operands,AnchorFailure.outputNames,gateWeight,outputs_potential,List.map_map,
      Function.comp_def]
  | gate op l r cut rest ih =>
    have tail := ih (id+1) (Fin.cases id name) cal.2
    simp only [operands,AnchorFailure.outputNames,gateWeight,gate_potential]
    simp only [potential,sumFin,Fin.cases_zero,Fin.cases_succ] at tail
    rw [cal.1]
    omega

private def hit (j i : Nat) : Nat := if i = j then 1 else 0

private theorem hit_mul (j : Nat) (f : Nat → Nat) (i : Nat) : f i * hit j i = f j * hit j i := by
  by_cases h : i=j <;> simp [hit,h]

private theorem sum_scalar (w : Nat) (f : Fin w → Nat) (k : Nat) :
    sumFin w (fun i => k * f i) = k * sumFin w f := by
  induction w with
  | zero => simp [sumFin]
  | succ n ih => simp only [sumFin,Nat.mul_add,ih]

private theorem gate_scalar (d : CutSchedule w) (id k : Nat) (f : Nat → Nat) :
    gateWeight (fun i => k * f i) d id = k * gateWeight f d id := by
  induction d generalizing id with
  | outputs => simp [gateWeight]
  | gate op l r c rest ih => simp [gateWeight,ih,Nat.mul_add]

private theorem raw_hit (w j : Nat) (q : Fin w → Bool) :
    sumFin w (fun i => if q i then hit j i.val else 0) ≤ (if j<w then 1 else 0) := by
  by_cases h : j < w
  · let k : Fin w := ⟨j,h⟩
    have eq : (fun i : Fin w => if q i then hit j i.val else 0) =
        (fun i => if k=i then (q i).toNat else 0) := by
      funext i; by_cases same : k=i
      · subst i; cases q k <;> simp [hit,k]
      · have ne : i.val ≠ j := fun p => same (Fin.ext p.symm)
        simp [hit,ne,same]
    rw [eq,sum_indicator]
    cases q k <;> simp [h]
  · have no (i : Fin w) : hit j i.val = 0 := by
      have ne : i.val ≠ j := by have := i.isLt; omega
      simp [hit,ne]
    simp [no,zeros,h]

private theorem gate_hit (d : CutSchedule w) (id j : Nat) :
    gateWeight (hit j) d id ≤ (if id ≤ j then 1 else 0) := by
  induction d generalizing id with
  | outputs => simp [gateWeight]
  | gate op l r c rest ih =>
    have h := ih (id+1)
    simp only [gateWeight,hit] at *
    split <;> split at h <;> split <;> omega

private theorem program_own {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w) (j : Nat) :
    ((program as d).map (Action.weight (hit j) (hit j))).sum ≤ 1 := by
  rw [program_weights]
  have raw := raw_hit w j (fun i => decide (0 < uses d i))
  simp only [decide_eq_true_eq] at raw
  have gate := gate_hit d w j
  split at gate <;> split at raw <;> omega

private theorem marked_degree {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w) (j : Nat)
    (deg : Nat → Nat) (rows : ∀ i : Fin w, deg i.val = uses d i) (cal : ExitIncidence.calibrated d w deg) :
    operands (hit j) d w Fin.val + ((AnchorFailure.outputNames d w Fin.val).map (hit j)).sum =
    deg j * ((program as d).map (Action.weight (hit j) (hit j))).sum := by
  rw [operand_degree d w Fin.val _ deg cal,program_weights,Nat.mul_add]
  have gates : (fun i => deg i * hit j i) = (fun i => deg j * hit j i) := funext (hit_mul j deg)
  rw [gates,gate_scalar,potential,← sum_scalar]
  congr 1
  apply congrArg (sumFin w)
  funext i
  by_cases live : 0 < uses d i
  · rw [ite_eq_left live,← rows i,hit_mul]
  · have zero : uses d i=0 := by omega
    simp [zero]

private theorem sum_hit (xs : List Nat) (j : Nat) : (xs.map (hit j)).sum = xs.count j := by
  induction xs with
  | nil => rfl
  | cons i xs ih => by_cases h : i=j <;> simp [hit,h,ih,Nat.add_comm]

private theorem occurs_weight (xs : List α) (v : α → Nat) (a : α) (mem : a ∈ xs) :
    v a ≤ (xs.map v).sum := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | m
    · omega
    · have := ih m; omega

private theorem block_owned (t : Group Nat) (multi : 2 ≤ t.width) :
    1 ≤ (Action.block t).weight (hit t.wire) (hit t.wire) := by
  cases t with
  | raw | port => contradiction
  | gate id op l r => simp [Action.weight,weight,hit,Group.wire]; omega

/-- A written selected block root is owned once. Every direct physical
operand port which reads that ID appears in the named program read list. -/
theorem block_operand_bound {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w)
    (deg : Nat → Nat) (rows : ∀ i : Fin w, deg i.val = uses d i) (cal : ExitIncidence.calibrated d w deg)
    (t : Group Nat) (multi : 2 ≤ t.width) (mem : Action.block t ∈ program as d) :
    deg t.wire ≤ ((program as d).flatMap Action.reads).count t.wire +
      (AnchorFailure.outputNames d w Fin.val).count t.wire := by
  let j := t.wire
  have low := Nat.le_trans (block_owned t multi) (occurs_weight _ (Action.weight (hit j) (hit j)) _ mem)
  have high := program_own as d j
  have own : ((program as d).map (Action.weight (hit j) (hit j))).sum = 1 := by omega
  have write := occurs_weight (program as d) (fun a => hit j a.out) (.block t) mem
  have one : hit j (Action.block t).out = 1 := by simp [hit,j,Action.out]
  rw [one] at write
  have balance := program_balance (hit j) (program as d)
  rw [own,program_edges,List.map_map] at balance
  have degree := marked_degree as d j deg rows cal
  rw [own,Nat.mul_one] at degree
  simp only [sum_hit,Function.comp_def] at balance degree
  change deg j ≤ ((program as d).flatMap Action.reads).count j + (AnchorFailure.outputNames d w Fin.val).count j
  omega

private theorem core_width (t : Group Nat) : (core t).width = t.width := by
  induction t with
  | raw | port => rfl
  | gate i op l r hl hr =>
    simp only [core]; split
    next h => exact h.symm
    next => simp only [Group.width,hl,hr]

/-- Every selected multiraw root occurs as a physical writer in the
actual chronological program. Refinement can reverse sibling order. -/
theorem selected_present {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w)
    (t : Group Nat) (mem : t ∈ (many d).flatMap (refined as)) (multi : 2 ≤ t.width) :
    Action.block (core t) ∈ program as d := by
  obtain ⟨u,hu,ht⟩ := List.mem_flatMap.mp mem
  have ⟨old,large⟩ := List.mem_filter.mp hu
  apply List.mem_flatMap.mpr ⟨u,old,?_⟩
  simp only [emitGroup,ite_eq_left (of_decide_eq_true large)]
  have localMem : Action.block (core t) ∈ emit t := by simp [emit,multi]
  rcases List.mem_cons.mp ht with rfl | h
  · exact List.mem_append_right _ localMem
  · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨t,List.mem_reverse.mpr h,localMem⟩)

/-- External marked-port count in the named action stream. The final
output selector is excluded, and duplicate operand slots contribute twice. -/
def readSlots (ids : List Nat) (steps : List Action) : Nat :=
  (steps.flatMap Action.reads).countP ids.contains

private theorem add_sum (ls : List α) (f g : α → Nat) :
    (ls.map (fun i => f i + g i)).sum = (ls.map f).sum + (ls.map g).sum := by
  induction ls <;> simp_all <;> omega

private theorem sum_count (ids rs : List Nat) (nodup : ids.Nodup) :
    (ids.map (fun i => rs.count i)).sum = rs.countP ids.contains := by
  induction rs with
  | nil =>
    induction ids <;> simp_all
  | cons r rs ih =>
    have changeCount (i : Nat) : (r :: rs).count i = hit r i + rs.count i := by
      by_cases h : i=r <;> simp [h,hit,Ne.symm,Nat.add_comm]
    simp only [changeCount,add_sum,sum_hit,ih,List.countP_cons]
    have cap := List.nodup_iff_count.mp nodup r
    by_cases mem : r ∈ ids
    · have pos := List.count_pos_iff.mpr mem
      have one : ids.count r=1 := by omega
      simp [mem,one,Nat.add_comm]
    · simp [mem,List.count_eq_zero.mpr mem]

private theorem sum_compare (ls : List α) (f g : α → Nat) (h : ∀ i ∈ ls, f i ≤ g i) :
    (ls.map f).sum ≤ (ls.map g).sum := by
  induction ls with
  | nil => exact Nat.le_refl 0
  | cons i ls ih =>
    exact Nat.add_le_add (h i (.head _)) (ih (fun i hi => h i (.tail _ hi)))

private theorem selector_length (d : CutSchedule w) (id : Nat) (names : Fin w → Nat) :
    (AnchorFailure.outputNames d id names).length = selectors d := by
  induction d generalizing id with
  | outputs outs => simp [AnchorFailure.outputNames,selectors]
  | gate op l r c rest ih => exact ih ..

/-- The selected physical exit deficit paid by original *operand* ports
is valid on the actual emitted action list, including ports in block cores. -/
theorem exit_slots {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w)
    (single : selectors d = 1) (trim : ∀ k ∈ internalUses d, 0 < k)
    (deg : Nat → Nat) (rows : ∀ i : Fin w, deg i.val = uses d i) (cal : ExitIncidence.calibrated d w deg)
    (mark : Group Nat → Bool) (onlyMulti : ∀ t, mark t = true → 2 ≤ t.width) :
    let ids := ((((many d).flatMap (refined as)).filter mark).map Group.wire)
    2*ids.length ≤ readSlots ids (program as d) + 3*((many d).map (fun t => (Group.cut as t).failures)).sum + 2 := by
  let roots := ((many d).flatMap (refined as)).filter mark
  let ids := roots.map Group.wire
  let read := (program as d).flatMap Action.reads
  let outs := AnchorFailure.outputNames d w Fin.val
  have distinct : ids.Nodup := ExitIncidence.selected_exits_distinct as d mark onlyMulti
  have sums := sum_compare ids deg (fun i => read.count i + outs.count i) (by
    intro i hi
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
    have ⟨original,selected⟩ := List.mem_filter.mp ht
    have multi := onlyMulti t selected
    have actual := block_operand_bound as d deg rows cal (core t) (by simpa only [core_width] using multi)
      (selected_present as d t original multi)
    simpa only [core_wire] using actual)
  rw [add_sum,sum_count _ _ distinct,sum_count _ _ distinct] at sums
  have selector : outs.countP ids.contains ≤ 1 := by
    have h := List.countP_le_length (p := ids.contains) (l := outs)
    exact Nat.le_trans h (Nat.le_of_eq ((selector_length d w Fin.val).trans single))
  have paid := ExitIncidence.forest_exit_credit as d single trim deg rows cal mark onlyMulti
  change 2*roots.length ≤ (roots.map (fun t => deg t.wire)).sum + _ + 1 at paid
  have names : (ids.map deg).sum = (roots.map (fun t => deg t.wire)).sum := by
    simp [ids,List.map_map,Function.comp_def]
  have len : ids.length = roots.length := by simp [ids]
  change 2*ids.length ≤ read.countP ids.contains + _ + 2
  omega

private def ownsWriter (j : Nat) (a : Action) : Prop :=
  hit j a.out ≤ a.weight (hit j) (hit j)

private theorem plain_owns (j : Nat) (t : Group Nat) : ∀ a ∈ plain t, ownsWriter j a := by
  induction t with
  | raw i => intro a h; obtain rfl := List.mem_singleton.mp h; exact Nat.le_refl _
  | port i => intro a h; contradiction
  | gate i op l r hl hr =>
    intro a ha
    simp only [plain,List.mem_append,List.mem_singleton] at ha
    rcases ha with (al | ar) | rfl
    · exact hl a al
    · exact hr a ar
    · exact Nat.le_refl _

private theorem side_owns (j : Nat) (t : Group Nat) : ∀ a ∈ sideActions t, ownsWriter j a := by
  induction t with
  | raw | port => intro a h; contradiction
  | gate i op l r hl hr =>
    unfold sideActions; split
    · exact plain_owns j _
    · exact fun a h => (List.mem_append.mp h).elim (hl a) (hr a)

private theorem emit_owns (j : Nat) (t : Group Nat) : ∀ a ∈ emit t, ownsWriter j a := by
  unfold emit; split
  next multi =>
    intro a h
    rcases List.mem_append.mp h with side | block
    · exact side_owns j t a side
    · obtain rfl := List.mem_singleton.mp block
      have width : 2 ≤ (core t).width := by simpa only [core_width] using multi
      generalize core t = u at *
      cases u with
      | raw | port => contradiction
      | gate i op l r => unfold ownsWriter; simp only [Action.out,Group.wire,Action.weight,weight]; omega
  next => exact plain_owns j _

private theorem writes_bound {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w) (j : Nat) :
    ((program as d).map (fun a => hit j a.out)).sum ≤
      ((program as d).map (Action.weight (hit j) (hit j))).sum := by
  apply sum_compare
  intro a ha
  obtain ⟨t,_,h⟩ := List.mem_flatMap.mp ha
  unfold emitGroup at h; split at h
  · rcases List.mem_append.mp h with closed | openTree
    · obtain ⟨u,_,inU⟩ := List.mem_flatMap.mp closed
      exact emit_owns j u a inU
    · exact emit_owns j _ a openTree
  · exact plain_owns j t a h

/-- The count is exact for an actual block writer, even when another core
or an ordinary gate uses it more than once or the output directly names it. -/
theorem block_operand_exact {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w)
    (deg : Nat → Nat) (rows : ∀ i : Fin w, deg i.val = uses d i) (cal : ExitIncidence.calibrated d w deg)
    (t : Group Nat) (multi : 2 ≤ t.width) (mem : Action.block t ∈ program as d) :
    deg t.wire = ((program as d).flatMap Action.reads).count t.wire +
      (AnchorFailure.outputNames d w Fin.val).count t.wire := by
  apply Nat.le_antisymm (block_operand_bound as d deg rows cal t multi mem)
  let j := t.wire
  have low := Nat.le_trans (block_owned t multi) (occurs_weight _ (Action.weight (hit j) (hit j)) _ mem)
  have high := program_own as d j
  have own : ((program as d).map (Action.weight (hit j) (hit j))).sum = 1 := by omega
  have write := writes_bound as d j
  have balance := program_balance (hit j) (program as d)
  rw [own,program_edges,List.map_map] at balance
  have degree := marked_degree as d j deg rows cal
  rw [own,Nat.mul_one] at degree
  simp only [sum_hit,Function.comp_def] at balance degree
  change ((program as d).flatMap Action.reads).count j + (AnchorFailure.outputNames d w Fin.val).count j ≤ deg j
  omega

theorem writers_distinct {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w) :
    ((program as d).map Action.out).Nodup := by
  apply List.nodup_iff_count.mpr
  intro j
  have written := Nat.le_trans (writes_bound as d j) (program_own as d j)
  rwa [← sum_hit,List.map_map]

private theorem no_plain (u t : Group Nat) : Action.block u ∉ plain t := by
  induction t <;> simp_all [plain]

private theorem no_side (u t : Group Nat) : Action.block u ∉ sideActions t := by
  induction t with
  | raw | port => simp [sideActions]
  | gate i op l r hl hr => unfold sideActions; split <;> simp [no_plain,hl,hr]

private theorem from_emit (u t : Group Nat) (mem : Action.block u ∈ emit t) :
    2 ≤ t.width ∧ u=core t := by
  unfold emit at mem; split at mem
  next multi =>
    have eq := (List.mem_append.mp mem).resolve_left (no_side _ _)
    cases List.mem_singleton.mp eq
    exact ⟨multi,rfl⟩
  next => exact False.elim (no_plain _ _ mem)

theorem block_origin {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w)
    (u : Group Nat) (mem : Action.block u ∈ program as d) :
    ∃ t ∈ (many d).flatMap (refined as), 2 ≤ t.width ∧ u.wire=t.wire := by
  obtain ⟨old,member,hu⟩ := List.mem_flatMap.mp mem
  unfold emitGroup at hu; split at hu
  next big =>
    have large : old ∈ many d := List.mem_filter.mpr ⟨member,decide_eq_true big⟩
    have finish (t : Group Nat) (ht : t ∈ refined as old) (em : Action.block u ∈ emit t) :
        ∃ t ∈ (many d).flatMap (refined as), 2 ≤ t.width ∧ u.wire=t.wire := by
      obtain ⟨multi,rfl⟩ := from_emit _ _ em
      exact ⟨t,List.mem_flatMap.mpr ⟨_,large,ht⟩,multi,core_wire t⟩
    rcases List.mem_append.mp hu with rest | head
    · obtain ⟨t,ht,em⟩ := List.mem_flatMap.mp rest
      exact finish t (.tail _ (List.mem_reverse.mp ht)) em
    · exact finish _ (.head _) head
  next => exact False.elim (no_plain _ _ hu)

/-- Any deduplicated subset of actual block writers receives the
exit credit. The mask can be chosen by a subsequent typed schedule. -/
theorem exit_slots_of_writers {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w)
    (single : selectors d = 1) (trim : ∀ k ∈ internalUses d, 0 < k)
    (ids : List Nat) (distinct : ids.Nodup)
    (present : ∀ j ∈ ids, ∃ u, Action.block u ∈ program as d ∧ u.wire = j) :
    2*ids.length ≤ readSlots ids (program as d) + 3*((many d).map (fun t => (Group.cut as t).failures)).sum + 2 := by
  let mark (t : Group Nat) := decide (2 ≤ t.width) && ids.contains t.wire
  have multi (t) (h : mark t=true) : 2 ≤ t.width := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  let chosen := ((((many d).flatMap (refined as)).filter mark).map Group.wire)
  have same (j : Nat) : j ∈ chosen ↔ j ∈ ids := by
    constructor
    · intro h
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      exact List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp ht).2).2
    · intro h
      obtain ⟨u,ht,rfl⟩ := present _ h
      obtain ⟨t,ht,big,eq⟩ := block_origin as d u ht
      exact List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨ht,by simp [mark,big,← eq,h]⟩,eq.symm⟩
  have len : ids.length ≤ chosen.length := by
    exact distinct.length_le_of_subset (fun _ h => (same _).mpr h)
  have sameMask : chosen.contains = ids.contains := by
    funext j; simp [same]
  have paid := exit_slots as d single trim _ (ExitIncidence.actual_degrees d).choose_spec.1
    (ExitIncidence.actual_degrees d).choose_spec.2 mark multi
  change 2*chosen.length ≤ ((program as d).flatMap Action.reads).countP chosen.contains + _ + 2 at paid
  change 2*ids.length ≤ ((program as d).flatMap Action.reads).countP ids.contains + _ + 2
  rw [sameMask] at paid
  omega

end PnpResearch.MarkedExitPorts
