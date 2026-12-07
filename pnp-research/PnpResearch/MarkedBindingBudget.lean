import PnpResearch.MarkedExitPorts
import PnpResearch.PrivateProjectionBinding

namespace PnpResearch.MarkedBindingBudget

open PrivateProjection GroupForest RefinedSchedule ProjectionBinding MarkedExitPorts

/-- Record each chronological writer's actual mark under the typed
schedule's constant propagation. Raw actions allocate no gate. -/
def labels (steps : List Action) (s : Schedule k) (m : Assignment k) : List (Nat × Bool) :=
  match steps with
  | [] => []
  | .raw id :: tail => (id,false) :: labels tail s m
  | .gate id _ _ _ :: tail => match s with
    | .gate _ _ _ rest => (id,false) :: labels tail rest (extend false m)
    | _ => []
  | .block u :: tail => match s with
    | .block p rest => (u.wire,p.constantTop m) :: labels tail rest (extend (p.constantTop m) m)
    | _ => []

def marked (tags : List (Nat × Bool)) : List Nat := (tags.filter Prod.snd).map Prod.fst

private theorem marked_cons (j : Nat) (b : Bool) (ts : List (Nat × Bool)) :
    marked ((j,b)::ts) = if b then j :: marked ts else marked ts := by cases b <;> simp [marked]

private theorem clean_cost (u : Group Nat) (ok : clean u) : u.spineGates = weight (fun _ => 0) (fun _ => 1) u := by
  induction u with
  | raw | port => rfl
  | gate id op l r hl hr =>
    have pos : l.width+r.width ≠ 0 := Nat.ne_zero_of_lt ok.1
    simp only [Group.spineGates,weight,ite_eq_right pos,hl ok.2.1,hr ok.2.2]; omega

private theorem clean_ports (u : Group Nat) (m : Nat → Bool) (ok : clean u) :
    u.spineSlots m + (if u.width=0 then (m u.wire).toNat else 0) = (ports u).countP m := by
  induction u with
  | raw id => simp [Group.spineSlots,Group.width,ports]
  | port id => cases h : m id <;> simp [Group.spineSlots,Group.width,ports,Group.wire,h]
  | gate id op l r hl hr =>
    have pos : l.width+r.width ≠ 0 := Nat.ne_zero_of_lt ok.1
    have left := hl ok.2.1
    have right := hr ok.2.2
    simp only [Group.spineSlots,Group.width,ports,List.countP_append]
    by_cases h : l.width = 0 <;> by_cases h' : r.width = 0 <;>
      simp_all [Nat.pos_iff_ne_zero] <;> omega

private def GoodBlocks (steps : List Action) :=
  ∀ u, Action.block u ∈ steps → clean u ∧ 2 ≤ u.width

private theorem accounting {bank rows : Nat → Fin k} {s : Schedule k} (bind : Binds out steps bank rows s) (m : Assignment k) (ok : GoodBlocks steps) :
    ((labels steps (s : Schedule k) m).map Prod.fst = steps.map Action.out) ∧
    (s.budget m).constantExits = (marked (labels steps s m)).length ∧
    (s.budget m).leaves = (steps.map Action.selected).sum ∧
    (s.budget m).old = (steps.map (Action.weight (fun _ => 0) (fun _ => 1))).sum ∧
    ∀ j ∈ marked (labels steps s m), ∃ u, Action.block u ∈ steps ∧ u.wire = j := by
  induction bind with
  | done => simp [labels,marked,Schedule.budget]
  | raw later ih =>
    obtain ⟨ns,ct,lv,old,act⟩ := ih m (fun u h => ok u (.tail _ h))
    simp only [labels,marked_cons,List.map_cons,Action.out,List.sum_cons,Action.selected,Action.weight,
      Bool.false_eq_true,ite_false,Nat.zero_add,ns,ct,lv,old,true_and]
    exact fun j h => (act j h).imp (fun u p => ⟨.tail _ p.1,p.2⟩)
  | gate g eq later ih =>
    obtain ⟨ns,ct,lv,old,act⟩ := ih (extend false m) (fun u h => ok u (.tail _ h))
    refine ⟨by simp [labels,Action.out,ns],?_,?_,?_,?_⟩
    · change 0 + _ = _
      simpa only [labels,marked_cons,Bool.false_eq_true,ite_false,Nat.zero_add] using ct
    · change 0 + _ = 0 + _
      exact congrArg (0+·) lv
    · change 1 + _ = 1 + _
      exact congrArg (1+·) old
    · intro j h; rw [labels,marked_cons] at h
      exact (act j h).imp (fun u p => ⟨.tail _ p.1,p.2⟩)
  | @block k bank rows u p tail rest shape later ih =>
    let tag := p.constantTop m
    obtain ⟨ns,ct,lv,old,act⟩ := ih (extend tag m) (fun v h => ok v (.tail _ h))
    have ⟨cl,_⟩ := ok u (.head _)
    have ⟨l,g,_⟩ := shape.counts m
    have ⟨_,wid,cost,_,_⟩ := u.rename_counts bank m
    refine ⟨by simpa only [labels,List.map_cons,Action.out,List.cons.injEq,true_and] using ns,?_,?_,?_,?_⟩
    · change tag.toNat + _ = _
      rw [labels,marked_cons]
      change tag.toNat + (rest.budget (extend tag m)).constantExits =
        (if tag then u.wire :: marked (labels tail rest (extend tag m)) else marked (labels tail rest (extend tag m))).length
      rw [ct]; cases tag <;> simp [Nat.add_comm]
    · change p.tree.leaves + _ = u.width + _
      rw [l,wid,lv]; rfl
    · change p.tree.gates + _ = weight (fun _ => 0) (fun _ => 1) u + _
      rw [g,cost,clean_cost u cl,old]; rfl
    · intro j h; rw [labels,marked_cons] at h
      split at h
      next yes =>
        rcases List.mem_cons.mp h with e | h
        · exact ⟨u,.head _,e.symm⟩
        · exact (act j h).imp (fun v p => ⟨.tail _ p.1,p.2⟩)
      next => exact (act j h).imp (fun v p => ⟨.tail _ p.1,p.2⟩)

private def Tracks (P : Known) (bank : Nat → Fin k) (m : Assignment k) (mask : Nat → Bool) :=
  ∀ j, P j → m (bank j) = mask j

private theorem step_track {P : Known} {bank : Nat → Fin k} {m : Assignment k} {mask : Nat → Bool}
    (track : Tracks P bank m mask) (id : Nat) (bit : Bool) (chosen : mask id = bit) :
    Tracks (insert P id) (push bank id) (extend bit m) mask := by
  intro j hj
  by_cases eq : j = id
  · subst j; simp [push,put,extend,chosen]
  · simp only [push,put,ite_eq_right eq]
    exact track j (hj.resolve_left eq)

private theorem chronological {bank rows : Nat → Fin k} {s : Schedule k} (bind : Binds out steps bank rows s) (m : Assignment k)
    (mask : Nat → Bool) (P : Known) (order : safe P steps) (ok : GoodBlocks steps)
    (physical : Tracks P bank m mask) (raw : ∀ j, m (rows j) = false)
    (marks : ∀ tag ∈ labels steps (s : Schedule k) m, mask tag.1 = tag.2) :
    (s.budget m).oldSlots = (steps.flatMap Action.reads).countP mask := by
  induction bind generalizing P with
  | done => rfl
  | @raw k bank rows id tail s later ih =>
    have head := marks (id,false) (.head _)
    apply ih m (insert P id) order.2 (fun u h => ok u (.tail _ h)) _ raw (fun a h => marks a (.tail _ h))
    intro j hj
    by_cases eq : j=id
    · subst j; simp [put,raw,head] at *
    · simp only [put,ite_eq_right eq]; exact physical j (hj.resolve_left eq)
  | @gate k bank rows id op l r tail s g eq later ih =>
    have head := marks (id,false) (.head _)
    have laterSlot := ih (extend false m) (insert P id) order.2 (fun u h => ok u (.tail _ h))
      (step_track physical id false head) (fun j => raw j) (fun a h => marks a (.tail _ h))
    have left := physical l (order.1 l (.head _))
    have right := physical r (order.1 r (.tail _ (.head _)))
    change (m (bank l)).toNat + (m (bank r)).toNat + _ = _
    cases h : mask l <;> cases h' : mask r <;>
      simp [Action.reads,left,right,h,h',laterSlot,Nat.add_comm] <;> omega
  | @block k bank rows u p tail s shape later ih =>
    let bit := p.constantTop m
    have head := marks (u.wire,bit) (.head _)
    have laterSlot := ih (extend bit m) (insert P u.wire) order.2 (fun v h => ok v (.tail _ h))
      (step_track physical u.wire bit head) (fun j => raw j) (fun a h => marks a (.tail _ h))
    have ⟨cl,multi⟩ := ok u (.head _)
    have shapeSlot := (shape.counts m).2.2
    have same := (u.rename_counts bank m).2.2.2.1
    have leafSlot := clean_ports u (m ∘ bank) cl
    have pos : u.width ≠ 0 := by omega
    simp only [ite_eq_right pos,Nat.add_zero] at leafSlot
    have eq : (ports u).countP (m ∘ bank) = (ports u).countP mask :=
      List.countP_congr (fun i hi => by rw [Function.comp_apply,physical i (order.1 i hi)])
    change p.tree.originalSlots m + _ = _
    rw [shapeSlot,same,leafSlot,eq,laterSlot]
    simp only [List.flatMap_cons,List.countP_append,Action.reads]

private theorem selected_sub (ts : List (Nat × Bool)) : (marked ts).Sublist (ts.map Prod.fst) :=
  (List.filter_sublist (p := Prod.snd) (l := ts)).map Prod.fst

private theorem mask_matches (ts : List (Nat × Bool)) (fresh : (ts.map Prod.fst).Nodup) :
    ∀ a ∈ ts, (marked ts).contains a.1 = a.2 := by
  induction ts with
  | nil => intro _ h; contradiction
  | cons hd ts ih =>
    obtain ⟨j,b⟩ := hd
    obtain ⟨new,distinct⟩ := List.nodup_cons.mp fresh
    have no : j ∉ marked ts := fun h => new ((selected_sub ts).subset h)
    intro a mem
    rcases List.mem_cons.mp mem with rfl | later
    · cases b <;> simp [marked_cons,no]
    · have ne : a.1 ≠ j := fun same => new (List.mem_map.mpr ⟨a,later,same⟩)
      cases b <;> simpa [marked_cons,ne,Ne.symm ne] using ih distinct a later

private theorem zero_sum (w : Nat) : sumFin w (fun _ => 0) = 0 := by
  induction w <;> simp [sumFin, *]

private theorem original_size (d : CutSchedule w) (id : Nat) : gateWeight (fun _ => 1) d id = PinMatchingAudit.gates d := by
  induction d generalizing id with
  | outputs => rfl
  | gate op l r cut rest ih => simp [gateWeight,ih,PinMatchingAudit.gates,Nat.add_comm]

/-- The chronological analysis of the actual typed binding pays exactly
the named operand slots of its constant selected block exits. -/
theorem physical_marks {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w)
    (norm : NormalizeBinaryDAG.Essential d) (traces : ∀ i, equations d w Fin.val (as i))
    {bank rows : Nat → Fin k} {s : Schedule k} (bind : Binds out (program as d) bank rows s) :
    let ids := marked (labels (program as d) s (fun _ => false))
    let b := s.budget (fun _ => false)
    ids.Nodup ∧ b.constantExits = ids.length ∧ b.oldSlots = readSlots ids (program as d) ∧
    (∀ j ∈ ids, ∃ u, Action.block u ∈ program as d ∧ u.wire = j) ∧
    b.leaves = Group.selectedWidth ((many d).flatMap (refined as)) ∧ b.old = PinMatchingAudit.gates d := by
  let tags := labels (program as d) s (fun _ => false)
  let ids := marked tags
  have ok : GoodBlocks (program as d) := by
    intro u hu
    have ⟨multi,_,cl,_⟩ := physical_admissible as d norm traces (.block u) hu
    exact ⟨cl,multi⟩
  obtain ⟨names,number,leaves,cost,present⟩ := accounting bind (fun _ => false) ok
  have fresh : (tags.map Prod.fst).Nodup := names ▸ writers_distinct as d
  have slots := chronological bind (fun _ => false) ids.contains (fun _ => False)
    (physical_program_safe as d).1 ok (fun _ h => False.elim h) (fun _ => rfl) (mask_matches tags fresh)
  refine ⟨fresh.sublist (selected_sub tags),number,slots,present,leaves.trans (program_selected_width as d),?_⟩
  rw [cost,program_weights,original_size]
  simp [zero_sum]

/-- The schedule made by binding the actual program carries the original
gate count, the whole selected width, and the physical exit deficit. -/
theorem physical_budget {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w)
    (norm : NormalizeBinaryDAG.Essential d) (traces : ∀ i, equations d w Fin.val (as i))
    (single : selectors d = 1) (trim : ∀ k ∈ internalUses d, 0 < k)
    {bank rows : Nat → Fin k} {s : Schedule k} (bind : Binds out (program as d) bank rows s) :
    let b := s.budget (fun _ => false)
    b.leaves = Group.selectedWidth ((many d).flatMap (refined as)) ∧
    b.old = PinMatchingAudit.gates d ∧
    2*b.constantExits ≤ b.oldSlots + 3*((many d).map (fun t => (Group.cut as t).failures)).sum + 2 := by
  obtain ⟨fresh,number,slots,present,leaves,cost⟩ := physical_marks as d norm traces bind
  exact ⟨leaves,cost,by rw [number,slots]; exact exit_slots_of_writers as d single trim _ fresh present⟩

end PnpResearch.MarkedBindingBudget
