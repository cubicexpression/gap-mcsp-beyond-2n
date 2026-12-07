import PnpResearch.AnchorFailureAudit

namespace PnpResearch.RefinedSchedule

open PrivateProjection GroupForest

/-- Name-preserving actions, before replacement of a singleton private
block by its signed template. Loading an unselected raw is free. -/
inductive Action where
  | raw (id : Nat)
  | gate (id : Nat) (op : Bool → Bool → Bool) (left right : Nat)
  | block (t : Group Nat)

def ports : Group Nat → List Nat
  | .raw _ => []
  | .port i => [i]
  | .gate _ _ l r => ports l ++ ports r

def Action.out : Action → Nat
  | .raw i | .gate i .. => i
  | .block t => t.wire

def Action.reads : Action → List Nat
  | .raw _ => []
  | .gate _ _ l r => [l,r]
  | .block t => ports t

/-- Every side subtree with no owned raw is supplied through its physical
exit. The resulting block is evaluated using exactly its exported side IDs. -/
def core : Group Nat → Group Nat
  | .raw i => .raw i
  | .port i => .port i
  | .gate i op l r => if l.width+r.width = 0 then .port i else .gate i op (core l) (core r)

@[simp] theorem core_wire (t : Group Nat) : (core t).wire = t.wire := by
  cases t with
  | raw | port => rfl
  | gate i op l r =>
    unfold core
    by_cases h : l.width+r.width = 0 <;> simp only [h,ite_false,ite_true,Group.wire]

def plain : Group Nat → List Action
  | .raw i => [.raw i]
  | .port _ => []
  | .gate i op l r => plain l ++ plain r ++ [.gate i op l.wire r.wire]

def sideActions : Group Nat → List Action
  | .raw _ | .port _ => []
  | .gate i op l r => if l.width+r.width = 0 then plain (.gate i op l r)
      else sideActions l ++ sideActions r

def emit (t : Group Nat) : List Action :=
  if 2 ≤ t.width then sideActions t ++ [.block (core t)] else plain t

/-- Earlier closed dependencies appear first. Sibling pieces can be emitted
in either order because any pre-existing crossing operand is already named. -/
noncomputable def emitGroup {ι : Type} (as : ι → Nat → Bool) (t : Group Nat) : List Action :=
  if 2 ≤ t.width then
    ((Group.cut as t).closed.reverse.flatMap emit) ++ emit (Group.cut as t).openTree
  else plain t

noncomputable def program {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w) :=
  (forest d).flatMap (emitGroup as)

abbrev Known := Nat → Prop

def insert (P : Known) (i : Nat) : Known := fun j => j = i ∨ P j
def after (P : Known) (actions : List Action) : Known :=
  actions.foldl (fun p a => insert p a.out) P

def safe (P : Known) : List Action → Prop
  | [] => True
  | a :: as => (∀ n ∈ a.reads, P n) ∧ safe (insert P a.out) as

theorem after_append (P : Known) (a b : List Action) : after P (a++b) = after (after P a) b :=
  List.foldl_append

private theorem persist (P : Known) (a : List Action) (h : P i) : after P a i := by
  induction a generalizing P with
  | nil => exact h
  | cons x xs ih => exact ih (insert P x.out) (Or.inr h)

private theorem safe_append (P : Known) (a b : List Action) : safe P (a++b) ↔
    safe P a ∧ safe (after P a) b := by
  induction a generalizing P with
  | nil => simp [safe,after]
  | cons x xs ih =>
    simp only [List.cons_append,safe]
    rw [ih]
    exact and_assoc.symm

def available (P : Known) (t : Group Nat) : Prop := ∀ n ∈ ports t, P n

private theorem available_later {P : Known} {t : Group Nat} (h : available P t) (a : List Action) :
    available (after P a) t := fun n hm => persist P a (h n hm)

private theorem binary_available {P : Known} {i l r} {op : Bool → Bool → Bool} :
    available P (.gate i op l r) ↔ available P l ∧ available P r := by
  constructor
  · intro q; exact ⟨fun n h => q n (List.mem_append_left _ h),fun n h => q n (List.mem_append_right _ h)⟩
  · rintro ⟨lh,rh⟩ n hn
    exact (List.mem_append.mp hn).elim (lh n) (rh n)

private theorem plain_safe (t : Group Nat) (P : Known) (portsOK : available P t) :
    safe P (plain t) ∧ after P (plain t) t.wire := by
  induction t generalizing P with
  | raw i => exact ⟨⟨by simp [Action.reads],True.intro⟩,Or.inl rfl⟩
  | port i => exact ⟨True.intro,portsOK i (.head _)⟩
  | gate i op l r hl hr =>
    obtain ⟨al,ar⟩ := binary_available.mp portsOK
    obtain ⟨sl,wl⟩ := hl P al
    obtain ⟨sr,wr⟩ := hr _ (available_later ar (plain l))
    simp only [plain, safe_append, after_append]
    refine ⟨⟨⟨sl,sr⟩,⟨?_,True.intro⟩⟩,Or.inl rfl⟩
    intro n h
    rcases List.mem_cons.mp h with rfl | h
    · exact persist _ _ wl
    · exact List.mem_singleton.mp h ▸ wr

private theorem side_safe (t : Group Nat) (P : Known) (portsOK : available P t) :
    safe P (sideActions t) ∧ available (after P (sideActions t)) (core t) := by
  induction t generalizing P with
  | raw | port => exact ⟨True.intro,portsOK⟩
  | gate i op l r hl hr =>
    simp only [sideActions,core]
    split
    · have ⟨ok,out⟩ := plain_safe _ P portsOK
      exact ⟨ok,fun _ hi => List.mem_singleton.mp hi ▸ out⟩
    · obtain ⟨al,ar⟩ := binary_available.mp portsOK
      obtain ⟨sl,pl⟩ := hl P al
      obtain ⟨sr,pr⟩ := hr _ (available_later ar (sideActions l))
      rw [safe_append,after_append]
      exact ⟨⟨sl,sr⟩,binary_available.mpr ⟨available_later pl _,pr⟩⟩

private theorem emit_safe (t : Group Nat) (P : Known) (h : available P t) :
    safe P (emit t) ∧ after P (emit t) t.wire := by
  unfold emit
  split
  · have ⟨ok,ready⟩ := side_safe t P h
    rw [safe_append,after_append]
    exact ⟨⟨ok,⟨ready,True.intro⟩⟩,Or.inl (core_wire t).symm⟩
  · exact plain_safe t P h

private theorem cut_closed_safe {ι : Type} (as : ι → Nat → Bool) (t : Group Nat) (P : Known)
    (h : available P t) :
    safe P ((Group.cut as t).closed.reverse.flatMap emit) ∧
      available (after P ((Group.cut as t).closed.reverse.flatMap emit)) (Group.cut as t).openTree := by
  induction t generalizing P with
  | raw | port => exact ⟨True.intro,h⟩
  | gate i op l r hl hr =>
    obtain ⟨al,ar⟩ := binary_available.mp h
    let R := (Group.cut as r).closed.reverse.flatMap emit
    let L := (Group.cut as l).closed.reverse.flatMap emit
    let l' := (Group.cut as l).openTree
    let r' := (Group.cut as r).openTree
    have ⟨sr,pr⟩ := hr P ar
    have ⟨sl,pl⟩ := hl (after P R) (available_later al R)
    have old : safe P (R++L) := (safe_append ..).mpr ⟨sr,sl⟩
    let Q := after (after P R) L
    have left : available Q l' := pl
    have right : available Q r' := available_later pr L
    unfold Group.cut
    dsimp only
    split
    · simp only [List.reverse_append,List.flatMap_append,after_append]
      exact ⟨old,binary_available.mpr ⟨left,right⟩⟩
    · let root := Group.gate i op (.port l'.wire) (.port r'.wire)
      have ⟨gr,rw⟩ := emit_safe r' Q right
      have ⟨gl,lw⟩ := emit_safe l' (after Q (emit r')) (available_later left _)
      have final := emit_safe root (after (after Q (emit r')) (emit l')) (binary_available.mpr
        ⟨fun _ hm => List.mem_singleton.mp hm ▸ lw,
         fun _ hm => List.mem_singleton.mp hm ▸ persist _ _ rw⟩)
      simp only [List.reverse_cons,List.reverse_append,List.flatMap_append,List.flatMap_singleton,
        safe_append,after_append]
      refine ⟨⟨⟨⟨⟨sr,sl⟩,gr⟩,gl⟩,final.1⟩,?_⟩
      intro n hn
      have hi : n = i := List.mem_singleton.mp hn
      rw [hi]
      exact final.2

theorem emitGroup_safe {ι : Type} (as : ι → Nat → Bool) (t : Group Nat) (P : Known) (h : available P t) :
    safe P (emitGroup as t) ∧ after P (emitGroup as t) t.wire := by
  unfold emitGroup
  split
  · obtain ⟨sc,op⟩ := cut_closed_safe as t P h
    have ⟨final,out⟩ := emit_safe _ _ op
    rw [safe_append,after_append]
    exact ⟨⟨sc,final⟩,Group.cut_open_wire as t ▸ out⟩
  · exact plain_safe t P h

private theorem emitGroups_safe {ι : Type} (as : ι → Nat → Bool) (ts : List (Group Nat))
    (P : Known) (ready : ∀ t ∈ ts, available P t) :
    safe P (ts.flatMap (emitGroup as)) ∧ ∀ t ∈ ts, after P (ts.flatMap (emitGroup as)) t.wire := by
  induction ts generalizing P with
  | nil => exact ⟨True.intro,by simp⟩
  | cons t ts ih =>
    have ⟨first,out⟩ := emitGroup_safe as t P (ready t (.head _))
    have ⟨next,rest⟩ := ih (after P (emitGroup as t)) (fun u hu => available_later (ready u (.tail _ hu)) _)
    simp only [List.flatMap_cons,safe_append,after_append]
    refine ⟨⟨first,next⟩,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | h
    · exact persist _ _ out
    · exact rest _ h

private theorem compile_safe {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w)
    (id : Nat) (env : Fin w → Group Nat) (P : Known) (ready : ∀ i, 0 < uses d i → available P (env i)) :
    safe P ((compile d id env).flatMap (emitGroup as)) ∧
      ∀ n ∈ AnchorFailure.outputNames d id (fun i => (env i).wire),
        after P ((compile d id env).flatMap (emitGroup as)) n := by
  induction d generalizing id P with
  | outputs outs =>
    have ⟨ok,all⟩ := emitGroups_safe as (outs.map env) P (fun t ht => by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
      exact ready i (List.count_pos_iff.mpr hi))
    refine ⟨ok,?_⟩
    intro n hn
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
    exact all (env i) (List.mem_map.mpr ⟨i,hi,rfl⟩)
  | @gate w op l r c d ih =>
    let t := Group.gate id op (env l) (env r)
    have lo : available P (env l) := ready _ (by simp [uses]; omega)
    have ro : available P (env r) := ready _ (by simp [uses]; split <;> omega)
    have both : available P t := binary_available.mpr ⟨lo,ro⟩
    have tail (i : Fin w) (used : 0 < uses d i.succ) : available P (env i) :=
      ready i (by change 0 < (if _ then 1 else 0)+(if _ then 1 else 0)+uses d i.succ; omega)
    have names (g : Group Nat) (same : g.wire = id) :
        (fun i : Fin (w+1) => (Fin.cases (motive := fun _ => Group Nat) g env i).wire) =
          Fin.cases id (fun i => (env i).wire) := by
      funext i; exact Fin.cases same (fun _ => rfl) i
    simp only [compile,AnchorFailure.outputNames]
    split
    · have h := ih (id+1) (Fin.cases t env) P (fun i => Fin.cases (fun _ => both) tail i)
      simpa only [names t rfl] using h
    · have ⟨ok,out⟩ := emitGroup_safe as t P both
      let Q := after P (emitGroup as t)
      have q : available Q (.port id) := fun n hn => by
        obtain rfl := List.mem_singleton.mp hn
        exact out
      have next := ih (id+1) (Fin.cases (.port id) env) Q (fun i => Fin.cases
        (fun _ => q) (fun a h => available_later (tail a h) _) i)
      rw [names (.port id) rfl] at next
      simp only [List.flatMap_cons,safe_append,after_append]
      exact ⟨⟨ok,next.1⟩,next.2⟩

private theorem rawmem (p : Fin w → α) (i : Fin w) : p i ∈ raws w p := by
  induction w with
  | zero => exact i.elim0
  | succ w ih => exact Fin.cases (.head _) (fun i => .tail _ (ih (fun j => p j.succ) i)) i

private theorem rawcases (p : Fin w → α) {a : α} (ma : a ∈ raws w p) : ∃ i, p i = a := by
  induction w with
  | zero => contradiction
  | succ w ih =>
    rcases List.mem_cons.mp ma with h | h
    · exact ⟨0,h.symm⟩
    · obtain ⟨i,rfl⟩ := ih (fun i => p i.succ) h
      exact ⟨i.succ,rfl⟩

/-- Starting with no available computed signals, every named operand read
by every retained gate or private block is introduced by an earlier action.
Every designated output ID is also available when execution terminates. -/
theorem physical_program_safe {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w) :
    safe (fun _ => False) (program as d) ∧
      ∀ n ∈ AnchorFailure.outputNames d w Fin.val, after (fun _ => False) (program as d) n := by
  let rawGroups := (raws w (fun i => if 1 < uses d i then [Group.raw i.val] else [])).flatten
  have ⟨first,roots⟩ := emitGroups_safe as rawGroups (fun _ => False) (fun t ht => by
    obtain ⟨xs,hx,ht⟩ := List.mem_flatten.mp ht
    obtain ⟨i,rfl⟩ := rawcases _ hx
    split at ht
    · obtain rfl := List.mem_singleton.mp ht; intro n hn; contradiction
    · contradiction)
  let P := after (fun _ => False) (rawGroups.flatMap (emitGroup as))
  have ready (i : Fin w) (used : 0 < uses d i) : available P (inputTrees d i) := by
    unfold inputTrees
    split
    · intro n hn; contradiction
    next ne =>
      intro n hn
      obtain rfl := List.mem_singleton.mp hn
      have high : 1 < uses d i := by omega
      exact roots (.raw i.val) (List.mem_flatten.mpr ⟨[.raw i.val],by
        simpa [high] using rawmem (fun j : Fin w => if 1 < uses d j then [Group.raw j.val] else []) i,.head _⟩)
  have ⟨later,out⟩ := compile_safe as d w (inputTrees d) P ready
  have names : (fun i => (inputTrees d i).wire) = Fin.val := by
    funext i; unfold inputTrees; split <;> rfl
  simp only [program,forest,List.flatMap_append,safe_append,after_append]
  rw [names] at out
  exact ⟨⟨first,later⟩,out⟩

def Action.value (a : Action) (raw env : Nat → Bool) : Bool :=
  match a with
  | .raw i => raw i
  | .gate _ op l r => op (env l) (env r)
  | .block t => t.eval env (t.anchor raw)

def run (raw : Nat → Bool) (env : Nat → Bool) : List Action → (Nat → Bool)
  | [] => env
  | a :: rest => run raw (fun i => if i = a.out then a.value raw env else env i) rest

theorem eval_ports (t : Group Nat) (env v : Nat → Bool) (a : t.Inputs)
    (agree : ∀ i ∈ ports t, env i = v i) : t.eval env a = t.eval v a := by
  induction t with
  | raw => rfl
  | port i => exact agree i (.head _)
  | gate i op l r hl hr =>
    simp only [Group.eval]
    rw [hl a.1 (fun j hj => agree j (List.mem_append_left _ hj)),
        hr a.2 (fun j hj => agree j (List.mem_append_right _ hj))]

private theorem value_ports (a : Action) (raw env v : Nat → Bool)
    (agree : ∀ i ∈ a.reads, env i = v i) : a.value raw env = a.value raw v := by
  cases a with
  | raw => rfl
  | gate i op l r => simp only [Action.value,agree l (.head _),agree r (.tail _ (.head _))]
  | block t => exact eval_ports t env v _ agree

private theorem run_correct (steps : List Action) (P : Known) (x e : Nat → Bool)
    (ready : safe P steps) (valid : ∀ a ∈ steps, a.value x x = x a.out)
    (input : ∀ i, P i → e i = x i) : ∀ i, after P steps i → run x e steps i = x i := by
  induction steps generalizing P e with
  | nil => exact input
  | cons a rest ih =>
    apply ih (insert P a.out) _ ready.2 (fun b hb => valid b (.tail _ hb))
    intro i h
    rcases h with rfl | h
    · simp only [ite_true]
      exact (value_ports a x e x (fun i hi => input i (ready.1 i hi))).trans (valid a (.head _))
    · by_cases eq : i = a.out
      · subst i
        simp only [ite_true]
        exact (value_ports a x e x (fun i hi => input i (ready.1 i hi))).trans (valid a (.head _))
      · simp only [ite_eq_right eq,input i h]

private theorem core_consistent (t : Group Nat) (x : Nat → Bool) (h : consistent x t) : consistent x (core t) := by
  induction t with
  | raw | port => trivial
  | gate i op l r hl hr =>
    unfold core; split
    · trivial
    · exact ⟨by simpa only [core_wire] using h.1,hl h.2.1,hr h.2.2⟩

private theorem plain_correct (t : Group Nat) (x : Nat → Bool) (h : consistent x t) :
    ∀ a ∈ plain t, a.value x x = x a.out := by
  induction t with
  | raw i => intro a ha; obtain rfl := List.mem_singleton.mp ha; rfl
  | port => intro a ha; contradiction
  | gate i op l r hl hr =>
    intro a ha
    simp only [plain,List.mem_append,List.mem_singleton] at ha
    rcases ha with (al | ar) | rfl
    · exact hl h.2.1 _ al
    · exact hr h.2.2 _ ar
    · exact h.1.symm

private theorem side_correct (t : Group Nat) (x : Nat → Bool) (h : consistent x t) :
    ∀ a ∈ sideActions t, a.value x x = x a.out := by
  induction t with
  | raw | port => intro a ha; contradiction
  | gate i op l r hl hr =>
    unfold sideActions; split
    · exact plain_correct _ _ h
    · exact fun a ha => (List.mem_append.mp ha).elim (hl h.2.1 a) (hr h.2.2 a)

private theorem emit_correct (t : Group Nat) (x : Nat → Bool) (h : consistent x t) :
    ∀ a ∈ emit t, a.value x x = x a.out := by
  unfold emit; split
  · intro a ha
    rcases List.mem_append.mp ha with side | block
    · exact side_correct _ _ h _ side
    · obtain rfl := List.mem_singleton.mp block
      exact local_anchor x (core t) (core_consistent t _ h)
  · exact plain_correct _ _ h

theorem refined_consistent {ι : Type} (as : ι → Nat → Bool) (t : Group Nat) (x : Nat → Bool)
    (ok : consistent x t) : consistent x (Group.cut as t).openTree ∧
      ∀ b ∈ (Group.cut as t).closed, consistent x b := by
  induction t with
  | raw | port => exact ⟨True.intro,by simp [Group.cut]⟩
  | gate i op l r hl hr =>
    obtain ⟨lo,lc⟩ := hl ok.2.1
    obtain ⟨ro,rc⟩ := hr ok.2.2
    have head : x i = op (x (Group.cut as l).openTree.wire) (x (Group.cut as r).openTree.wire) := by
      simpa only [Group.cut_open_wire] using ok.1
    simp only [Group.cut]; split
    · exact ⟨⟨head,lo,ro⟩,fun t ht => (List.mem_append.mp ht).elim (lc t) (rc t)⟩
    · refine ⟨True.intro,?_⟩
      intro b hb
      simp only [List.mem_cons,List.mem_append] at hb
      rcases hb with rfl | rfl | rfl | h | h
      · exact ⟨head,True.intro,True.intro⟩
      · exact lo
      · exact ro
      · exact lc _ h
      · exact rc _ h

theorem all_correct {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w)
    (x : Nat → Bool) (eqs : equations d w Fin.val x) : ∀ a ∈ program as d, a.value x x = x a.out := by
  intro a ha
  obtain ⟨t,ht,ha⟩ := List.mem_flatMap.mp ha
  have con := AnchorFailure.forest_consistent d x eqs t ht
  unfold emitGroup at ha; split at ha
  · have ⟨op,cl⟩ := refined_consistent as t x con
    rcases List.mem_append.mp ha with old | fin
    · obtain ⟨b,hb,mem⟩ := List.mem_flatMap.mp old
      exact emit_correct b x (cl _ (List.mem_reverse.mp hb)) a mem
    · exact emit_correct _ _ op a fin
  · exact plain_correct _ _ con a ha

/-- Executing the emitted actions with their original raw inputs, even
from arbitrary garbage in unallocated registers, reproduces every original
output. The only reads of the raw assignment are raw actions and owned leaves
of blocks. All ordinary and external side-port reads use the program state. -/
theorem physical_replay {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w)
    (x init : Nat → Bool) (eqs : equations d w Fin.val x) :
    (AnchorFailure.outputNames d w Fin.val).map (run x init (program as d)) =
      (d.observe (fun i => x i.val)).2 := by
  obtain ⟨order,outputs⟩ := physical_program_safe as d
  have exec := run_correct (program as d) (fun _ => False) x init order (all_correct as d x eqs)
    (fun _ h => False.elim h)
  rw [AnchorFailure.forest_replay d x x (fun u hu => local_anchor x u (AnchorFailure.forest_consistent d x eqs u hu))]
  exact List.map_congr_left (fun i hi => exec i (outputs i hi))

def Action.weight (r g : Nat → Nat) : Action → Nat
  | .raw i => r i
  | .gate i .. => g i
  | .block t => GroupForest.weight r g t

private theorem plain_weight (t : Group Nat) (r g : Nat → Nat) :
    ((plain t).map (Action.weight r g)).sum = weight r g t := by
  induction t <;> simp_all [plain,Action.weight,weight] <;> omega

private theorem side_weight (t : Group Nat) (r g : Nat → Nat) :
    ((sideActions t).map (Action.weight r g)).sum + weight r g (core t) = weight r g t := by
  induction t with
  | raw | port => simp [core,sideActions,weight]
  | gate i op l u hl hr =>
    simp only [sideActions,core]
    split <;> simp [plain_weight,weight] <;> omega

private theorem emit_weight (t : Group Nat) (r g : Nat → Nat) :
    ((emit t).map (Action.weight r g)).sum = weight r g t := by
  unfold emit; split
  · simpa [Action.weight] using side_weight t r g
  · exact plain_weight t r g

private theorem flat_weight (ts : List (Group Nat)) (f : Group Nat → List Action)
    (c : Action → Nat) (q : Group Nat → Nat) (each : ∀ t, ((f t).map c).sum = q t) :
    ((ts.flatMap f).map c).sum = (ts.map q).sum := by induction ts <;> simp_all

private theorem cut_weight {ι : Type} (as : ι → Nat → Bool) (t : Group Nat) (r g : Nat → Nat) :
    ((Group.cut as t).closed.map (weight r g)).sum + weight r g (Group.cut as t).openTree = weight r g t := by
  induction t with
  | raw | port => simp [Group.cut]
  | gate n op l u hl hr =>
    unfold Group.cut; dsimp only; split <;>
      simp only [weight,List.map_cons,List.sum_cons,List.map_append,List.sum_append_nat] <;> omega

private theorem group_weight {ι : Type} (as : ι → Nat → Bool) (t : Group Nat) (r g : Nat → Nat) :
    ((emitGroup as t).map (Action.weight r g)).sum = weight r g t := by
  unfold emitGroup; split
  · rw [List.map_append,List.sum_append_nat,flat_weight _ _ _ _ (fun a => emit_weight a r g),emit_weight]
    simpa using cut_weight as t r g
  · exact plain_weight t r g

/-- Every original gate and used raw is counted exactly once in the actual
chronological actions. Arbitrary per-ID weights preserve physical ownership
even when an external operand occurs many times. -/
theorem program_weights {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w) (r g : Nat → Nat) :
    ((program as d).map (Action.weight r g)).sum = gateWeight g d w +
      sumFin w (fun i => if 0 < uses d i then r i.val else 0) := by
  exact (flat_weight _ _ _ _ (fun a => group_weight as a r g)).trans (forest_conserves d r g)

def Action.selected : Action → Nat
  | .block t => t.width
  | _ => 0

private theorem core_width (t : Group Nat) : (core t).width = t.width := by
  induction t with
  | raw | port => rfl
  | gate i op l r hl hr =>
    simp only [core]; split
    next h => exact h.symm
    next => simp only [Group.width,hl,hr]

private theorem zero_plain (t : Group Nat) : ((plain t).map Action.selected).sum = 0 := by
  induction t <;> simp_all [plain,Action.selected]

private theorem zero_side (t : Group Nat) : ((sideActions t).map Action.selected).sum = 0 := by
  induction t with
  | raw | port => rfl
  | gate i op l r hl hr => unfold sideActions; split <;> simp [zero_plain,hl,hr]

private theorem emit_selected (t : Group Nat) : ((emit t).map Action.selected).sum =
    if 2 ≤ t.width then t.width else 0 := by
  unfold emit; split <;> simp [Action.selected,zero_side,zero_plain,core_width]

private theorem selected_sum (ts : List (Group Nat)) : Group.selectedWidth ts =
    (ts.map (fun t => if 2 ≤ t.width then t.width else 0)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : 2 ≤ t.width <;> simp [Group.selectedWidth,h] at ih ⊢ <;> omega

private theorem group_selected {ι : Type} (as : ι → Nat → Bool) (t : Group Nat) :
    ((emitGroup as t).map Action.selected).sum =
      if 2 ≤ t.width then Group.selectedWidth (refined as t) else 0 := by
  unfold emitGroup; split
  · rw [List.map_append,List.sum_append_nat,flat_weight _ _ _ _ emit_selected,emit_selected]
    simp [refined,selected_sum,Nat.add_comm]
  · exact zero_plain t

theorem program_selected_width {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w) :
    ((program as d).map Action.selected).sum = Group.selectedWidth ((many d).flatMap (refined as)) := by
  rw [program,flat_weight _ _ _ _ (group_selected as),many]
  generalize forest d = ts
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : 2 ≤ t.width <;> simp [Group.selectedWidth,h] at ih ⊢ <;> omega

end PnpResearch.RefinedSchedule
