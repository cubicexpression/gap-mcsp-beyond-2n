import PnpResearch.SameRawNormalization

namespace PnpResearch.SameRawPorts

open PinMatchingAudit SameRawNormalization PhysicalPinSavings

private def rowPort : Port → Bool
  | .raw _ => true
  | .gate _ => false

private theorem raw_slot (v : Node) (x : Nat) : x ∈ v.raw ↔ v.left=.raw x ∨ v.right=.raw x := by
  cases v with
  | mk i f l r => cases l <;> cases r <;> simp [Node.raw,rows,eq_comm]

private theorem parent_slot (v : Node) (p : Nat) : p ∈ v.pred ↔ v.left=.gate p ∨ v.right=.gate p := by
  cases v with
  | mk i f l r => cases l <;> cases r <;> simp [Node.pred,predecessors,eq_comm]

private def push (env : Fin w → Port) (id : Nat) : Fin (w+1) → Port := Fin.cases (.gate id) env

private def Fresh (env : Fin w → Port) (n : Nat) := ∀ i j, j ≤ n → env i ≠ .gate j

private theorem next_inj {env : Fin w → Port} {n} (inj : Function.Injective env) (fresh : Fresh env (n+1)) :
    Function.Injective (push env (n+1)) := by
  intro i j eq
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · exact False.elim (fresh _ _ (Nat.le_refl _) eq.symm)
  · exact False.elim (fresh _ _ (Nat.le_refl _) eq)
  · exact congrArg Fin.succ (inj eq)

private theorem next_fresh {env : Fin w → Port} {n} (fresh : Fresh env (n+1)) :
    Fresh (push env (n+1)) n := by
  intro i j hj
  cases i using Fin.cases with
  | zero => intro eq; have : n+1=j := Port.gate.inj eq; omega
  | succ i => exact fresh _ _ (by omega)

private theorem ids_below (d : CutSchedule w) (env : Fin w → Port) (v : Node)
    (mem : v ∈ trace d env) : v.id ≤ gates d := by
  induction d with
  | outputs => contradiction
  | gate f l r c tail ih =>
    rcases List.mem_cons.mp mem with rfl | below
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le (ih _ below)

private theorem reader_found (d : CutSchedule w) (env : Fin w → Port) (inj : Function.Injective env)
    (fresh : Fresh env (gates d)) (row src : Fin w) (v : Node) (mem : v ∈ trace d env)
    (nr : env row = .raw x) (ns : env src = .gate g) (rr : x ∈ v.raw) (gg : g ∈ v.pred) :
    Nonempty (Reader row src d) := by
  induction d with
  | outputs => contradiction
  | gate f l r c tail ih =>
    rcases List.mem_cons.mp mem with rfl | below
    · rcases (raw_slot _ _).mp rr with rl | rr <;> rcases (parent_slot _ _).mp gg with gl | gr
      · exact False.elim (Port.noConfusion (rl.symm.trans gl))
      · have ll := inj (rl.trans nr.symm); have r' := inj (gr.trans ns.symm)
        subst l; subst r; exact ⟨.right f c _⟩
      · have ll := inj (gl.trans ns.symm); have r' := inj (rr.trans nr.symm)
        subst l; subst r; exact ⟨.left f c _⟩
      · exact False.elim (Port.noConfusion (rr.symm.trans gr))
    · obtain ⟨loc⟩ := ih (push env (gates tail+1)) (next_inj inj fresh) (next_fresh fresh)
        row.succ src.succ below nr ns
      exact ⟨.later f l r c loc⟩

private theorem conflict_found (d : CutSchedule w) (env : Fin w → Port) (inj : Function.Injective env)
    (fresh : Fresh env (gates d)) (src dst : Node) (hs : src ∈ trace d env) (hd : dst ∈ trace d env)
    (parent : src.id ∈ dst.pred) (x : Nat) (srow : x ∈ src.raw) (drow : x ∈ dst.raw) :
    Nonempty (Location (fun i => rowPort (env i)) d) := by
  induction d with
  | outputs => contradiction
  | gate f l r c tail ih =>
    let next := push env (gates tail+1)
    rcases List.mem_cons.mp hd with rfl | hd
    · have bound := ids_below _ _ _ hs
      rcases (parent_slot _ _).mp parent with bad | bad <;> exact False.elim (fresh _ _ bound bad)
    · rcases List.mem_cons.mp hs with rfl | hs
      · rcases (raw_slot _ _).mp srow with left | right
        · obtain ⟨p⟩ := reader_found tail next (next_inj inj fresh) (next_fresh fresh) l.succ 0 _
            hd left rfl drow parent
          exact ⟨.left l r (by exact congrArg rowPort left) f c p⟩
        · obtain ⟨p⟩ := reader_found tail next (next_inj inj fresh) (next_fresh fresh) r.succ 0 _
            hd right rfl drow parent
          exact ⟨.right r l (by exact congrArg rowPort right) f c p⟩
      · obtain ⟨p⟩ := ih next (next_inj inj fresh) (next_fresh fresh) hs hd
        have eq : (fun i => rowPort (next i)) = extend false (fun i => rowPort (env i)) := by
          funext i; exact Fin.cases rfl (fun _ => rfl) i
        rw [eq] at p
        exact ⟨.later f l r c p⟩

/-- The syntactic no-rewrite normal form implies exactly the separation
required of physical pin incidences, using the actual reverse-ID trace. -/
theorem trace_separated (d : CutSchedule w) (clear : ¬ Nonempty (Location (fun _ => true) d))
    (src dst : Node) (hs : src ∈ trace d (fun i => .raw i.val)) (hd : dst ∈ trace d (fun i => .raw i.val))
    (parent : src.id ∈ dst.pred) : ∀ x ∈ src.raw, x ∉ dst.raw := by
  intro x hsraw hdraw
  apply clear
  exact conflict_found d (fun i => .raw i.val) (fun _ _ h => Fin.ext (Port.raw.inj h))
    (by intro _ _ _ h; contradiction) src dst hs hd parent x hsraw hdraw

open PhysicalPinCredit

def quadratic (v : Node) := v.op false false ^^ v.op false true ^^ v.op true false ^^ v.op true true

/-- The constant row (or column) of an odd-parity two-input truth table.
The row name selects which input port is being pinned. -/
def forcingBit (v : Node) (x : Nat) : Bool :=
  if v.left = .raw x then v.op false false ^^ v.op false true
  else v.op false false ^^ v.op true false

private theorem forces_bit (v : Node) (x : Nat) (occ : x ∈ v.raw) (nonlin : quadratic v = true) :
    v.forces (x, forcingBit v x) := by
  have rows (a b c d : Bool) (h : (a ^^ b ^^ c ^^ d) = true) :
      (if a ^^ b then c=d else a=b) ∧ (if a ^^ c then b=d else a=c) := by
    revert a b c d; decide
  have flags := rows _ _ _ _ nonlin
  by_cases l : v.left = .raw x
  · refine Or.inl ⟨l,v.op (forcingBit v x) false,?_⟩
    intro b; cases b with
    | false => rfl
    | true =>
      cases h : v.op false false ^^ v.op false true <;>
        simp [forcingBit,l,h] at * <;> simp_all
  · have r := ((raw_slot v x).mp occ).resolve_left l
    refine Or.inr ⟨r,v.op false (forcingBit v x),?_⟩
    intro b; cases b with
    | false => rfl
    | true =>
      cases h : v.op false false ^^ v.op true false <;>
        simp [forcingBit,l,h] at * <;> simp_all

def keys (out : Nat) (v : Node) : List Event :=
  if v.id = out then [] else if quadratic v then v.raw.map (fun x => (x,forcingBit v x)) else []

private theorem key_named (out : Nat) (v : Node) (e : Event) (h : e ∈ keys out v) :
    e.1 ∈ v.raw ∧ v.forces e := by
  unfold keys at h; split at h
  next => contradiction
  next =>
    split at h
    next nl =>
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp h
      exact ⟨mem,forces_bit v x mem nl⟩
    next => contradiction

private theorem key_ids (out : Nat) (v : Node) :
    ((keys out v).map Prod.fst).Sublist v.raw := by
  unfold keys; split <;> first | exact List.nil_sublist _ | skip
  split <;> simp [List.map_map,Function.comp_def]

private def atID (ns : List Node) (j : Nat) := ns.find? (fun v => v.id == j)

private theorem at_member (ns : List Node) (unique : (ns.map Node.id).Nodup) (v : Node) (mem : v ∈ ns) :
    atID ns v.id = some v := by
  induction ns with
  | nil => contradiction
  | cons u ns ih =>
    obtain ⟨fresh,dups⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with rfl | mem
    · simp [atID]
    · have ne : u.id ≠ v.id := fun eq => fresh (List.mem_map.mpr ⟨v,mem,eq.symm⟩)
      simpa [atID,ne] using ih dups mem

private def field (ns : List Node) (f : Node → List α) (j : Nat) := ((atID ns j).map f).getD []

private theorem field_known (ns : List Node) (unique : (ns.map Node.id).Nodup) (v : Node) (mem : v ∈ ns)
    (f : Node → List α) : field ns f v.id = f v := by simp [field,at_member ns unique v mem]

private theorem field_mem (ns : List Node) (f : Node → List α) {j : Nat} {a : α} (mem : a ∈ field ns f j) :
    ∃ v ∈ ns, v.id=j ∧ a ∈ f v := by
  unfold field at mem
  cases h : atID ns j with
  | none => simp [h] at mem
  | some v =>
    exact ⟨v,List.mem_of_find?_eq_some h,beq_iff_eq.mp (List.find?_some (p := fun u : Node => u.id == j) h),by simpa [h] using mem⟩

private def bounded (env : Fin m → Port) (w : Nat) := ∀ k x, env k = .raw x → x<w

private theorem clean_nodes (d : CutSchedule m) (env : Fin m → Port) (inj : Function.Injective env)
    (fresh : Fresh env (gates d)) (small : bounded env w) (essential : NormalizeBinaryDAG.Essential d) :
    ∀ v ∈ trace d env, v.raw.Nodup ∧ ∀ x ∈ v.raw, x<w := by
  induction d with
  | outputs => intro _ h; contradiction
  | gate f l r c tail ih =>
    intro v h
    rcases List.mem_cons.mp h with rfl | h
    · have ne : env l ≠ env r := fun eq => essential.1 (inj eq)
      constructor
      · cases hl : env l <;> cases hr : env r <;> simp [Node.raw,rows,hl,hr] at *
        grind
      · intro x hx
        rcases (raw_slot _ _).mp hx with left | right
        · exact small l x left
        · exact small r x right
    · apply ih (push env (gates tail+1)) (next_inj inj fresh) (next_fresh fresh) _ essential.2.2 v h
      intro k x eq
      cases k using Fin.cases with
      | zero => contradiction
      | succ k => exact small k x eq

private theorem quadraticAt (ns : List Node) (v : Node) (mem : v ∈ ns) (unique : (ns.map Node.id).Nodup) :
    (ns.any fun u => (u.id == v.id) && quadratic u) = quadratic v := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hit
    obtain ⟨u,hu,yes⟩ := List.any_eq_true.mp hit
    have ⟨id,hq⟩ := Bool.and_eq_true_iff.mp yes
    have same := at_member ns unique u hu
    rw [beq_iff_eq.mp id,at_member ns unique v mem] at same
    exact (Option.some.inj same) ▸ hq
  · intro h; exact List.any_eq_true.mpr ⟨v,mem,by simp [h]⟩

/-- Build every field of the incidence from the original physical trace.
Missing IDs have empty fields. Exactly one event is retained per nonlinear
raw operand, except at the supplied excluded physical gate. -/
def incidence (d : CutSchedule w) (out : Nat) (essential : NormalizeBinaryDAG.Essential d)
    (clear : ¬ Nonempty (Location (fun _ => true) d)) : Incidence := by
  let ns := trace d (fun i => .raw i.val)
  have unique : (ns.map Node.id).Nodup := ids_distinct d
  have clean := clean_nodes d (fun i => .raw i.val) (fun _ _ h => Fin.ext (Port.raw.inj h))
    (by intro _ _ _ h; contradiction) (w := w) (fun i x eq => (Port.raw.inj eq) ▸ i.isLt) essential
  refine ⟨w,field ns Node.raw,field ns Node.pred,field ns (keys out),?_,?_,?_,?_,?_,?_⟩
  · intro g
    cases h : atID ns g with
    | none => simp [field,h]
    | some v =>
      simp only [field,h,Option.map_some,Option.getD_some]
      cases v with
      | mk i f l r => cases l <;> cases r <;> simp [Node.raw,Node.pred,rows,predecessors]
  · intro g x h
    obtain ⟨v,mem,_,yes⟩ := field_mem _ _ h
    exact (clean v mem).2 x yes
  · intro g
    cases h : atID ns g with
    | none => simp [field,h]
    | some v => simpa only [field,h,Option.map_some,Option.getD_some] using (clean v (List.mem_of_find?_eq_some h)).1
  · intro g x h
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨v,hv,rfl,he⟩ := field_mem _ _ mem
    rw [field_known ns unique v hv]
    exact (key_named out v e he).1
  · intro g
    cases h : atID ns g with
    | none => simp [field,h]
    | some v =>
      simpa only [field,h,Option.map_some,Option.getD_some] using
        (clean v (List.mem_of_find?_eq_some h)).1.sublist (key_ids out v)
  · intro g p hp x hx hbad
    obtain ⟨dst,hd,rfl,pred⟩ := field_mem _ _ hp
    obtain ⟨src,hs,rfl,raw⟩ := field_mem _ _ hx
    rw [field_known ns unique dst hd] at hbad
    exact trace_separated d clear src dst hs hd pred x raw hbad

theorem incidence_spec (d : CutSchedule w) (out : Nat) (essential : NormalizeBinaryDAG.Essential d)
    (clear : ¬ Nonempty (Location (fun _ => true) d)) :
    let net := incidence d out essential clear
    Fits net (trace d (fun i => .raw i.val)) ∧
    (∀ g i,i ∈ net.pred g → g ∈ gateIDs d) ∧
    (∀ g ∈ gateIDs d, (net.keys g).length =
      (if g=out then 0 else if nonlinearAt d g then (net.raw g).length else 0)) := by
  let ns := trace d (fun i => .raw i.val)
  have unique : (ns.map Node.id).Nodup := ids_distinct d
  constructor
  · intro v hv
    change (field ns Node.raw v.id).Perm _ ∧ (field ns Node.pred v.id).Perm _ ∧
      ∀ e ∈ field ns (keys out) v.id, v.forces e
    simp only [field_known ns unique v hv]
    exact ⟨.refl _,.refl _,fun e h => (key_named out v e h).2⟩
  constructor
  · intro g i h
    obtain ⟨v,m,rfl,_⟩ := field_mem ns Node.pred h
    exact List.mem_map.mpr ⟨v,m,rfl⟩
  · intro g h
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp h
    change (field ns (keys out) v.id).length =
      (if v.id=out then 0 else if ns.any (fun u => (u.id == v.id) && quadratic u) then (field ns Node.raw v.id).length else 0)
    rw [field_known ns unique v m,field_known ns unique v m,quadraticAt ns v m unique]
    unfold keys; split <;> first | rfl | skip
    split <;> simp

private def node (tail : CutSchedule (w+1)) (env : Fin w → Port) (f : Bool → Bool → Bool) (l r : Fin w) : Node :=
  ⟨gates tail+1,f,env l,env r⟩

private inductive View (out : Nat) (e : Event) : {w : Nat} → Fin w → (Fin w → Port) →
    CutSchedule w → MarkedDAG w → Prop where
  | output (i : Fin w) : View out e row env (.outputs [i]) (.output i)
  | gate (f : Bool → Bool → Bool) (l r : Fin w) (cut : Bool) {tail a}
      (plain : e ∉ keys out (node tail env f l r))
      (rest : View out e row.succ (push env (gates tail+1)) tail a) :
      View out e row env (.gate f l r cut tail) (.gate f l r a)
  | left (f : Bool → Bool → Bool) (r : Fin w) (cut : Bool) {tail a} (s c : Bool)
      (marked : e ∈ keys out (node tail env f row r))
      (form : ∀ x y, f x y = if x=e.2 then c else y ^^ s)
      (rest : View out e row.succ (push env (gates tail+1)) tail a) :
      View out e row env (.gate f row r cut tail) (.source r s c a)
  | right (f : Bool → Bool → Bool) (l : Fin w) (cut : Bool) {tail a} (s c : Bool)
      (marked : e ∈ keys out (node tail env f l row))
      (form : ∀ x y, f y x = if x=e.2 then c else y ^^ s)
      (rest : View out e row.succ (push env (gates tail+1)) tail a) :
      View out e row env (.gate f l row cut tail) (.source l s c a)

private theorem cold_form (f : Bool → Bool → Bool) (b c : Bool)
    (odd : (f false false ^^ f false true ^^ f true false ^^ f true true) = true)
    (cold : ∀ y,f b y=c) : ∃ s, ∀ x y, f x y = if x=b then c else y ^^ s := by
  refine ⟨f (!b) false,?_⟩
  have pair := And.intro (cold false) (cold true)
  intro x y
  cases b <;> cases x <;> cases y <;> cases h₁ : f false false <;>
    cases h₂ : f false true <;> cases h₃ : f true false <;> cases h₄ : f true true <;> simp_all

private theorem key_odd (out : Nat) (v : Node) (e : Event) (h : e ∈ keys out v) :
    quadratic v=true ∧ v.id ≠ out := by
  unfold keys at h; split at h
  · contradiction
  next neq => split at h <;> first | exact ⟨by assumption,neq⟩ | contradiction

private theorem view_exists (d : CutSchedule w) (out : Nat) (e : Event) (row : Fin w) (env : Fin w → Port)
    (one : GroupForest.selectors d=1) (nr : env row = .raw e.1) (inj : Function.Injective env)
    (fresh : Fresh env (gates d)) : ∃ a, View out e row env d a := by
  induction d with
  | outputs ls =>
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp one
    exact ⟨_,.output i⟩
  | gate f l r cut tail ih =>
    obtain ⟨a,rest⟩ := ih row.succ (push env (gates tail+1)) one nr (next_inj inj fresh) (next_fresh fresh)
    let v := node tail env f l r
    by_cases key : e ∈ keys out v
    · have odd := (key_odd _ _ _ key).1
      rcases (key_named _ _ _ key).2 with ⟨lr,c,cold⟩ | ⟨rr,c,cold⟩
      · have li := inj (lr.trans nr.symm)
        subst l
        obtain ⟨sign,form⟩ := cold_form f e.2 c odd cold
        exact ⟨_,.left f r cut sign c key form rest⟩
      · have ri := inj (rr.trans nr.symm)
        subst r
        have swapped : (f false false ^^ f true false ^^ f false true ^^ f true true)=true := by
          change (f false false ^^ f false true ^^ f true false ^^ f true true)=true at odd
          simpa only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm] using odd
        obtain ⟨sign,form⟩ := cold_form (fun x y => f y x) e.2 c swapped cold
        exact ⟨_,.right f l cut sign c key form rest⟩
    · exact ⟨_,.gate f l r cut key rest⟩

private theorem View.size {row : Fin w} (v : View out e row env d a) : a.size = gates d := by
  induction v <;> simp_all [MarkedDAG.size,gates]

private theorem View.eval {row : Fin w} (v : View out e row env d a) (x : Assignment w) :
    [a.eval (x row == e.2) x] = (d.observe x).2 := by
  induction v with
  | output => rfl
  | gate f l r cut _ _ ih => cases cut <;> exact ih (extend (f (x l) (x r)) x)
  | @left _ env row f r cut _ _ s c _ form _ ih =>
    have ok := ih (extend (f (x row) (x r)) x)
    cases cut <;> simp only [CutSchedule.observe,MarkedDAG.eval,extend,Fin.cases_succ,form,
      beq_iff_eq,Bool.false_eq_true,ite_false,ite_true] at ok ⊢ <;> exact ok
  | @right _ env row f l cut _ _ s c _ form _ ih =>
    have ok := ih (extend (f (x l) (x row)) x)
    cases cut <;> simp only [CutSchedule.observe,MarkedDAG.eval,extend,Fin.cases_succ,form,
      beq_iff_eq,Bool.false_eq_true,ite_false,ite_true] at ok ⊢ <;> exact ok

private theorem View.eligible {row : Fin w} (v : View out e row env d a) (j : Nat) :
    j ∈ a.eligible ↔ ∃ n ∈ trace d env,n.id=j ∧ e ∈ keys out n := by
  induction v with
  | output => simp [MarkedDAG.eligible,trace]
  | gate _ _ _ _ no _ ih =>
    simp only [MarkedDAG.eligible,trace,List.mem_cons,exists_eq_or_imp]
    constructor
    · exact fun h => Or.inr (ih.mp h)
    · rintro (⟨_,bad⟩|h)
      · exact False.elim (no bad)
      · exact ih.mpr h
  | left f r cut s c key _ rest ih | right f r cut s c key _ rest ih =>
    simp only [MarkedDAG.eligible,trace,List.mem_cons,exists_eq_or_imp,rest.size]
    constructor
    · rintro (eq | h)
      · exact Or.inl ⟨eq.symm,key⟩
      · exact Or.inr (ih.mp h)
    · rintro (⟨eq,_⟩ | h)
      · exact Or.inl eq.symm
      · exact Or.inr (ih.mpr h)

def selectorsAt (d : CutSchedule w) (env : Fin w → Port) : List Port :=
  match d with
  | .outputs xs => xs.map env
  | .gate _ _ _ _ rest => selectorsAt rest (push env (gates rest+1))

private theorem selector_arity (d : CutSchedule w) (env : Fin w → Port) :
    (selectorsAt d env).length = GroupForest.selectors d := by
  induction d with
  | outputs => simp [selectorsAt,GroupForest.selectors]
  | gate _ _ _ _ _ ih => exact ih _

private def Reaches (ns : List Node) (sel : List Port) (i j : Nat) :=
  if j=0 then Port.gate i ∈ sel else ∃ v ∈ ns,v.id=j ∧ i ∈ v.pred

private theorem Reaches.more {ns : List Node} {sel : List Port} {i j : Nat} (h : Reaches ns sel i j)
    (v : Node) : Reaches (v::ns) sel i j := by
  unfold Reaches at *; split at h
  next eq => simpa [eq] using h
  next ne => obtain ⟨u,mem,eq,par⟩ := h; rw [ite_eq_right ne]; exact ⟨u,.tail _ mem,eq,par⟩

private def Names {w} (tags : Fin w → Bool) (env : Fin w → Port) (src : Nat) :=
  ∀ k,tags k = true → env k = .gate src

private theorem names_push {w id i} {tags : Fin w → Bool} {env : Fin w → Port}
    (tr : Names tags env i) (b : Bool) (head : b=true → id=i) :
    Names (extend b tags) (push env id) i := fun k => Fin.cases (fun h => congrArg Port.gate (head h)) tr k

private theorem View.hit {row : Fin w} (view : View out e row env d a) (i j : Nat)
    (tags : Fin w → Bool) (name : Names tags env i) (hit : a.hit (· == i) tags j = true) :
    Reaches (trace d env) (selectorsAt d env) i j := by
  induction view with
  | output k =>
    have ⟨zero,kt⟩ := Bool.and_eq_true_iff.mp hit
    have zj : j=0 := beq_iff_eq.mp zero
    simp [Reaches,zj,selectorsAt,name k kt]
  | @gate w env row f l r cut tail a _ rest ih =>
    by_cases eq : j=a.size+1
    · have gateName : gates tail+1=j := by rw [eq,rest.size]
      have arcs : tags l || tags r = true := by simpa [MarkedDAG.hit,eq] using hit
      have nz : j≠0 := by omega
      change Reaches (node tail env f l r :: _) _ i j
      unfold Reaches; rw [ite_eq_right nz]
      refine ⟨_,.head _,gateName,(parent_slot _ _).mpr ?_⟩
      rcases Bool.or_eq_true_iff.mp arcs with z | z
      · exact Or.inl (name l z)
      · exact Or.inr (name r z)
    · have t := ih (extend false tags) (names_push name false (fun h => by contradiction))
        (by simpa only [MarkedDAG.hit,ite_eq_right eq] using hit)
      exact t.more _
  | @left w env row f r cut tail a s c _ _ rest ih =>
    by_cases eq : j=a.size+1
    · have gateName : gates tail+1=j := by rw [eq,rest.size]
      have rt : tags r=true := by simpa [MarkedDAG.hit,eq] using hit
      have nz : j≠0 := by omega
      change Reaches (node tail env f row r :: _) _ i j
      unfold Reaches; rw [ite_eq_right nz]
      exact ⟨_,.head _,gateName,(parent_slot _ _).mpr (Or.inr (name r rt))⟩
    · have t := ih (extend (a.size+1 == i) tags) (names_push name _ (fun h => rest.size ▸ beq_iff_eq.mp h))
        (by simpa only [MarkedDAG.hit,ite_eq_right eq] using hit)
      exact t.more _
  | @right w env row f l cut tail a s c _ _ rest ih =>
    by_cases eq : j=a.size+1
    · have gateName : gates tail+1=j := by rw [eq,rest.size]
      have lt : tags l=true := by simpa [MarkedDAG.hit,eq] using hit
      have nz : j≠0 := by omega
      change Reaches (node tail env f l row :: _) _ i j
      unfold Reaches; rw [ite_eq_right nz]
      exact ⟨_,.head _,gateName,(parent_slot _ _).mpr (Or.inl (name l lt))⟩
    · have t := ih (extend (a.size+1 == i) tags) (names_push name _ (fun h => rest.size ▸ beq_iff_eq.mp h))
        (by simpa only [MarkedDAG.hit,ite_eq_right eq] using hit)
      exact t.more _

def excludedGate : Port → Nat
  | .gate g => g
  | .raw _ => 0

/-- The representative assignment and all forcing-group annotations arise
from the one physical schedule. The sole final selector can name a raw row. -/
theorem selected_assignment (d : CutSchedule w) (essential : NormalizeBinaryDAG.Essential d)
    (clear : ¬ Nonempty (Location (fun _ => true) d)) (min : Minimum d) (one : GroupForest.selectors d=1) :
    ∃ sel : Port, selectorsAt d (fun i => .raw i.val) = [sel] ∧
      ∃ a : PhysicalPinCredit.Assignment (incidence d (excludedGate sel) essential clear),
        a.origins = (incidence d (excludedGate sel) essential clear).origins (gateIDs d) ∧
        ∀ o ∈ a.origins, a.send o ∈ gateIDs d := by
  classical
  let env : Fin w → Port := fun i => .raw i.val
  let ns := trace d env
  obtain ⟨sel,atEnd⟩ := List.length_eq_one_iff.mp ((selector_arity d env).trans one)
  let out := excludedGate sel
  let net := incidence d out essential clear
  have spec := incidence_spec d out essential clear
  have pos : 0 < w := by
    cases d with
    | outputs xs => obtain ⟨x,_⟩ := List.length_eq_one_iff.mp one; have := x.isLt; omega
    | gate _ l _ _ _ => have := l.isLt; omega
  let row (e : Event) : Fin w := if h : e.1 < w then ⟨e.1,h⟩ else ⟨0,pos⟩
  let named (e : Event) : Event := ((row e).val,e.2)
  have choose (e : Event) := view_exists d out (named e) (row e) env one rfl
    (fun _ _ h => Fin.ext (Port.raw.inj h)) (by intro _ _ _ h; contradiction)
  let views (e : Event) := (choose e).choose
  have cert (e : Event) : View out (named e) (row e) env d (views e) := (choose e).choose_spec
  have sz e : gates ((views e).physical (row e) e.2) = gates d :=
    (physical_size ..).trans (cert e).size
  have same e x : (((views e).physical (row e) e.2).observe x).2 = (d.observe x).2 :=
    (physical_eval ..).trans ((cert e).eval x)
  have elig (o : Origin) (hp : o ∈ net.origins (gateIDs d)) : o.1 ∈ (views o.2).eligible := by
    obtain ⟨g,hg,inside⟩ := List.mem_flatMap.mp hp
    obtain ⟨ev,he,rfl⟩ := List.mem_map.mp inside
    obtain ⟨v,mem,id,key⟩ := field_mem ns (keys out) he
    have within := net.rawRange g ev.1 (net.keyRows g (List.mem_map.mpr ⟨ev,he,rfl⟩))
    change ev.1<w at within
    have evsame : named ev = ev := Prod.ext (by simp [named,row,within]) rfl
    apply ((cert ev).eligible g).mpr
    exact ⟨v,mem,id,by rw [evsame]; exact key⟩
  have noOutput (e : Event) (i : Nat) (source : i ∈ (views e).eligible) : (views e).edge i 0=false := by
    obtain ⟨v,_,id,yes⟩ := ((cert e).eligible i).mp source
    have ne := (key_odd _ _ _ yes).2
    cases arc : (views e).edge i 0 with
    | false => rfl
    | true =>
      have link := (cert e).hit i 0 (fun _ => false) (fun _ h => by contradiction) arc
      have member : Port.gate i ∈ [sel] := atEnd ▸ (show Port.gate i ∈ selectorsAt d env from link)
      obtain rfl := List.mem_singleton.mp member
      exact False.elim (ne id)
  have arcs (e : Event) (i j : Nat) (_ : i ∈ (views e).eligible) (pos : 0<j) (arc : (views e).edge i j=true) :
      i ∈ net.pred j := by
    have link := (cert e).hit i j (fun _ => false) (fun _ h => by contradiction) arc
    have nz : j≠0 := by omega
    rw [Reaches,ite_eq_right nz] at link
    obtain ⟨v,mem,rfl,par⟩ := link
    exact ((spec.1 v mem).2.1.mem_iff).mpr par
  let assignment := PhysicalPinCredit.Assignment.fromMinimalGroups net (gateIDs d) (ids_distinct d) d min
    views row sz same elig noOutput arcs
  exact ⟨sel,atEnd,assignment,rfl,fun o h => spec.2.1 _ _ (assignment.physical o h)⟩

/-- The raw-port names of the original gate with this physical ID. -/
def rawInputs (d : CutSchedule w) (g : Nat) := field (trace d (fun i => .raw i.val)) Node.raw g

/-- Finite, scaled version of (2). The incidence counts refer directly
to the physical circuit; the witness gives an actual restricted circuit
on the free rows of *every* mask and its full Boolean output. -/
def PinBound (d : CutSchedule w) (trials : List Mask) (pinLow bothPin fireLow bothFire : Nat) : Prop :=
  let gs := gateIDs d
  let G := gs.countP (fun g => nonlinearAt d g && !(rawInputs d g).isEmpty)
  let Q := gs.countP (fun g => nonlinearAt d g && ((rawInputs d g).length == 2))
  ∃ c : (z : Mask) → PhysicalPinReduction.Residual (freeRows w z).length,
    (∀ z x, (c z).eval x = (d.observe (fun i => (inputAt z i).value x)).2) ∧
    total trials (fun z => (c z).size) + total gs (fun g => (rawInputs d g).length)*pinLow +
      (G+Q-2)*fireLow ≤ trials.length*gates d +
      gs.countP (fun g => (rawInputs d g).length == 2)*bothPin + gates d*(6*bothFire)

theorem restriction_sizes (d : CutSchedule w) (essential : NormalizeBinaryDAG.Essential d)
    (clear : ¬ Nonempty (Location (fun _ => true) d)) (min : Minimum d) (one : GroupForest.selectors d=1)
    (trials : List Mask) (law : Frequencies w trials pinLow bothPin fireLow bothFire) :
    PinBound d trials pinLow bothPin fireLow bothFire := by
  obtain ⟨sel,_,a,complete,within⟩ := selected_assignment d essential clear min one
  have spec := incidence_spec d (excludedGate sel) essential clear
  exact PhysicalPinSavings.inequality_two a d spec.1 within complete (excludedGate sel) spec.2.2 trials law

/-- A trimmed minimum signed B₂ parent admits one equivalent essential
parent for which (2) holds for every supplied empirical mask library.
The parent is chosen before the trials. The score measuring varying
gates on any given menu is preserved by equality of all gate values. -/
theorem normalize_pin_bound (d : CutSchedule w) (min : SignedMinimum d) (trim : Trimmed d)
    (one : GroupForest.selectors d=1) :
    ∃ e : CutSchedule w, NormalizeBinaryDAG.Essential e ∧ SignedMinimum e ∧ Trimmed e ∧
      gates e = gates d ∧ excess e ≤ excess d ∧
      (∀ x, e.observe x = d.observe x ∧ values e x = values d x) ∧
      ∀ trials pinLow bothPin fireLow bothFire, Frequencies w trials pinLow bothPin fireLow bothFire →
        PinBound e trials pinLow bothPin fireLow bothFire := by
  obtain ⟨e,clear,essential,emin,tr,size,charge,same⟩ := normalize_essential d min trim
  have arity {m} (c : CutSchedule m) (z : PnpResearch.Assignment m) :
      (c.observe z).2.length = GroupForest.selectors c := by
    induction c with
    | outputs => simp [CutSchedule.observe,GroupForest.selectors]
    | gate _ _ _ cut _ ih => cases cut <;> exact ih _
  have output : GroupForest.selectors e = 1 := by
    let x : PnpResearch.Assignment w := fun _ => false
    rw [← arity e x,(same x).1,arity,one]
  exact ⟨e,essential,emin,tr,size,charge,same,fun trials _ _ _ _ law =>
    restriction_sizes e essential clear (minimum_of_signed emin) output trials law⟩

end PnpResearch.SameRawPorts
