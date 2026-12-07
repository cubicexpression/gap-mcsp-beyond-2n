import PnpResearch.RefinedScheduleAudit
import PnpResearch.NormalizeBinaryDAG

namespace PnpResearch.ProjectionBinding

open PrivateProjection GroupForest RefinedSchedule

def clean : Group ν → Prop
  | .raw _ | .port _ => True
  | .gate _ _ l r => 0 < l.width+r.width ∧ clean l ∧ clean r

private theorem core_width' (t : Group Nat) : (core t).width = t.width := by
  induction t with
  | raw | port => rfl
  | gate i op l r hl hr =>
    simp only [core]; split
    next h => exact h.symm
    next => simp only [Group.width,hl,hr]

private theorem core_clean (t : Group Nat) : clean (core t) := by
  induction t with
  | raw | port => trivial
  | gate i op l r hl hr =>
    unfold core; split
    · trivial
    next h => exact ⟨by rw [core_width',core_width']; omega,hl,hr⟩

private theorem core_normal (t : Group Nat) (h : t.normalized) : (core t).normalized := by
  induction t with
  | raw | port => trivial
  | gate i op l r hl hr =>
    unfold core; split
    · trivial
    · exact ⟨hl h.1,hr h.2.1,h.2.2⟩

private theorem empty_unique (t : Group ν) (zero : t.width = 0) (a b : t.Inputs) : a = b := by
  induction t with
  | raw => simp [Group.width] at zero
  | port => rfl
  | gate i op l r hl hr =>
    change l.width+r.width = 0 at zero
    exact Prod.ext (hl (by omega) a.1 b.1) (hr (by omega) a.2 b.2)

private structure CoreRepresentation (u t : Group Nat) where
  pack : u.Inputs → t.Inputs
  unpack : t.Inputs → u.Inputs
  left : ∀ z, unpack (pack z) = z
  right : ∀ z, pack (unpack z) = z
  raw : ∀ z, pack (u.anchor z) = t.anchor z
  correct : ∀ x, consistent x u → ∀ z, t.eval x (pack z) = u.eval x z

private theorem core_rep (u : Group Nat) : Nonempty (CoreRepresentation u (core u)) := by
  induction u with
  | raw | port => exact ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩
  | gate i op l r il ir =>
    unfold core; split
    next none =>
      let u := Group.gate i op l r
      refine ⟨fun _ => (),fun _ => u.anchor (fun _ => false),?_,fun _ => rfl,fun _ => rfl,?_⟩
      · exact fun z => empty_unique u none _ z
      · intro x con a
        exact (local_anchor x u con).symm.trans (congrArg (u.eval x) (empty_unique u none _ a))
    next _ =>
      obtain ⟨L⟩ := il
      obtain ⟨R⟩ := ir
      refine ⟨fun z => (L.pack z.1,R.pack z.2),fun z => (L.unpack z.1,R.unpack z.2),
        fun z => Prod.ext (L.left _) (R.left _),fun z => Prod.ext (L.right _) (R.right _),
        fun z => Prod.ext (L.raw _) (R.raw _),?_⟩
      intro x con z
      simp only [Group.eval,L.correct x con.2.1,R.correct x con.2.2]

private theorem core_good {ι : Type} (as : ι → Nat → Bool) (u : Group Nat) (one : u.good as)
    (realized : ∀ i, consistent (as i) u) : (core u).good as := by
  obtain ⟨rep⟩ := core_rep u
  intro i z eq
  have raw := rep.raw (as i)
  have ex (v) := rep.correct (as i) (realized i) v
  have oe : u.eval (as i) (rep.unpack z) = u.eval (as i) (u.anchor (as i)) := by
    rw [← ex,rep.right,← ex,raw]
    exact eq
  exact (rep.right z).symm.trans ((congrArg rep.pack (one i _ oe)).trans raw)

def admissible {ι : Type} (as : ι → Nat → Bool) : Action → Prop
  | .raw _ => True
  | .gate _ op _ _ => ∃ g : SignedPathGate, ∀ a b, g.eval a b = op a b
  | .block t => 2 ≤ t.width ∧ t.normalized ∧ clean t ∧ t.good as

private theorem essential_eval (g : SignedPathGate) :
    (∃ b, g.eval false b ≠ g.eval true b) ∧ ∃ a, g.eval a false ≠ g.eval a true := by
  cases g with
  | xorGate sign => cases sign <;> decide
  | andGate l r o => cases l <;> cases r <;> cases o <;> decide

private theorem compile_normal (d : CutSchedule w) (id : Nat) (env : Fin w → Group Nat)
    (norm : NormalizeBinaryDAG.Essential d) (old : ∀ i, (env i).normalized) :
    ∀ t ∈ compile d id env, t.normalized := by
  induction d generalizing id with
  | outputs outs =>
    intro t ht; obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht; exact old i
  | gate op l r c d ih =>
    obtain ⟨_,⟨g,eq⟩,later⟩ := norm
    have both := essential_eval g
    simp only [eq] at both
    have atNode : (Group.gate id op (env l) (env r)).normalized := ⟨old l,old r,both⟩
    simp only [compile]; split
    · exact ih (id+1) _ later (fun i => Fin.cases atNode old i)
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | h
      · exact atNode
      · exact ih (id+1) _ later (fun i => Fin.cases True.intro old i) _ h

private theorem forest_normal (d : CutSchedule w) (norm : NormalizeBinaryDAG.Essential d) :
    ∀ t ∈ forest d, t.normalized := by
  intro t ht
  rcases List.mem_append.mp ht with raw | comp
  · obtain ⟨ls,hl,ht⟩ := List.mem_flatten.mp raw
    have mem {w : Nat} (f : Fin w → List (Group Nat)) {ls} (h : ls ∈ raws w f) : ∃ i,f i = ls := by
      induction w with
      | zero => contradiction
      | succ n ih =>
        rcases List.mem_cons.mp h with he | he
        · exact ⟨0,he.symm⟩
        · obtain ⟨i,rfl⟩ := ih _ he; exact ⟨i.succ,rfl⟩
    obtain ⟨i,rfl⟩ := mem _ hl
    split at ht
    · obtain rfl := List.mem_singleton.mp ht; trivial
    · contradiction
  · exact compile_normal d w (inputTrees d) norm (fun i => by unfold inputTrees; split <;> trivial) _ comp

private theorem cut_normal {ι : Type} (as : ι → Nat → Bool) (t : Group Nat) (norm : t.normalized) :
    (Group.cut as t).openTree.normalized ∧ ∀ v ∈ (Group.cut as t).closed, v.normalized := by
  induction t with
  | raw | port => exact ⟨True.intro,by simp [Group.cut]⟩
  | gate i op l r hl hr =>
    obtain ⟨ll,lc⟩ := hl norm.1
    obtain ⟨rr,rc⟩ := hr norm.2.1
    let arms := norm.2.2
    simp only [Group.cut]; split
    · exact ⟨⟨ll,rr,arms⟩,fun u h => (List.mem_append.mp h).elim (lc u) (rc u)⟩
    · refine ⟨True.intro,?_⟩
      intro u h; simp only [List.mem_cons,List.mem_append] at h
      rcases h with rfl | rfl | rfl | h | h
      · exact ⟨True.intro,True.intro,arms⟩
      · exact ll
      · exact rr
      · exact lc _ h
      · exact rc _ h

private theorem plain_ok {ι : Type} (as : ι → Nat → Bool) (t : Group Nat) (norm : t.normalized) :
    ∀ a ∈ plain t, admissible as a := by
  induction t with
  | raw => intro a ha; obtain rfl := List.mem_singleton.mp ha; trivial
  | port => intro a ha; contradiction
  | gate i op l r hl hr =>
    intro a ha; simp only [plain,List.mem_append,List.mem_singleton] at ha
    rcases ha with (la | ra) | rfl
    · exact hl norm.1 _ la
    · exact hr norm.2.1 _ ra
    · exact SignedPathGate.exists_for_essential op norm.2.2.1 norm.2.2.2

private theorem side_ok {ι : Type} (as : ι → Nat → Bool) (t : Group Nat) (norm : t.normalized) :
    ∀ a ∈ sideActions t, admissible as a := by
  induction t with
  | raw | port => intro a h; contradiction
  | gate i op l r hl hr =>
    unfold sideActions; split
    · exact plain_ok as _ norm
    · exact fun a ha => (List.mem_append.mp ha).elim (hl norm.1 a) (hr norm.2.1 a)

private theorem emit_ok {ι : Type} (as : ι → Nat → Bool) (t : Group Nat) (norm : t.normalized)
    (one : t.good as) (con : ∀ i, consistent (as i) t) : ∀ a ∈ emit t, admissible as a := by
  unfold emit; split
  next multi =>
    intro a h
    rcases List.mem_append.mp h with h | h
    · exact side_ok as t norm _ h
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨core_width' t ▸ multi,core_normal t norm,core_clean t,core_good as t one con⟩
  · exact plain_ok as _ norm

theorem physical_admissible {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w)
    (norm : NormalizeBinaryDAG.Essential d) (traces : ∀ i, equations d w Fin.val (as i)) :
    ∀ a ∈ program as d, admissible as a := by
  intro a ha
  obtain ⟨t,ht,ha⟩ := List.mem_flatMap.mp ha
  have nt := forest_normal d norm t ht
  have cutN := cut_normal as t nt
  have cutG := Group.cut_good as t
  have cutC i := RefinedSchedule.refined_consistent as t (as i) (AnchorFailure.forest_consistent d _ (traces i) t ht)
  unfold emitGroup at ha; split at ha
  · rcases List.mem_append.mp ha with early | last
    · obtain ⟨u,hu,ha⟩ := List.mem_flatMap.mp early
      have member := List.mem_reverse.mp hu
      exact emit_ok as u (cutN.2 _ member) (cutG.2 _ member) (fun i => (cutC i).2 _ member) _ ha
    · exact emit_ok as _ cutN.1 cutG.1 (fun i => (cutC i).1) _ last
  · exact plain_ok as _ nt _ ha

def put (bank : Nat → Fin k) (id : Nat) (slot : Fin k) : Nat → Fin k :=
  fun j => if j = id then slot else bank j

def push (bank : Nat → Fin k) (id : Nat) : Nat → Fin (k+1) :=
  put (fun j => (bank j).succ) id 0

/-- A private block owns its domain inputs. An ordinary gate and a block
allocate one additional value slot. A raw-name action just binds a known
input register. These are exactly the three actions in the named program. -/
inductive Binds (output : Nat) : {k : Nat} → List Action → (Nat → Fin k) → (Nat → Fin k) →
    Schedule k → Prop where
  | done {bank rawSlot : Nat → Fin k} : Binds output [] bank rawSlot (.output (bank output) false)
  | raw {bank rawSlot : Nat → Fin k} {id tail s}
      (later : Binds output tail (put bank id (rawSlot id)) rawSlot s) :
      Binds output (.raw id :: tail) bank rawSlot s
  | gate {bank rawSlot : Nat → Fin k} {id op l r tail s} (g : SignedPathGate)
      (eq : ∀ a b, g.eval a b = op a b)
      (later : Binds output tail (push bank id) (fun j => (rawSlot j).succ) s) :
      Binds output (.gate id op l r :: tail) bank rawSlot (.gate g (bank l) (bank r) s)
  | block {bank rawSlot : Nat → Fin k} {u : Group Nat} {p : Piece k} {tail s}
      (shape : Group.Spine (u.rename bank) p.tree)
      (later : Binds output tail (push bank u.wire) (fun j => (rawSlot j).succ) s) :
      Binds output (.block u :: tail) bank rawSlot (.block p s)

private theorem rename_clean (u : Group Nat) (bank : Nat → Fin k) (h : clean u) : clean (u.rename bank) := by
  induction u with
  | raw | port => trivial
  | gate i op l r hl hr =>
    have a := (l.rename_counts bank (fun _ => false)).2.1
    have b := (r.rename_counts bank (fun _ => false)).2.1
    exact ⟨by simpa only [a,b] using h.1,hl h.2.1,hr h.2.2⟩

private theorem clean_cal (u : Group ν) (x : ν → Bool) (h : clean u) : u.calibrated x := by
  induction u with
  | raw | port => trivial
  | gate i op l r hl hr =>
    exact ⟨hl h.2.1,hr h.2.2,fun eq => False.elim (by have := h.1; omega)⟩

private theorem rename_varies {ι : Type} (u : Group ν) (f : ν → μ) (raw : ι → u.Inputs)
    (h : u.varying raw) : (u.rename f).varying (fun i => u.packNames f (raw i)) := by
  induction u with
  | raw | port => exact h
  | gate j op l r hl hr => exact ⟨hl _ h.1,hr _ h.2⟩

private def Tracks {ι : Type} (P : Known) (bank : Nat → Fin k) (env : ι → Assignment k)
    (as : ι → Nat → Bool) := ∀ i j, P j → env i (bank j) = as i j

private theorem track_push {ι : Type} {P : Known} {bank : Nat → Fin k} {env : ι → Assignment k}
    {as : ι → Nat → Bool} (old : Tracks P bank env as) (id : Nat) :
    Tracks (insert P id) (push bank id) (fun i => extend (as i id) (env i)) as := by
  intro i j hj
  by_cases eq : j = id
  · subst j; simp [push,put,extend]
  · simp only [push,put,ite_eq_right eq]
    exact old i j (hj.resolve_left eq)

private theorem make_block {ι : Type} (as : ι → Nat → Bool) (witness : ι) (u : Group Nat)
    (ok : admissible as (.block u)) (P : Known) (bank : Nat → Fin k) (env : ι → Assignment k)
    (track : Tracks P bank env as) (known : ∀ n ∈ ports u, P n)
    (real : ∀ i, u.eval (as i) (u.anchor (as i)) = as i u.wire)
    (vary : u.varying (fun i => u.anchor (as i))) :
    ∃ p : Piece k, Group.Spine (u.rename bank) p.tree ∧
      ∃ raw : ι → p.tree.Inputs, p.tree.varying raw ∧
        (∀ i, SingletonFiberAt (p.tree.eval (env i)) (raw i)) ∧
        ∀ i, p.tree.eval (env i) (raw i) = as i u.wire := by
  obtain ⟨multi,norm,cleanU,one⟩ := ok
  let v := u.rename bank
  let a := fun i => u.packNames bank (u.anchor (as i))
  have atName (i) (z : u.Inputs) : u.eval ((env i) ∘ bank) z = u.eval (as i) z :=
    eval_ports u _ _ z (fun j hj => track i j (known j hj))
  have original (i) : SingletonFiberAt (u.eval ((env i) ∘ bank)) (u.anchor (as i)) :=
    fun z eq => one i z ((atName i z).symm.trans (eq.trans (atName i _)))
  have vs (i) : SingletonFiberAt (v.eval (env i)) (a i) := u.rename_single bank _ _ (original i)
  have count := u.rename_counts bank (fun _ => false)
  have width : 2 ≤ v.width := count.2.1 ▸ multi
  have normalized : v.normalized := count.2.2.2.2.mpr norm
  obtain ⟨p,shape,_,_,_,_,_⟩ := v.project_multiraw normalized width (env witness) (a witness) (vs witness)
  obtain ⟨rep⟩ := shape.representation
  have cal i := clean_cal v (env i) (rename_clean u bank cleanU)
  refine ⟨p,shape,fun i => rep.pack (a i),rep.preservesVariation _ (rename_varies u bank _ vary),
    fun i => rep.single _ (cal i) _ (vs i),?_⟩
  intro i
  exact (rep.correct _ (cal i) _).trans ((u.rename_eval bank _ _).trans ((atName i _).trans (real i)))

/-- Convert the checked action stream to one typed private schedule. The
same schedule works at all anchors; private leaves keep their individual
variation witnesses. The output register is the actual selected wire. -/
theorem build {ι : Type} (as : ι → Nat → Bool) (witness : ι) (steps : List Action)
    (P : Known) (bank rawSlot : Nat → Fin k) (env : ι → Assignment k)
    (output : Nat) (valid : safe P steps) (endWire : after P steps output)
    (adm : ∀ a ∈ steps, admissible as a) (real : ∀ i a, a ∈ steps → a.value (as i) (as i) = as i a.out)
    (var : ∀ u, Action.block u ∈ steps → u.varying (fun i => u.anchor (as i)))
    (readRaw : ∀ j, Action.raw j ∈ steps → ∀ i, env i (rawSlot j) = as i j)
    (track : Tracks P bank env as) :
    ∃ s : Schedule k, Binds output steps bank rawSlot s ∧
      ∃ zs : ι → s.Inputs, s.varyingAt zs ∧ (∀ i, s.singletonAt (env i) (zs i)) ∧
        ∀ i, s.original (env i) (zs i) = as i output := by
  induction steps generalizing k P with
  | nil =>
    refine ⟨.output (bank output) false,.done,fun _ => (),True.intro,fun _ => True.intro,?_⟩
    exact fun i => by simpa [Schedule.original] using track i output endWire
  | cons a tail ih =>
    have known := valid.1
    have tailOK := valid.2
    have tailAdm a (h : a ∈ tail) := adm a (.tail _ h)
    have tailReal i a (h : a ∈ tail) := real i a (.tail _ h)
    have tailVar u (h : Action.block u ∈ tail) := var u (.tail _ h)
    cases a with
    | raw id =>
      have read := readRaw id (.head _)
      have next : Tracks (insert P id) (put bank id (rawSlot id)) env as := by
        intro i j hj
        by_cases eq : j=id
        · subst j; simpa [put] using read i
        · simpa [put,eq] using track i j (hj.resolve_left eq)
      obtain ⟨s,bind,zs,rv,single,ans⟩ := ih _ _ _ env tailOK endWire tailAdm tailReal tailVar
        (fun j h => readRaw j (.tail _ h)) next
      exact ⟨s,.raw bind,zs,rv,single,ans⟩
    | gate id op l r =>
      obtain ⟨g,ge⟩ := adm _ (.head _)
      have same i : g.eval (env i (bank l)) (env i (bank r)) = as i id := by
        rw [ge,track i l (known l (.head _)),track i r (known r (.tail _ (.head _)))]
        exact real i _ (.head _)
      obtain ⟨s,bind,zs,rv,single,ans⟩ := ih _ (push bank id) (fun j => (rawSlot j).succ) (fun i => extend (as i id) (env i)) tailOK endWire
        tailAdm tailReal tailVar (fun j h i => readRaw j (.tail _ h) i) (track_push track id)
      refine ⟨.gate g (bank l) (bank r) s,.gate g ge bind,zs,rv,?_,?_⟩
      · intro i; simpa only [Schedule.singletonAt,same] using single i
      · intro i; simpa only [Schedule.original,same] using ans i
    | block u =>
      obtain ⟨p,shape,raw,vary,one,value⟩ := make_block as witness u (adm _ (.head _)) P bank env track known
        (fun i => real i _ (.head _)) (var u (.head _))
      obtain ⟨s,bind,zs,v2,u2,answer⟩ := ih _ (push bank u.wire) (fun j => (rawSlot j).succ) (fun i => extend (as i u.wire) (env i)) tailOK endWire
        tailAdm tailReal tailVar (fun j h i => readRaw j (.tail _ h) i) (track_push track u.wire)
      refine ⟨.block p s,.block shape bind,fun i => (raw i,zs i),⟨vary,v2⟩,?_,?_⟩
      · intro i; simp only [Schedule.singletonAt,value]; exact ⟨one i,u2 i⟩
      · intro i; simpa only [Schedule.original,value] using answer i

def owned : Action → List Nat
  | .raw id => [id]
  | .gate .. => []
  | .block u => u.rawNames

def privateRows : Action → List Nat
  | .block u => u.rawNames
  | _ => []

private theorem private_sub (steps : List Action) : (steps.flatMap privateRows).Sublist (steps.flatMap owned) := by
  induction steps with
  | nil => exact .slnil
  | cons a steps ih =>
    cases a with
    | raw id => exact .cons id ih
    | gate => exact ih
    | block u => exact ih.append_left u.rawNames

private theorem owned_count (steps : List Action) (id : Nat) :
    (steps.flatMap owned).count id =
      (steps.map (Action.weight (fun j => if j = id then 1 else 0) (fun _ => 0))).sum := by
  induction steps with
  | nil => rfl
  | cons a steps ih =>
    cases a with
    | raw j => by_cases eq : j=id <;> simp [owned,Action.weight,eq,ih] <;> omega
    | gate => simpa [owned,Action.weight] using ih
    | block u => simp [owned,Action.weight,AnchorFailure.zero_weights,List.count] at ih ⊢; exact ih

theorem owned_physical {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w) :
    ((program as d).flatMap owned).Nodup ∧ ∀ r ∈ (program as d).flatMap owned, r < w := by
  have bound i : ((program as d).flatMap owned).count i ≤ if i < w then 1 else 0 := by
    rw [owned_count,program_weights,zero_gate_weight,Nat.zero_add]
    have h := AnchorFailure.bounded_sum (uses d) Fin.val (fun _ _ eq => Fin.ext eq) i
    by_cases low : i < w
    · simpa [low,show ∃ j : Fin w, j.val = i from ⟨⟨i,low⟩,rfl⟩] using h
    · have ne : ¬∃ j : Fin w, j.val=i := by rintro ⟨j,rfl⟩; exact low j.isLt
      simpa [low,ne] using h
  refine ⟨List.nodup_iff_count.mpr (fun i => by have h := bound i; split at h <;> omega),?_⟩
  intro i mem
  have h := bound i
  have pos := List.count_pos_iff.mpr mem
  split at h <;> omega

def retained (w : Nat) (steps : List Action) : List Nat :=
  (List.range w).filter (fun i => !(steps.flatMap privateRows).contains i)

private theorem raw_width (u : Group Nat) : u.rawNames.length = u.width := by
  induction u <;> simp_all [Group.rawNames,Group.width]

private theorem private_count (steps : List Action) :
    (steps.flatMap privateRows).length = (steps.map Action.selected).sum := by
  induction steps with
  | nil => rfl
  | cons a steps ih => cases a <;> simp [privateRows,Action.selected,raw_width,ih]

theorem physical_width {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w) :
    (retained w (program as d)).length + ((program as d).map Action.selected).sum = w := by
  let steps := program as d
  let left := retained w steps
  let right := steps.flatMap privateRows
  obtain ⟨nd,small⟩ := owned_physical as d
  have sub := private_sub steps
  have nr : right.Nodup := nd.sublist sub
  have nl : left.Nodup := (List.nodup_range).filter _
  have disj (a) (h : a ∈ left) : a ∉ right := by
    exact (by simpa [left,retained,right] using (List.mem_filter.mp h).2)
  have tot : (left++right).Nodup := List.pairwise_append.mpr ⟨nl,nr,
    fun a ha b hb eq => disj a ha (eq ▸ hb)⟩
  have all : left++right ⊆ List.range w := by
    intro i hi
    rcases List.mem_append.mp hi with la | ra
    · exact (List.mem_filter.mp la).1
    · exact List.mem_range.mpr (small i (sub.subset ra))
  have back : List.range w ⊆ left++right := by
    intro i hi; by_cases h : i ∈ right
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hi,by simpa [right] using h⟩)
  have eq := Nat.le_antisymm (tot.length_le_of_subset all) (List.nodup_range.length_le_of_subset back)
  simpa only [left,right,List.length_append,List.length_range,private_count] using eq

private theorem raw_free {steps : List Action} (nd : (steps.flatMap owned).Nodup)
    (id : Nat) (ha : Action.raw id ∈ steps) : id ∉ steps.flatMap privateRows := by
  induction steps with
  | nil => contradiction
  | cons a steps ih =>
    have hx : (owned a ++ steps.flatMap owned).Nodup := nd
    obtain ⟨_,tail,disj⟩ := List.pairwise_append.mp hx
    rcases List.mem_cons.mp ha with rfl | ht
    · exact fun h => disj _ (.head _) _ ((private_sub steps).subset h) rfl
    · intro h
      rcases List.mem_append.mp h with head | rest
      · have x : id ∈ owned a := by cases a <;> first | exact head | contradiction
        exact disj _ x _ (List.mem_flatMap.mpr ⟨.raw id,ht,.head _⟩) rfl
      · exact ih tail ht rest

def initialSlot (names : List Nat) (j : Nat) : Fin (names.length+1) :=
  if h : names.idxOf j < names.length then (⟨names.idxOf j,h⟩ : Fin names.length).succ else 0

def initialEnv (names : List Nat) (x : Nat → Bool) : Assignment (names.length+1) :=
  extend false (fun j => x names[j])

private theorem initial_get (names : List Nat) (x : Nat → Bool) (j : Nat) (member : j ∈ names) :
    initialEnv names x (initialSlot names j) = x j := by
  simp only [initialEnv,initialSlot,List.idxOf_lt_length_of_mem member,dite_eq_left]
  exact congrArg x (List.getElem_idxOf _)

private theorem named_variation {ι : Type} (u : Group Nat) (as : ι → Nat → Bool)
    (each : ∀ j ∈ u.rawNames, ∃ a b, as a j ≠ as b j) : u.varying (fun i => u.anchor (as i)) := by
  induction u with
  | raw id => exact each _ (.head _)
  | port => trivial
  | gate id op l r hl hr => exact ⟨hl (fun j h => each j (List.mem_append_left _ h)),
      hr (fun j h => each j (List.mem_append_right _ h))⟩

/-- Actual physical-anchor extraction at the retained width with one
fixed false sentinel. Zero retained rows are allowed. -/
theorem physical_binding {ι : Type} (as : ι → Nat → Bool) (witness : ι) (d : CutSchedule w)
    (norm : NormalizeBinaryDAG.Essential d) (traces : ∀ i,equations d w Fin.val (as i))
    (variation : ∀ id : Fin w, ∃ a b, as a id.val ≠ as b id.val)
    (output : Nat) (select : output ∈ AnchorFailure.outputNames d w Fin.val) :
    let steps := program as d
    let names := retained w steps
    ∃ s : Schedule (names.length+1), Binds output steps (fun _ => 0) (initialSlot names) s ∧
      ∃ raw : ι → s.Inputs, s.varyingAt raw ∧
        (∀ i, s.singletonAt (initialEnv names (as i)) (raw i)) ∧
        ∀ i, s.original (initialEnv names (as i)) (raw i) = as i output := by
  let steps := program as d
  let names := retained w steps
  obtain ⟨ok,sel⟩ := physical_program_safe as d
  obtain ⟨unique,small⟩ := owned_physical as d
  refine build as witness steps (fun _ => False) (fun _ => 0) (initialSlot names)
    (fun i => initialEnv names (as i)) output ok (sel _ select) (physical_admissible as d norm traces)
    (fun i => RefinedSchedule.all_correct as d _ (traces i)) ?_ ?_ (fun _ _ h => False.elim h)
  · intro u hu
    exact named_variation _ _ (fun j hj => variation ⟨j,small _ (List.mem_flatMap.mpr ⟨_,hu,hj⟩)⟩)
  · intro j member i
    exact initial_get names _ _ (List.mem_filter.mpr
      ⟨List.mem_range.mpr (small _ (List.mem_flatMap.mpr ⟨.raw j,member,.head _⟩)),
       by simpa using raw_free unique j member⟩)

private def write (e : Nat → Bool) (id : Nat) (v : Bool) : Nat → Bool :=
  fun j => if j=id then v else e j

private theorem write_tracks (P : Known) (bank : Nat → Fin k) (e : Nat → Bool) (x : Assignment k)
    (old : ∀ j, P j → e j = x (bank j)) (id : Nat) (v : Bool) :
    ∀ j, insert P id j → write e id v j = extend v x (push bank id j) := by
  intro j hj; by_cases same : j=id
  · subst j; simp [write,push,put,extend]
  · simp only [write,push,put,ite_eq_right same]
    exact old j (hj.resolve_left same)

private theorem value_owned (a : Action) (z v e : Nat → Bool)
    (eq : ∀ j ∈ owned a, z j = v j) : a.value z e = a.value v e := by
  cases a with
  | raw j => exact eq j (.head _)
  | gate => rfl
  | block u => exact congrArg (u.eval e) (u.anchor_congr _ _ eq)

private theorem run_owned (steps : List Action) (z v e : Nat → Bool)
    (eq : ∀ j ∈ steps.flatMap owned, z j = v j) : run z e steps = run v e steps := by
  induction steps generalizing e with
  | nil => rfl
  | cons a tail ih =>
    have first := value_owned a z v e (fun j hj => eq j (List.mem_append_left _ hj))
    simp only [run,first]
    exact ih _ (fun j hj => eq j (List.mem_append_right _ hj))

/-- Realize any typed assignment to the private inputs in the *same*
named action program; only its owned private rows may change. The seed on
every other raw is kept, regardless of its use or the final output value. -/
theorem Binds.realize {output : Nat} {steps : List Action} {bank rawSlot : Nat → Fin k}
    {s : Schedule k} (bound : Binds output steps bank rawSlot s) (P : Known)
    (ready : safe P steps) (endWire : after P steps output)
    (nd : (steps.flatMap owned).Nodup) (coreReady : ∀ u, Action.block u ∈ steps → clean u)
    (x : Assignment k) (raw : s.Inputs) (seed e : Nat → Bool)
    (agree : ∀ j, P j → e j = x (bank j))
    (base : ∀ j, Action.raw j ∈ steps → seed j = x (rawSlot j)) :
    ∃ z : Nat → Bool, (∀ j, j ∉ steps.flatMap privateRows → z j = seed j) ∧
      run z e steps output = s.original x raw := by
  induction bound generalizing P e seed with
  | @done k bank rawSlot =>
    exact ⟨seed,fun _ _ => rfl,by simpa [run,Schedule.original] using agree output endWire⟩
  | @raw k bank rawSlot id tail s later ih =>
    change (id :: tail.flatMap owned).Nodup at nd
    have ⟨unused,tailnd⟩ := List.nodup_cons.mp nd
    have fixed := base id (.head _)
    have next (j) (hj : insert P id j) : write e id (seed id) j = x ((put bank id (rawSlot id)) j) := by
      by_cases eq : j=id
      · subst j; simpa [write,put] using fixed
      · simpa [write,put,eq] using agree j (hj.resolve_left eq)
    obtain ⟨z,keep,out⟩ := ih _ ready.2 endWire tailnd (fun u h => coreReady u (.tail _ h))
      x raw seed _ next (fun j h => base j (.tail _ h))
    refine ⟨z,keep,?_⟩
    have unchanged : z id = seed id := keep id (fun h => unused ((private_sub tail).subset h))
    change run z (write e id (z id)) tail output = _
    rwa [unchanged]
  | @gate k bank rawSlot id op l r tail s g eq later ih =>
    let v := g.eval (x (bank l)) (x (bank r))
    have same : op (e l) (e r) = v := by
      rw [agree l (ready.1 l (.head _)),agree r (ready.1 r (.tail _ (.head _))),← eq]
    obtain ⟨z,keep,out⟩ := ih _ ready.2 endWire nd (fun u h => coreReady u (.tail _ h))
      (extend v x) raw seed (write e id v) (write_tracks _ _ _ _ agree _ _) (fun j h => base j (.tail _ h))
    refine ⟨z,keep,?_⟩
    change run z (write e id (op (e l) (e r))) tail output = _
    rwa [same]
  | @block k bank rawSlot u p tail s shape later ih =>
    have ⟨own,tailnd,disj⟩ := List.pairwise_append.mp (show (u.rawNames ++ tail.flatMap owned).Nodup from nd)
    obtain ⟨rep⟩ := shape.representation
    let a := u.unpackNames bank (rep.unpack raw.1)
    obtain ⟨y,ry⟩ := u.realize_raws own a
    let seed' := fun j => if j ∈ u.rawNames then y j else seed j
    let v := p.tree.eval x raw.1
    have tailprim j (h : Action.raw j ∈ tail) : seed' j = extend v x ((rawSlot j).succ) := by
      have absent : j ∉ u.rawNames := fun hj => disj _ hj _ (List.mem_flatMap.mpr ⟨.raw j,h,.head _⟩) rfl
      simpa [seed',absent,extend] using base j (.tail _ h)
    obtain ⟨z,keep,out⟩ := ih _ ready.2 endWire tailnd (fun g hg => coreReady g (.tail _ hg))
      (extend v x) raw.2 seed' (write e u.wire v) (write_tracks _ _ _ _ agree _ _) tailprim
    have ownBits : u.anchor z = a := (u.anchor_congr z y (fun j hj => by
      have apart : j ∉ tail.flatMap privateRows := fun h => disj _ hj _ ((private_sub tail).subset h) rfl
      simpa [seed',hj] using keep j apart)).trans ry
    have cal := clean_cal (u.rename bank) x (rename_clean u bank (coreReady u (.head _)))
    have node : u.eval e (u.anchor z) = v := by
      rw [ownBits,eval_ports u e (x ∘ bank) a (fun j hj => agree j (ready.1 j hj))]
      change u.eval (x ∘ bank) (u.unpackNames bank (rep.unpack raw.1)) = _
      rw [← u.rename_eval bank x,(u.rename_inverses bank).2,← rep.correct x cal,rep.rightInverse]
    refine ⟨z,?_,?_⟩
    · intro j outside
      have h := keep j (fun h => outside (List.mem_append_right _ h))
      have notOwn : j ∉ u.rawNames := fun h => outside (List.mem_append_left _ h)
      simpa [seed',notOwn] using h
    · change run z (write e u.wire (u.eval e (u.anchor z))) tail output = _
      rwa [node]

/-- The original full-binary physical circuit realizes arbitrary raw data
supplied to the named program. External gate values in the raw oracle are
irrelevant, because every owned leaf is an actual primary row. -/
theorem replay_any {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w) (z init : Nat → Bool) :
    (AnchorFailure.outputNames d w Fin.val).map (run z init (program as d)) =
      (d.observe (fun i => z i.val)).2 := by
  obtain ⟨v,before,eqs⟩ := actual_values d w Fin.val (fun i => i.isLt) z
  have same := run_owned (program as d) z v init (fun j h => (before j ((owned_physical as d).2 j h)).symm)
  rw [same,physical_replay as d v init eqs]
  have prim : (fun i : Fin w => v i.val) = (fun i : Fin w => z i.val) :=
    funext (fun i => before i.val i.isLt)
  rw [prim]

theorem retained_lt (w : Nat) (steps : List Action) (j : Fin (retained w steps).length) :
    (retained w steps)[j] < w :=
  List.mem_range.mp (List.mem_filter.mp (List.getElem_mem j.isLt)).1

def project (w : Nat) (steps : List Action) (v : Assignment w) : Assignment (retained w steps).length :=
  fun j => v ⟨(retained w steps)[j],retained_lt w steps j⟩

theorem initialEnv_project (w : Nat) (steps : List Action) (x : Nat → Bool) :
    initialEnv (retained w steps) x = extend false (project w steps (fun j => x j.val)) := rfl

private theorem initial_get_index (names : List Nat) (nd : names.Nodup) (x : Assignment names.length)
    (j : Fin names.length) : extend false x (initialSlot names names[j]) = x j := by
  have idx : names.idxOf names[j] = j.val := nd.idxOf_getElem j.val j.isLt
  have short : names.idxOf names[j] < names.length := by rw [idx]; exact j.isLt
  have pos : initialSlot names names[j] = j.succ := by
    unfold initialSlot
    rw [dite_eq_left short]
    exact congrArg Fin.succ (Fin.ext idx)
  rw [pos]
  rfl

/-- For every assignment on the retained raws and every choice of typed
private inputs, the original circuit has a raw assignment with exactly that
output bit. Projection of the reconstructed assignment is the input supplied
to the reduced circuit. This works for either acceptance polarity. -/
theorem physical_lift {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w)
    (norm : NormalizeBinaryDAG.Essential d) (traces : ∀ i, equations d w Fin.val (as i))
    (output : Nat) (selector : AnchorFailure.outputNames d w Fin.val = [output])
    (s : Schedule ((retained w (program as d)).length+1))
    (bound : Binds output (program as d) (fun _ => 0) (initialSlot (retained w (program as d))) s)
    (v : Assignment (retained w (program as d)).length) (r : s.Inputs) :
    ∃ y : Assignment w, (d.observe y).2 = [s.original (extend false v) r] ∧
        project w (program as d) y = v := by
  let steps := program as d
  let names := retained w steps
  let coords := extend false v
  let seed := fun j => coords (initialSlot names j)
  obtain ⟨safe,points⟩ := physical_program_safe as d
  have final : after (fun _ => False) steps output := points _ (by simp [selector])
  have ok (u) (member : Action.block u ∈ steps) : clean u :=
    (physical_admissible as d norm traces (.block u) member).2.2.1
  obtain ⟨z,kept,ans⟩ := bound.realize (fun _ => False) safe final (owned_physical as d).1 ok
    coords r seed (fun _ => false) (fun _ f => False.elim f) (fun _ _ => rfl)
  refine ⟨fun i => z i.val,?_,?_⟩
  · have replay := replay_any as d z (fun _ => false)
    rw [selector] at replay
    exact replay.symm.trans (congrArg (fun b => [b]) ans)
  · funext j
    have mem : names[j] ∈ names := List.getElem_mem j.isLt
    have notOwned : names[j] ∉ steps.flatMap privateRows := by
      simpa [names,retained] using (List.mem_filter.mp mem).2
    exact (kept _ notOwned).trans (initial_get_index names (List.nodup_range.filter _) v j)

end PnpResearch.ProjectionBinding
