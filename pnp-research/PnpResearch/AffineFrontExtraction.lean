import PnpResearch.AnchorFailureAudit
import PnpResearch.AffineCardinality
import PnpResearch.PinMatchingAudit
import PnpResearch.NormalizeBinaryDAG

namespace PnpResearch.AffineFrontExtraction

open GroupForest PinMatchingAudit

/-- The affine value of one physical output name. Distinct gates can have
identical values and still occupy distinct suffix inputs. -/
inductive Form (N : Nat) where
  | row (j : Fin N)
  | pair (id : Nat) (l r : Fin N) (sign : Bool)
  deriving DecidableEq

def Form.name : Form N → Nat
  | .row j => j.val
  | .pair i .. => i

def Form.eval (x : Assignment N) : Form N → Bool
  | .row j => x j
  | .pair _ l r s => (x l ^^ x r) ^^ s

structure Gate where
  id : Nat
  op : Bool → Bool → Bool
  l : Nat
  r : Nat

def Gate.pick (g : Gate) (N : Nat) : Option (Form N) :=
  if hl : g.l < N then
    if hr : g.r < N then
      if ∀ a b, g.op a b = ((a ^^ b) ^^ g.op false false) then
        some (.pair g.id ⟨g.l,hl⟩ ⟨g.r,hr⟩ (g.op false false))
      else none
    else none
  else none

theorem pick_spec {g : Gate} {f : Form N} (h : g.pick N = some f) :
    f.name = g.id ∧ g.l < N ∧ g.r < N ∧
    ∀ (x : Assignment N) (v : Nat → Bool), (∀ i : Fin N, v i.val = x i) →
      f.eval x = g.op (v g.l) (v g.r) := by
  unfold Gate.pick at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  rename_i hl hr op
  refine ⟨rfl,hl,hr,fun x v eq => ?_⟩
  change _ = g.op _ _
  rw [eq ⟨g.l,hl⟩,eq ⟨g.r,hr⟩]
  exact (op _ _).symm

def ordered (d : CutSchedule w) (id : Nat) (name : Fin w → Nat) : List Gate :=
  match d with
  | .outputs _ => []
  | .gate f l r _ rest =>
    ⟨id,f,name l,name r⟩ :: ordered rest (id+1) (Fin.cases id name)

def kept (N : Nat) (gs : List Gate) := gs.filter (fun g => (g.pick N).isNone)

def reads (gs : List Gate) (outs : List Nat) := gs.flatMap (fun g => [g.l,g.r]) ++ outs

def sources (N : Nat) (gs : List Gate) (outs : List Nat) : List (Form N) :=
  gs.filterMap (fun g => g.pick N) ++
    (((List.finRange N).filter (fun i => (reads (kept N gs) outs).contains i.val)).map Form.row)

private theorem checked_names (gs : List Gate) (N : Nat) :
    ((gs.filterMap (fun g => g.pick N)).map Form.name) ++ (kept N gs).map Gate.id
    |>.Perm (gs.map Gate.id) := by
  induction gs with
  | nil => simp [kept]
  | cons g gs ih =>
    cases e : g.pick N with
    | none => simpa [kept,List.filterMap_cons,e] using
        (List.perm_middle (a:=g.id) (l₁:=(gs.filterMap (fun h => h.pick N)).map Form.name)
          (l₂:=(kept N gs).map Gate.id)).trans (ih.cons g.id)
    | some f => simpa [kept,List.filterMap_cons,e,(pick_spec e).1] using ih.cons g.id

private theorem ids (d : CutSchedule w) (id : Nat) (name : Fin w → Nat) :
    (ordered d id name).map Gate.id = List.range' id (gates d) := by
  induction d generalizing id with
  | outputs => rfl
  | gate _ _ _ _ _ ih => simp [ordered,gates,ih,List.range'_succ]

private def Ready (seen : List Nat) : List Gate → List Nat → Prop
  | [], outs => outs ⊆ seen
  | g::gs, outs => g.l ∈ seen ∧ g.r ∈ seen ∧ Ready (g.id::seen) gs outs

private theorem all_ready (d : CutSchedule w) (id : Nat) (name : Fin w → Nat)
    (seen : List Nat) (known : ∀ i, name i ∈ seen) :
    Ready seen (ordered d id name) (AnchorFailure.outputNames d id name) := by
  induction d generalizing id seen with
  | outputs os =>
    intro a h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact known i
  | gate _ l r _ _ ih =>
    exact ⟨known l,known r,ih _ _ _ (fun i => Fin.cases List.mem_cons_self
      (fun j => List.mem_cons_of_mem _ (known j)) i)⟩

private theorem kept_ready (N : Nat) (gs : List Gate) (outs before seen : List Nat)
    (old : Ready before gs outs)
    (live : ∀ i ∈ before, i ∈ reads (kept N gs) outs → i ∈ seen)
    (front : ∀ f ∈ gs.filterMap (fun g => g.pick N), f.name ∈ seen) :
    Ready seen (kept N gs) outs := by
  induction gs generalizing before seen with
  | nil => exact fun _ h => live _ (old h) h
  | cons g gs ih =>
    obtain ⟨left,right,ready⟩ := old
    have nextFront (f : Form N) (hf : f ∈ gs.filterMap (fun v => v.pick N)) : f.name ∈ seen :=
      front _ (List.mem_filterMap.mpr (by
        obtain ⟨v,hv,eq⟩ := List.mem_filterMap.mp hf
        exact ⟨v,.tail _ hv,eq⟩))
    cases e : g.pick N with
    | some f =>
      have keepEq : kept N (g::gs) = kept N gs := by simp [kept,e]
      rw [keepEq] at live ⊢
      apply ih (g.id::before) seen ready _ nextFront
      intro i h hr
      rcases List.mem_cons.mp h with rfl | h
      · rw [← (pick_spec e).1]
        exact front f (List.mem_filterMap.mpr ⟨_,.head _,e⟩)
      · exact live i h hr
    | none =>
      have keepEq : kept N (g::gs) = g :: kept N gs := by simp [kept,e]
      rw [keepEq] at live ⊢
      refine ⟨live _ left (by simp [reads]),live _ right (by simp [reads]),?_⟩
      apply ih (g.id::before) (g.id::seen) ready _ (fun f hf => .tail _ (nextFront f hf))
      intro i h hr
      rcases List.mem_cons.mp h with rfl | h
      · exact .head _
      · exact .tail _ (live i h (by simpa [reads] using Or.inr (Or.inr hr) :
          i ∈ reads (g :: kept N gs) outs))

private def slot (seen : List Nat) (i : Nat) (h : i ∈ seen) : Fin seen.length :=
  ⟨seen.idxOf i,List.idxOf_lt_length_of_mem h⟩

private def build (seen : List Nat) (gs : List Gate) (outs : List Nat)
    (ready : Ready seen gs outs) : CutSchedule seen.length :=
  match gs with
  | [] => .outputs (outs.attach.map (fun i => slot seen i.val (ready i.property)))
  | g::rest => .gate g.op (slot seen g.l ready.1) (slot seen g.r ready.2.1) false
      (build (g.id::seen) rest outs ready.2.2)

private theorem build_spec (seen : List Nat) (gs : List Gate) (outs : List Nat)
    (ready : Ready seen gs outs) :
    gates (build seen gs outs ready) = gs.length ∧
    ∀ (v : Nat → Bool), (∀ g ∈ gs, v g.id = g.op (v g.l) (v g.r)) →
    ((build seen gs outs ready).observe (fun i => v seen[i])).2 = outs.map v := by
  induction gs generalizing seen with
  | nil =>
    refine ⟨rfl,fun v _ => ?_⟩
    simp [build,CutSchedule.observe,List.map_map,Function.comp_def,slot, List.getElem_idxOf]
  | cons g gs ih =>
    obtain ⟨num,ev⟩ := ih (g.id::seen) ready.2.2
    refine ⟨congrArg (·+1) num,fun v ok => ?_⟩
    have ext : extend (g.op (v seen[slot seen g.l ready.1]) (v seen[slot seen g.r ready.2.1]))
        (fun i => v seen[i]) = fun i : Fin (g.id::seen).length => v (g.id::seen)[i] := by
      funext i
      exact Fin.cases (by simp [extend,slot,List.getElem_idxOf,ok g (.head _)]) (fun _ => rfl) i
    change ((build (g.id::seen) gs outs _).observe _).2 = _
    rw [ext]
    exact ev v (fun h hm => ok h (.tail _ hm))

private theorem trace_values (d : CutSchedule w) (id : Nat) (name : Fin w → Nat)
    (v : Nat → Bool) (ok : equations d id name v) :
    (∀ g ∈ ordered d id name, v g.id = g.op (v g.l) (v g.r)) ∧
      (d.observe (fun i => v (name i))).2 = (AnchorFailure.outputNames d id name).map v := by
  induction d generalizing id with
  | outputs ls => exact ⟨by simp [ordered],by simp [CutSchedule.observe,AnchorFailure.outputNames,
      List.map_map,Function.comp_def]⟩
  | gate f l r cut rest ih =>
    obtain ⟨vals,eq⟩ := ih _ _ ok.2
    constructor
    · intro g h
      rcases List.mem_cons.mp h with rfl | later
      · exact ok.1
      · exact vals g later
    · have step : (fun j => v (Fin.cases (motive := fun _ => Nat) id name j)) =
          extend (f (v (name l)) (v (name r))) (fun i => v (name i)) :=
        funext fun i => Fin.cases ok.1 (fun _ => rfl) i
      rw [step] at eq
      cases cut <;> exact eq

private theorem inputs_ready (d : CutSchedule N) :
    let gs := ordered d N Fin.val
    let outs := AnchorFailure.outputNames d N Fin.val
    Ready ((sources N gs outs).map Form.name) (kept N gs) outs := by
  intro gs outs
  apply kept_ready N gs outs (List.range N)
  · exact all_ready d N Fin.val _ (fun i => List.mem_range.mpr i.isLt)
  · intro i member used
    have h : i<N := List.mem_range.mp member
    apply List.mem_map.mpr
    refine ⟨.row ⟨i,h⟩,List.mem_append_right _ (List.mem_map.mpr ⟨⟨i,h⟩,?_,rfl⟩),rfl⟩
    exact List.mem_filter.mpr ⟨List.mem_finRange _,List.contains_iff_mem.mpr used⟩
  · intro f hf
    exact List.mem_map.mpr ⟨f,List.mem_append_left _ hf,rfl⟩

def interface (d : CutSchedule N) :=
  sources N (ordered d N Fin.val) (AnchorFailure.outputNames d N Fin.val)

def suffix (d : CutSchedule N) : CutSchedule (interface d).length :=
  (List.length_map Form.name ▸ build ((interface d).map Form.name)
    (kept N (ordered d N Fin.val)) (AnchorFailure.outputNames d N Fin.val) (inputs_ready d))

private theorem build_cast {k j : Nat} (e : k=j) (d : CutSchedule k) :
    gates (e ▸ d) = gates d ∧ ∀ x : Assignment j,
    ((e ▸ d).observe x).2 = (d.observe (fun i => x (Fin.cast e i))).2 := by
  cases e; exact ⟨rfl,fun _ => rfl⟩

/-- Every original affine raw-pair gate is extracted, every remaining gate is
emitted exactly once, and its suffix has one input for each listed gate and
each distinct raw still mentioned by a retained gate or the selector. -/
theorem extraction (d : CutSchedule N) :
    let gs := ordered d N Fin.val
    let outs := AnchorFailure.outputNames d N Fin.val
    let F := (gs.filterMap (fun g => g.pick N)).length
    let P := ((List.finRange N).filter (fun i => (reads (kept N gs) outs).contains i.val)).length
    gates (suffix d) + F = gates d ∧ (interface d).length = F+P ∧
      ∀ x : Assignment N, ((suffix d).observe (fun j => (interface d)[j].eval x)).2 =
        (d.observe x).2 := by
  intro gs outs F P
  let lab := interface d
  let names := lab.map Form.name
  let core := build names (kept N gs) outs (inputs_ready d)
  have casted := build_cast (List.length_map (as:=lab) Form.name) core
  have spec := build_spec names (kept N gs) outs (inputs_ready d)
  have cnt := (checked_names gs N).length_eq
  have len := congrArg List.length (ids d N Fin.val)
  simp only [List.length_append,List.length_map] at cnt
  simp only [List.length_range',List.length_map] at len
  refine ⟨?_,by simp [interface,sources,F,P,gs,outs],?_⟩
  · change gates (List.length_map _ ▸ core) + F = _
    have bspec : gates core = (kept N gs).length := spec.1
    have same := casted.1
    dsimp [F,gs] at *
    omega
  · intro x
    let seed := fun i => if h : i<N then x ⟨i,h⟩ else false
    obtain ⟨v,vraw,veq⟩ := actual_values d N Fin.val (fun i => i.isLt) seed
    have raw (i : Fin N) : v i.val = x i := by simp [vraw i.val i.isLt,seed,i.isLt]
    obtain ⟨values,output⟩ := trace_values d N Fin.val v veq
    have col (f : Form N) (h : f ∈ lab) : f.eval x = v f.name := by
      rcases List.mem_append.mp h with pair | row
      · obtain ⟨g,hg,eq⟩ := List.mem_filterMap.mp pair
        have ⟨hn,_,_,ev⟩ := pick_spec eq
        exact (ev x v raw).trans ((values g hg).symm.trans (congrArg v hn.symm))
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp row
        exact (raw i).symm
    have eqInputs : (fun j : Fin names.length =>
        lab[Fin.cast (List.length_map (as:=lab) Form.name) j].eval x) = (fun j => v names[j]) := by
      funext j
      simpa [names] using col _ (List.getElem_mem (l:=lab)
        (n:=(Fin.cast (List.length_map (as:=lab) Form.name) j).val) (Fin.cast (List.length_map (as:=lab) Form.name) j).isLt)
    have result := casted.2 (fun j => lab[j].eval x)
    rw [eqInputs,spec.2 v (fun g h => values g (List.mem_filter.mp h).1),← output,
      show (fun i : Fin N => v i.val) = x from funext raw] at result
    exact result

private def firstLayer (fs : List (Form N)) (raw : Fin N → Fin w)
    (saved : List (Fin w)) : CutSchedule w :=
  match fs with
  | [] => .outputs saved.reverse
  | .row j :: rest => firstLayer rest raw (raw j :: saved)
  | .pair _ l r sign :: rest =>
    .gate (fun a b => (a ^^ b) ^^ sign) (raw l) (raw r) false
      (firstLayer rest (fun j => (raw j).succ) (0 :: saved.map Fin.succ))

def front (d : CutSchedule N) := firstLayer (interface d) id ([] : List (Fin N))

private def Form.paid : Form N → Bool
  | .row _ => false
  | .pair .. => true

private theorem first_layer_spec (fs : List (Form N)) (raw : Fin N → Fin w) (saved : List (Fin w)) :
    gates (firstLayer fs raw saved) = fs.countP Form.paid ∧
      ∀ x, ((firstLayer fs raw saved).observe x).2 =
        saved.reverse.map x ++ fs.map (Form.eval (fun i => x (raw i))) := by
  induction fs generalizing w with
  | nil => exact ⟨rfl,fun x => by simp [firstLayer,CutSchedule.observe]⟩
  | cons f fs ih =>
    cases f with
    | row j =>
      obtain ⟨sz,ev⟩ := ih raw (raw j :: saved)
      exact ⟨by simpa [firstLayer,List.countP_cons,Form.paid] using sz,
        fun x => by simpa [firstLayer,Form.eval] using ev x⟩
    | pair id l r sign =>
      obtain ⟨sz,ev⟩ := ih (fun j => (raw j).succ) (0 :: saved.map Fin.succ)
      refine ⟨by simpa [firstLayer,gates,List.countP_cons,Form.paid] using sz,?_⟩
      intro x
      have e := ev (extend ((x (raw l) ^^ x (raw r)) ^^ sign) x)
      simpa [firstLayer,CutSchedule.observe,Form.eval,List.map_reverse,List.map_map,Function.comp_def,extend] using e

private theorem paid_pick (g : Gate) {f : Form N} (h : g.pick N = some f) : f.paid = true := by
  unfold Gate.pick at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h; rfl

/-- The compiler can produce the first layer as a gate-level circuit too.
Each charged gate reads two original inputs, even when later readers share
one of its outputs or two different affine gates compute the same bit. -/
theorem front_spec (d : CutSchedule N) :
    gates (front d) = ((ordered d N Fin.val).filterMap (fun g => g.pick N)).length ∧
      ∀ x, ((front d).observe x).2 = (interface d).map (Form.eval x) := by
  obtain ⟨sz,ev⟩ := first_layer_spec (interface d) id ([] : List (Fin N))
  refine ⟨?_,fun x => by simpa [front] using ev x⟩
  unfold front
  rw [sz]
  unfold interface sources
  rw [List.countP_append]
  have a (gs : List Gate) : (gs.filterMap (fun g => g.pick N)).countP Form.paid =
      (gs.filterMap (fun g => g.pick N)).length := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      cases e : g.pick N with
      | none => simpa [e] using ih
      | some f => simp [e,paid_pick g e,ih]
  rw [a]; simp [List.countP_map,Function.comp_def,Form.paid]

def Form.coeff (i : Fin N) : Form N → Bool
  | .row j => decide (i=j)
  | .pair _ l r _ => decide (i=l) ^^ decide (i=r)

def Form.offset : Form N → Bool
  | .row _ => false
  | .pair _ _ _ s => s

private def dot (f : Fin N → Bool) (x : Assignment N) : List (Fin N) → Bool
  | [] => false
  | i::is => (x i && f i) ^^ dot f x is

private theorem dot_single (js : List (Fin N)) (nd : js.Nodup) (x : Assignment N) (r : Fin N) :
    dot (fun i => decide (i=r)) x js = if r∈js then x r else false := by
  induction js with
  | nil => simp [dot]
  | cons j js ih =>
    have ⟨absent,dt⟩ := List.nodup_cons.mp nd
    by_cases e : r=j
    · subst r; simp [dot,ih dt,absent]
    · simp [dot,ih dt,e,Ne.symm e]

private theorem dot_xor (a b : Fin N → Bool) (x : Assignment N) (js : List (Fin N)) :
    dot (fun i => a i ^^ b i) x js = (dot a x js ^^ dot b x js) := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    simp only [dot,ih]
    cases x i <;> cases a i <;> cases b i <;> cases dot a x js <;> cases dot b x js <;> rfl

/-- Explicit affine column for each original raw coordinate. A repeated
endpoint cancels over GF(2). Physical gate identity is kept separately. -/
theorem columns_for (fs : Fin k → Form N) (x : Assignment N) :
    (fun j : Fin k => (fs j).eval x) =
      affineTranscript (fun i j => (fs j).coeff i) (List.finRange N) (fun j => (fs j).offset) x := by
  funext j
  have scalar (js : List (Fin N)) :
      columnSum (fun i t => (fs t).coeff i) js x j = dot (fun i => (fs j).coeff i) x js := by
    induction js with
    | nil => rfl
    | cons i js ih => simp only [columnSum,dot,ih]
  simp only [affineTranscript,scalar]
  cases h : fs j with
  | row i => simp [Form.eval,Form.offset,Form.coeff,dot_single _ (List.nodup_finRange _)]
  | pair id l r s =>
    simp [Form.eval,Form.offset,Form.coeff,dot_xor,dot_single _ (List.nodup_finRange _)]
    cases s <;> cases x l <;> cases x r <;> rfl

theorem columns (fs : List (Form N)) (x : Assignment N) :
    (fun j : Fin fs.length => fs[j].eval x) =
      affineTranscript (fun i j => fs[j].coeff i) (List.finRange N) (fun j => fs[j].offset) x :=
  columns_for (fun j => fs[j]) x

/-- Semantic endpoint in the affine transcript convention used by the rank
and entropy lemmas. No external factorization certificate is supplied. -/
theorem affine_suffix (d : CutSchedule N) (x : Assignment N) :
    let fs := interface d
    ((suffix d).observe (affineTranscript (fun i j => fs[j].coeff i)
      (List.finRange N) (fun j => fs[j].offset) x)).2 = (d.observe x).2 := by
  dsimp only
  rw [← columns (interface d) x]
  exact (extraction d).2.2 x

private theorem reads_cons (g : Gate) (gs : List Gate) (outs : List Nat) :
    reads (g::gs) outs = g.l :: g.r :: reads gs outs := rfl

private theorem slot_eq {seen : List Nat} (nd : seen.Nodup) {a : Nat}
    (mem : a∈seen) (j : Fin seen.length) : slot seen a mem = j ↔ a=seen[j] := by
  constructor
  · intro h
    have g : seen[(slot seen a mem).val] = a := List.getElem_idxOf (List.idxOf_lt_length_of_mem mem)
    exact g.symm.trans (congrArg (fun k : Fin seen.length => seen[k]) h)
  · intro h
    apply Fin.ext
    simpa [slot,h] using nd.idxOf_getElem j.val j.isLt

private theorem build_live (seen : List Nat) (gs : List Gate) (outs : List Nat)
    (ready : Ready seen gs outs) (fresh : (seen ++ gs.map Gate.id).Nodup) (j : Fin seen.length) :
    0 < uses (build seen gs outs ready) j ↔ seen[j] ∈ reads gs outs := by
  have nd := (List.nodup_append.mp fresh).1
  induction gs generalizing seen with
  | nil =>
    change 0 < (outs.attach.map _).count j ↔ seen[j]∈outs
    rw [List.count_pos_iff, List.mem_map]
    constructor
    · rintro ⟨i,_,h⟩
      exact (slot_eq nd _ j |>.mp h) ▸ i.property
    · intro h
      exact ⟨⟨seen[j],h⟩,List.mem_attach _ _,(slot_eq nd _ j).mpr rfl⟩
  | cons g gs ih =>
    have nf : ((g.id :: seen) ++ gs.map Gate.id).Nodup :=
      (List.perm_middle (a:=g.id) (l₁:=seen) (l₂:=gs.map Gate.id)).nodup_iff.mp fresh
    have tail := ih (g.id::seen) ready.2.2 nf j.succ (List.nodup_append.mp nf).1
    change 0 < uses (build (g.id :: seen) gs outs _) j.succ ↔ seen[j]∈reads gs outs at tail
    simp only [build,uses,reads_cons,List.mem_cons]
    have a := slot_eq nd ready.1 j
    have b := slot_eq nd ready.2.1 j
    split <;> split <;> grind

private theorem original_use (d : CutSchedule w) (id : Nat) (name : Fin w → Nat) (i : Fin w)
    (live : 0 < uses d i) : name i ∈ reads (ordered d id name) (AnchorFailure.outputNames d id name) := by
  induction d generalizing id with
  | outputs outs => exact List.mem_map.mpr ⟨i,List.count_pos_iff.mp live,rfl⟩
  | gate _ l r _ rest ih =>
    simp only [ordered,reads_cons,List.mem_cons]
    by_cases left : l=i
    · exact Or.inl (congrArg name left.symm)
    by_cases right : r=i
    · exact Or.inr (Or.inl (congrArg name right.symm))
    exact Or.inr (Or.inr (ih (id+1) (Fin.cases id name) i.succ (by simpa [uses,left,right] using live)))

private theorem gate_read (d : CutSchedule w) (id : Nat) (name : Fin w → Nat)
    (trim : ∀ i ∈ internalUses d, 0<i) :
    ∀ g ∈ ordered d id name, g.id ∈ reads (ordered d id name) (AnchorFailure.outputNames d id name) := by
  induction d generalizing id with
  | outputs => simp [ordered]
  | gate _ l r _ rest ih =>
    intro g h
    simp only [ordered,reads_cons,List.mem_cons]
    apply Or.inr; apply Or.inr
    rcases List.mem_cons.mp h with rfl | later
    · exact original_use rest (id+1) (Fin.cases id name) 0 (trim _ (.head _))
    · exact ih (id+1) (Fin.cases id name) (fun k hk => trim k (.tail _ hk)) g later

private theorem high_read (N i : Nat) (large : N≤i) (gs : List Gate) (outs : List Nat) :
    i ∈ reads gs outs → i ∈ reads (kept N gs) outs := by
  induction gs with
  | nil => exact id
  | cons g gs ih =>
    cases e : g.pick N with
    | none => simp [kept,e,reads_cons] at *; grind
    | some f =>
      have ⟨_,l,r,_⟩ := pick_spec e
      simp [kept,e,reads_cons,show i≠g.l by omega,show i≠g.r by omega] at *
      exact ih

private theorem interface_fresh (d : CutSchedule N) :
    ((interface d).map Form.name ++ (kept N (ordered d N Fin.val)).map Gate.id).Nodup := by
  let gs := ordered d N Fin.val
  let outs := AnchorFailure.outputNames d N Fin.val
  let fronts := (gs.filterMap (fun g => g.pick N)).map Form.name
  let raws := ((List.finRange N).filter (fun i => (reads (kept N gs) outs).contains i.val)).map Fin.val
  have hs : (interface d).map Form.name = fronts ++ raws := by
    simp [interface,sources,fronts,raws,gs,outs,List.map_map,Function.comp_def,Form.name]
  have perm := checked_names gs N
  have allId := ids d N Fin.val
  have idrange (i : Nat) (h : i∈fronts ++ (kept N gs).map Gate.id) : N≤i := by
    have hi := perm.mem_iff.mp h
    change i ∈ (ordered d N Fin.val).map Gate.id at hi
    rw [allId] at hi
    exact (List.mem_range'_1.mp hi).1
  have unique : (fronts ++ (kept N gs).map Gate.id).Nodup := perm.nodup_iff.mpr (by
    rw [show gs=ordered d N Fin.val from rfl,allId]; exact List.nodup_range')
  have rawSmall (a : Nat) (h : a ∈ raws) : a<N := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact i.isLt
  have rawNd : raws.Nodup := List.Pairwise.map _ (fun a b ne h => ne (Fin.ext h)) ((List.nodup_finRange N).filter _)
  have ⟨frontNd,keepNd,separate⟩ := List.nodup_append.mp unique
  show ((interface d).map Form.name ++ (kept N gs).map Gate.id).Nodup
  rw [hs]
  apply List.nodup_append.mpr
  refine ⟨List.nodup_append.mpr ⟨frontNd,rawNd,?_⟩,keepNd,?_⟩
  · intro a ha b hb eq
    have := idrange _ (List.mem_append_left _ ha)
    have := rawSmall _ hb; omega
  · intro a ha b hb eq
    rcases List.mem_append.mp ha with fr | rw
    · exact separate _ fr _ hb eq
    · have := idrange _ (List.mem_append_right _ hb)
      have := rawSmall _ rw; omega

/-- For a trimmed original output cone every interface input is physically
live. The count includes the selector even when it selects an unmodified raw. -/
theorem live_interface (d : CutSchedule N) (trim : ∀ i ∈ internalUses d, 0<i)
    (j : Fin (interface d).length) : 0 < uses (suffix d) j := by
  let gs := ordered d N Fin.val
  let outs := AnchorFailure.outputNames d N Fin.val
  let fronts := (gs.filterMap (fun g => g.pick N)).map Form.name
  let raws := ((List.finRange N).filter (fun i => (reads (kept N gs) outs).contains i.val)).map Fin.val
  have hs : (interface d).map Form.name = fronts ++ raws := by
    simp [interface,sources,fronts,raws,gs,outs,List.map_map,Function.comp_def,Form.name]
  have high (g : Gate) (mem : g∈gs) : N≤g.id := by
    have h := List.mem_map_of_mem (f:=Gate.id) mem
    rw [show gs=ordered d N Fin.val from rfl, ids] at h
    exact (List.mem_range'_1.mp h).1
  have fresh := interface_fresh d
  have read {a : Nat} (ha : a∈(interface d).map Form.name) : a∈reads (kept N gs) outs := by
    rw [hs] at ha
    rcases List.mem_append.mp ha with fr | rw
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp fr
      obtain ⟨g,hg,eg⟩ := List.mem_filterMap.mp hf
      apply high_read _ _ (by rw [(pick_spec eg).1]; exact high _ hg)
      rw [(pick_spec eg).1]
      exact gate_read d N Fin.val trim g hg
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp rw
      exact List.contains_iff_mem.mp (List.mem_filter.mp hi).2
  have castUses {u v : Nat} (e : u=v) (c : CutSchedule u) (q : Fin v) :
      uses (e ▸ c) q = uses c (Fin.cast e.symm q) := by cases e; rfl
  unfold suffix
  rw [castUses]
  apply (build_live _ _ _ _ fresh _).mpr
  exact read (List.getElem_mem _)

private def HasReader (gs : List Gate) (outs : List Nat) : Prop :=
  match gs with
  | [] => True
  | g::tail => g.id ∈ reads tail outs ∧ HasReader tail outs

private theorem kept_reader (d : CutSchedule w) (id : Nat) (name : Fin w → Nat) (large : N≤id)
    (trim : ∀ i ∈ internalUses d, 0<i) :
    HasReader (kept N (ordered d id name)) (AnchorFailure.outputNames d id name) := by
  induction d generalizing id with
  | outputs => trivial
  | gate f l r cut rest ih =>
    let g : Gate := ⟨id,f,name l,name r⟩
    have tail := ih (id+1) (Fin.cases id name) (by omega) (fun i m => trim i (.tail _ m))
    cases e : g.pick N with
    | some p => simpa [ordered,kept,← show g=⟨id,f,name l,name r⟩ from rfl,e,AnchorFailure.outputNames] using tail
    | none =>
      simp only [ordered,AnchorFailure.outputNames,kept,List.filter_cons,
        ← show g=⟨id,f,name l,name r⟩ from rfl,e,Option.isNone_none,ite_true]
      exact ⟨high_read N id large _ _ (original_use rest (id+1) (Fin.cases id name) 0
        (trim _ (.head _))),tail⟩

private theorem build_trimmed (seen : List Nat) (gs : List Gate) (outs : List Nat)
    (ready : Ready seen gs outs) (fresh : (seen ++ gs.map Gate.id).Nodup)
    (used : HasReader gs outs) :
    ∀ n ∈ internalUses (build seen gs outs ready), 0<n := by
  induction gs generalizing seen with
  | nil => simp [build,internalUses]
  | cons g gs ih =>
    have nf : ((g.id :: seen) ++ gs.map Gate.id).Nodup :=
      (List.perm_middle (a:=g.id) (l₁:=seen) (l₂:=gs.map Gate.id)).nodup_iff.mp fresh
    intro n m
    rcases List.mem_cons.mp m with rfl | later
    · exact (build_live _ _ _ _ nf 0).mpr used.1
    · exact ih (g.id::seen) ready.2.2 nf used.2 n later

theorem suffix_trimmed (d : CutSchedule N) (trim : ∀ n ∈ internalUses d, 0<n) :
    ∀ n ∈ internalUses (suffix d), 0<n := by
  have shape {k v : Nat} (e : k=v) (c : CutSchedule k) :
      internalUses (e ▸ c) = internalUses c := by cases e; rfl
  unfold suffix
  rw [shape]
  apply build_trimmed _ _ _ _ (interface_fresh d)
  exact kept_reader d N Fin.val (Nat.le_refl _) trim

private def EssentialGate (g : Gate) : Prop :=
  g.l ≠ g.r ∧ ∃ p : SignedPathGate, ∀ x y, p.eval x y = g.op x y

private theorem named_essential (d : CutSchedule w) (id : Nat) (name : Fin w → Nat)
    (inj : Function.Injective name) (old : ∀ i, name i < id) (ess : NormalizeBinaryDAG.Essential d) :
    ∀ g ∈ ordered d id name, EssentialGate g := by
  induction d generalizing id with
  | outputs => simp [ordered]
  | gate f l r cut rest ih =>
    intro g h
    rcases List.mem_cons.mp h with rfl | later
    · exact ⟨fun e => ess.1 (inj e),ess.2.1⟩
    · apply ih (id+1) (Fin.cases id name) _ _ ess.2.2 g later
      · intro i j same
        cases i using Fin.cases <;> cases j using Fin.cases <;> simp_all
        all_goals grind
      · exact fun i => Fin.cases (by simp) (fun j => by simp; have := old j; omega) i

private theorem build_essential (seen : List Nat) (gs : List Gate) (outs : List Nat)
    (ready : Ready seen gs outs) (proper : ∀ g ∈ gs, EssentialGate g) :
    NormalizeBinaryDAG.Essential (build seen gs outs ready) := by
  induction gs generalizing seen with
  | nil => trivial
  | cons g gs ih =>
    refine ⟨?_,(proper g (.head _)).2,ih (g.id::seen) ready.2.2 (fun v h => proper v (.tail _ h))⟩
    intro same
    have eq := congrArg (fun j : Fin seen.length => seen[j]) same
    exact (proper g (.head _)).1 (by simpa [slot, List.getElem_idxOf] using eq)

theorem suffix_essential (d : CutSchedule N) (ess : NormalizeBinaryDAG.Essential d) :
    NormalizeBinaryDAG.Essential (suffix d) := by
  have castEss {u v : Nat} (e : u=v) (c : CutSchedule u) :
      NormalizeBinaryDAG.Essential c → NormalizeBinaryDAG.Essential (e ▸ c) := by cases e; exact id
  apply castEss
  apply build_essential
  exact fun g h => named_essential d N Fin.val (fun _ _ => Fin.ext) (fun i => i.isLt) ess g
    (List.mem_filter.mp h).1

end PnpResearch.AffineFrontExtraction
