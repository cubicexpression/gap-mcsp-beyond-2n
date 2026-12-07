import PnpResearch.PhysicalPinSavings
import PnpResearch.GroupForestAudit
import PnpResearch.AnchorProjectionInterface

namespace PnpResearch.SameRawNormalization

open GroupForest PinMatchingAudit

/-- Every computed Boolean value in chronological order, whether or not
the corresponding cut annotation asks the observer to report it. -/
def values (d : CutSchedule w) (x : Assignment w) : List Bool :=
  match d with
  | .outputs _ => []
  | .gate f l r _ tail =>
    let b := f (x l) (x r)
    b :: values tail (extend b x)

def indexSum (d : CutSchedule w) (id : Nat) (name : Fin w → Nat) : Nat :=
  match d with
  | .outputs _ => 0
  | .gate _ l r _ tail => name l + name r + indexSum tail (id+1) (Fin.cases id name)

/-- One identified physical successor, in either port order and with
arbitrarily many intervening gates. -/
inductive Reader : {w : Nat} → Fin w → Fin w → CutSchedule w → Type where
  | left (op : Bool → Bool → Bool) (cut : Bool) (tail : CutSchedule (w+1)) :
      Reader raw src (.gate op src raw cut tail)
  | right (op : Bool → Bool → Bool) (cut : Bool) (tail : CutSchedule (w+1)) :
      Reader raw src (.gate op raw src cut tail)
  | later (op : Bool → Bool → Bool) (l r : Fin w) (cut : Bool) {tail}
      (rest : Reader raw.succ src.succ tail) : Reader raw src (.gate op l r cut tail)

def Reader.edit {raw src : Fin w} {d : CutSchedule w} (atGate : Reader raw src d) (side : Fin w) (f : Bool → Bool → Bool) : CutSchedule w :=
  match atGate with
  | .left op cut tail => .gate (fun s x => op (f x s) x) side raw cut tail
  | .right op cut tail => .gate (fun x s => op x (f x s)) raw side cut tail
  | .later op l r cut rest => .gate op l r cut (rest.edit side.succ f)

private theorem Reader.sound {raw src : Fin w} {d : CutSchedule w} (h : Reader raw src d) (side : Fin w) (f : Bool → Bool → Bool)
    (x : Assignment w) (eq : x src = f (x raw) (x side)) :
    (h.edit side f).observe x = d.observe x ∧ values (h.edit side f) x = values d x := by
  induction h with
  | left | right => simp only [edit,CutSchedule.observe,values,eq]; exact ⟨True.intro,True.intro⟩
  | later op l r cut rest ih =>
    have tail := ih side.succ (extend (op (x l) (x r)) x) eq
    cases cut <;> simp [edit,CutSchedule.observe,values,tail.1,tail.2]

private theorem Reader.counts {raw src : Fin w} {d : CutSchedule w} (h : Reader raw src d) (side : Fin w) (f : Bool → Bool → Bool) :
    internalUses (h.edit side f) = internalUses d ∧ gates (h.edit side f) = gates d ∧
    selectors (h.edit side f) = selectors d ∧
    ∀ j, uses (h.edit side f) j + (if src=j then 1 else 0) =
      uses d j + (if side=j then 1 else 0) := by
  induction h with
  | left | right =>
    refine ⟨rfl,rfl,rfl,fun j => ?_⟩
    simp only [edit,uses]; omega
  | later op l r cut rest ih =>
    obtain ⟨counts,cost,sel,ports⟩ := ih side.succ
    have zero := ports 0
    simp only [Fin.succ_ne_zero,ite_false,Nat.add_zero] at zero
    refine ⟨by simp only [edit,internalUses,counts,zero],congrArg (·+1) cost,sel,?_⟩
    intro j
    have tail := ports j.succ
    simp only [Fin.succ_inj] at tail
    simp only [edit,uses]; omega

private theorem Reader.indices {raw src : Fin w} {d : CutSchedule w} (h : Reader raw src d) (side : Fin w) (f : Bool → Bool → Bool)
    (id : Nat) (name : Fin w → Nat) :
    indexSum (h.edit side f) id name + name src = indexSum d id name + name side := by
  induction h generalizing id with
  | left | right => simp only [indexSum,edit]; omega
  | later op l r cut tail ih =>
    have step := ih side.succ (id+1) (Fin.cases id name)
    simp only [Fin.cases_succ] at step
    simp only [indexSum,edit]; omega

/-- Locate first the reader of an actual raw, then a successor that also
reads it. A deeper source can be separated from the input by any prefix. -/
inductive Location : {w : Nat} → (Fin w → Bool) → CutSchedule w → Type where
  | left (row side : Fin w) (isRaw : isInput row = true) (f : Bool → Bool → Bool)
      (cut : Bool) {tail} (read : Reader row.succ 0 tail) : Location isInput (.gate f row side cut tail)
  | right (row side : Fin w) (isRaw : isInput row = true) (f : Bool → Bool → Bool)
      (cut : Bool) {tail} (read : Reader row.succ 0 tail) : Location isInput (.gate f side row cut tail)
  | later (op : Bool → Bool → Bool) (l r : Fin w) (cut : Bool) {tail}
      (rest : Location (extend false isInput) tail) : Location isInput (.gate op l r cut tail)

def Location.edit {d : CutSchedule w} (h : Location isInput d) : CutSchedule w :=
  match h with
  | .left row side _ f cut rd => .gate f row side cut (rd.edit side.succ f)
  | .right row side _ f cut rd => .gate f side row cut (rd.edit side.succ (fun x y => f y x))
  | .later op l r cut rest => .gate op l r cut rest.edit

theorem Location.sound {d : CutSchedule w} (h : Location isInput d) (x : Assignment w) :
    h.edit.observe x = d.observe x ∧ values h.edit x = values d x := by
  induction h with
  | left row side _ f cut rd =>
    have z := rd.sound side.succ f (extend (f (x row) (x side)) x) rfl
    cases cut <;> simp [edit,CutSchedule.observe,values,z.1,z.2]
  | right row side _ f cut rd =>
    have z := rd.sound side.succ (fun x y => f y x) (extend (f (x side) (x row)) x) rfl
    cases cut <;> simp [edit,CutSchedule.observe,values,z.1,z.2]
  | later op l r cut rest ih =>
    have z := ih (extend (op (x l) (x r)) x)
    cases cut <;> simp [edit,CutSchedule.observe,values,z.1,z.2]

theorem Location.decreases {d : CutSchedule w} (h : Location isInput d) (id : Nat) (name : Fin w → Nat)
    (early : ∀ i,name i < id) : indexSum h.edit id name < indexSum d id name := by
  induction h generalizing id with
  | left row side _ f cut rd =>
    have z := rd.indices side.succ f (id+1) (Fin.cases id name)
    simp only [Fin.cases_zero,Fin.cases_succ] at z
    have e := early side
    simp only [edit,indexSum]; omega
  | right row side _ f cut rd =>
    have z := rd.indices side.succ (fun x y => f y x) (id+1) (Fin.cases id name)
    simp only [Fin.cases_zero,Fin.cases_succ] at z
    have e := early side
    simp only [edit,indexSum]; omega
  | later op l r cut rest ih =>
    have z := ih (id+1) (Fin.cases id name) (fun j => Fin.cases (Nat.lt_succ_self id) (fun k => Nat.lt_succ_of_lt (early k)) j)
    simp only [edit,indexSum]; omega

def Location.shared {d : CutSchedule w} (h : Location isInput d) : Prop :=
  match h with
  | @left _ _ _ _ _ _ _ tail _ | @right _ _ _ _ _ _ _ tail _ => 2 ≤ uses tail 0
  | .later _ _ _ _ rest => rest.shared

def Trimmed (d : CutSchedule w) : Prop := ∀ k ∈ internalUses d, 0 < k

private theorem Location.geometry {d : CutSchedule w} (h : Location isInput d) :
    gates h.edit = gates d ∧ selectors h.edit = selectors d ∧
    (∀ j, uses d j ≤ uses h.edit j) ∧ (Trimmed d → h.shared → Trimmed h.edit) ∧
    (¬h.shared → 0 ∈ internalUses h.edit) := by
  induction h with
  | left row side raw f cut rd =>
    obtain ⟨g,c,s,p⟩ := rd.counts side.succ f
    have head := p 0
    simp only [ite_true,Fin.succ_ne_zero,ite_false,Nat.add_zero] at head
    refine ⟨congrArg (·+1) c,s,?_,?_,?_⟩
    · intro j; have := p j.succ; simp only [ite_eq_right (Ne.symm (Fin.succ_ne_zero j)),Nat.add_zero] at this
      simp only [edit,uses]; omega
    · intro tr sh k hk
      rcases List.mem_cons.mp hk with rfl | tail
      · change 2 ≤ uses _ 0 at sh; omega
      · exact tr k (.tail _ (g ▸ tail))
    · intro small
      change ¬2 ≤ uses _ 0 at small
      apply List.mem_cons.mpr (Or.inl _); omega
  | right row side raw f cut rd =>
    obtain ⟨g,c,s,p⟩ := rd.counts side.succ (fun x y => f y x)
    have head := p 0
    simp only [ite_true,Fin.succ_ne_zero,ite_false,Nat.add_zero] at head
    refine ⟨congrArg (·+1) c,s,?_,?_,?_⟩
    · intro j; have := p j.succ; simp only [ite_eq_right (Ne.symm (Fin.succ_ne_zero j)),Nat.add_zero] at this
      simp only [edit,uses]; omega
    · intro tr sh k hk
      rcases List.mem_cons.mp hk with rfl | tail
      · change 2 ≤ uses _ 0 at sh; omega
      · exact tr k (.tail _ (g ▸ tail))
    · intro small
      change ¬2 ≤ uses _ 0 at small
      apply List.mem_cons.mpr (Or.inl _); omega
  | later op l r cut rest ih =>
    obtain ⟨g,sel,ports,trim,sole⟩ := ih
    refine ⟨congrArg (·+1) g,sel,fun j => Nat.add_le_add_left (ports j.succ) _,?_,?_⟩
    · intro tr sh k hk; rcases List.mem_cons.mp hk with rfl | tail
      · exact Nat.lt_of_lt_of_le (tr _ (.head _)) (ports 0)
      · exact trim (fun i hi => tr i (.tail _ hi)) sh k tail
    · exact fun h => .tail _ (sole h)

/-- Internal fan-out beyond one use, including the final selector. -/
def excess (d : CutSchedule w) := ((internalUses d).map (fun n => n-1)).sum

private theorem trimmed_sum (xs : List Nat) (h : ∀ i ∈ xs, 0 < i) :
    (xs.map (fun n => n-1)).sum + xs.length = xs.sum := by
  induction xs with
  | nil => rfl
  | cons n ns ih =>
    have pos := h n (.head _)
    have tail := ih (fun i hi => h i (.tail _ hi))
    simp only [List.map_cons,List.sum_cons,List.length_cons]; omega

private theorem fin_mono (n : Nat) (f g : Fin n → Nat) (le : ∀ i, f i ≤ g i) : sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (le 0) (ih _ _ (fun i => le i.succ))

private theorem gate_len (d : CutSchedule w) : (internalUses d).length = gates d := by
  induction d <;> simp_all [internalUses,gates]

/-- Every gate in a trimmed cone uses one internal port. The remaining
internal fan-out and the raw ports account for the entire circuit. -/
theorem raw_excess_identity (d : CutSchedule w) (tr : Trimmed d) :
    sumFin w (uses d) + excess d = gates d + selectors d := by
  have a := trimmed_sum _ tr
  have b := port_total d
  rw [gate_len] at a b
  unfold excess
  omega

/-- For a shared source in a trimmed cone the entire computed-wire
fan-out excess can only decrease. The other port can itself be shared. -/
theorem Location.shared_cost {d : CutSchedule w} (h : Location isInput d) (tr : Trimmed d) (sh : h.shared) :
    gates h.edit = gates d ∧ Trimmed h.edit ∧ excess h.edit ≤ excess d := by
  have ⟨size,selector,inc,trim,_⟩ := h.geometry
  have trim' := trim tr sh
  have raw := fin_mono w _ _ inc
  have old := port_total d
  have new := port_total h.edit
  have a := trimmed_sum _ tr
  have b := trimmed_sum _ trim'
  rw [gate_len] at old new a b
  exact ⟨size,trim',by unfold excess; omega⟩

private def rename (d : CutSchedule w) (wire : Fin w → Fin v) : CutSchedule v :=
  match d with
  | .outputs outs => .outputs (outs.map wire)
  | .gate op i j cut rest => .gate op (wire i) (wire j) cut
      (rename rest (Fin.cases 0 (fun i => (wire i).succ)))

private theorem rename_law (d : CutSchedule w) (wire : Fin w → Fin v) :
    gates (rename d wire) = gates d ∧
    ∀ x, ((rename d wire).observe x).2 = (d.observe (fun i => x (wire i))).2 := by
  induction d generalizing v with
  | outputs => exact ⟨rfl,fun _ => by simp [rename,CutSchedule.observe,List.map_map,Function.comp_def]⟩
  | gate f i j cut rest ih =>
    obtain ⟨size,correct⟩ := ih (Fin.cases (0 : Fin (v+1)) (fun i => (wire i).succ))
    refine ⟨congrArg (·+1) size,fun x => ?_⟩
    let a := f (x (wire i)) (x (wire j))
    have h := correct (extend a x)
    have frontier : (fun k => extend a x (Fin.cases (0 : Fin (v+1)) (fun j => (wire j).succ) k)) =
        extend a (fun j => x (wire j)) := funext (fun k => Fin.cases rfl (fun _ => rfl) k)
    rw [frontier] at h
    cases cut <;> exact h

private theorem prune (d : CutSchedule w) (bad : 0 ∈ internalUses d) :
    ∃ e : CutSchedule w, gates e < gates d ∧ ∀ x, (e.observe x).2 = (d.observe x).2 := by
  induction d with
  | outputs => contradiction
  | gate f i j cut rest ih =>
    rcases List.mem_cons.mp bad with head | tail
    · let wire : Fin (_+1) → Fin _ := Fin.cases i id
      obtain ⟨sz,correct⟩ := rename_law rest wire
      refine ⟨rename rest wire,by change _ < gates rest+1; omega,fun x => ?_⟩
      have h := AnchorProjection.agreement_on_reads rest (fun k => x (wire k)) (extend (f (x i) (x j)) x)
        (fun k => Fin.cases (fun pos => False.elim (by omega)) (fun _ _ => rfl) k)
      cases cut <;> exact (correct x).trans h
    · obtain ⟨smaller,size,correct⟩ := ih tail
      refine ⟨.gate f i j cut smaller,Nat.succ_lt_succ size,fun x => ?_⟩
      cases cut <;> exact correct _

def Minimum (d : CutSchedule w) : Prop := ∀ e : CutSchedule w,
  (∀ x, (e.observe x).2 = (d.observe x).2) → gates d ≤ gates e

theorem Location.shared_of_minimum {d : CutSchedule w} (h : Location isInput d) (minimum : Minimum d) : h.shared := by
  apply Classical.byContradiction
  intro no
  have geom := h.geometry
  obtain ⟨e,lt,yes⟩ := prune h.edit (geom.2.2.2.2 no)
  have le := minimum e (fun x => (yes x).trans (congrArg Prod.snd (h.sound x).1))
  omega

/-- Finite descent on the actual operands produces a physical circuit
without any same-raw source/successor pair. Every gate has the same full
truth function at its original position, and every cut annotation survives. -/
theorem normalize (d : CutSchedule w) (minimum : Minimum d) (trim : Trimmed d) :
    ∃ e : CutSchedule w, (¬ Nonempty (Location (fun _ => true) e)) ∧ Trimmed e ∧
      gates e = gates d ∧ excess e ≤ excess d ∧
      (∀ x, e.observe x = d.observe x ∧ values e x = values d x) := by
  classical
  by_cases none : ¬ Nonempty (Location (fun _ => true) d)
  · exact ⟨d,none,trim,rfl,Nat.le_refl _,fun _ => ⟨rfl,rfl⟩⟩
  · have present : Nonempty (Location (fun _ => true) d) := Classical.byContradiction
      (fun no => none no)
    obtain ⟨p⟩ := present
    have ⟨size,tr,k⟩ := p.shared_cost trim (p.shared_of_minimum minimum)
    have m : Minimum p.edit := fun e h => size ▸ minimum e
      (fun x => (h x).trans (congrArg Prod.snd (p.sound x).1))
    have lower := p.decreases w Fin.val (fun i => i.isLt)
    obtain ⟨e,endp,t,c,kk,ok⟩ := normalize p.edit m tr
    exact ⟨e,endp,t,c.trans size,Nat.le_trans kk k,fun x =>
      ⟨(ok x).1.trans (p.sound x).1,(ok x).2.trans (p.sound x).2⟩⟩
termination_by indexSum d w Fin.val

open PhysicalPinReduction NormalizeBinaryDAG

/-- The paper's size comparison allows signs at the output selector. -/
def SignedMinimum (d : CutSchedule w) : Prop := ∀ n : Net w,
  (∀ x, n.eval x = (d.observe x).2) → gates d ≤ n.size

theorem minimum_of_signed {d : CutSchedule w} (m : SignedMinimum d) : Minimum d := by
  intro e agree
  obtain ⟨n,_,cost,ok⟩ := normalized_trimmed e
  exact Nat.le_trans (m n (fun x => (ok x).trans (agree x))) cost

private theorem unary_literal (f : Bool → Bool) (i : Fin w) :
    ∃ a : Literal w, ∀ x, a.value x = f (x i) := by
  cases l : f false <;> cases r : f true
  · exact ⟨.fixed false,fun x => by cases x i <;> simp [Literal.value,l,r]⟩
  · exact ⟨.wire i false,fun x => by cases z : x i <;> simp [Literal.value,l,r,z]⟩
  · exact ⟨.wire i true,fun x => by cases z : x i <;> simp [Literal.value,l,r,z]⟩
  · exact ⟨.fixed true,fun x => by cases x i <;> simp [Literal.value,l,r]⟩

private theorem single_literal (op : Bool → Bool → Bool) (l r : Fin w)
    (bad : ¬ (l≠r ∧ ∃ g : SignedPathGate, ∀ a b, g.eval a b = op a b)) :
    ∃ lit : Literal w, ∀ x, lit.value x = op (x l) (x r) := by
  by_cases same : l=r
  · subst r; exact unary_literal (fun a => op a a) l
  by_cases left : ∃ b,op false b ≠ op true b
  · by_cases right : ∃ a,op a false ≠ op a true
    · exact False.elim (bad ⟨same,SignedPathGate.exists_for_essential op left right⟩)
    · obtain ⟨v,h⟩ := unary_literal (fun a => op a false) l
      refine ⟨v,fun x => (h x).trans ?_⟩
      cases z : x r
      · rfl
      · exact Classical.byContradiction (fun ne => right ⟨x l,ne⟩)
  · obtain ⟨v,h⟩ := unary_literal (op false) r
    refine ⟨v,fun x => (h x).trans ?_⟩
    cases z : x l
    · rfl
    · exact Classical.byContradiction (fun ne => left ⟨x r,ne⟩)

private theorem nonessential_smaller (d : CutSchedule w) (bad : ¬ Essential d) :
    ∃ n : Net w, n.size < gates d ∧ ∀ x, n.eval x = (d.observe x).2 := by
  induction d with
  | outputs => exact False.elim (bad trivial)
  | gate f l r cut rest ih =>
    by_cases head : l≠r ∧ ∃ g : SignedPathGate, ∀ a b, g.eval a b = f a b
    · obtain ⟨ne,g,truth⟩ := head
      obtain ⟨n,sz,ok⟩ := ih (fun h => bad ⟨ne,⟨g,truth⟩,h⟩)
      refine ⟨.gate g l r ne n,Nat.succ_lt_succ sz,fun x => ?_⟩
      simp only [Net.eval,truth,ok]; cases cut <;> rfl
    · obtain ⟨v,lit⟩ := single_literal f l r head
      let env : Fin (_+1) → Literal _ := Fin.cases v (fun i => .wire i false)
      obtain ⟨n,sz,ok⟩ := NormalizeBinaryDAG.normalize rest env
      refine ⟨n,by change _ < gates rest+1; omega,fun x => ?_⟩
      have bank : (fun i => (env i).value x) = extend (f (x l) (x r)) x := by
        funext i; exact Fin.cases (lit x) (fun i => by simp [env,Literal.value,extend]) i
      rw [ok,bank]; cases cut <;> rfl

theorem essential_of_signed {d : CutSchedule w} (m : SignedMinimum d) : Essential d := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨n,less,eq⟩ := nonessential_smaller d bad
  have := m n eq
  omega

/-- In the signed B₂ extremum the result of the descent is essential,
preserves every named gate on all menu inputs, and preserves minimal size. -/
theorem normalize_essential (d : CutSchedule w) (m : SignedMinimum d) (trim : Trimmed d) :
    ∃ e : CutSchedule w, (¬ Nonempty (Location (fun _ => true) e)) ∧ Essential e ∧ SignedMinimum e ∧
      Trimmed e ∧ gates e = gates d ∧ excess e ≤ excess d ∧
      ∀ x, e.observe x = d.observe x ∧ values e x = values d x := by
  obtain ⟨e,none,clean,size,charge,same⟩ := normalize d (minimum_of_signed m) trim
  have emin : SignedMinimum e := fun n ok => size ▸ m n
    (fun x => (ok x).trans (congrArg Prod.snd (same x).1))
  exact ⟨e,none,essential_of_signed emin,emin,clean,size,charge,same⟩

end PnpResearch.SameRawNormalization
