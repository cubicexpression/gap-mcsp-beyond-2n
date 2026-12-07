import PnpResearch.TwoAnchorGap
import PnpResearch.SameRawNormalization

namespace PnpResearch.PrivateXorProjection

open GroupForest PinMatchingAudit

/-- A chronological schedule with one named private coordinate chosen at
each contracted XOR/XNOR. A raw-pair gate has only one chosen pivot. -/
inductive Chart (n : Nat) : Nat → Type where
  | out (ls : List (Fin w)) : Chart n w
  | keep (op : Bool → Bool → Bool) (l r : Fin w) (cut : Bool) (tail : Chart n (w+1)) : Chart n w
  | swap (pivot : Fin n) (raw side : Fin w) (sign cut : Bool) (tail : Chart n (w+1)) : Chart n w

namespace Chart

def original : Chart n w → CutSchedule w
  | .out ls => .outputs ls
  | .keep f l r cut t => .gate f l r cut t.original
  | .swap _ raw side s cut t => .gate (fun x y => x ^^ (y ^^ s)) raw side cut t.original

def reduced (p : Chart n w) (env : Fin w → Fin v) (row : Fin n → Fin v) : CutSchedule v :=
  match p with
  | .out ls => .outputs (ls.map env)
  | .keep f l r cut t => .gate f (env l) (env r) cut (t.reduced (Fin.cases 0 (fun i => (env i).succ)) (fun j => (row j).succ))
  | .swap i _ _ _ _ t => t.reduced (Fin.cases (row i) env) row

def pivots : Chart n w → List (Fin n)
  | .out _ => []
  | .keep _ _ _ _ t => t.pivots
  | .swap i _ _ _ _ t => i :: t.pivots

theorem cost (p : Chart n w) (env : Fin w → Fin v) (row : Fin n → Fin v) :
    gates (p.reduced env row) + p.pivots.length = gates p.original ∧
    selectors (p.reduced env row) = selectors p.original := by
  induction p generalizing v with
  | out => simp [reduced,original,pivots,gates,selectors]
  | keep f l r cut t ih =>
    obtain ⟨sz,n⟩ := ih (Fin.cases (0 : Fin (v+1)) (fun i => (env i).succ)) (fun j => (row j).succ)
    exact ⟨by simp only [pivots,original,reduced,gates]; omega,n⟩
  | swap i raw side s cut t ih =>
    obtain ⟨sz,n⟩ := ih (Fin.cases (row i) env) row
    exact ⟨by simp only [pivots,original,reduced,gates,List.length_cons]; omega,n⟩

def Bits : Chart n w → Type
  | .out _ => Unit
  | .keep _ _ _ _ t => t.Bits
  | .swap _ _ _ _ _ t => Bool × t.Bits

def read (p : Chart n w) (x : Assignment n) : p.Bits :=
  match p with
  | .out _ => ()
  | .keep _ _ _ _ t => t.read x
  | .swap i _ _ _ _ t => (x i,t.read x)

def write (p : Chart n w) (base : Assignment n) : p.Bits → Assignment n :=
  match p with
  | .out _ => fun _ => base
  | .keep _ _ _ _ t => t.write base
  | .swap i _ _ _ _ t => fun z j => if j=i then z.1 else t.write base z.2 j

private theorem write_external (p : Chart n w) (base : Assignment n) (z : p.Bits) (j : Fin n) (h : j ∉ p.pivots) :
    p.write base z j = base j := by
  induction p with
  | out => rfl
  | keep _ _ _ _ _ ih => exact ih z h
  | swap i _ _ _ _ t ih =>
    have ne : j ≠ i := fun e => h (List.mem_cons.mpr (Or.inl e))
    have no : j ∉ t.pivots := fun m => h (.tail _ m)
    simpa only [write,ite_eq_right ne] using ih z.2 no

private theorem read_on (p : Chart n w) (x y : Assignment n)
    (agree : ∀ i ∈ p.pivots,x i=y i) : p.read x = p.read y := by
  induction p with
  | out => rfl
  | keep _ _ _ _ _ ih => exact ih agree
  | swap _ _ _ _ _ t ih => exact Prod.ext (agree _ (.head _)) (ih (fun i h => agree i (.tail _ h)))

private theorem read_write (p : Chart n w) (base : Assignment n) (z : p.Bits) (fresh : p.pivots.Nodup) :
    p.read (p.write base z) = z := by
  induction p with
  | out => rfl
  | keep _ _ _ _ _ ih => exact ih z fresh
  | swap j raw side s cut t ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp fresh
    refine Prod.ext (by simp [read,write]) (Eq.trans ?_ (ih z.2 nd))
    apply read_on
    intro i mem
    have ne : i≠j := fun e => no (e ▸ mem)
    simp [write,ne]

private theorem write_read (p : Chart n w) (base x : Assignment n) (old : ∀ i, i ∉ p.pivots → base i = x i) :
    p.write base (p.read x) = x := by
  have atPivot (q : Chart n w) (j : Fin n) (h : j ∈ q.pivots) : q.write base (q.read x) j = x j := by
    clear old p
    induction q with
    | out => contradiction
    | keep _ _ _ _ _ ih => exact ih h
    | swap i _ _ _ _ _ ih =>
      by_cases same : j=i
      · simp [write,read,same]
      · simp [write,read,same,ih ((List.mem_cons.mp h).resolve_left same)]
  funext i
  by_cases mem : i ∈ p.pivots
  · exact atPivot p i mem
  · exact (p.write_external base _ i mem).trans (old i mem)

/-- Running forward emits the old gate output as new coordinate; running
backward emits the recovered raw and propagates the given new coordinate. -/
def run (p : Chart n w) (back : Bool) (env : Assignment w) : p.Bits → List Bool × p.Bits :=
  match p with
  | .out ls => fun _ => (ls.map env,())
  | .keep f l r _ t => t.run back (extend (f (env l) (env r)) env)
  | .swap _ _ side s _ t => fun z =>
    let flipped := z.1 ^^ (env side ^^ s)
    let next := t.run back (extend (if back then z.1 else flipped) env) z.2
    (next.1,(flipped,next.2))

set_option backward.isDefEq.respectTransparency false in
private theorem run_inverse (p : Chart n w) (b : Bool) (env : Assignment w) (a : p.Bits) :
    let t := p.run b env a
    p.run (!b) env t.2 = (t.1,a) := by
  induction p with
  | out => rfl
  | keep f l r _ _ ih => exact ih (extend (f (env l) (env r)) env) a
  | swap i r side s cut t ih =>
    obtain ⟨u,z⟩ := a
    have cancel (x y : Bool) : ((x ^^ y) ^^ y) = x := by cases x <;> cases y <;> rfl
    cases b <;> simp only [run,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
    all_goals rw [cancel]
    · exact congrArg (fun z => (z.1,(u,z.2))) (ih (extend (u ^^ (env side ^^ s)) env) z)
    · exact congrArg (fun z => (z.1,(u,z.2))) (ih (extend u env) z)

private def shifted (m : Fin w → List (Fin n)) : Fin (w+1) → List (Fin n) := Fin.cases [] m

/-- All raw occurrences outside the exchanged operand slots, including
the selector. Stored gate values have no raw name and may be reused. -/
def external (p : Chart n w) (bank : Fin w → List (Fin n)) : List (Fin n) :=
  match p with
  | .out ls => ls.flatMap bank
  | .keep _ l r _ t => bank l ++ bank r ++ t.external (shifted bank)
  | .swap _ _ r _ _ t => bank r ++ t.external (shifted bank)

def bound (p : Chart n w) (bank : Fin w → List (Fin n)) : Prop :=
  match p with
  | .out _ => True
  | .keep _ _ _ _ t => t.bound (shifted bank)
  | .swap i l _ _ _ t => bank l=[i] ∧ t.bound (shifted bank)

private def Connect (bank : Fin w → List (Fin n)) (env : Assignment w) (x : Assignment n) :=
  ∀ k j,j ∈ bank k → env k=x j

private theorem connect_step (bank : Fin w → List (Fin n)) (env : Assignment w) (x : Assignment n) (b : Bool)
    (con : Connect bank env x) : Connect (shifted bank) (extend b env) x :=
  fun k => Fin.cases (fun _ h => False.elim (List.not_mem_nil h)) con k

private theorem original_run (p : Chart n w) (bank : Fin w → List (Fin n)) (env : Assignment w)
    (x : Assignment n) (root : p.bound bank) (con : Connect bank env x) :
    (p.run false env (p.read x)).1 = (p.original.observe env).2 := by
  induction p with
  | out => rfl
  | keep f l r cut t ih =>
    cases cut <;> exact ih _ _ root (connect_step _ _ _ _ con)
  | swap j raw side s cut t ih =>
    have same := con raw j (root.1 ▸ List.mem_singleton_self j)
    cases cut <;> simpa only [run,read,original,CutSchedule.observe,Bool.false_eq_true,ite_false,
      ite_true,← same] using ih _ _ root.2 (connect_step bank env x (env raw ^^ (env side ^^ s)) con)

private theorem reduced_run (p : Chart n w) (env : Fin w → Fin v) (row : Fin n → Fin v) (x : Assignment v) :
    (p.run true (fun i => x (env i)) (p.read (fun j => x (row j)))).1 = ((p.reduced env row).observe x).2 := by
  induction p generalizing v with
  | out => simp [run,reduced,CutSchedule.observe,List.map_map,Function.comp_def]
  | keep f l r cut t ih =>
    let b := f (x (env l)) (x (env r))
    let next (i : Fin _) : Fin (v+1) := Fin.cases 0 (fun i => (env i).succ) i
    have z := ih next (fun j => (row j).succ) (extend b x)
    have eq : (fun i => extend b x (next i)) = extend b (fun i => x (env i)) := funext (fun i => Fin.cases rfl (fun _ => rfl) i)
    rw [eq] at z
    cases cut <;> exact z
  | swap j _ _ _ _ t ih =>
    have z := ih (Fin.cases (row j) env) row x
    have eq : (fun i => x (Fin.cases (motive := fun _ => Fin v) (row j) env i)) =
        extend (x (row j)) (fun i => x (env i)) := funext (fun i => Fin.cases rfl (fun _ => rfl) i)
    rw [eq] at z; exact z

private def Agree (m : Fin w → List (Fin n)) (needed : List (Fin n)) (x y : Assignment w) :=
  ∀ k, (∀ j ∈ m k, j ∈ needed) → x k = y k

private theorem agree_step (m : Fin w → List (Fin n)) (pre rest : List (Fin n)) (x y : Assignment w)
    (b : Bool) (h : Agree m (pre ++ rest) x y) :
    Agree (shifted m) rest (extend b x) (extend b y) :=
  fun k => Fin.cases (fun _ => rfl)
    (fun i hi => h i (fun j hj => List.mem_append_right pre (hi j hj))) k

private theorem run_congr (p : Chart n w) (bank : Fin w → List (Fin n)) (back : Bool)
    (x y : Assignment w) (z : p.Bits) (h : Agree bank (p.external bank) x y) :
    p.run back x z = p.run back y z := by
  induction p with
  | out ls =>
    (change (ls.map x, ()) = (ls.map y, ()))
    apply congrArg (fun a => (a,()))
    exact List.map_congr_left fun k hk => h k (fun j hj => List.mem_flatMap.mpr ⟨k,hk,hj⟩)
  | keep f l r cut t ih =>
    have hl := h l (fun _ hj => List.mem_append_left _ (List.mem_append_left _ hj))
    have hr := h r (fun _ hj => List.mem_append_left _ (List.mem_append_right _ hj))
    simp only [run,hl,hr]
    exact ih _ _ _ z (agree_step bank (bank l ++ bank r) _ _ _ _ h)
  | swap i l r s cut t ih =>
    have hr := h r (fun _ hj => List.mem_append_left _ hj)
    simp only [run,hr]
    rw [ih _ _ _ z.2 (agree_step bank (bank r) _ _ _ _ h)]

private theorem incidence (p : Chart n w) (bank : Fin w → List (Fin n)) (j : Fin n) (bd : p.bound bank) :
    potential p.original (fun k => (bank k).count j) = p.pivots.count j + (p.external bank).count j := by
  have tail_count {v : Nat} (q : Chart n (v+1)) (m : Fin v → List (Fin n)) :
      potential q.original (fun k => ((shifted m) k).count j) =
      sumFin v (fun k => uses q.original k.succ * (m k).count j) := by
    simp [potential,sumFin,shifted]
  induction p with
  | out ls =>
    simp only [original,outputs_potential,pivots,List.count_nil,Nat.zero_add,external]
    induction ls with
    | nil => rfl
    | cons _ _ ih => simp [List.flatMap_cons,ih trivial]
  | keep f l r cut t ih =>
    have ht := ih (shifted bank) bd
    rw [tail_count] at ht
    simp only [original,gate_potential,external,pivots,List.count_append]
    omega
  | swap i l r s cut t ih =>
    have ht := ih (shifted bank) bd.2
    rw [tail_count] at ht
    simp only [original,gate_potential,external,pivots,List.count_append,bd.1,List.count_cons,
      List.count_nil,Nat.zero_add]
    omega

def roots (i : Fin n) : List (Fin n) := [i]

/-- The marked inputs occur at precisely their named physical ports. Degree
counts include both slots and the output selector. -/
theorem root_incidence (p : Chart n n) (bd : p.bound roots) (j : Fin n) :
    uses p.original j = p.pivots.count j + (p.external roots).count j := by
  have h := p.incidence roots j bd
  rw [← h, potential, ← sum_indicator j (uses p.original)]
  congr 1
  funext i
  by_cases eq : j=i <;> simp [eq,roots,eq_comm]

def Private (p : Chart n n) := p.bound roots ∧ ∀ j ∈ p.pivots, uses p.original j = 1

private theorem unique (p : Chart n n) (h : p.Private) :
    p.pivots.Nodup ∧ ∀ i ∈ p.external roots, i ∉ p.pivots := by
  have each (j : Fin n) (hj : j ∈ p.pivots) := (p.root_incidence h.1 j).symm.trans (h.2 j hj)
  constructor
  · apply List.nodup_iff_count.mpr
    intro j
    by_cases hj : j ∈ p.pivots
    · have := each j hj; omega
    · simp [List.count_eq_zero.mpr hj]
  · intro i ext mem
    have := each i mem
    have := List.count_pos_iff.mpr ext
    have := List.count_pos_iff.mpr mem
    omega

theorem distinct_pivots (p : Chart n n) (h : p.Private) : p.pivots.Nodup := (p.unique h).1

def relabel (p : Chart n n) (back : Bool) (x : Assignment n) : Assignment n :=
  p.write x (p.run back x (p.read x)).2

private theorem replay (p : Chart n n) (h : p.Private) (b : Bool) (x : Assignment n) :
    p.run (!b) (p.relabel b x) (p.read (p.relabel b x)) =
    ((p.run b x (p.read x)).1,p.read x) := by
  obtain ⟨fresh,ext⟩ := p.unique h
  have readBack := p.read_write x (p.run b x (p.read x)).2 fresh
  change p.read (p.relabel b x) = _ at readBack
  rw [readBack]
  apply Eq.trans _ (p.run_inverse b x (p.read x))
  apply p.run_congr roots
  intro k hk
  exact p.write_external x _ _ (ext k (hk k (by simp [roots])))

/-- The forward and backward maps are inverse on the complete Boolean cube. -/
theorem relabel_inverse (p : Chart n n) (h : p.Private) (b : Bool) (x : Assignment n) :
    p.relabel (!b) (p.relabel b x) = x := by
  change p.write _ (p.run (!b) (p.relabel b x) (p.read (p.relabel b x))).2 = x
  rw [p.replay h b x]
  exact p.write_read _ x fun i hi => p.write_external x _ i hi

/-- Arbitrary surviving fan-out and the complete selected-output list are preserved. -/
theorem output (p : Chart n n) (h : p.Private) (x : Assignment n) :
    ((p.reduced id id).observe (p.relabel false x)).2 = (p.original.observe x).2 := by
  calc
    _ = (p.run true (p.relabel false x) (p.read (p.relabel false x))).1 :=
      (p.reduced_run id id _).symm
    _ = (p.run false x (p.read x)).1 := by have e := congrArg Prod.fst (p.replay h false x); exact e
    _ = _ := p.original_run roots x x h.1 fun k j hj => by simpa [roots] using congrArg x (List.mem_singleton.mp hj).symm

/-- Every marked physical XOR output takes both values on the original
menu, evaluated through the actual earlier gates. -/
def varying (p : Chart n w) (env : Fin L → Assignment w) : Prop :=
  match p with
  | .out _ => True
  | .keep f l r _ t => t.varying fun a => extend (f (env a l) (env a r)) (env a)
  | .swap _ l r s _ t =>
    let bit a := env a l ^^ (env a r ^^ s)
    (∃ a b, bit a ≠ bit b) ∧ t.varying (fun a => extend (bit a) (env a))

private theorem pivot_varies (p : Chart n w) (bank : Fin w → List (Fin n))
    (base : Fin L → Assignment n) (env : Fin L → Assignment w) (bd : p.bound bank)
    (conn : ∀ a, Connect bank (env a) (base a)) (var : p.varying env) (j : Fin n) (hj : j ∈ p.pivots) :
    ∃ a b, p.write (base a) (p.run false (env a) (p.read (base a))).2 j ≠
           p.write (base b) (p.run false (env b) (p.read (base b))).2 j := by
  induction p with
  | out => contradiction
  | keep f l r _ t ih =>
    exact ih _ _ bd (fun a => connect_step bank (env a) (base a) _ (conn a)) var hj
  | swap i l r s _ t ih =>
    have head (a : Fin L) := conn a l i (bd.1 ▸ List.mem_singleton_self i)
    by_cases e : j=i
    · obtain ⟨a,b,ne⟩ := var.1
      exact ⟨a,b,by simpa [e,write,read,run,← head] using ne⟩
    · obtain ⟨a,b,ne⟩ := ih (shifted bank) _ bd.2
        (fun a => connect_step bank (env a) (base a) _ (conn a)) var.2 ((List.mem_cons.mp hj).resolve_left e)
      exact ⟨a,b,by simpa only [write,read,run,ite_eq_right e,Bool.false_eq_true,ite_false,← head] using ne⟩

theorem relabel_varies (p : Chart n n) (h : p.Private) (base : Fin L → Assignment n)
    (raws : ∀ j, ∃ a b, base a j ≠ base b j) (var : p.varying base) :
    ∀ j, ∃ a b, p.relabel false (base a) j ≠ p.relabel false (base b) j := by
  intro j
  by_cases hj : j ∈ p.pivots
  · exact p.pivot_varies roots base base h.1
      (fun a _ _ mem => congrArg (base a) (List.mem_singleton.mp mem).symm) var j hj
  · obtain ⟨a,b,ne⟩ := raws j
    exact ⟨a,b,by simpa only [relabel,p.write_external _ _ j hj] using ne⟩

/-- Exact acceptance transport in both directions, including duplicated catalog entries. -/
theorem transport_catalog (p : Chart n n) (h : p.Private) (accept : List Bool → Prop)
    (cat : List (Assignment n)) (covers : ∀ x, accept (p.original.observe x).2 → x ∈ cat) :
    ∀ y, accept ((p.reduced id id).observe y).2 → y ∈ cat.map (p.relabel false) := by
  intro y hy
  have inv : p.relabel false (p.relabel true y) = y := p.relabel_inverse h true y
  have eq := p.output h (p.relabel true y)
  rw [inv] at eq
  exact List.mem_map.mpr ⟨_,covers _ (eq ▸ hy),inv⟩

/-- Map an exact enumeration of accepted assignments to an exact
enumeration with the same length and no repeated assignment. -/
theorem accepted_count (p : Chart n n) (h : p.Private) (accept : List Bool → Prop)
    (cat : List (Assignment n)) (unique : cat.Nodup)
    (exactly : ∀ x, x ∈ cat ↔ accept (p.original.observe x).2) :
    let after := cat.map (p.relabel false)
    after.Nodup ∧ after.length = cat.length ∧
      ∀ y, y ∈ after ↔ accept ((p.reduced id id).observe y).2 := by
  have inj : Function.Injective (p.relabel false) := by
    intro x y e
    have z := congrArg (p.relabel true) e
    exact (p.relabel_inverse h false x).symm.trans (z.trans (p.relabel_inverse h false y))
  refine ⟨List.Pairwise.map _ (fun _ _ ne e => ne (inj e)) unique,List.length_map _,fun y => ⟨?_,?_⟩⟩
  · intro mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    rw [p.output h]
    exact (exactly x).mp hx
  · exact p.transport_catalog h accept cat (fun x => (exactly x).mpr) y

/-- The finite varying-menu theorem applied to the physically shortened
circuit at its original width. No cost is charged for the input bijection. -/
theorem deleted_gate_bound (p : Chart n n) (h : p.Private) (one : selectors p.original = 1)
    (accept : List Bool → Prop) (base : Fin L → Assignment n) (nonempty : 0 < L)
    (raws : ∀ j, ∃ a b, base a j ≠ base b j) (var : p.varying base)
    (yes : ∀ a, accept (p.original.observe (base a)).2) (cat : List (Assignment n))
    (covers : ∀ x, accept (p.original.observe x).2 → x ∈ cat) (cap : cat.length.log2 ≤ H) :
    let deficit := 2*n + p.pivots.length - gates p.original
    deficit*deficit ≤ 100*n*(L*H+1) := by
  obtain ⟨sz,sel⟩ := p.cost (v := n) id id
  have b := AnchorProjection.varying_list_finite (p.reduced id id) (sel.trans one) accept
    (fun a => p.relabel false (base a)) nonempty (p.relabel_varies h base raws var)
    (fun a => by rw [p.output h]; exact yes a) (cat.map (p.relabel false))
    (p.transport_catalog h accept cat covers) (h := H) (by simpa using cap)
  have width : 2*n + p.pivots.length - gates p.original = 2*n - gates (p.reduced id id) := by omega
  dsimp only
  rw [width]
  exact b

end Chart
end PnpResearch.PrivateXorProjection
