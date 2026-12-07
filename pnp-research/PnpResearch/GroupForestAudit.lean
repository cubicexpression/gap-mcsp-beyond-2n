import PnpResearch.PrivateProjectionAudit
import PnpResearch.PrincipalInnovations

namespace PnpResearch.GroupForest

open PrivateProjection

/-- Physical uses of a live inbound wire. Both operands pay a port when
equal. The selected output contributes one final use. -/
def uses (d : CutSchedule w) (i : Fin w) : Nat :=
  match d with
  | .outputs outs => outs.count i
  | .gate _ l r _ tail => (if l = i then 1 else 0) + (if r = i then 1 else 0) + uses tail i.succ

def sumFin : (w : Nat) → (Fin w → Nat) → Nat
  | 0, _ => 0
  | w+1, f => f 0 + sumFin w (fun i => f i.succ)

private theorem sum_add {w} (a b : Fin w → Nat) :
    sumFin w (fun i => a i + b i) = sumFin w a + sumFin w b := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [sumFin, ih (fun i => a i.succ) (fun i => b i.succ)]
    omega

private theorem sum_zero (w : Nat) : sumFin w (fun _ => 0) = 0 := by
  induction w <;> simp [sumFin, *]

theorem sum_indicator {w} (x : Fin w) (f : Fin w → Nat) :
    sumFin w (fun i => if x = i then f i else 0) = f x := by
  induction w with
  | zero => exact x.elim0
  | succ w ih =>
    cases x using Fin.cases with
    | zero =>
      have ne (i : Fin w) : (0 : Fin (w+1)) ≠ i.succ := Ne.symm (Fin.succ_ne_zero i)
      simp [sumFin,ne,sum_zero]
    | succ x => simpa [sumFin,Fin.succ_ne_zero] using ih x (fun i => f i.succ)

def potential (d : CutSchedule w) (f : Fin w → Nat) : Nat :=
  sumFin w (fun i => uses d i * f i)

theorem gate_potential (op : Bool → Bool → Bool) (l r : Fin w) (cut : Bool)
    (d : CutSchedule (w+1)) (f : Fin w → Nat) :
    potential (.gate op l r cut d) f =
      f l + f r + sumFin w (fun i => uses d i.succ * f i) := by
  simp only [potential, uses,Nat.add_mul]
  have point (x : Fin w) : (fun i => (if x = i then 1 else 0)*f i) =
      (fun i => if x = i then f i else 0) := by funext i; split <;> simp
  rw [sum_add, sum_add, point, point, sum_indicator, sum_indicator]

theorem outputs_potential (outs : List (Fin w)) (f : Fin w → Nat) :
    potential (.outputs outs) f = (outs.map f).sum := by
  induction outs with
  | nil => simp [potential,uses,sum_zero]
  | cons i outs ih =>
    change sumFin w (fun j => (i::outs).count j * f j) = _
    have point (j : Fin w) : (i::outs).count j * f j =
        (if i=j then f j else 0) + outs.count j * f j := by
      by_cases e : i=j <;> simp [e,Nat.add_mul] <;> omega
    simp only [point,sum_add,sum_indicator,List.map_cons,List.sum_cons]
    rw [← ih]; rfl

/-- A unique-use value stays inside its reader's tree. A cut emits one
named tree and leaves a named external port for all subsequent reads. -/
def compile (d : CutSchedule w) (id : Nat) (env : Fin w → Group Nat) : List (Group Nat) :=
  match d with
  | .outputs outs => outs.map env
  | .gate op l r _ tail =>
    let t := Group.gate id op (env l) (env r)
    if uses tail 0 = 1 then compile tail (id+1) (Fin.cases t env)
    else t :: compile tail (id+1) (Fin.cases (.port id) env)

def weight (rawCost gateCost : Nat → Nat) : Group Nat → Nat
  | .raw i => rawCost i
  | .port _ => 0
  | .gate i _ l r => gateCost i + weight rawCost gateCost l + weight rawCost gateCost r

def gateWeight (cost : Nat → Nat) (d : CutSchedule w) (id : Nat) : Nat :=
  match d with
  | .outputs _ => 0
  | .gate _ _ _ _ rest => cost id + gateWeight cost rest (id+1)

/-- Weighted conservation for arbitrary wire-specific costs. Setting the
cost to a single gate's indicator checks that the compiler emits that
physical gate exactly once, even if it has many consumers. -/
theorem compile_conserves (d : CutSchedule w) (id : Nat) (env : Fin w → Group Nat)
    (rawCost gateCost : Nat → Nat) :
    ((compile d id env).map (weight rawCost gateCost)).sum =
      gateWeight gateCost d id + potential d (fun i => weight rawCost gateCost (env i)) := by
  induction d generalizing id with
  | outputs outs => simp [compile,gateWeight,outputs_potential,List.map_map,Function.comp_def]
  | gate op l r cut rest ih =>
    simp only [compile,gateWeight,gate_potential]
    split <;> simp_all [potential,sumFin,weight,Nat.add_assoc,Nat.add_left_comm]

def raws : (w : Nat) → (Fin w → α) → List α
  | 0, _ => []
  | w+1, f => f 0 :: raws w (fun i => f i.succ)

def inputTrees (d : CutSchedule w) (i : Fin w) : Group Nat :=
  if uses d i = 1 then .raw i.val else .port i.val

/-- Emissions from multiply read raws precede all gate groups. Dead raw
inputs have no group. Gate names start at the original input width. -/
def forest (d : CutSchedule w) : List (Group Nat) :=
  (raws w (fun i => if 1 < uses d i then [Group.raw i.val] else [])).flatten ++
    compile d w (inputTrees d)

theorem raw_forest_sum (k : Fin w → Nat) (name : Fin w → Nat) (rawCost gateCost : Nat → Nat) :
    (((raws w (fun i => if 1 < k i then [Group.raw (name i)] else [])).flatten).map
      (weight rawCost gateCost)).sum = sumFin w (fun i => if 1 < k i then rawCost (name i) else 0) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [raws,List.flatten_cons,List.map_append,List.sum_append_nat,sumFin]
    rw [ih (fun i => k i.succ) (fun i => name i.succ)]
    split <;> simp [weight]

theorem forest_conserves (d : CutSchedule w) (rawCost gateCost : Nat → Nat) :
    ((forest d).map (weight rawCost gateCost)).sum = gateWeight gateCost d w +
      sumFin w (fun i => if 0 < uses d i then rawCost i.val else 0) := by
  simp only [forest,List.map_append,List.sum_append_nat,raw_forest_sum,compile_conserves,potential]
  rw [Nat.add_left_comm,← sum_add]
  congr 2
  funext i
  simp only [inputTrees]
  split <;> split <;> simp_all [weight] <;> omega

def internalUses : CutSchedule w → List Nat
  | .outputs _ => []
  | .gate _ _ _ _ d => uses d 0 :: internalUses d

def selectors : CutSchedule w → Nat
  | .outputs outs => outs.length
  | .gate _ _ _ _ d => selectors d

private theorem ones (xs : List α) : (xs.map (fun _ => 1)).sum = xs.length := by
  induction xs <;> simp_all [Nat.add_comm]

theorem port_total (d : CutSchedule w) :
    sumFin w (uses d) + (internalUses d).sum = 2*(internalUses d).length + selectors d := by
  induction d with
  | outputs outs =>
    have h := outputs_potential outs (fun _ => 1)
    simpa [potential,internalUses,selectors,ones] using h
  | gate op l r cut rest ih =>
    have h := gate_potential op l r cut rest (fun _ => 1)
    simp only [potential,Nat.mul_one] at h
    simp only [internalUses,List.sum_cons,List.length_cons,selectors]
    simp only [sumFin] at ih
    rw [show sumFin _ (uses (.gate op l r cut rest)) = _ from h]
    omega

private theorem compiled_length (d : CutSchedule w) (id : Nat) (e : Fin w → Group Nat) :
    (compile d id e).length = selectors d + (internalUses d).countP (fun k => k != 1) := by
  induction d generalizing id with
  | outputs outs => simp [compile,selectors,internalUses]
  | gate op l r cut rest ih =>
    by_cases h : uses rest 0 = 1 <;> simp_all [compile, selectors,internalUses] <;> omega

private theorem raw_cut_count (k : Fin w → Nat) (name : Fin w → Nat) :
    ((raws w (fun i => if 1 < k i then [Group.raw (name i)] else [])).flatten).length =
      sumFin w (fun i => if 1 < k i then 1 else 0) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [raws, List.flatten_cons, List.length_append, sumFin]
    rw [ih (fun i => k i.succ) (fun i => name i.succ)]
    split <;> simp

private theorem internal_debit (ks : List Nat) (trim : ∀ k ∈ ks, 0 < k) :
    ks.length + ks.countP (fun k => k != 1) ≤ ks.sum := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have h := trim k (.head _)
    have tail := ih (fun x hx => trim x (.tail _ hx))
    by_cases one : k=1 <;> simp_all <;> omega

private theorem raw_debit (k : Fin w → Nat) :
    sumFin w (fun i => if 1 < k i then 1 else 0) +
    sumFin w (fun i => if 0 < k i then 1 else 0) ≤ sumFin w k := by
  induction w with
  | zero => simp [sumFin]
  | succ w ih =>
    have tail := ih (fun i => k i.succ)
    simp only [sumFin]
    split <;> split <;> omega

/-- There are at most s−D+2 initial single-exit groups in a trimmed
single-output circuit with D used input rows and s physical gates. -/
theorem group_count (d : CutSchedule w) (output : selectors d = 1)
    (trim : ∀ k ∈ internalUses d, 0 < k) :
    (forest d).length + sumFin w (fun i => if 0 < uses d i then 1 else 0) ≤
      (internalUses d).length + 2 := by
  have edges := port_total d
  have gates := internal_debit _ trim
  have inputs := raw_debit (uses d)
  simp only [forest,List.length_append,compiled_length,raw_cut_count]
  omega

private theorem raw_width (t : Group Nat) :
    weight (fun _ => 1) (fun _ => 0) t = t.width := by
  induction t <;> simp_all [weight, Group.width]

theorem zero_gate_weight (d : CutSchedule w) (id : Nat) :
    gateWeight (fun _ => 0) d id = 0 := by
  induction d generalizing id <;> simp_all [gateWeight]

theorem used_raws_in_forest (d : CutSchedule w) :
    ((forest d).map Group.width).sum = sumFin w (fun i => if 0 < uses d i then 1 else 0) := by
  have h := forest_conserves d (fun _ => 1) (fun _ => 0)
  simpa [zero_gate_weight,funext raw_width] using h

private theorem small_groups (ts : List (Group Nat)) :
    (ts.map Group.width).sum ≤ ts.length + ((ts.filter (fun t => 2 ≤ t.width)).map Group.width).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    by_cases h : 2 ≤ t.width <;> simp [h] <;> omega

theorem multiraw_width (d : CutSchedule w) (output : selectors d = 1)
    (trim : ∀ k ∈ internalUses d, 0 < k) :
    2*sumFin w (fun i => if 0 < uses d i then 1 else 0) ≤
      (internalUses d).length + 2 + (((forest d).filter (fun t => 2 ≤ t.width)).map Group.width).sum := by
  have groups := group_count d output trim
  have small := small_groups (forest d)
  rw [used_raws_in_forest] at small
  omega

def many (d : CutSchedule w) := (forest d).filter (fun t => 2 ≤ t.width)

noncomputable def refined {ι : Type} (as : ι → Nat → Bool) (t : Group Nat) :
    List (Group Nat) := (Group.cut as t).openTree :: (Group.cut as t).closed

private theorem after_cuts {ι : Type} (as : ι → Nat → Bool) (ts : List (Group Nat))
    (multi : ∀ t ∈ ts, 2 ≤ t.width) :
    (ts.map Group.width).sum ≤ Group.selectedWidth (ts.flatMap (refined as)) +
      4*(ts.map (fun t => (Group.cut as t).failures)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have a := Group.selected_width as t (multi t (.head _))
    have b := ih (fun t h => multi t (.tail _ h))
    simp only [List.flatMap_cons,Group.selectedWidth,List.filter_append,List.map_append,
      List.sum_append_nat,List.map_cons,List.sum_cons, refined] at *
    omega

/-- The first width inequality on the actual forest and its actual
anchor-dependent cuts. K is computed by the cut procedure itself. -/
theorem selected_after_cuts {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w)
    (output : selectors d = 1) (trim : ∀ k ∈ internalUses d, 0 < k) :
    2*sumFin w (fun i => if 0 < uses d i then 1 else 0) ≤ (internalUses d).length + 2 +
      Group.selectedWidth ((many d).flatMap (refined as)) +
      4*((many d).map (fun t => (Group.cut as t).failures)).sum := by
  have a := multiraw_width d output trim
  have b := after_cuts as (many d) (fun t h => of_decide_eq_true (List.mem_filter.mp h).2)
  change 2*_ ≤ _ + 2 + ((many d).map Group.width).sum at a
  omega

/-- Original physical gate equations in chronological order, under a
single assignment of bits to raw and computed wire IDs. -/
def equations (d : CutSchedule w) (id : Nat) (name : Fin w → Nat) (value : Nat → Bool) : Prop :=
  match d with
  | .outputs _ => True
  | .gate op l r _ rest =>
    value id = op (value (name l)) (value (name r)) ∧
      equations rest (id+1) (Fin.cases id name) value

theorem actual_values (d : CutSchedule w) (id : Nat) (name : Fin w → Nat)
    (older : ∀ i, name i < id) (seed : Nat → Bool) :
    ∃ value, (∀ i, i < id → value i = seed i) ∧ equations d id name value := by
  induction d generalizing id seed with
  | outputs outs => exact ⟨seed,fun _ _ => rfl,True.intro⟩
  | gate op l r cut rest ih =>
    let next : Nat → Bool := fun j => if j = id then op (seed (name l)) (seed (name r)) else seed j
    obtain ⟨value,agrees,eqs⟩ := ih (id+1) (Fin.cases id name)
      (fun i => Fin.cases (by simp) (fun j => by simp; have := older j; omega) i) next
    have old (j) (hj : j < id) : value j = seed j := by
      rw [agrees j (by omega)]; simp [next,show j ≠ id by omega]
    exact ⟨value,old,by
      change value id = _ ∧ _
      refine ⟨?_,eqs⟩
      rw [old _ (older l),old _ (older r),agrees id (by omega)]
      simp [next]⟩

def consistent (v : Nat → Bool) : Group Nat → Prop
  | .raw _ | .port _ => True
  | .gate id op l r => v id = op (v l.wire) (v r.wire) ∧ consistent v l ∧ consistent v r

theorem local_anchor (v : Nat → Bool) (t : Group Nat) (ok : consistent v t) :
    t.eval v (t.anchor v) = v t.wire := by
  induction t with
  | raw => rfl
  | port => rfl
  | gate id op l r il ir =>
    change op (l.eval v (l.anchor v)) (r.eval v (r.anchor v)) = v id
    rw [il ok.2.1, ir ok.2.2]; exact ok.1.symm

theorem compile_consistent (d : CutSchedule w) (id : Nat) (env : Fin w → Group Nat)
    (v : Nat → Bool) (eqs : equations d id (fun i => (env i).wire) v)
    (old : ∀ i, consistent v (env i)) : ∀ t ∈ compile d id env, consistent v t := by
  induction d generalizing id with
  | outputs outs =>
    intro t ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    exact old i
  | gate op l r cut rest ih =>
    have ok : consistent v (Group.gate id op (env l) (env r)) := ⟨eqs.1,old l,old r⟩
    have cont (t : Group Nat) (name : t.wire = id) (good : consistent v t) :
        ∀ z ∈ compile rest (id+1) (Fin.cases t env), consistent v z :=
      ih (id+1) (Fin.cases t env) (by
        have same : (fun i : Fin (_+1) => (Fin.cases (motive := fun _ => Group Nat) t env i).wire) = (fun i => Fin.cases (motive := fun _ => Nat) id (fun j => (env j).wire) i) := by
          funext i
          exact Fin.cases name (fun _ => rfl) i
        rw [same]; exact eqs.2) (fun i => Fin.cases good old i)
    simp only [compile]
    split
    · exact cont _ rfl ok
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | h
      · exact ok
      · exact cont (.port id) rfl True.intro t h

end PnpResearch.GroupForest
