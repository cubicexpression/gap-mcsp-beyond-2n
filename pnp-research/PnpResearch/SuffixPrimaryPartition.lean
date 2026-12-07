import PnpResearch.PrivateProjectionAudit
import PnpResearch.GroupForestAudit

/-! Retain one later reader per wire of a trimmed single-output suffix. In
that binary tree an unretained operand is a named port. The compiler constructs
the tree and its pieces, preserving every physical gate with both named operands. -/

namespace PnpResearch.SuffixPrimaryPartition

open PrivateProjection
open GroupForest (sumFin)

inductive Node (ι : Type) where
  | raw (id : ι)
  | gate (id left right : ι)
  deriving DecidableEq, Repr

def Node.id : Node ι → ι
  | .raw i | .gate i .. => i

/-- Every stored gate records both original operands, including equal ones. -/
def nodes : Group ι → List (Node ι)
  | .raw i => [.raw i]
  | .port _ => []
  | .gate i _ l r => .gate i l.wire r.wire :: (nodes l ++ nodes r)

def refs : Group ι → List ι
  | .raw _ => []
  | .port i => [i]
  | .gate _ _ l r => refs l ++ refs r

def bill (f : Node ι → Nat) (b : ι → Nat) : Group ι → Nat
  | .raw i => f (.raw i)
  | .port i => b i
  | .gate i _ l r => f (.gate i l.wire r.wire) + bill f b l + bill f b r

private theorem bill_lists (f : Node ι → Nat) (b : ι → Nat) (t : Group ι) :
    bill f b t = ((nodes t).map f).sum + ((refs t).map b).sum := by
  induction t with
  | raw i => simp [bill,nodes,refs]
  | port i => simp [bill,nodes,refs]
  | gate i op l r hl hr =>
    simp only [bill,nodes,refs,List.map_cons,List.sum_cons,List.map_append,List.sum_append,hl,hr]
    omega

def primary (mark : ι → Bool) : Node ι → Nat
  | .raw i => if mark i then 1 else 0
  | .gate .. => 0

def redundant (mark : ι → Bool) : Node ι → Nat
  | .raw i => if mark i then 0 else 1
  | .gate .. => 0

def mass (mark : ι → Bool) : Group ι → Nat := bill (primary mark) (fun _ => 0)

/-- The open remainder may be only a port to a just-closed component. -/
structure Pieces (ι : Type) where
  rest : Group ι
  closed : List (Group ι)

def closePiece (mark : ι → Bool) (t : Group ι) (cs : List (Group ι)) : Pieces ι :=
  if 4 ≤ mass mark t then ⟨.port t.wire,t::cs⟩ else ⟨t,cs⟩

def cut (mark : ι → Bool) : Group ι → Pieces ι
  | .raw i => ⟨.raw i,[]⟩
  | .port i => ⟨.port i,[]⟩
  | .gate i op l r =>
    let a := cut mark l
    let b := cut mark r
    closePiece mark (.gate i op a.rest b.rest) (a.closed ++ b.closed)

def pieces (mark : ι → Bool) (t : Group ι) : List (Group ι) :=
  (cut mark t).rest :: (cut mark t).closed

theorem rest_wire (mark : ι → Bool) (t : Group ι) : (cut mark t).rest.wire=t.wire := by
  cases t with
  | raw | port => rfl
  | gate i op l r => simp only [cut,closePiece]; split <;> rfl

/-- Exact general accounting. Closing a piece adds one named external
reference. It does not change any physical node or either operand name. -/
theorem cut_bill (mark : ι → Bool) (f : Node ι → Nat) (b : ι → Nat) (t : Group ι) :
    bill f b (cut mark t).rest + ((cut mark t).closed.map (bill f b)).sum =
      bill f b t + ((cut mark t).closed.map (fun p => b p.wire)).sum := by
  induction t with
  | raw i => simp [cut]
  | port i => simp [cut]
  | gate i op l r hl hr =>
    simp only [cut,closePiece]; split <;>
      simp only [List.map_cons,List.sum_cons,List.map_append,List.sum_append,bill,rest_wire] <;>
      omega

theorem cut_sizes (mark : ι → Bool) (t : Group ι) :
    mass mark (cut mark t).rest ≤ 3 ∧
      ∀ p ∈ (cut mark t).closed, 4 ≤ mass mark p ∧ mass mark p ≤ 6 := by
  induction t with
  | raw i => simp [cut,mass,bill,primary]; split <;> decide
  | port i => simp [cut,mass,bill]
  | gate i op l r hl hr =>
    have merge : mass mark (.gate i op (cut mark l).rest (cut mark r).rest) =
        mass mark (cut mark l).rest + mass mark (cut mark r).rest := by
      simp [mass,bill,primary]
    simp only [cut,closePiece]
    split
    · rename_i closed
      refine ⟨by simp [mass,bill],?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with h|h
      · subst p
        exact ⟨closed, by omega⟩
      · rcases List.mem_append.mp h with h|h
        · exact hl.2 p h
        · exact hr.2 p h
    · rename_i small
      refine ⟨Nat.le_of_lt_succ (Nat.lt_of_not_ge small),?_⟩
      intro p hp
      rcases List.mem_append.mp hp with h|h
      · exact hl.2 p h
      · exact hr.2 p h

private theorem closed_min (mark : ι → Bool) (ps : List (Group ι))
    (h : ∀ p∈ps, 4 ≤ mass mark p) : 4*ps.length ≤ (ps.map (mass mark)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have head := h p (.head _)
    have tail := ih (fun z hz => h z (.tail _ hz))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem primary_budget (mark : ι → Bool) (t : Group ι) :
    (cut mark t).closed.length ≤ mass mark t / 4 ∧
      ∀ p∈pieces mark t, mass mark p ≤ 6 := by
  obtain ⟨rem,hr⟩ := cut_sizes mark t
  have bound := closed_min mark _ (fun p hp => (hr p hp).1)
  have conserved := cut_bill mark (primary mark) (fun _ => 0) t
  change mass mark (cut mark t).rest + ((cut mark t).closed.map (mass mark)).sum =
    mass mark t + ((cut mark t).closed.map (fun _ => 0)).sum at conserved
  simp only [List.map_const',List.sum_replicate_nat,Nat.mul_zero,Nat.add_zero] at conserved
  refine ⟨by omega,?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl|h
  · omega
  · exact (hr p h).2

def requests (ps : List (Group ι)) : List ι := ps.flatMap refs

private theorem request_length (ps : List (Group ι)) :
    (requests ps).length = (ps.map (bill (fun _ => 0) (fun _ => 1))).sum := by
  induction ps with
  | nil => rfl
  | cons t ps ih =>
    simp only [requests,List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons] at *
    rw [ih,bill_lists]
    simp [List.map_const',List.sum_replicate_nat]

private def rawCost : Node ι → Nat
  | .raw _ => 1
  | .gate .. => 0

private def gateCost : Node ι → Nat
  | .raw _ => 0
  | .gate .. => 1

private theorem placeholder_balance (t : Group ι) :
    bill (fun _ => 0) (fun _ => 1) t +
      bill rawCost (fun _ => 0) t =
      bill gateCost (fun _ => 0) t + 1 := by
  induction t with
  | raw | port => rfl
  | gate i op l r hl hr => simp only [bill,rawCost,gateCost]; omega

/-- A physical node's operand is locally owned or its name occurs as an
input request; this also holds for parallel physical operand slots. -/
theorem operand_owned_or_requested (t : Group ι) {g l r : ι}
    (hg : Node.gate g l r ∈ nodes t) {v : ι} (hv : v=l ∨ v=r) :
    v ∈ (nodes t).map Node.id ∨ v ∈ refs t := by
  have root (s : Group ι) : s.wire ∈ (nodes s).map Node.id ∨ s.wire ∈ refs s := by
    cases s <;> simp [Group.wire,nodes,refs,Node.id]
  induction t with
  | raw | port => simp [nodes] at hg
  | gate i op a b ha hb =>
    simp only [nodes,List.mem_cons,List.mem_append] at hg
    simp only [nodes,List.map_cons,List.map_append,List.mem_cons,List.mem_append,refs,Node.id]
    rcases hg with eqn|h|h
    · cases eqn
      rcases hv with rfl|rfl
      · rcases root a with h|h
        · exact .inl (.inr (.inl h))
        · exact .inr (.inl h)
      · rcases root b with h|h
        · exact .inl (.inr (.inr h))
        · exact .inr (.inr h)
    · rcases ha h with q|q
      · exact .inl (.inr (.inl q))
      · exact .inr (.inl q)
    · rcases hb h with q|q
      · exact .inl (.inr (.inr q))
      · exact .inr (.inr q)

/-- Physical operand slots, with one final selector use. -/
def uses (d : OwnedDAG ρ w) (i : Fin w) : Nat :=
  match d with
  | .output o => if o=i then 1 else 0
  | .gate _ _ l r tail => (if l=i then 1 else 0) + (if r=i then 1 else 0) + uses tail i.succ

/-- A trimmed one-output cone has a later reader for each computed wire.
Unused front labels can simply be omitted or counted separately. -/
def liveGates : OwnedDAG ρ w → Prop
  | .output _ => True
  | .gate _ _ _ _ tail => 0 < uses tail 0 ∧ liveGates tail

def nextTree (tail : OwnedDAG ρ (w+1)) (op : Bool → Bool → Bool)
    (l r : Fin w) (env : Fin w → Group Nat) : Group Nat :=
  .gate w op
    (if uses tail l.succ = 0 ∧ l ≠ r then env l else .port (env l).wire)
    (if uses tail r.succ = 0 then env r else .port (env r).wire)

/-- Put a wire's full subtree at its last use. Earlier operand slots become
named references. For repeated operands the right slot is considered last. -/
def retain (d : OwnedDAG ρ w) (env : Fin w → Group Nat) : Group Nat :=
  match d with
  | .output o => env o
  | .gate _ op l r tail => retain tail (Fin.cases (nextTree tail op l r env) env)

def gateNodes (d : OwnedDAG ρ w) (names : Fin w → Nat) : List (Node Nat) :=
  match d with
  | .output _ => []
  | .gate _ _ l r tail =>
    .gate w (names l) (names r) :: gateNodes tail (Fin.cases w names)

def selector (d : OwnedDAG ρ w) (names : Fin w → Nat) : Nat :=
  match d with
  | .output o => names o
  | .gate _ _ _ _ tail => selector tail (Fin.cases w names)

private theorem next_wire (t : OwnedDAG ρ (w+1)) (op) (l r : Fin w) (env : Fin w → Group Nat) :
    (fun i : Fin (w+1) => (Fin.cases (motive:=fun _ => Group Nat) (nextTree t op l r env) env i).wire) =
      Fin.cases w (fun i => (env i).wire) :=
  by
    funext i
    cases i using Fin.cases <;> rfl

theorem retain_selector (d : OwnedDAG ρ w) (env : Fin w → Group Nat) :
    (retain d env).wire = selector d (fun i => (env i).wire) := by
  induction d with
  | output => rfl
  | gate g op l r tail ih => simp only [retain,selector,ih,next_wire]

private theorem total_add {w} (f g : Fin w → Nat) :
    sumFin w (fun i => f i+g i) = sumFin w f + sumFin w g := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [sumFin,ih]; omega

private def credit (d : OwnedDAG ρ w) (f : Fin w → Nat) : Nat :=
  sumFin w fun i => if uses d i=0 then 0 else f i

private theorem credit_step (t : OwnedDAG ρ (w+1)) (g : ρ) (op) (l r : Fin w) (f : Fin w → Nat) :
    credit (.gate g op l r t) f =
      sumFin w (fun i => if uses t i.succ=0 then 0 else f i) +
      (if uses t l.succ=0 ∧ l≠r then f l else 0) +
      (if uses t r.succ=0 then f r else 0) := by
  let pa := fun (i : Fin w) => if uses t i.succ=0 ∧ i≠r then f i else 0
  let pb := fun (i : Fin w) => if uses t i.succ=0 then f i else 0
  have point : (fun i => if uses (.gate g op l r t) i=0 then 0 else f i) =
      (fun i => ((if uses t i.succ=0 then 0 else f i) + (if l=i then pa i else 0)) +
        (if r=i then pb i else 0)) := by
    funext i
    by_cases hl : l=i <;> by_cases hr : r=i <;> by_cases hz : uses t i.succ=0 <;>
      simp_all [uses,pa,pb,Ne.symm]
  unfold credit
  rw [point,total_add,total_add,GroupForest.sum_indicator,GroupForest.sum_indicator]

private theorem next_bill (t : OwnedDAG ρ (w+1)) (op) (l r : Fin w) (env : Fin w → Group Nat)
    (f : Node Nat → Nat) :
    bill f (fun _ => 0) (nextTree t op l r env) =
      f (.gate w (env l).wire (env r).wire) +
        (if uses t l.succ=0 ∧ l≠r then bill f (fun _ => 0) (env l) else 0) +
        (if uses t r.succ=0 then bill f (fun _ => 0) (env r) else 0) := by
  unfold nextTree
  split <;> split <;> rfl

/-- For arbitrary prices on physical gate IDs and both operands, the retained
tree contains exactly the original gates and exactly the used frontier. -/
theorem retain_bill (d : OwnedDAG ρ w) (live : liveGates d) (env : Fin w → Group Nat)
    (f : Node Nat → Nat) :
    bill f (fun _ => 0) (retain d env) =
      ((gateNodes d (fun i => (env i).wire)).map f).sum +
        credit d (fun i => bill f (fun _ => 0) (env i)) := by
  induction d with
  | output o =>
    let val := fun i => bill f (fun _=>0) (env i)
    have pt : (fun i => if uses (OwnedDAG.output (ρ:=ρ) o) i=0 then 0 else val i) =
        (fun i => if o=i then val i else 0) := by
      funext i
      by_cases h : o=i <;> simp [uses,h]
    change val o = 0 + sumFin _ _
    rw [Nat.zero_add,pt,GroupForest.sum_indicator]
  | gate g op l r t ih =>
    obtain ⟨hu,hv⟩ := live
    rw [retain,ih hv,next_wire]
    simp only [gateNodes,List.map_cons,List.sum_cons,credit_step]
    unfold credit
    simp only [sumFin,Fin.cases_zero,Fin.cases_succ,Nat.ne_of_gt hu,ite_false,next_bill]
    omega

def tree (d : OwnedDAG ρ k) : Group Nat := retain d (fun i => .raw i.val)

def physicalNodes (d : OwnedDAG ρ k) : List (Node Nat) :=
  (List.range k).map Node.raw ++ gateNodes d Fin.val

def size (d : OwnedDAG ρ k) : Nat :=
  match d with
  | .output _ => 0
  | .gate _ _ _ _ tail => size tail + 1

private theorem sum_finRange {w} (f : Fin w → Nat) :
    sumFin w f = ((List.finRange w).map f).sum := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [sumFin,List.finRange_succ,List.map_cons,List.map_map,List.sum_cons,ih,
      Function.comp_def]

private theorem finRange_values (w : Nat) : (List.finRange w).map Fin.val = List.range w := by
  apply List.ext_getElem <;> simp

/-- Exact incidence and ownership inventory of the list of pieces compiled
from a single-selector full binary DAG with all k front labels live. -/
theorem physical_inventory (d : OwnedDAG ρ k) (hg : liveGates d) (hi : ∀ i,0<uses d i)
    (mark : Nat → Bool) (f : Node Nat → Nat) :
    ((pieces mark (tree d)).map (bill f (fun _=>0))).sum = ((physicalNodes d).map f).sum := by
  have h := cut_bill mark f (fun _=>0) (tree d)
  simp only [List.map_const',List.sum_replicate_nat,Nat.mul_zero,Nat.add_zero] at h
  simp only [pieces,List.map_cons,List.sum_cons]
  rw [h,tree,retain_bill _ hg]
  have vals := congrArg (fun l => (l.map (fun i => f (.raw i))).sum) (finRange_values k)
  simp only [List.map_map,Function.comp_def] at vals
  unfold credit physicalNodes; simp only [Nat.ne_of_gt (hi _),ite_false,sum_finRange,bill,
    List.map_append,List.sum_append,List.map_map,Function.comp_def,Group.wire,vals]
  exact Nat.add_comm _ _

private theorem gate_names (d : OwnedDAG ρ k) (name : Fin k → Nat) :
    (gateNodes d name).map Node.id = List.range' k (size d) := by
  induction d with
  | output => rfl
  | gate g op l r tail ih => simp only [size,gateNodes,List.map_cons,Node.id,ih,List.range'_succ]

private theorem all_node_names (d : OwnedDAG ρ k) :
    (physicalNodes d).map Node.id = List.range (k+size d) := by
  simp only [physicalNodes,List.map_append,List.map_map,Function.comp_def,Node.id,
    gate_names,List.range_add,List.range'_eq_map_range]
  simp

private theorem sum_map_add (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x+g x)).sum = (xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem compare_sum (xs : List α) (f g : α → Nat) (h : ∀ x∈xs,f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (.head _)) (ih (fun z hz => h z (.tail _ hz)))

private theorem counted_requests (names rs : List Nat) (hd : names.Nodup) :
    (names.map (fun i => rs.count i)).sum ≤ rs.length := by
  have indicators (q : Nat) (xs : List Nat) :
      (xs.map (fun j => if q=j then 1 else 0)).sum = xs.count q := by
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      by_cases h : q=j
      · subst j; simp [ih,Nat.add_comm]
      · simp [ih,h,Ne.symm]
  induction rs with
  | nil => simp [List.map_const',List.sum_replicate_nat]
  | cons q rs ih =>
    have eqn (j : Nat) : (q::rs).count j = rs.count j + (if q=j then 1 else 0) := by
      by_cases h : q=j <;> simp [h]
    simp only [eqn,sum_map_add,indicators,List.length_cons]
    have cap := List.nodup_iff_count.mp hd q
    omega

private theorem bill_nodes (f : Node ι → Nat) (t : Group ι) :
    bill f (fun _=>0) t = ((nodes t).map f).sum := by
  simp [bill_lists,List.map_const',List.sum_replicate_nat]

def owned (p : Group Nat) (i : Nat) : Bool := ((nodes p).map Node.id).contains i

private def external (inside : Nat → Bool) (i : Nat) := if inside i then 0 else 1

private def externalPorts (inside : Nat → Bool) : Node Nat → Nat
  | .raw _ => 0
  | .gate _ l r => external inside l + external inside r

/-- Count physical operand occurrences entering this piece, separately
even when the reader takes the same source twice. -/
def crossings (p : Group Nat) : Nat := bill (externalPorts (owned p)) (fun _=>0) p

private theorem external_le (t : Group Nat) (inside : Nat → Bool)
    (allIn : ∀ n∈nodes t, inside n.id=true) :
    external inside t.wire + bill (externalPorts inside) (fun _=>0) t ≤ (refs t).length := by
  induction t with
  | raw i =>
    have h := allIn _ (.head _)
    change inside i=true at h
    simp [external,Group.wire,bill,refs,externalPorts,h]
  | port i => cases eqn : inside i <;> simp [external,bill,Group.wire,refs,eqn]
  | gate i op l r hl hr =>
    have lg := hl (fun n hn => allIn n (.tail _ (List.mem_append_left _ hn)))
    have rg := hr (fun n hn => allIn n (.tail _ (List.mem_append_right _ hn)))
    have self := allIn _ (.head _)
    change inside i=true at self
    change external inside i + (external inside l.wire+external inside r.wire+
      bill (externalPorts inside) (fun _=>0) l+bill (externalPorts inside) (fun _=>0) r) ≤ _
    simp only [refs,List.length_append]
    have h : external inside i=0 := by simp [external,self]
    rw [h]
    omega

theorem crossings_le_requests (p : Group Nat) : crossings p ≤ (refs p).length := by
  have h := external_le p (owned p) (fun n hn => by simp [owned,List.mem_map.mpr ⟨n,hn,rfl⟩])
  unfold crossings
  omega

def entering (p : Group Nat) : Node Nat → List Nat
  | .raw _ => []
  | .gate _ l r => (if owned p l then [] else [l]) ++ (if owned p r then [] else [r])

def incoming (p : Group Nat) : List Nat := (nodes p).flatMap (entering p)

def needed (ps : List (Group Nat)) : List Nat := ps.flatMap incoming

theorem incoming_length (p : Group Nat) : (incoming p).length=crossings p := by
  have eqn (n : Node Nat) : (entering p n).length = externalPorts (owned p) n := by
    cases n with
    | raw => rfl
    | gate i l r => cases a : owned p l <;> cases b : owned p r <;> simp [entering,externalPorts,external,a,b]
  simp only [incoming,List.length_flatMap,crossings,bill_nodes,eqn]

/-- Make the actual local observation. Incoming port names occur first;
each owned redundant raw is read once. An owned producer supplies one bit
per named request, including the distinguished final selector. -/
def record (mark : Nat → Bool) (exported : List Nat) (p : Group Nat) : List Nat :=
  incoming p ++ (nodes p).flatMap (fun n =>
    List.replicate (redundant mark n+exported.count n.id) n.id)

theorem record_length (mark : Nat → Bool) (out : List Nat) (p : Group Nat) :
    (record mark out p).length = (incoming p).length +
      bill (fun n => redundant mark n+out.count n.id) (fun _=>0) p := by
  simp [record,List.length_flatMap,bill_nodes]

/-- Crossing source and receiving piece both observe the source bit. This
works for arbitrary gate functions and for interleaved pieces. -/
theorem crossing_observed (mark : Nat → Bool) (out : Nat) (ps : List (Group Nat))
    (a b : Group Nat) (hb : b∈ps) {g l r v : Nat} (gate : Node.gate g l r ∈ nodes b)
    (port : v=l ∨ v=r) (outside : v ∉ (nodes b).map Node.id) (source : v∈(nodes a).map Node.id) :
    let ex := out :: needed ps
    v ∈ record mark ex a ∧ v ∈ record mark ex b := by
  have absent : owned b v=false := by simp [owned,outside]
  have request : v∈incoming b := by
    apply List.mem_flatMap.mpr
    refine ⟨_,gate,?_⟩
    rcases port with rfl|rfl <;> simp [entering,absent]
  have req : v∈ out :: needed ps := .tail _ (List.mem_flatMap.mpr ⟨b,hb,request⟩)
  obtain ⟨n,hn,eqn⟩ := List.mem_map.mp source
  refine ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨n,hn,?_⟩),List.mem_append_left _ request⟩
  apply List.mem_replicate.mpr
  have pos := List.count_pos_iff.mpr req
  exact ⟨by rw [eqn]; omega,eqn.symm⟩

def primaryCount (k : Nat) (mark : Nat → Bool) : Nat :=
  ((List.range k).map (fun i => if mark i then 1 else 0)).sum

private theorem constant_gate_cost (d : OwnedDAG ρ k) (nm : Fin k → Nat) (f : Node Nat → Nat)
    (c : Nat) (hg : ∀ i l r, f (.gate i l r)=c) :
    ((gateNodes d nm).map f).sum = size d*c := by
  induction d with
  | output => simp [size,gateNodes]
  | gate g op l r t ih => simp only [gateNodes,size,List.map_cons,List.sum_cons,hg,ih,Nat.add_mul]; omega

private theorem front_price (d : OwnedDAG ρ k) (hg : liveGates d) (hi : ∀ i,0<uses d i)
    (f : Node Nat → Nat) (c : Nat) (allg : ∀ i l r, f (.gate i l r)=c) :
    bill f (fun _=>0) (tree d) =
      ((List.range k).map (fun i => f (.raw i))).sum + size d*c := by
  let mark : Nat → Bool := fun _=>false
  have cost := physical_inventory d hg hi mark f
  have cons := cut_bill mark f (fun _=>0) (tree d)
  simp only [pieces,List.map_cons,List.sum_cons] at cost
  simp only [List.map_const',List.sum_replicate_nat,Nat.mul_zero,Nat.add_zero] at cons
  rw [← cons,cost]
  simp only [physicalNodes,List.map_append,List.sum_append,List.map_map,Function.comp_def,
    constant_gate_cost d Fin.val f c allg]

private theorem redundant_total (d : OwnedDAG ρ k) (mark : Nat → Bool) :
    ((physicalNodes d).map (redundant mark)).sum + primaryCount k mark = k := by
  simp only [physicalNodes,List.map_append,List.sum_append,List.map_map,Function.comp_def,
    constant_gate_cost d Fin.val (redundant mark) 0 (by intros; rfl),Nat.mul_zero,
    Nat.add_zero,primaryCount,←sum_map_add]
  have pair (i : Nat) : redundant mark (.raw i) + (if mark i then 1 else 0)=1 := by
    cases h : mark i <;> simp [redundant,h]
  simp [pair,List.map_const',List.sum_replicate_nat]

/-- Physical four-to-six-primary partition. Every nonroot closed piece has
at least four primaries (see cut_sizes). W counts actual crossing operand
slots. The returned named records at both ends include precisely the incoming
requests, owned redundant labels, and outgoing requests including the selector.
No retained tree, crossing count, or gate-to-piece annotation is assumed. -/
theorem physical_bound (d : OwnedDAG ρ k) (hg : liveGates d) (hi : ∀ i,0<uses d i)
    (mark : Nat → Bool) :
    let t := tree d
    let ps := pieces mark t
    let W := (needed ps).length
    let r := primaryCount k mark
    (∀ p∈ps, mass mark p ≤ 6) ∧
      W ≤ size d + 1-k + r/4 ∧
      (ps.map (fun p => (record mark (selector d Fin.val :: needed ps) p).length)).sum ≤
        2*W+(k-r)+1 := by
  let t := tree d
  let ps := pieces mark t
  let req := needed ps
  let ex := selector d Fin.val :: req
  have prim := front_price d hg hi (primary mark) 0 (by intros; rfl)
  change mass mark t = primaryCount k mark + size d*0 at prim
  simp only [Nat.mul_zero,Nat.add_zero] at prim
  have cap := primary_budget mark t
  refine ⟨cap.2,?_,?_⟩
  · have counted : req.length ≤ (requests ps).length := by
      change (List.flatMap incoming ps).length ≤ (List.flatMap refs ps).length
      simp only [List.length_flatMap]
      exact compare_sum ps _ _ (fun p _ => by simpa only [incoming_length] using crossings_le_requests p)
    have cost := cut_bill mark (fun _=>0) (fun _=>1) t
    change (ps.map (bill (fun _=>0) (fun _=>1))).sum =
      bill (fun _=>0) (fun _=>1) t + ((cut mark t).closed.map (fun _=>1)).sum at cost
    rw [← request_length] at cost
    simp only [List.map_const',List.sum_replicate_nat,Nat.mul_one] at cost
    have slots := placeholder_balance t
    have rows := front_price d hg hi rawCost
      0 (by intros; rfl)
    have gates := front_price d hg hi gateCost
      1 (by intros; rfl)
    simp only [List.map_const',List.sum_replicate_nat,List.length_range,Nat.mul_zero,Nat.mul_one,
      Nat.add_zero,Nat.zero_add,rawCost,gateCost] at rows gates
    change bill (fun _=>0) (fun _=>1) t + bill rawCost (fun _=>0) t = bill gateCost (fun _=>0) t + 1 at slots
    have rc : bill rawCost (fun _=>0) t=k := rows
    have gc : bill gateCost (fun _=>0) t=size d := gates
    rw [rc,gc] at slots
    change req.length ≤ size d+1-k+primaryCount k mark/4
    rw [prim] at cap
    omega
  · have reg := physical_inventory d hg hi mark (fun n => redundant mark n + ex.count n.id)
    have red := redundant_total d mark
    have names := all_node_names d
    have unique : ((physicalNodes d).map Node.id).Nodup := names ▸ List.nodup_range
    have used := counted_requests _ ex unique
    simp only [List.map_map,Function.comp_def] at used
    rw [sum_map_add] at reg
    change (ps.map (bill (fun n => redundant mark n + ex.count n.id) (fun _=>0))).sum = _ at reg
    have eqn : (ps.map (fun p => (record mark ex p).length)).sum =
        req.length + ((physicalNodes d).map (redundant mark)).sum +
          ((physicalNodes d).map (fun n => ex.count n.id)).sum := by
      simp only [record_length,sum_map_add]
      change (ps.map (fun p => (incoming p).length)).sum + _ = _
      change (ps.map (fun p => (incoming p).length)).sum + _ = (ps.flatMap incoming).length + _ + _
      simp only [List.length_flatMap,reg]
      omega
    change (ps.map (fun p => (record mark ex p).length)).sum ≤ 2*req.length+(k-primaryCount k mark)+1
    rw [eqn]
    have len : ex.length=req.length+1 := rfl
    omega

/-- The empirical record fixes every owned redundant primary-complement label
and the owner of the final selector observes its actual source. -/
theorem fixed_observed (mark : Nat → Bool) (out : Nat) (rs : List Nat) (p : Group Nat) :
    (∀ i, Node.raw i ∈ nodes p → mark i=false → i∈record mark (out::rs) p) ∧
      (out∈(nodes p).map Node.id → out∈record mark (out::rs) p) := by
  constructor
  · intro i hi hm
    apply List.mem_append_right _
    apply List.mem_flatMap.mpr
    refine ⟨.raw i,hi,List.mem_replicate.mpr ⟨?_,rfl⟩⟩
    simp [redundant,hm]
  · intro ho
    obtain ⟨n,hn,eqn⟩ := List.mem_map.mp ho
    apply List.mem_append_right _
    apply List.mem_flatMap.mpr
    refine ⟨n,hn,List.mem_replicate.mpr ⟨?_,eqn.symm⟩⟩
    simp [eqn]

/-- Each physical node belongs to exactly one piece. Its position in that
piece and both of a gate's source names are stored in nodes. -/
theorem physical_ownership (d : OwnedDAG ρ k) (hg : liveGates d) (hi : ∀ i,0<uses d i)
    (mark : Nat → Bool) (v : Nat) (hv : v < k + size d) :
    ((pieces mark (tree d)).flatMap (fun p => (nodes p).map Node.id)).count v = 1 := by
  let ps := pieces mark (tree d)
  let f := fun (n : Node Nat) => if v=n.id then 1 else 0
  have ctr (xs : List (Node Nat)) :
      ((xs.map Node.id).count v) = (xs.map f).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : v=x.id
      · have h₁ : (x.id==v)=true := by simp [h]
        have h₂ : f x=1 := by simp [f,h]
        simp [List.count_cons,h₁,h₂,ih,Nat.add_comm]
      · have h₁ : (x.id==v)=false := by simp [Ne.symm h]
        have h₂ : f x=0 := by simp [f,h]
        simp [List.count_cons,h₁,h₂,ih,Nat.add_comm]
  have flat (ls : List (Group Nat)) :
      (ls.flatMap (fun p => (nodes p).map Node.id)).count v =
        (ls.map (bill f (fun _=>0))).sum := by
    induction ls with
    | nil => rfl
    | cons p ls ih =>
      simp only [List.flatMap_cons,List.count_append,List.map_cons,List.sum_cons,ih,ctr,bill_nodes]
  rw [flat,physical_inventory d hg hi,← ctr,all_node_names]
  exact (Nat.le_antisymm (List.nodup_iff_count.mp List.nodup_range v)
    (List.count_pos_iff.mpr (List.mem_range.mpr hv)))

end PnpResearch.SuffixPrimaryPartition
