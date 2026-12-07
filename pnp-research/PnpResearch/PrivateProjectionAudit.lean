import PnpResearch.PrivateRealization
import PnpResearch.CriticalPathOrientation

/-! Projection of disjoint single-exit raw trees in a topological schedule.
A side operand refers to an earlier physical exit or retained input. Repeated
uses of those wires are permitted. Every private leaf owns its own input bit. -/

namespace PnpResearch.PrivateProjection

structure Side (w : Nat) where
  gate : SignedPathGate
  onRight : Bool
  source : Fin w

abbrev Path (w : Nat) := List (Side w)

namespace Path

def read (p : Path w) (x : Assignment w) : List CriticalPathStep :=
  p.map fun s => ⟨s.gate, s.onRight, x s.source⟩
def apply (p : Path w) (x : Assignment w) (b : Bool) : Bool := CriticalPath.eval (read p x) b
def enabled (p : Path w) (x : Assignment w) : Bool := (read p x).all CriticalPathStep.enabled
def phase (p : Path w) (x : Assignment w) : Bool := CriticalPath.sign (read p x)

theorem apply_enabled (p : Path w) (x : Assignment w) (b : Bool) (h : enabled p x = true) :
    apply p x b = (b ^^ phase p x) := by
  exact (CriticalPath.eval_orientation (read p x) b).trans (ite_eq_left h)

private theorem singleton_transmits {α : Type} (p : Path w) (x : Assignment w)
    (f : α → Bool) (a b : α) (hne : b ≠ a)
    (unique : SingletonFiberAt (fun z => apply p x (f z)) a) :
    enabled p x = true ∧ SingletonFiberAt f a := by
  refine ⟨?_, fun z h => unique z (congrArg (apply p x) h)⟩
  cases h : enabled p x with
  | true => rfl
  | false =>
    have hc (v : Bool) : apply p x v = apply p x false :=
      (CriticalPath.eval_orientation (read p x) v).trans (ite_eq_right (by change ¬ enabled p x = true; rw [h]; decide))
    exact False.elim (hne (unique b ((hc _).trans (hc _).symm)))

def affine : Path w → Nat := List.countP fun s => match s.gate with
  | .xorGate _ => true | .andGate .. => false

theorem affine_le (p : Path w) : affine p ≤ p.length := List.countP_le_length

end Path

/-- Chains run upward, from a leaf or a branch toward its parent. A branch is
a signed AND; the singleton-fiber rule forces precisely its minority corner. -/
inductive Tree (w : Nat) where
  | leaf (chain : Path w)
  | fork (left right : Tree w) (leftSign rightSign outSign : Bool) (chain : Path w)

namespace Tree

def Inputs : Tree w → Type
  | .leaf _ => Bool
  | .fork l r .. => Inputs l × Inputs r

def eval (t : Tree w) (x : Assignment w) : t.Inputs → Bool :=
  match t with
  | .leaf p => Path.apply p x
  | .fork l r ls rs os p => fun a =>
    Path.apply p x ((SignedPathGate.andGate ls rs os).eval (l.eval x a.1) (r.eval x a.2))

/-- On leaves, any demanded bit can be obtained. At an internal branch,
the original hardware must yield its minority bit and both arms must
supply the specified corner. -/
def check (t : Tree w) (x : Assignment w) (want : Bool) : Bool :=
  match t with
  | .leaf p => Path.enabled p x
  | .fork l r ls rs os p => Path.enabled p x && (want == ((!os) ^^ Path.phase p x)) &&
      l.check x (!ls) && r.check x (!rs)

def restore (t : Tree w) (x : Assignment w) (want : Bool) : t.Inputs :=
  match t with
  | .leaf p => want ^^ Path.phase p x
  | .fork l r ls rs _ _ => (l.restore x (!ls), r.restore x (!rs))

private theorem alternative (t : Tree w) (a : t.Inputs) : ∃ b, b ≠ a := by
  induction t with
  | leaf => exact ⟨!a, by change (!a) ≠ (a : Bool); cases a <;> decide⟩
  | fork l r ls rs os p ih _ =>
    obtain ⟨b,h⟩ := ih a.1
    exact ⟨(b,a.2), fun eq => h (congrArg Prod.fst eq)⟩

private theorem minority (ls rs os a b : Bool)
    (h : SingletonFiberAt (fun z : Bool × Bool => (SignedPathGate.andGate ls rs os).eval z.1 z.2)
      (a,b)) : a = !ls ∧ b = !rs := by
  have test : ∀ ls rs os a b : Bool,
      (∀ u v : Bool, (SignedPathGate.andGate ls rs os).eval u v =
        (SignedPathGate.andGate ls rs os).eval a b → u = a ∧ v = b) → a = !ls ∧ b = !rs := by decide
  exact test ls rs os a b (fun u v eq =>
    ⟨congrArg Prod.fst (h (u,v) eq), congrArg Prod.snd (h (u,v) eq)⟩)

private theorem corner (ls rs os : Bool) :
    (SignedPathGate.andGate ls rs os).eval (!ls) (!rs) = !os := by
  revert ls rs os
  decide

theorem restore_eval (t : Tree w) (x : Assignment w) (want : Bool) (h : t.check x want = true) :
    t.eval x (t.restore x want) = want := by
  induction t generalizing want with
  | leaf p =>
    change Path.apply p x (want ^^ Path.phase p x) = want
    rw [Path.apply_enabled _ _ _ h]
    simp
  | fork l r ls rs os p ihl ihr =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    simp only [eval, restore]
    rw [ihl _ h.1.2, ihr _ h.2, corner, Path.apply_enabled _ _ _ h.1.1.1]
    exact h.1.1.2.symm

theorem check_of_singleton (t : Tree w) (x : Assignment w) (a : t.Inputs)
    (h : SingletonFiberAt (t.eval x) a) : t.check x (t.eval x a) = true := by
  induction t with
  | leaf p =>
    exact (Path.singleton_transmits p x id a (!a) (by cases a <;> simp) h).1
  | fork l r ls rs os p ihl ihr =>
    obtain ⟨altL, neL⟩ := alternative l a.1
    obtain ⟨altR, neR⟩ := alternative r a.2
    let f (z : l.Inputs × r.Inputs) :=
      (SignedPathGate.andGate ls rs os).eval (l.eval x z.1) (r.eval x z.2)
    have ⟨en, hu⟩ := Path.singleton_transmits p x f a (altL,a.2)
      (fun eq => neL (congrArg Prod.fst eq)) h
    have ⟨ul, ur, uq⟩ := (singleton_fiber_at_merge (l.eval x) (r.eval x)
      (SignedPathGate.andGate ls rs os).eval a.1 altL a.2 altR neL neR).mp hu
    obtain ⟨hl, hr⟩ := minority ls rs os _ _ uq
    have lc := ihl a.1 ul
    have rc := ihr a.2 ur
    simp only [check, eval, Bool.and_eq_true, beq_iff_eq]
    rw [hl] at lc
    rw [hr] at rc
    rw [hl, hr, corner, Path.apply_enabled _ _ _ en]
    exact ⟨⟨⟨en, rfl⟩, lc⟩, rc⟩

end Tree

/-- A selected piece has a genuine branch at the base of its top chain. -/
structure Piece (w : Nat) where
  left : Tree w
  right : Tree w
  leftSign : Bool
  rightSign : Bool
  outSign : Bool
  top : Path w

namespace Piece

def tree (p : Piece w) : Tree w := .fork p.left p.right p.leftSign p.rightSign p.outSign p.top
def exit (p : Piece w) (x : Assignment w) : Bool := (!p.outSign) ^^ Path.phase p.top x

theorem project_anchor (p : Piece w) (x : Assignment w) (a : p.tree.Inputs)
    (h : SingletonFiberAt (p.tree.eval x) a) :
    p.tree.eval x a = p.exit x ∧ p.tree.check x (p.exit x) = true := by
  have ht := p.tree.check_of_singleton x a h
  have same : p.tree.eval x a = p.exit x := by
    simp only [tree, Tree.check, Bool.and_eq_true, beq_iff_eq] at ht
    exact ht.1.1.2
  exact ⟨same, same ▸ ht⟩

end Piece

/-- Every retained gate or contracted piece appends one output. Later steps
can read any earlier exit multiple times; no interior raw-bearing gate of a
piece is independently exported. Side computations can stand as retained gates. -/
inductive Schedule : Nat → Type where
  | output {w} (wire : Fin w) (sign : Bool) : Schedule w
  | gate {w} (op : SignedPathGate) (left right : Fin w) (rest : Schedule (w+1)) : Schedule w
  | block {w} (piece : Piece w) (rest : Schedule (w+1)) : Schedule w

namespace Schedule

def Inputs : Schedule w → Type
  | .output .. => Unit
  | .gate _ _ _ rest => Inputs rest
  | .block p rest => p.tree.Inputs × Inputs rest

def original (s : Schedule w) (x : Assignment w) : s.Inputs → Bool :=
  match s with
  | .output i sign => fun _ => x i ^^ sign
  | .gate op i j rest => rest.original (extend (op.eval (x i) (x j)) x)
  | .block p rest => fun a => rest.original (extend (p.tree.eval x a.1) x) a.2

def projected (s : Schedule w) (x : Assignment w) : Bool :=
  match s with
  | .output i sign => x i ^^ sign
  | .gate op i j rest => rest.projected (extend (op.eval (x i) (x j)) x)
  | .block p rest => p.tree.check x (p.exit x) && rest.projected (extend (p.exit x) x)

def recover (s : Schedule w) (x : Assignment w) : s.Inputs :=
  match s with
  | .output .. => ()
  | .gate op i j rest => rest.recover (extend (op.eval (x i) (x j)) x)
  | .block p rest => (p.tree.restore x (p.exit x), rest.recover (extend (p.exit x) x))

def singletonAt (s : Schedule w) (x : Assignment w) : s.Inputs → Prop :=
  match s with
  | .output .. => fun _ => True
  | .gate op i j rest => rest.singletonAt (extend (op.eval (x i) (x j)) x)
  | .block p rest => fun a => SingletonFiberAt (p.tree.eval x) a.1 ∧
      rest.singletonAt (extend (p.tree.eval x a.1) x) a.2

theorem recover_accept (s : Schedule w) (x : Assignment w) (h : s.projected x = true) :
    s.original x (s.recover x) = true := by
  induction s with
  | output => exact h
  | gate op i j rest ih => exact ih _ h
  | block p rest ih =>
    simp only [projected, Bool.and_eq_true] at h
    obtain ⟨pass, next⟩ := h
    have value := p.tree.restore_eval x (p.exit x) pass
    simp only [original, recover, value]
    exact ih _ next

/-- Every projected acceptance has an explicit distinct accepting lift. -/
theorem injective_lift (s : Schedule w) :
    ∃ lift : {x : Assignment w // s.projected x = true} →
        {a : Assignment w × s.Inputs // s.original a.1 a.2 = true},
      (∀ x, (lift x).val.1 = x.val) ∧ Function.Injective lift := by
  refine ⟨fun x => ⟨(x.val,s.recover x.val), s.recover_accept x.val x.property⟩,
    fun _ => rfl, ?_⟩
  exact fun x y eq => Subtype.ext (congrArg (fun p => p.val.1) eq)

theorem preserves_anchor (s : Schedule w) (x : Assignment w) (a : s.Inputs)
    (good : s.singletonAt x a) : s.projected x = s.original x a := by
  induction s with
  | output => rfl
  | gate op i j rest ih => exact ih _ a good
  | block p rest ih =>
    have ⟨same, pass⟩ := p.project_anchor x a.1 good.1
    simp only [projected, original, pass, Bool.true_and]
    rw [← same]
    exact ih _ a.2 good.2

end Schedule

namespace Tree

def leaves : Tree w → Nat
  | .leaf _ => 1
  | .fork l r .. => l.leaves + r.leaves

def branches : Tree w → Nat
  | .leaf _ => 0
  | .fork l r .. => l.branches + r.branches + 1

def gates : Tree w → Nat
  | .leaf p => p.length
  | .fork l r _ _ _ p => l.gates + r.gates + 1 + p.length

def leafAffine : Tree w → Nat
  | .leaf p => Path.affine p
  | .fork l r .. => l.leafAffine + r.leafAffine

/-- Cost of checking an arm against its specified branch bit, including
conjunction with the running answer. On a leaf only enabling literals are
tested. On a branch chain with j>0 affine steps, its j-1 parity gates and
one conjunction together cost j. At j=0 the signed equality is static. -/
def guardCost : Tree w → Nat
  | .leaf p => p.length - Path.affine p
  | .fork l r _ _ _ p => l.guardCost + r.guardCost + p.length

theorem leaves_eq (t : Tree w) : t.leaves = t.branches + 1 := by
  induction t with
  | leaf => rfl
  | fork _ _ _ _ _ _ hl hr => simp only [leaves, branches]; omega

theorem guard_cost (t : Tree w) : t.guardCost + t.leafAffine + t.branches = t.gates := by
  induction t with
  | leaf p =>
    have h := Path.affine_le p
    simp only [guardCost, leafAffine, branches, gates]
    omega
  | fork _ _ _ _ _ _ hl hr =>
    simp only [guardCost, leafAffine, branches, gates]
    omega

end Tree

/-- Top parity supplies the actual shared exit, with no final output test.
The left and right arms are checked against the signed minority corner. -/
def Piece.templateCost (p : Piece w) : Nat :=
  p.left.guardCost + p.right.guardCost + (p.top.length - Path.affine p.top) +
    (Path.affine p.top - 1)

theorem Piece.template_count (p : Piece w) :
    p.templateCost + p.tree.leafAffine + p.tree.branches +
        (if Path.affine p.top = 0 then 0 else 1) = p.tree.gates := by
  have ha := p.left.guard_cost
  have hb := p.right.guard_cost
  have ht := Path.affine_le p.top
  simp only [templateCost, tree, Tree.leafAffine, Tree.branches, Tree.gates]
  split <;> omega

namespace Path

def affineSources : Path w → List (Fin w)
  | [] => []
  | s :: rest => match s.gate with
    | .xorGate _ => s.source :: affineSources rest
    | .andGate .. => affineSources rest

def controls : Path w → List (Fin w × Bool)
  | [] => []
  | s :: rest => match s.gate with
    | .xorGate _ => controls rest
    | .andGate l r _ => (s.source, !(if s.onRight then l else r)) :: controls rest

theorem affine_length (p : Path w) : (affineSources p).length = affine p := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    cases s with | mk g r i =>
      cases g <;> simp [affineSources, affine] at ih ⊢ <;> omega

theorem controls_length (p : Path w) : (controls p).length + affine p = p.length := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    cases s with | mk g r i =>
      cases g <;> simp [controls, affine] at ih ⊢ <;> omega

/-- Occurrences are kept even if a side wire is read more than once. -/
def hits (marked : Fin w → Bool) (p : Path w) := p.countP fun s => marked s.source

theorem hits_split (marked : Fin w → Bool) (p : Path w) :
    hits marked p = (affineSources p).countP marked + (controls p).countP (fun c => marked c.1) := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    cases s with | mk g r i =>
      cases g <;> cases h : marked i <;>
        simp [hits, affineSources, controls, h] at ih ⊢ <;> omega

theorem phase_congr (p : Path w) (x y : Assignment w)
    (agree : ∀ i ∈ affineSources p, x i = y i) : phase p x = phase p y := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    cases s with | mk g r i =>
      cases g with
      | xorGate sign =>
        simp only [affineSources, List.mem_cons] at agree
        have first := agree i (Or.inl rfl)
        have rest := ih (fun j hj => agree j (Or.inr hj))
        simp only [phase, read, List.map_cons, CriticalPath.sign, CriticalPathStep.sign] at rest ⊢
        rw [first, rest]
      | andGate l r' o =>
        have rest := ih agree
        simp only [phase, read, List.map_cons, CriticalPath.sign, CriticalPathStep.sign] at rest ⊢
        rw [rest]

end Path

namespace Tree

def varying {ι : Type} (t : Tree w) (raw : ι → t.Inputs) : Prop :=
  match t with
  | .leaf _ => ∃ i j, raw i ≠ raw j
  | .fork l r .. => l.varying (fun i => (raw i).1) ∧ r.varying (fun i => (raw i).2)

def leafHits (marked : Fin w → Bool) : Tree w → Nat
  | .leaf p => (Path.affineSources p).countP marked
  | .fork l r .. => l.leafHits marked + r.leafHits marked

/-- At a leaf with a fixed demanded value but varying raw bit, at least one
affine side slot must come from outside the designated constant exits. The
two witnesses of variation may be different at every leaf. -/
theorem leaf_payment {ι : Type} (t : Tree w) (x : ι → Assignment w) (raw : ι → t.Inputs)
    (marked : Fin w → Bool) (stable : ∀ i j a, marked a = true → x i a = x j a)
    (want : Bool) (checks : ∀ i, t.check (x i) want = true)
    (recovered : ∀ i, t.restore (x i) want = raw i) (varies : t.varying raw) :
    t.leaves + t.leafHits marked ≤ t.leafAffine := by
  induction t generalizing want with
  | leaf p =>
    obtain ⟨i,j,different⟩ := varies
    have diff : Path.phase p (x i) ≠ Path.phase p (x j) := by
      intro eq
      apply different
      rw [← recovered i, ← recovered j]
      change (want ^^ Path.phase p (x i)) = (want ^^ Path.phase p (x j))
      rw [eq]
    have shorter : (Path.affineSources p).countP marked < (Path.affineSources p).length := by
      rw [List.countP_eq_length_filter, List.length_filter_lt_length_iff_exists]
      apply Classical.byContradiction
      intro hn
      apply diff (Path.phase_congr p (x i) (x j) (fun a ha => stable i j a (by
        cases hm : marked a with
        | true => rfl
        | false => exact False.elim (hn ⟨a,ha,by simp [hm]⟩))))
    rw [Path.affine_length] at shorter
    change 1 + (Path.affineSources p).countP marked ≤ Path.affine p
    omega
  | fork l r ls rs os p ihl ihr =>
    have left := ihl (fun i => (raw i).1) (!ls)
      (fun i => by have h := checks i; simp only [check, Bool.and_eq_true] at h; exact h.1.2)
      (fun i => congrArg Prod.fst (recovered i)) varies.1
    have right := ihr (fun i => (raw i).2) (!rs)
      (fun i => by have h := checks i; simp only [check, Bool.and_eq_true] at h; exact h.2)
      (fun i => congrArg Prod.snd (recovered i)) varies.2
    simp only [leaves, leafHits, leafAffine]
    omega

end Tree

theorem Piece.leaf_payment {ι : Type} (p : Piece w) (x : ι → Assignment w)
    (raw : ι → p.tree.Inputs) (marked : Fin w → Bool)
    (stable : ∀ i j a, marked a = true → x i a = x j a)
    (single : ∀ i, SingletonFiberAt (p.tree.eval (x i)) (raw i)) (vary : p.tree.varying raw) :
    p.tree.leaves + p.tree.leafHits marked ≤ p.tree.leafAffine := by
  have pass i := (p.project_anchor (x i) (raw i) (single i)).2
  have recovered i : p.tree.restore (x i) (p.exit (x i)) = raw i := by
    apply single i
    exact (p.tree.restore_eval _ _ (pass i)).trans
      (p.project_anchor (x i) (raw i) (single i)).1.symm
  have left := p.left.leaf_payment x (fun i => (raw i).1) marked stable (!p.leftSign)
    (fun i => by have h := pass i; simp only [tree, Tree.check, Bool.and_eq_true] at h; exact h.1.2)
    (fun i => congrArg Prod.fst (recovered i)) vary.1
  have right := p.right.leaf_payment x (fun i => (raw i).2) marked stable (!p.rightSign)
    (fun i => by have h := pass i; simp only [tree, Tree.check, Bool.and_eq_true] at h; exact h.2)
    (fun i => congrArg Prod.snd (recovered i)) vary.2
  simp only [tree, Tree.leaves, Tree.leafHits, Tree.leafAffine]
  omega

/-- Physical external operand ports of a template gate. Omitted operands
are local intermediate wires or the accumulating body answer. -/
inductive Reader (w : Nat) where
  | localOnly | one (i : Fin w) | two (i j : Fin w)

namespace Reader

def hits (marked : Fin w → Bool) : Reader w → Nat
  | .localOnly => 0
  | .one i => (marked i).toNat
  | .two i j => (marked i).toNat + (marked j).toNat

def slots (marked : Fin w → Bool) (rs : List (Reader w)) : Nat :=
  (rs.map (hits marked)).sum

theorem slots_le_twice_readers (marked : Fin w → Bool) (rs : List (Reader w)) :
    slots marked rs ≤ 2 * rs.countP (fun r => 0 < r.hits marked) := by
  induction rs with
  | nil => simp [slots]
  | cons r rs ih =>
    have bound : r.hits marked ≤ 2 := by
      cases r with
      | localOnly => simp [hits]
      | one i => cases h : marked i <;> simp [hits,h]
      | two i j => cases h : marked i <;> cases h' : marked j <;> simp [hits,h,h']
    simp only [slots, List.map_cons, List.sum_cons] at ih ⊢
    rw [List.countP_cons]
    split <;> simp_all <;> omega

def parity : List (Fin w) → List (Reader w)
  | a :: b :: tail => .two a b :: tail.map .one
  | _ => []

def test : List (Fin w) → List (Reader w)
  | [] => []
  | [a] => [.one a]
  | a :: b :: tail => parity (a :: b :: tail) ++ [.localOnly]

theorem parity_length (xs : List (Fin w)) : (parity xs).length = xs.length - 1 := by
  match xs with | [] | [_] => rfl | _ :: _ :: _ => simp [parity]

theorem test_length (xs : List (Fin w)) : (test xs).length = xs.length := by
  match xs with | [] | [_] => rfl | _ :: _ :: _ => simp [test, parity]

private theorem one_slots (marked : Fin w → Bool) (xs : List (Fin w)) :
    slots marked (xs.map .one) = xs.countP marked := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    cases h : marked i <;> simp [slots, hits, h] at ih ⊢ <;> omega

theorem test_slots (marked : Fin w → Bool) (xs : List (Fin w)) :
    slots marked (test xs) = xs.countP marked := by
  match xs with
  | [] => rfl
  | [a] => cases h : marked a <;> simp [slots, test, hits, h]
  | a :: b :: tail =>
    have tailCount := one_slots marked tail
    cases ha : marked a <;> cases hb : marked b <;>
      simp [slots, test, parity, hits, ha, hb] at tailCount ⊢ <;> omega

/-- A one-affine-side top is a free signed alias. Its unique marked slot
is the promoted-exit debit; otherwise the original affine slots remain
in real XOR readers, including duplicate occurrences. -/
theorem parity_slots (marked : Fin w → Bool) (xs : List (Fin w)) :
    slots marked (parity xs) + (if xs.length = 1 then xs.countP marked else 0) =
      xs.countP marked := by
  match xs with
  | [] => rfl
  | [a] => simp [parity, slots]
  | a :: b :: tail =>
    have tailCount := one_slots marked tail
    cases ha : marked a <;> cases hb : marked b <;>
      simp [slots, parity, hits, ha, hb] at tailCount ⊢ <;> omega

end Reader

def Path.controlReaders (p : Path w) : List (Reader w) := (controls p).map fun c => .one c.1

theorem Path.control_slots (marked : Fin w → Bool) (p : Path w) :
    Reader.slots marked (controlReaders p) = (controls p).countP (fun c => marked c.1) := by
  unfold controlReaders
  generalize controls p = cs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases h : marked c.1 <;> simp [Reader.slots, Reader.hits, h] at ih ⊢ <;> omega

def Tree.originalSlots (marked : Fin w → Bool) : Tree w → Nat
  | .leaf p => Path.hits marked p
  | .fork l r _ _ _ p => l.originalSlots marked + r.originalSlots marked + Path.hits marked p

def Tree.readers : Tree w → List (Reader w)
  | .leaf p => Path.controlReaders p
  | .fork l r _ _ _ p => l.readers ++ r.readers ++ Path.controlReaders p ++
      Reader.test (Path.affineSources p)

private theorem Reader.slots_append (marked : Fin w → Bool) (a b : List (Reader w)) :
    Reader.slots marked (a ++ b) = Reader.slots marked a + Reader.slots marked b := by
  simp [Reader.slots]

theorem Tree.readers_count (t : Tree w) : t.readers.length = t.guardCost := by
  induction t with
  | leaf p =>
    have h := Path.controls_length p
    simp only [readers, Path.controlReaders, List.length_map, guardCost]
    omega
  | fork l r ls rs os p hl hr =>
    simp only [readers, List.length_append, Path.controlReaders, List.length_map,
      Reader.test_length, Path.affine_length, guardCost, hl, hr]
    have h := Path.controls_length p
    omega

theorem Tree.reader_slots (t : Tree w) (marked : Fin w → Bool) :
    Reader.slots marked t.readers + t.leafHits marked = t.originalSlots marked := by
  induction t with
  | leaf p =>
    simp only [readers, Path.control_slots, leafHits, originalSlots, Path.hits_split]
    omega
  | fork l r ls rs os p hl hr =>
    simp only [readers, Reader.slots_append, Path.control_slots, Reader.test_slots,
      leafHits, originalSlots, Path.hits_split]
    omega

def Piece.readers (p : Piece w) : List (Reader w) :=
  p.left.readers ++ p.right.readers ++ Path.controlReaders p.top ++
    Reader.parity (Path.affineSources p.top)

/-- A top with one affine operand coming directly from a marked exit is
promoted. Every other surviving external occurrence is accounted for by the
actual gate it reaches in the parity/literal template. -/
def Piece.promotionDebit (p : Piece w) (marked : Fin w → Bool) : Nat :=
  if (Path.affineSources p.top).length = 1 then (Path.affineSources p.top).countP marked else 0

theorem Piece.readers_count (p : Piece w) : p.readers.length = p.templateCost := by
  have h := Path.controls_length p.top
  simp only [readers, List.length_append, Path.controlReaders, List.length_map,
    Tree.readers_count, Reader.parity_length, Path.affine_length, templateCost]
  omega

theorem Piece.reader_slots (p : Piece w) (marked : Fin w → Bool) :
    Reader.slots marked p.readers + p.tree.leafHits marked + p.promotionDebit marked =
      p.tree.originalSlots marked := by
  have hl := p.left.reader_slots marked
  have hr := p.right.reader_slots marked
  have ht := Reader.parity_slots marked (Path.affineSources p.top)
  simp only [readers, Reader.slots_append, Path.control_slots, tree, Tree.leafHits,
    Tree.originalSlots, Path.hits_split, promotionDebit]
  omega

/-- A single marked reader is removed once, even if it has two marked ports.
This combines the tree's finite list of physical readers with actual singleton
fibers and coordinatewise variation of its anchors. -/
theorem Piece.savings {ι : Type} (p : Piece w) (x : ι → Assignment w)
    (raw : ι → p.tree.Inputs) (marked : Fin w → Bool)
    (stable : ∀ i j a, marked a = true → x i a = x j a)
    (single : ∀ i, SingletonFiberAt (p.tree.eval (x i)) (raw i)) (vary : p.tree.varying raw) :
    2 * (p.templateCost - p.readers.countP (fun r => 0 < r.hits marked)) +
       2 * p.tree.branches + 2 * p.tree.leaves + p.tree.leafHits marked +
       p.tree.originalSlots marked + 2 * (if Path.affine p.top = 0 then 0 else 1)
       ≤ 2 * p.tree.gates + p.promotionDebit marked := by
  have leaf := p.leaf_payment x raw marked stable single vary
  have old := p.template_count
  have eq := p.reader_slots marked
  have bound := Reader.slots_le_twice_readers marked p.readers
  have cap := List.countP_le_length (l := p.readers) (p := fun r => 0 < r.hits marked)
  rw [p.readers_count] at cap
  omega

/-- Topological closure of the constant-exit rule. The only promoted top
has exactly one affine side and that side is already marked. -/
def Piece.constantTop (p : Piece w) (marked : Assignment w) : Bool :=
  match Path.affineSources p.top with
  | [] => true
  | [a] => marked a
  | _ => false

theorem Piece.constantTop_agrees (p : Piece w) (marked : Assignment w) (x y : Assignment w)
    (agree : ∀ i, marked i = true → x i = y i) (h : p.constantTop marked = true) :
    p.exit x = p.exit y := by
  have same := Path.phase_congr p.top x y (by
    intro a ha
    unfold constantTop at h
    cases hs : Path.affineSources p.top with
    | nil => simp [hs] at ha
    | cons b tail =>
      cases tail with
      | nil =>
        have eq : a = b := by simpa [hs] using ha
        subst a
        exact agree b (by simpa [hs] using h)
      | cons c rest => simp [hs] at h)
  simp only [exit, same]

structure Budget where
  old : Nat
  remaining : Nat
  leaves : Nat
  constantExits : Nat
  oldSlots : Nat

def Budget.add (a b : Budget) : Budget :=
  ⟨a.old+b.old, a.remaining+b.remaining, a.leaves+b.leaves,
    a.constantExits+b.constantExits, a.oldSlots+b.oldSlots⟩

def Budget.pays (a : Budget) : Prop :=
  2*a.remaining + 4*a.leaves + a.oldSlots ≤ 2*a.old + 2*a.constantExits

private theorem Budget.pays_add {a b : Budget} (ha : a.pays) (hb : b.pays) : (a.add b).pays := by
  simp only [pays, add] at *
  omega

def Piece.budget (p : Piece w) (marked : Assignment w) : Budget :=
  ⟨p.tree.gates, p.templateCost - p.readers.countP (fun r => 0 < r.hits marked), p.tree.leaves,
    (p.constantTop marked).toNat, p.tree.originalSlots marked⟩

theorem Piece.budget_pays {ι : Type} (p : Piece w) (x : ι → Assignment w)
    (raw : ι → p.tree.Inputs) (marked : Assignment w)
    (stable : ∀ i j a, marked a = true → x i a = x j a)
    (single : ∀ i, SingletonFiberAt (p.tree.eval (x i)) (raw i)) (vary : p.tree.varying raw) :
    (p.budget marked).pays := by
  have hs := p.savings x raw marked stable single vary
  have hl := p.tree.leaves_eq
  have len := Path.affine_length p.top
  simp only [Budget.pays, budget, constantTop]
  unfold promotionDebit at hs
  cases h : Path.affineSources p.top with
  | nil => simp [h] at len hs ⊢; simp [len.symm] at hs; omega
  | cons a r =>
    cases r with
    | nil => cases hm : marked a <;> simp [h,hm] at len hs ⊢ <;> simp [len.symm] at hs <;> omega
    | cons b r =>
      simp [h] at len hs ⊢
      have nonzero : Path.affine p.top ≠ 0 := by omega
      simp [nonzero] at hs
      omega

private def gateBudget (marked : Assignment w) (i j : Fin w) : Budget :=
  let hits := (Reader.two i j).hits marked
  ⟨1, if hits = 0 then 1 else 0, 0, 0, hits⟩

private theorem gateBudget_pays (marked : Assignment w) (i j : Fin w) : (gateBudget marked i j).pays := by
  cases h : marked i <;> cases h' : marked j <;> simp [gateBudget, Budget.pays, Reader.hits,h,h']

/-- Every retained gate and each template reader is counted once before
propagating constants. A one-side top alias never introduces a reader. -/
def Schedule.budget (s : Schedule w) (marked : Assignment w) : Budget :=
  match s with
  | .output .. => ⟨0,0,0,0,0⟩
  | .gate _ i j rest => (gateBudget marked i j).add (rest.budget (extend false marked))
  | .block p rest => (p.budget marked).add (rest.budget (extend (p.constantTop marked) marked))

def Schedule.varyingAt {ι : Type} (s : Schedule w) (raw : ι → s.Inputs) : Prop :=
  match s with
  | .output .. => True
  | .gate _ _ _ rest => rest.varyingAt raw
  | .block p rest => p.tree.varying (fun i => (raw i).1) ∧ rest.varyingAt (fun i => (raw i).2)

private theorem extend_stable {ι : Type} {x : ι → Assignment w} {marked : Assignment w}
    (stable : ∀ i j a, marked a = true → x i a = x j a) {v : ι → Bool} {tag : Bool}
    (head : ∀ i j, tag = true → v i = v j) :
    ∀ i j a, extend tag marked a = true → extend (v i) (x i) a = extend (v j) (x j) a := by
  intro i j a
  exact Fin.cases (head i j) (fun a => stable i j a) a

/-- All pieces and retained gates may share earlier exits. The local
constant rules are recomputed from the same chronological schedule as the
physical multiplicities. Variation can use different anchor pairs per leaf. -/
theorem Schedule.budget_pays {ι : Type} (s : Schedule w) (x : ι → Assignment w) (raw : ι → s.Inputs)
    (marked : Assignment w) (stable : ∀ i j a, marked a = true → x i a = x j a)
    (single : ∀ i, s.singletonAt (x i) (raw i)) (vary : s.varyingAt raw) : (s.budget marked).pays := by
  induction s with
  | output => simp [budget, Budget.pays]
  | gate op i j rest ih =>
    exact Budget.pays_add (gateBudget_pays marked i j)
      (ih (fun a => extend (op.eval (x a i) (x a j)) (x a)) raw (extend false marked)
        (extend_stable stable (fun _ _ h => by contradiction)) single vary)
  | block p rest ih =>
    have one i := (single i).1
    have next i := (single i).2
    have left := p.budget_pays x (fun i => (raw i).1) marked stable one vary.1
    apply Budget.pays_add left
    apply ih (fun i => extend (p.tree.eval (x i) (raw i).1) (x i)) (fun i => (raw i).2)
      (extend (p.constantTop marked) marked) _ next vary.2
    apply extend_stable stable
    intro i j h
    rw [(p.project_anchor _ _ (one i)).1, (p.project_anchor _ _ (one j)).1]
    exact p.constantTop_agrees _ _ _ (stable i j) h

/-- The external incidence bound isolates precisely what must be proved
of a cut schedule obtained from an arbitrary normalized physical DAG. -/
theorem Schedule.savings_of_exit_incidence {ι : Type} (s : Schedule w) (x : ι → Assignment w)
    (raw : ι → s.Inputs) (single : ∀ i, s.singletonAt (x i) (raw i)) (vary : s.varyingAt raw)
    (lost : Nat) (incidence : 2*(s.budget (fun _ => false)).constantExits ≤
      (s.budget (fun _ => false)).oldSlots + lost) :
    2*(s.budget (fun _ => false)).remaining + 4*(s.budget (fun _ => false)).leaves ≤
      2*(s.budget (fun _ => false)).old + lost := by
  have h := s.budget_pays x raw (fun _ => false) (fun _ _ _ h => by contradiction) single vary
  unfold Budget.pays at h
  omega

/-- Independently exercising a local choice for every component of an
arbitrarily interleaved topological binary DAG. An ownership annotation
does not restrict gate functions, fan-out or the relative order of groups. -/
inductive OwnedDAG (ρ : Type) : Nat → Type where
  | output {w} (source : Fin w) : OwnedDAG ρ w
  | gate {w} (owner : ρ) (op : Bool → Bool → Bool) (i j : Fin w)
      (rest : OwnedDAG ρ (w+1)) : OwnedDAG ρ w

namespace OwnedDAG

def eval (d : OwnedDAG ρ w) (x : Assignment w) : Bool :=
  match d with
  | .output i => x i
  | .gate _ op i j rest => rest.eval (extend (op (x i) (x j)) x)

/-- Supply the alternative bit only to a consumer in the same component.
This is precisely evaluation of a local alternative with its exterior held
to its baseline, even if that exterior is downstream of another component. -/
def localRead [DecidableEq ρ] (owner : Fin w → ρ) (base alt : Assignment w)
    (consumer : ρ) (operand : Fin w) : Bool :=
  if owner operand = consumer then alt operand else base operand

def blend (choice : ρ → Bool) (owner : Fin w → ρ) (base alt : Assignment w) : Assignment w :=
  fun i => if choice (owner i) then alt i else base i

/-- Check each *actual crossing port* against the local trace of its producer,
and check the final output as an additional observed boundary. No condition
is imposed on the unexported interior gates. Baseline and local-alternative
traces are both computed, not guessed. -/
def compatible [DecidableEq ρ] (d : OwnedDAG ρ w) (owner : Fin w → ρ)
    (base alt : Assignment w) : Prop :=
  match d with
  | .output i => alt i = base i
  | .gate a op i j rest =>
    (owner i ≠ a → alt i = base i) ∧ (owner j ≠ a → alt j = base j) ∧
      rest.compatible (Fin.cases a owner) (extend (op (base i) (base j)) base)
        (extend (op (localRead owner base alt a i) (localRead owner base alt a j)) alt)

private theorem blend_port [DecidableEq ρ] (choice : ρ → Bool) (owner : Fin w → ρ)
    (base alt : Assignment w) (a : ρ) (i : Fin w) (cross : owner i ≠ a → alt i = base i) :
    blend choice owner base alt i = if choice a then localRead owner base alt a i else base i := by
  by_cases eq : owner i = a
  · simp [blend, localRead, eq]
  · simp [blend, localRead, eq, cross eq]

theorem eval_blend [DecidableEq ρ] (d : OwnedDAG ρ w) (owner : Fin w → ρ)
    (base alt : Assignment w) (ok : d.compatible owner base alt) (choice : ρ → Bool) :
    d.eval (blend choice owner base alt) = d.eval base := by
  induction d with
  | output i =>
    change alt i = base i at ok
    simp only [eval, blend, ok, ite_self]
  | gate a op i j rest ih =>
    obtain ⟨ci,cj,next⟩ := ok
    have e := ih _ _ _ next
    have extended :
        extend (op (blend choice owner base alt i) (blend choice owner base alt j))
            (blend choice owner base alt) =
        blend choice (Fin.cases a owner) (extend (op (base i) (base j)) base)
          (extend (op (localRead owner base alt a i) (localRead owner base alt a j)) alt) := by
      funext k
      refine Fin.cases ?_ (fun _ => rfl) k
      change op _ _ = if choice a then _ else _
      rw [blend_port _ _ _ _ _ _ ci, blend_port _ _ _ _ _ _ cj]
      cases choice a <;> rfl
    simpa only [eval, extended] using e

/-- Every independently flippable owner provides one whole bit of the
accepting fiber if it changes any of its owned raw inputs. Different
components can be adjacent, nested in gate order, or share later consumers. -/
theorem inject_component_choices [DecidableEq ρ] (d : OwnedDAG ρ w) (owner : Fin w → ρ)
    (base alt : Assignment w) (ok : d.compatible owner base alt) (accepted : d.eval base = true)
    (different : ∀ a, ∃ i, owner i = a ∧ alt i ≠ base i) :
    ∃ inj : (ρ → Bool) → {x : Assignment w // d.eval x = true}, Function.Injective inj := by
  refine ⟨fun c => ⟨blend c owner base alt, (d.eval_blend owner base alt ok c).trans accepted⟩, ?_⟩
  intro c e same
  funext a
  obtain ⟨i, hi, diff⟩ := different a
  have v := congrArg (fun x : {x : Assignment w // d.eval x = true} => x.val i) same
  change (if c (owner i) then alt i else base i) = (if e (owner i) then alt i else base i) at v
  rw [hi] at v
  cases hc : c a <;> cases he : e a <;> simp_all

end OwnedDAG
namespace Path

def parityValue (xs : List (Fin w)) (x : Assignment w) : Bool :=
  xs.foldr (fun i b => x i ^^ b) false

/-- The required nonlinear tests read exactly the enabling literals; the
parity needs only the listed affine operands, not the nonlinear side wires. -/
theorem enabled_eq_controls (p : Path w) (x : Assignment w) :
    enabled p x = (controls p).all (fun c => x c.1 == c.2) := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    cases s with | mk g o i =>
      cases g with
      | xorGate sign => simpa [enabled, read, controls, CriticalPathStep.enabled] using ih
      | andGate l r sign =>
        simp only [enabled, read, List.map_cons, List.all_cons, CriticalPathStep.enabled, controls] at ih ⊢
        rw [ih]
        cases o <;> cases l <;> cases r <;> cases x i <;> rfl

theorem phase_eq_affine (p : Path w) (x : Assignment w) :
    phase p x = (parityValue (affineSources p) x ^^ phase p (fun _ => false)) := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    cases s with | mk g o i =>
      cases g with
      | xorGate sign =>
        simp only [phase, read, List.map_cons, CriticalPath.sign, CriticalPathStep.sign,
          affineSources, parityValue, List.foldr_cons, Bool.false_xor] at ih ⊢
        rw [ih]
        simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]
      | andGate l r sign =>
        simp only [phase, read, List.map_cons, CriticalPath.sign, CriticalPathStep.sign,
          affineSources] at ih ⊢
        rw [ih]
        simp only [Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm]

end Path
/-- One original single-exit group, before separating its raw-bearing arms.
Wire names persist at every gate and cut. An external operand owns no raw. -/
inductive Group (ν : Type) where
  | raw (wire : ν)
  | port (wire : ν)
  | gate (wire : ν) (op : Bool → Bool → Bool) (left right : Group ν)

namespace Group

def wire : Group ν → ν
  | .raw i | .port i | .gate i .. => i

def width : Group ν → Nat
  | .raw _ => 1
  | .port _ => 0
  | .gate _ _ l r => l.width+r.width

def Inputs : Group ν → Type
  | .raw _ => Bool
  | .port _ => Unit
  | .gate _ _ l r => l.Inputs × r.Inputs

def anchor (t : Group ν) (x : ν → Bool) : t.Inputs :=
  match t with
  | .raw i => x i
  | .port _ => ()
  | .gate _ _ l r => (l.anchor x,r.anchor x)

def eval (t : Group ν) (x : ν → Bool) : t.Inputs → Bool :=
  match t with
  | .raw _ => id
  | .port i => fun _ => x i
  | .gate _ op l r => fun a => op (l.eval x a.1) (r.eval x a.2)

def good {ι : Type} (anchors : ι → ν → Bool) (t : Group ν) : Prop :=
  ∀ i, SingletonFiberAt (t.eval (anchors i)) (t.anchor (anchors i))

structure Cut (ν : Type) where
  openTree : Group ν
  closed : List (Group ν)
  failures : Nat
  bad : List (Group ν)

/-- A failed candidate's root becomes a retained, raw-free gate. Its two
formerly open children are closed separately, and its exact wire name is
returned as the exterior input to subsequent candidates. -/
noncomputable def cut {ι : Type} (anchors : ι → ν → Bool) : Group ν → Cut ν
  | .raw a => ⟨.raw a,[],0,[]⟩
  | .port a => ⟨.port a,[],0,[]⟩
  | .gate a op l r => by
    classical
    let left := cut anchors l
    let right := cut anchors r
    let root := Group.gate a op left.openTree right.openTree
    let old := left.closed ++ right.closed
    let k := left.failures+right.failures
    let bad := left.bad ++ right.bad
    exact if good anchors root then ⟨root,old,k,bad⟩ else
      ⟨.port a, Group.gate a op (.port left.openTree.wire) (.port right.openTree.wire) ::
        left.openTree :: right.openTree :: old, k+1, root::bad⟩

theorem cut_open_wire {ι : Type} (anchors : ι → ν → Bool) (t : Group ν) :
    (cut anchors t).openTree.wire = t.wire := by
  cases t with
  | raw => rfl
  | port => rfl
  | gate => unfold cut; dsimp only; split <;> rfl

private theorem port_good {ι : Type} (as : ι → ν → Bool) (a : ν) : good as (.port a) := by
  intro _ _ _
  rfl

/-- Every returned piece has a singleton fiber at every listed anchor,
including a failed root whose two operands have become external. -/
theorem cut_good {ι : Type} (as : ι → ν → Bool) (t : Group ν) :
    good as (cut as t).openTree ∧ ∀ u ∈ (cut as t).closed, good as u := by
  induction t with
  | raw => exact ⟨fun _ _ h => h, by simp [cut]⟩
  | port a => exact ⟨port_good as a, by simp [cut]⟩
  | gate a op l r hl hr =>
    unfold cut
    dsimp only
    split
    next keep =>
      exact ⟨keep, fun u hu => (List.mem_append.mp hu).elim (hl.2 u) (hr.2 u)⟩
    next =>
      refine ⟨port_good as a, ?_⟩
      intro u hu
      simp only [List.mem_cons, List.mem_append] at hu
      rcases hu with h | h | h | h | h
      · subst u
        intro _ v _
        change (v : Unit × Unit) = ((),())
        exact @Subsingleton.elim (Unit × Unit) _ _ _
      · exact h ▸ hl.1
      · exact h ▸ hr.1
      · exact hl.2 u h
      · exact hr.2 u h

/-- Counting placeholder pieces only overestimates the cuts. Every failure
closes three pieces, and the ownership count is preserved exactly. -/
theorem cut_count {ι : Type} (as : ι → ν → Bool) (t : Group ν) :
    (cut as t).closed.length = 3*(cut as t).failures ∧
    (cut as t).openTree.width + ((cut as t).closed.map width).sum = t.width := by
  induction t with
  | raw => exact ⟨rfl,rfl⟩
  | port => exact ⟨rfl,rfl⟩
  | gate a op l r hl hr =>
    obtain ⟨hlc,hlw⟩ := hl
    obtain ⟨hrc,hrw⟩ := hr
    unfold cut
    dsimp only
    split <;> simp only [width, List.length_append, List.map_append, List.sum_append,
      List.length_cons, List.map_cons, List.sum_cons] <;> omega

def selectedWidth (ts : List (Group ν)) : Nat :=
  ((ts.filter fun t => 2 ≤ t.width).map width).sum

private theorem widths_le (ts : List (Group ν)) :
    (ts.map width).sum ≤ selectedWidth ts + ts.length := by
  induction ts with
  | nil => simp [selectedWidth]
  | cons t ts ih =>
    by_cases h : 2 ≤ t.width <;> simp [selectedWidth,h] at ih ⊢ <;> omega

/-- Selecting all remaining multiraw pieces loses at most four raw inputs
per failure. The charge vanishes when a multiraw group never fails. -/
theorem selected_width {ι : Type} (as : ι → ν → Bool) (t : Group ν) (multi : 2 ≤ t.width) :
    t.width ≤ selectedWidth ((cut as t).openTree :: (cut as t).closed) + 4*(cut as t).failures := by
  obtain ⟨hc,hw⟩ := cut_count as t
  have lost := widths_le ((cut as t).openTree :: (cut as t).closed)
  simp only [List.map_cons, List.sum_cons, List.length_cons] at lost
  by_cases h : (cut as t).failures = 0
  · have empty : (cut as t).closed = [] := List.length_eq_zero_iff.mp (by omega)
    simp [empty] at hw
    simp [selectedWidth,empty,hw,multi]
  · omega

end Group
namespace Tree

/-- Append one original gate above the current root of a raw-bearing arm. -/
def appendSide (t : Tree w) (s : Side w) : Tree w :=
  match t with
  | .leaf p => .leaf (p ++ [s])
  | .fork l r ls rs os p => .fork l r ls rs os (p ++ [s])

def packSide (t : Tree w) (s : Side w) : t.Inputs → (t.appendSide s).Inputs := by
  cases t <;> exact id

def unpackSide (t : Tree w) (s : Side w) : (t.appendSide s).Inputs → t.Inputs := by
  cases t <;> exact id

theorem pack_unpack (t : Tree w) (s : Side w) (z : (t.appendSide s).Inputs) :
    t.packSide s (t.unpackSide s z) = z := by cases t <;> rfl

theorem unpack_pack (t : Tree w) (s : Side w) (z : t.Inputs) :
    t.unpackSide s (t.packSide s z) = z := by cases t <;> rfl

private theorem apply_last (p : Path w) (s : Side w) (x : Assignment w) (b : Bool) :
    Path.apply (p++[s]) x b = s.gate.restrict s.onRight (x s.source) (Path.apply p x b) := by
  induction p generalizing b with
  | nil => rfl
  | cons a tail ih =>
    exact ih (a.gate.restrict a.onRight (x a.source) b)

theorem eval_appendSide (t : Tree w) (s : Side w) (x : Assignment w) (z : t.Inputs) :
    (t.appendSide s).eval x (t.packSide s z) = s.gate.restrict s.onRight (x s.source) (t.eval x z) := by
  cases t <;> exact apply_last _ _ _ _

theorem appendSide_counts (t : Tree w) (s : Side w) (m : Assignment w) :
    (t.appendSide s).leaves = t.leaves ∧ (t.appendSide s).gates = t.gates+1 ∧
    (t.appendSide s).originalSlots m = t.originalSlots m + (m s.source).toNat := by
  cases t <;> cases hm : m s.source <;>
    simp [appendSide,leaves,gates,originalSlots,Path.hits,hm,Nat.add_assoc]

end Tree

namespace Group

/-- Physical gates lying on at least one path from an owned raw. -/
def spineGates : Group ν → Nat
  | .raw _ | .port _ => 0
  | .gate _ _ l r =>
    l.spineGates + r.spineGates + (if l.width+r.width = 0 then 0 else 1)

/-- Incoming slots of the raw-bearing paths from raw-free/exterior operands,
including occurrences of the same wire at different physical gates. -/
def spineSlots (m : ν → Bool) : Group ν → Nat
  | .raw _ | .port _ => 0
  | .gate _ _ l r => l.spineSlots m + r.spineSlots m +
    (if l.width = 0 ∧ 0 < r.width then (m l.wire).toNat else 0) +
    (if r.width = 0 ∧ 0 < l.width then (m r.wire).toNat else 0)

def normalized : Group ν → Prop
  | .raw _ | .port _ => True
  | .gate _ op l r => l.normalized ∧ r.normalized ∧
    (∃ b, op false b ≠ op true b) ∧ ∃ a, op a false ≠ op a true

private theorem empty_counts (t : Group ν) (none : t.width = 0) (m : ν → Bool) :
    t.spineGates = 0 ∧ t.spineSlots m = 0 := by
  induction t with
  | raw a => simp [width] at none
  | port a => exact ⟨rfl,rfl⟩
  | gate a op l r hl hr =>
    change l.width+r.width = 0 at none
    have zl : l.width = 0 := by omega
    have zr : r.width = 0 := by omega
    have ⟨cl,sl⟩ := hl zl
    have ⟨cr,sr⟩ := hr zr
    simp [spineGates,spineSlots,cl,sl,cr,sr,zl,zr]

private theorem empty_inputs (t : Group ν) (none : t.width = 0) (u v : t.Inputs) : u = v := by
  induction t with
  | raw a => simp [width] at none
  | port a => rfl
  | gate a op l r hl hr =>
    change l.width+r.width = 0 at none
    exact Prod.ext (hl (by omega) u.1 v.1) (hr (by omega) u.2 v.2)

private theorem other_input (t : Group ν) (nonempty : 0 < t.width) (a : t.Inputs) : ∃ b, b ≠ a := by
  induction t with
  | raw => exact ⟨!a, by change (!a) ≠ (a : Bool); cases a <;> decide⟩
  | port => simp [width] at nonempty
  | gate i op l r hl hr =>
    change 0 < l.width+r.width at nonempty
    by_cases h : 0 < l.width
    · obtain ⟨b,ne⟩ := hl h a.1
      exact ⟨(b,a.2),fun eq => ne (congrArg Prod.fst eq)⟩
    · obtain ⟨b,ne⟩ := hr (by omega) a.2
      exact ⟨(a.1,b),fun eq => ne (congrArg Prod.snd eq)⟩

/-- Relation between a named cut group and the concrete signed-tree
schedule. Only gates on raw-free sides are retained outside this tree.
Each such operand enters at its actual output wire. -/
inductive Spine : Group (Fin w) → Tree w → Prop where
  | raw (i : Fin w) : Spine (.raw i) (.leaf [])
  | left {l r t} (i : Fin w) (op : Bool → Bool → Bool) (g : SignedPathGate)
      (eq : ∀ a b, op a b = g.eval a b) (side : r.width = 0) (child : Spine l t) :
      Spine (.gate i op l r) (t.appendSide ⟨g,false,r.wire⟩)
  | right {l r t} (i : Fin w) (op : Bool → Bool → Bool) (g : SignedPathGate)
      (eq : ∀ a b, op a b = g.eval a b) (side : l.width = 0) (child : Spine r t) :
      Spine (.gate i op l r) (t.appendSide ⟨g,true,l.wire⟩)
  | branch {l r tl tr} (i : Fin w) (op : Bool → Bool → Bool) (ls rs os : Bool)
      (eq : ∀ a b, op a b = (SignedPathGate.andGate ls rs os).eval a b)
      (left : Spine l tl) (right : Spine r tr) :
      Spine (.gate i op l r) (.fork tl tr ls rs os [])

private theorem xor_not_singleton (sign a b : Bool) :
    ¬ SingletonFiberAt (fun z : Bool × Bool => (SignedPathGate.xorGate sign).eval z.1 z.2) (a,b) := by
  intro h
  have eq : (SignedPathGate.xorGate sign).eval (!a) (!b) = (SignedPathGate.xorGate sign).eval a b := by
    cases sign <;> cases a <;> cases b <;> rfl
  have same := congrArg Prod.fst (h (!a,!b) eq)
  cases a <;> contradiction

/-- A single singleton anchor rules out an affine merger at every physical
binary branch. All its nonempty subarms have singleton fibers at that anchor. -/
theorem exists_spine (u : Group (Fin w)) (norm : u.normalized) (width : 0 < u.width)
    (x : Assignment w) (a : u.Inputs) (single : SingletonFiberAt (u.eval x) a) :
    ∃ t, Spine u t := by
  induction u with
  | raw i => exact ⟨_,.raw i⟩
  | port i => simp [Group.width] at width
  | gate i op l r hl hr =>
    change 0 < l.width+r.width at width
    obtain ⟨nl,nr,ol,or⟩ := norm
    obtain ⟨g,eq⟩ := SignedPathGate.exists_for_essential op ol or
    have ul : SingletonFiberAt (l.eval x) a.1 := fun z he =>
      congrArg Prod.fst (single (z,a.2) (congrArg (fun b => op b (r.eval x a.2)) he))
    have ur : SingletonFiberAt (r.eval x) a.2 := fun z he =>
      congrArg Prod.snd (single (a.1,z) (congrArg (op (l.eval x a.1)) he))
    by_cases lw : l.width = 0
    · obtain ⟨t,ht⟩ := hr nr (by omega) a.2 ur
      exact ⟨_,.right i op g (fun a b => (eq a b).symm) lw ht⟩
    by_cases rw : r.width = 0
    · obtain ⟨t,ht⟩ := hl nl (by omega) a.1 ul
      exact ⟨_,.left i op g (fun a b => (eq a b).symm) rw ht⟩
    obtain ⟨tl,stl⟩ := hl nl (by omega) a.1 ul
    obtain ⟨tr,str⟩ := hr nr (by omega) a.2 ur
    cases g with
    | andGate ls rs os => exact ⟨_,.branch i op ls rs os (fun a b => (eq a b).symm) stl str⟩
    | xorGate sign =>
      obtain ⟨bl,neL⟩ := other_input l (by omega) a.1
      obtain ⟨br,neR⟩ := other_input r (by omega) a.2
      have ug := ((singleton_fiber_at_merge (l.eval x) (r.eval x) op a.1 bl a.2 br neL neR).mp single).2.2
      apply False.elim (xor_not_singleton sign (l.eval x a.1) (r.eval x a.2) ?_)
      intro z hz
      apply ug z
      simpa only [eq] using hz

private theorem Tree.positive (t : Tree w) : 0 < t.leaves := by have := t.leaves_eq; omega

/-- The extracted spine preserves exactly its selected raw count, physical
gate count, and every marked input-port multiplicity. -/
theorem Spine.counts {u : Group (Fin w)} {t : Tree w} (h : Spine u t) (m : Assignment w) :
    t.leaves = u.width ∧ t.gates = u.spineGates ∧ t.originalSlots m = u.spineSlots m := by
  induction h with
  | raw i => exact ⟨rfl,rfl,rfl⟩
  | @left l r t i op g eq side child ih =>
    have ⟨a,b,c⟩ := t.appendSide_counts ⟨g,false,r.wire⟩ m
    obtain ⟨lf,cost,ports⟩ := ih
    have positive : 0 < l.width := lf ▸ Tree.positive t
    obtain ⟨zeroCost,zeroPorts⟩ := empty_counts r side m
    simp [width,spineGates,spineSlots,lf,cost,ports,positive,Nat.ne_zero_of_lt positive,side,zeroCost,zeroPorts] at a b c ⊢
    exact ⟨a,b,c⟩
  | @right l r t i op g eq side child ih =>
    have ⟨a,b,c⟩ := t.appendSide_counts ⟨g,true,l.wire⟩ m
    obtain ⟨lf,cost,ports⟩ := ih
    have positive : 0 < r.width := lf ▸ Tree.positive t
    obtain ⟨zeroCost,zeroPorts⟩ := empty_counts l side m
    simp [width,spineGates,spineSlots,lf,cost,ports,positive,Nat.ne_zero_of_lt positive,side,zeroCost,zeroPorts] at a b c ⊢
    exact ⟨a,b,c⟩
  | @branch l r tl tr i op ls rs os eq sl sr il ir =>
    obtain ⟨ll,gl,pl⟩ := il
    obtain ⟨lr,gr,pr⟩ := ir
    have posL : 0 < l.width := ll ▸ Tree.positive tl
    have posR : 0 < r.width := lr ▸ Tree.positive tr
    simp [Tree.leaves,Tree.gates,Tree.originalSlots,Path.hits,width,spineGates,spineSlots,
      ll,gl,pl,lr,gr,pr,Nat.ne_zero_of_lt posL,Nat.ne_zero_of_lt posR]

/-- The environment supplies actual outputs of retained computations on
raw-free sides. No equality is required at the output of a raw-bearing gate. -/
def calibrated (x : ν → Bool) : Group ν → Prop
  | .raw _ | .port _ => True
  | .gate i op l r => calibrated x l ∧ calibrated x r ∧
      (l.width+r.width = 0 → ∀ z, (Group.gate i op l r).eval x z = x i)

private theorem empty_value (u : Group ν) (z : u.Inputs) (x : ν → Bool)
    (empty : u.width = 0) (cal : u.calibrated x) : u.eval x z = x u.wire := by
  cases u with
  | raw => simp [width] at empty
  | port => rfl
  | gate => exact cal.2.2 empty z

/-- An external port owns no variable; each owned leaf must attain both
values somewhere on the supplied (possibly noncomplementary) list. -/
def varying {ι : Type} (u : Group ν) (a : ι → u.Inputs) : Prop :=
  match u with
  | .raw _ => ∃ i j, a i ≠ a j
  | .port _ => True
  | .gate _ _ l r => l.varying (fun i => (a i).1) ∧ r.varying (fun i => (a i).2)

private theorem tree_append_varies {ι : Type} (t : Tree w) (s : Side w) (z : ι → t.Inputs)
    (h : t.varying z) : (t.appendSide s).varying (fun i => t.packSide s (z i)) := by
  cases t <;> exact h

structure Representation (u : Group (Fin w)) (t : Tree w) where
  pack : u.Inputs → t.Inputs
  unpack : t.Inputs → u.Inputs
  leftInverse : ∀ a, unpack (pack a) = a
  rightInverse : ∀ a, pack (unpack a) = a
  correct : ∀ x, u.calibrated x → ∀ a, t.eval x (pack a) = u.eval x a
  preservesVariation : ∀ {ι : Type}, ∀ z : ι → u.Inputs, u.varying z → t.varying (fun i => pack (z i))

/-- The corresponding raw assignments are in bijection. Keeping the
raw-free side computations at their labelled values gives equality for
*every* private assignment, including away from the anchor. -/
theorem Spine.representation {u : Group (Fin w)} {t : Tree w} (h : Spine u t) :
    Nonempty (Representation u t) := by
  induction h with
  | raw => exact ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ _ _ => rfl,fun _ h => h⟩
  | @left l r t i op g eq side child ih =>
    obtain ⟨rep⟩ := ih
    let step : Side w := ⟨g,false,r.wire⟩
    refine ⟨fun z => t.packSide step (rep.pack z.1),
      fun z => (rep.unpack (t.unpackSide step z), r.anchor (fun _ => false)), ?_, ?_, ?_, ?_⟩
    · intro z
      exact Prod.ext ((congrArg rep.unpack (t.unpack_pack _ _)).trans (rep.leftInverse _))
        (empty_inputs r side _ _)
    · intro z
      exact (congrArg (t.packSide step) (rep.rightInverse _)).trans (t.pack_unpack _ _)
    · intro x cal z
      rw [t.eval_appendSide, rep.correct x cal.1]
      change g.eval _ _ = op _ _
      rw [empty_value r z.2 x side cal.2.1, eq]
    · intro ι z h
      exact tree_append_varies t step _ (rep.preservesVariation (fun i => (z i).1) h.1)
  | @right l r t i op g eq side child ih =>
    obtain ⟨rep⟩ := ih
    let step : Side w := ⟨g,true,l.wire⟩
    refine ⟨fun z => t.packSide step (rep.pack z.2),
      fun z => (l.anchor (fun _ => false),rep.unpack (t.unpackSide step z)), ?_, ?_, ?_, ?_⟩
    · intro z
      exact Prod.ext (empty_inputs l side _ _)
        ((congrArg rep.unpack (t.unpack_pack _ _)).trans (rep.leftInverse _))
    · intro z
      exact (congrArg (t.packSide step) (rep.rightInverse _)).trans (t.pack_unpack _ _)
    · intro x cal z
      rw [t.eval_appendSide, rep.correct x cal.2.1]
      change g.eval _ _ = op _ _
      rw [empty_value l z.1 x side cal.1, eq]
    · intro ι z h
      exact tree_append_varies t step _ (rep.preservesVariation (fun i => (z i).2) h.2)
  | @branch l r tl tr i op ls rs os eq sl sr il ir =>
    obtain ⟨left⟩ := il
    obtain ⟨right⟩ := ir
    refine ⟨fun z => (left.pack z.1,right.pack z.2), fun z => (left.unpack z.1,right.unpack z.2),
      fun z => Prod.ext (left.leftInverse _) (right.leftInverse _),
      fun z => Prod.ext (left.rightInverse _) (right.rightInverse _), ?_,
      fun z h => ⟨left.preservesVariation (fun i => (z i).1) h.1,
        right.preservesVariation (fun i => (z i).2) h.2⟩⟩
    intro x cal z
    change (SignedPathGate.andGate ls rs os).eval _ _ = op _ _
    rw [left.correct x cal.1,right.correct x cal.2.1,eq]

/-- An arbitrary local singleton-fiber anchor transfers to the extracted
tree. The same representation works simultaneously at all calibrated anchors. -/
theorem Representation.single {u : Group (Fin w)} {t : Tree w} (rep : Representation u t)
    (x : Assignment w) (cal : u.calibrated x) (a : u.Inputs) (one : SingletonFiberAt (u.eval x) a) :
    SingletonFiberAt (t.eval x) (rep.pack a) := by
  intro b eq
  have ob : u.eval x (rep.unpack b) = u.eval x a := by
    rw [← rep.correct x cal (rep.unpack b),rep.rightInverse,← rep.correct x cal a]
    exact eq
  exact (rep.rightInverse b).symm.trans (congrArg rep.pack (one _ ob))

/-- End-to-end projection of a named multiraw group. The count uses
exactly the raw-bearing gates and original marked port occurrences.
The checker accepts each calibrated singleton anchor, and every passing
environment realizes the prescribed exit in the original group. -/
theorem project_multiraw (u : Group (Fin w)) (norm : u.normalized) (multi : 2 ≤ u.width)
    (base : Assignment w) (b : u.Inputs) (unique : SingletonFiberAt (u.eval base) b) :
    ∃ p : Piece w, Spine u p.tree ∧
      p.tree.leaves = u.width ∧ p.tree.gates = u.spineGates ∧
      (∀ m, p.tree.originalSlots m = u.spineSlots m) ∧
      (∀ x z, u.calibrated x → SingletonFiberAt (u.eval x) z →
        u.eval x z = p.exit x ∧ p.tree.check x (p.exit x) = true) ∧
      (∀ x, u.calibrated x → p.tree.check x (p.exit x) = true →
        ∃ z, u.eval x z = p.exit x) := by
  obtain ⟨t,sp⟩ := u.exists_spine norm (by omega) base b unique
  obtain ⟨rows,gates,_⟩ := sp.counts (fun _ => false)
  cases t with
  | leaf p =>
    change 1 = u.width at rows
    omega
  | fork l r ls rs os path =>
    let p : Piece w := ⟨l,r,ls,rs,os,path⟩
    have repr : Spine u p.tree := sp
    obtain ⟨rep⟩ := repr.representation
    refine ⟨p,repr,rows,gates,fun m => (sp.counts m).2.2,?_,?_⟩
    · intro x z cal one
      have anchor := p.project_anchor x (rep.pack z) (rep.single x cal z one)
      exact ⟨(rep.correct x cal z).symm.trans anchor.1,anchor.2⟩
    · intro x cal pass
      let z := p.tree.restore x (p.exit x)
      refine ⟨rep.unpack z,?_⟩
      rw [← rep.correct x cal,rep.rightInverse]
      exact p.tree.restore_eval x (p.exit x) pass

/-- Transfer a finite labelling, e.g. from global chronological natural
numbers to available finite wire slots. Only the names are changed. -/
def rename (f : ν → μ) : Group ν → Group μ
  | .raw i => .raw (f i)
  | .port i => .port (f i)
  | .gate i op l r => .gate (f i) op (l.rename f) (r.rename f)

def packNames (u : Group ν) (f : ν → μ) : u.Inputs → (u.rename f).Inputs :=
  match u with
  | .raw _ | .port _ => id
  | .gate _ _ l r => fun z => (l.packNames f z.1,r.packNames f z.2)

def unpackNames (u : Group ν) (f : ν → μ) : (u.rename f).Inputs → u.Inputs :=
  match u with
  | .raw _ | .port _ => id
  | .gate _ _ l r => fun z => (l.unpackNames f z.1,r.unpackNames f z.2)

theorem rename_inverses (u : Group ν) (f : ν → μ) :
    (∀ z, u.unpackNames f (u.packNames f z) = z) ∧ (∀ z, u.packNames f (u.unpackNames f z) = z) := by
  induction u with
  | raw | port => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | gate i op l r hl hr =>
    exact ⟨fun z => Prod.ext (hl.1 z.1) (hr.1 z.2),fun z => Prod.ext (hl.2 z.1) (hr.2 z.2)⟩

theorem rename_eval (u : Group ν) (f : ν → μ) (x : μ → Bool) (z : u.Inputs) :
    (u.rename f).eval x (u.packNames f z) = u.eval (x ∘ f) z := by
  induction u with
  | raw | port => rfl
  | gate i op l r hl hr =>
    simp only [rename,eval,packNames,hl,hr]

theorem rename_counts (u : Group ν) (f : ν → μ) (m : μ → Bool) :
    (u.rename f).wire = f u.wire ∧ (u.rename f).width = u.width ∧
    (u.rename f).spineGates = u.spineGates ∧ (u.rename f).spineSlots m = u.spineSlots (m ∘ f) ∧
    ((u.rename f).normalized ↔ u.normalized) := by
  induction u with
  | raw | port => exact ⟨rfl,rfl,rfl,rfl,Iff.rfl⟩
  | gate i op l r hl hr =>
    obtain ⟨lw,lc,lg,ls,ln⟩ := hl
    obtain ⟨rw,rc,rg,rs,rn⟩ := hr
    simp only [rename,width,spineGates,spineSlots,normalized,lw,lc,lg,ls,ln,rw,rc,rg,rs,rn,Function.comp_apply]
    simp [wire]

theorem rename_single (u : Group ν) (f : ν → μ) (x : μ → Bool) (z : u.Inputs)
    (one : SingletonFiberAt (u.eval (x ∘ f)) z) :
    SingletonFiberAt ((u.rename f).eval x) (u.packNames f z) := by
  intro b he
  have inv := (u.rename_inverses f).2 b
  have old : u.eval (x ∘ f) (u.unpackNames f b) = u.eval (x ∘ f) z := by
    rw [← u.rename_eval f x (u.unpackNames f b), inv,← u.rename_eval f x z]
    exact he
  exact inv.symm.trans (congrArg (u.packNames f) (one _ old))

def rawNames : Group ν → List ν
  | .raw i => [i]
  | .port _ => []
  | .gate _ _ l r => l.rawNames ++ r.rawNames

/-- The failure count is witnessed by actual failed pre-refinement pieces.
Their private raws, together with the eventual open remainder, partition the
original raw occurrences exactly. Counting any given name exposes overlaps. -/
theorem failed_occurrences {ι : Type} (as : ι → ν → Bool) (u : Group ν) (m : ν → Bool) :
    (cut as u).bad.length = (cut as u).failures ∧
    (∀ t ∈ (cut as u).bad, ¬ good as t) ∧
    ((cut as u).openTree.rawNames.countP m) +
      (((cut as u).bad.map (fun t => t.rawNames.countP m)).sum) = u.rawNames.countP m := by
  induction u with
  | raw => exact ⟨rfl,by simp [cut],rfl⟩
  | port => exact ⟨rfl,by simp [cut],rfl⟩
  | gate i op l r hl hr =>
    obtain ⟨ll,lb,ln⟩ := hl
    obtain ⟨rl,rb,rn⟩ := hr
    unfold cut
    dsimp only
    split
    next keep =>
      simp only [List.length_append,List.mem_append,List.map_append,List.sum_append,
        rawNames,List.countP_append]
      exact ⟨by omega, fun t ht => ht.elim (lb t) (rb t), by omega⟩
    next bad =>
      simp only [List.length_cons,List.length_append,List.mem_cons,List.mem_append,List.map_cons,
        List.sum_cons,List.map_append,List.sum_append,rawNames,List.countP_nil,List.countP_append]
      refine ⟨by omega, ?_, by omega⟩
      intro t ht
      rcases ht with h | h | h
      · exact h ▸ bad
      · exact lb t h
      · exact rb t h

/-- Gluing through the actual sequence of failed cuts. Earlier cuts are
evaluated first, so even a failed piece which reads several failed exits
only needs their anchored values. The raw assignment can vary elsewhere. -/
theorem cut_reconstruct {ι : Type} (as : ι → ν → Bool) (u : Group ν) (x z : ν → Bool)
    (kept : ∀ v ∈ (cut as u).bad, v.eval x (v.anchor z) = x v.wire) :
    u.eval x (u.anchor z) = (cut as u).openTree.eval x ((cut as u).openTree.anchor z) := by
  induction u with
  | raw | port => rfl
  | gate i op l r hl hr =>
    simp only [cut] at kept ⊢
    split at kept
    next good =>
      rw [ite_eq_left good]
      have lv := hl (fun v hv => kept v (List.mem_append_left _ hv))
      have rv := hr (fun v hv => kept v (List.mem_append_right _ hv))
      simp only [eval,anchor,lv,rv]
    next bad =>
      rw [ite_eq_right bad]
      have lv := hl (fun v hv => kept v (.tail _ (List.mem_append_left _ hv)))
      have rv := hr (fun v hv => kept v (.tail _ (List.mem_append_right _ hv)))
      have atRoot := kept _ (.head _)
      simp only [eval,anchor,wire] at atRoot ⊢
      simpa only [lv,rv] using atRoot

theorem anchor_congr (u : Group ν) (x z : ν → Bool) (same : ∀ i ∈ u.rawNames, x i = z i) :
    u.anchor x = u.anchor z := by
  induction u with
  | raw i => exact same i (List.mem_singleton.mpr rfl)
  | port => rfl
  | gate i op l r hl hr =>
    exact Prod.ext (hl (fun i hi => same i (List.mem_append_left _ hi)))
      (hr (fun i hi => same i (List.mem_append_right _ hi)))

/-- A private witness expressed as a product of leaf assignments is an
actual global named raw assignment if the group's owned raws are distinct. -/
theorem realize_raws [DecidableEq ν] (u : Group ν) (unique : u.rawNames.Nodup) (a : u.Inputs) :
    ∃ z : ν → Bool, u.anchor z = a := by
  induction u with
  | raw i => exact ⟨fun _ => a,rfl⟩
  | port i => exact ⟨fun _ => false,rfl⟩
  | gate i op l r hl hr =>
    change (l.rawNames++r.rawNames).Nodup at unique
    obtain ⟨ul,ur,disjoint⟩ := List.pairwise_append.mp unique
    obtain ⟨zl,vl⟩ := hl ul a.1
    obtain ⟨zr,vr⟩ := hr ur a.2
    let z := fun j => if j ∈ l.rawNames then zl j else zr j
    refine ⟨z,Prod.ext ((l.anchor_congr z zl ?_).trans vl) ((r.anchor_congr z zr ?_).trans vr)⟩
    · intro j h
      simp [z,h]
    · intro j h
      have left : j ∉ l.rawNames := fun hj => disjoint _ hj _ h rfl
      simp [z,left]

end Group
end PnpResearch.PrivateProjection
