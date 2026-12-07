import PnpResearch.PrivateProjectionAudit
import PnpResearch.PhysicalPinReduction

namespace PnpResearch.PrivateTemplateCompiler

open PrivateProjection PhysicalPinReduction

/-- Existing physical wires are named by position. Their Boolean functions
are used only in the correctness proof, never as unit-cost oracle gates. -/
private structure Bank (m : Nat) where
  width : Nat
  values : Assignment m → Assignment width

private def Bank.push (B : Bank m) (op : Bool → Bool → Bool) (i j : Fin B.width) : Bank m :=
  ⟨B.width+1, fun x => extend (op (B.values x i) (B.values x j)) (B.values x)⟩

private def Bank.Has (B : Bank m) (f : BoolFunction m) : Prop :=
  ∃ l : Literal B.width, ∀ x, l.value (B.values x) = f x

private def Bank.Keeps (B D : Bank m) : Prop := ∀ f, B.Has f → D.Has f
private def Const (f : BoolFunction m) := ∃ b, ∀ x, f x = b

private theorem Bank.constant (B : Bank m) (b : Bool) : B.Has (fun _ => b) := ⟨.fixed b, fun _ => rfl⟩

private theorem Bank.unary {B : Bank m} {f : BoolFunction m} (avail : B.Has f) (u : Bool → Bool) :
    B.Has (fun x => u (f x)) := by
  obtain ⟨l,h⟩ := avail
  cases l with
  | fixed b => exact ⟨.fixed (u b), fun x => congrArg u (h x)⟩
  | wire i s =>
    by_cases k : u false = u true
    · refine ⟨.fixed (u false), fun x => ?_⟩
      change u false = u (f x)
      cases f x <;> simp_all
    · refine ⟨.wire i (s ^^ u false), fun x => ?_⟩
      change (B.values x i ^^ (s ^^ u false)) = u (f x)
      rw [← h x]
      cases p : u false <;> cases q : u true <;> cases a : B.values x i <;> cases s <;>
        simp_all [Literal.value]

private inductive Adds : Bank m → Bank m → Nat → Prop
  | zero (B : Bank m) : Adds B B 0
  | step (B : Bank m) (op : Bool → Bool → Bool) (i j : Fin B.width)
      (tail : Adds (B.push op i j) D k) : Adds B D (k+1)

private theorem Adds.thenDo (a : Adds B D k) (b : Adds D E l) : Adds B E (k+l) := by
  induction a with
  | zero => simpa using b
  | step B op i j _ ih => simpa [Nat.add_right_comm, Nat.add_assoc, Nat.add_comm] using
                            Adds.step B op i j (ih b)

private theorem Adds.keeps (a : Adds B D k) : B.Keeps D := by
  induction a with
  | zero => exact fun _ h => h
  | step B op i j _ ih =>
    intro f hf
    apply ih
    obtain ⟨lit, h⟩ := hf
    cases lit with
    | fixed b => exact ⟨.fixed b, h⟩
    | wire t sign => exact ⟨.wire t.succ sign, h⟩

private theorem Adds.physical {B D : Bank m} (a : Adds B D k) (c : Residual D.width) :
    ∃ r : Residual B.width, r.size = c.size+k ∧ ∀ x, r.eval (B.values x) = c.eval (D.values x) := by
  induction a with
  | zero => exact ⟨c, by simp, fun _ => rfl⟩
  | step B op i j _ ih =>
    obtain ⟨tail, cost, sound⟩ := ih c
    exact ⟨.gate op i j tail, by change tail.size + 1 = _; omega, sound⟩

private def Build (B : Bank m) (cap : Nat) (f : BoolFunction m) :=
  ∃ D k, Adds B D k ∧ k ≤ cap ∧ D.Has f

private theorem immediate {B : Bank m} (h : B.Has f) : Build B 0 f :=
  ⟨B,0,.zero _,Nat.le_refl _,h⟩

private theorem widen (a : Build B k f) (h : k ≤ l) : Build B l f := by
  obtain ⟨D,n,add,cost,has⟩ := a
  exact ⟨D,n,add,Nat.le_trans cost h,has⟩

private theorem bind (a : Build B k f) (next : ∀ D, B.Keeps D → D.Has f → Build D l g) :
    Build B (k+l) g := by
  obtain ⟨D,n,add,cost,has⟩ := a
  obtain ⟨E,p,more,price,final⟩ := next D add.keeps has
  exact ⟨E,n+p,add.thenDo more,Nat.add_le_add cost price,final⟩

private theorem binary {B : Bank m} {f g : BoolFunction m} (hf : B.Has f) (hg : B.Has g)
    (op : Bool → Bool → Bool) : Build B 1 (fun x => op (f x) (g x)) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  cases u with
  | fixed a =>
    apply widen (l := 1) (k := 0) _ (by decide)
    apply immediate
    have h := Bank.unary (B := B) ⟨v,hv⟩ (op a)
    simpa only [← hu, Literal.value] using h
  | wire i s =>
    cases v with
    | fixed b =>
      apply widen (l := 1) (k := 0) _ (by decide)
      apply immediate
      have h := Bank.unary (B := B) ⟨.wire i s,hu⟩ (fun x => op x b)
      simpa only [← hv, Literal.value] using h
    | wire j t =>
      let table a b := op (a ^^ s) (b ^^ t)
      refine ⟨B.push table i j,1,Adds.step B table i j (.zero _),by decide,.wire (0 : Fin (B.width+1)) false,fun x => ?_⟩
      simp [Literal.value, Bank.push, extend, table, ← hu x, ← hv x]

private theorem binary_free {B : Bank m} {f g : BoolFunction m} (hf : B.Has f) (hg : B.Has g)
    (op : Bool → Bool → Bool) (free : Const f ∨ Const g) : Build B 0 (fun x => op (f x) (g x)) := by
  apply immediate
  rcases free with ⟨a,ha⟩ | ⟨b,hb⟩
  · simpa only [ha] using Bank.unary hg (op a)
  · simpa only [hb] using Bank.unary hf (fun x => op x b)

private def price (marked : Assignment w) (rs : List (Reader w)) :=
  rs.countP (fun r => r.hits marked == 0)

private theorem price_append (m : Assignment w) (a b : List (Reader w)) :
    price m (a++b) = price m a + price m b := List.countP_append

private theorem price_eq (m : Assignment w) (rs : List (Reader w)) :
    price m rs = rs.length - rs.countP (fun r => 0 < r.hits m) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have c := List.countP_le_length (p := fun r : Reader w => decide (0 < r.hits m)) (l := rs)
    by_cases h : r.hits m = 0
    · simp [price, h] at *; omega
    · have pos : 0 < r.hits m := by omega
      simp [price, h, pos] at *; omega

private def Available (B : Bank m) (xs : Fin w → BoolFunction m) := ∀ i, B.Has (xs i)
private def Fixed (xs : Fin w → BoolFunction m) (marked : Assignment w) :=
  ∀ i, marked i = true → Const (xs i)

private theorem unary_const (u : Bool → Bool) {f : BoolFunction m} (h : Const f) :
    Const (fun x => u (f x)) := by
  obtain ⟨b,h⟩ := h
  exact ⟨u b,fun x => congrArg u (h x)⟩

private theorem two_cost {B : Bank m} {xs : Fin w → BoolFunction m} {marked : Assignment w}
    (av : Available B xs) (fixed : Fixed xs marked) (i j : Fin w) (op : Bool → Bool → Bool) :
    Build B (price marked [.two i j]) (fun x => op (xs i x) (xs j x)) := by
  cases a : marked i <;> cases b : marked j
  · simpa [price, Reader.hits, a,b] using binary (av i) (av j) op
  · simpa [price, Reader.hits, a,b] using binary_free (av i) (av j) op (Or.inr (fixed _ b))
  · simpa [price, Reader.hits, a,b] using binary_free (av i) (av j) op (Or.inl (fixed _ a))
  · simpa [price, Reader.hits, a,b] using binary_free (av i) (av j) op (Or.inl (fixed _ a))

private theorem one_cost {B : Bank m} {xs : Fin w → BoolFunction m} {marked : Assignment w}
    (av : Available B xs) (fixed : Fixed xs marked) (i : Fin w) (g : BoolFunction m) (hg : B.Has g)
    (op : Bool → Bool → Bool) :
    Build B (price marked [.one i]) (fun x => op (xs i x) (g x)) := by
  cases h : marked i
  · simpa [price, Reader.hits, h] using binary (av i) hg op
  · simpa [price, Reader.hits, h] using binary_free (av i) hg op (Or.inl (fixed _ h))

private def values (xs : Fin w → BoolFunction m) (x : Assignment m) : Assignment w := fun i => xs i x
private def parityF (xs : Fin w → BoolFunction m) (ps : List (Fin w)) (x : Assignment m) :=
  Path.parityValue ps (values xs x)

private theorem cheap_cons (marked : Assignment w) (r : Reader w) (rs : List (Reader w)) :
    price marked (r :: rs) = price marked [r] + price marked rs :=
  price_append marked [r] rs

private theorem xor_tail {B : Bank m} {xs : Fin w → BoolFunction m} {marked : Assignment w}
    (av : Available B xs) (fixed : Fixed xs marked) (ps : List (Fin w))
    (acc : BoolFunction m) (ha : B.Has acc) :
    Build B (price marked (ps.map Reader.one)) (fun x => acc x ^^ parityF xs ps x) := by
  induction ps generalizing B acc with
  | nil => simpa [price, parityF, Path.parityValue] using immediate ha
  | cons i ps ih =>
    have step := one_cost av fixed i acc ha (· ^^ ·)
    have built := bind step (fun D keep h =>
      ih (fun i => keep _ (av i)) (fun x => xs i x ^^ acc x) h)
    rw [List.map_cons, cheap_cons]
    simpa only [parityF, Path.parityValue, List.foldr_cons, values,
      Bool.xor_assoc, Bool.xor_left_comm, Bool.xor_comm] using built

private theorem parity {B : Bank m} {xs : Fin w → BoolFunction m} {marked : Assignment w}
    (av : Available B xs) (fixed : Fixed xs marked) (ps : List (Fin w)) :
    Build B (price marked (Reader.parity ps)) (parityF xs ps) := by
  match ps with
  | [] => exact immediate (B.constant false)
  | [i] =>
    have eq : parityF xs [i] = xs i := by funext x; simp [parityF, Path.parityValue, values]
    rw [eq]; exact immediate (av i)
  | i :: j :: rest =>
    have step := two_cost av fixed i j (· ^^ ·)
    have built := bind step (fun D keep h =>
      xor_tail (fun i => keep _ (av i)) fixed rest _ h)
    rw [Reader.parity, cheap_cons]
    change Build B _ (fun x => parityF xs (i :: j :: rest) x)
    simpa only [parityF, Path.parityValue, List.foldr_cons, values,
      Bool.xor_assoc] using built

private theorem parity_test {B : Bank m} {xs : Fin w → BoolFunction m} {marked : Assignment w}
    (av : Available B xs) (fixed : Fixed xs marked) (ps : List (Fin w))
    (u : Bool → Bool) (g : BoolFunction m) (hg : B.Has g) :
    Build B (price marked (Reader.test ps)) (fun x => u (parityF xs ps x) && g x) := by
  match ps with
  | [] => exact immediate (Bank.unary hg (fun b => u false && b))
  | [i] =>
    simpa [Reader.test, parityF, Path.parityValue, values] using
      one_cost av fixed i g hg (fun a b => u a && b)
  | i :: j :: rest =>
    have built := bind (parity av fixed (i :: j :: rest))
      (fun D keep h => binary h (keep _ hg) (fun a b => u a && b))
    simpa [Reader.test, price_append, price, Reader.hits] using built

private theorem control_list {B : Bank m} {xs : Fin w → BoolFunction m} {marked : Assignment w}
    (av : Available B xs) (fixed : Fixed xs marked) (cs : List (Fin w × Bool))
    (g : BoolFunction m) (hg : B.Has g) :
    Build B (price marked (cs.map fun c => Reader.one c.1))
      (fun x => cs.all (fun c => xs c.1 x == c.2) && g x) := by
  induction cs generalizing B with
  | nil => simpa [price] using immediate hg
  | cons c cs ih =>
    have built := bind (ih av hg) (fun D keep h =>
      one_cost (fun i => keep _ (av i)) fixed c.1 _ h (fun a b => (a == c.2) && b))
    rw [List.map_cons, cheap_cons, Nat.add_comm]
    simpa [Bool.and_assoc] using built

private theorem controls {B : Bank m} {xs : Fin w → BoolFunction m} {marked : Assignment w}
    (av : Available B xs) (fixed : Fixed xs marked) (p : Path w)
    (g : BoolFunction m) (hg : B.Has g) :
    Build B (price marked (Path.controlReaders p))
      (fun x => Path.enabled p (values xs x) && g x) := by
  simpa only [Path.controlReaders, Path.enabled_eq_controls, values] using
    control_list av fixed (Path.controls p) g hg

private theorem arm {B : Bank m} {xs : Fin w → BoolFunction m} {marked : Assignment w}
    (av : Available B xs) (fixed : Fixed xs marked) (t : Tree w) (want : Bool)
    (g : BoolFunction m) (hg : B.Has g) :
    Build B (price marked t.readers) (fun x => t.check (values xs x) want && g x) := by
  induction t generalizing B want g with
  | leaf p => exact controls av fixed p _ hg
  | fork l r ls rs os p ihl ihr =>
    let u a := want == ((!os) ^^ (a ^^ Path.phase p (fun _ => false)))
    have h := bind (ihl av (!ls) g hg) (fun D keep armL =>
      bind (ihr (fun i => keep _ (av i)) (!rs) _ armL) (fun E keep' armR =>
      bind (controls (fun i => keep' _ (keep _ (av i))) fixed p _ armR) (fun F keep'' enabled =>
        parity_test (fun i => keep'' _ (keep' _ (keep _ (av i)))) fixed (Path.affineSources p) u _ enabled)))
    have ph (x : Assignment m) : u (parityF xs (Path.affineSources p) x) =
        (want == ((!os) ^^ Path.phase p (values xs x))) := by
      unfold u parityF
      rw [← Path.phase_eq_affine]
    simpa only [Tree.readers, Tree.check, price_append, Nat.add_assoc, ph,
      Bool.and_assoc, Bool.and_left_comm, Bool.and_comm] using h

private theorem top_exit {B : Bank m} {xs : Fin w → BoolFunction m} {marked : Assignment w}
    (av : Available B xs) (fixed : Fixed xs marked) (p : Piece w) :
    Build B (price marked (Reader.parity (Path.affineSources p.top)))
      (fun x => p.exit (values xs x)) := by
  obtain ⟨D,k,add,cost,has⟩ := parity av fixed (Path.affineSources p.top)
  refine ⟨D,k,add,cost,?_⟩
  have u := Bank.unary has (fun a => (!p.outSign) ^^ (a ^^ Path.phase p.top (fun _ => false)))
  simpa only [parityF, ← Path.phase_eq_affine, Piece.exit] using u

private theorem block_guard {B : Bank m} {xs : Fin w → BoolFunction m} {marked : Assignment w}
    (av : Available B xs) (fixed : Fixed xs marked) (p : Piece w) (g : BoolFunction m) (hg : B.Has g) :
    Build B (price marked p.left.readers + price marked p.right.readers + price marked (Path.controlReaders p.top))
      (fun x => p.tree.check (values xs x) (p.exit (values xs x)) && g x) := by
  have built := bind (arm av fixed p.left (!p.leftSign) g hg) (fun D keep left =>
    bind (arm (fun i => keep _ (av i)) fixed p.right (!p.rightSign) _ left) (fun E keep' right =>
      controls (fun i => keep' _ (keep _ (av i))) fixed p.top _ right))
  simpa [Piece.tree, Piece.exit, Tree.check, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm,
    Nat.add_assoc] using built

private def prepend (f : BoolFunction m) (xs : Fin w → BoolFunction m) (i : Fin (w+1)) : BoolFunction m :=
  Fin.cases f xs i

private theorem values_prepend (f : BoolFunction m) (xs : Fin w → BoolFunction m) (x : Assignment m) :
    values (prepend f xs) x = extend (f x) (values xs x) := by
  funext i; exact Fin.cases rfl (fun _ => rfl) i

private theorem available_prepend {B : Bank m} {xs : Fin w → BoolFunction m} {f : BoolFunction m}
    (h : B.Has f) (av : Available B xs) : Available B (prepend f xs) := fun i => Fin.cases h av i

private theorem fixed_prepend {xs : Fin w → BoolFunction m} {f : BoolFunction m} {marked : Assignment w}
    {tag : Bool} (head : tag = true → Const f) (fixed : Fixed xs marked) :
    Fixed (prepend f xs) (extend tag marked) := fun i => Fin.cases head fixed i

private theorem schedule {B : Bank m} {xs : Fin w → BoolFunction m} {marked : Assignment w}
    (av : Available B xs) (fixed : Fixed xs marked) (s : Schedule w) :
    Build B (s.budget marked).remaining (fun x => s.projected (values xs x)) := by
  induction s generalizing B m with
  | output i sign => exact immediate (Bank.unary (av i) (fun b => b ^^ sign))
  | gate op i j rest ih =>
    let f x := op.eval (xs i x) (xs j x)
    have built := bind (two_cost av fixed i j op.eval) (fun D keep haveF =>
      ih (available_prepend haveF (fun p => keep _ (av p))) (fixed_prepend
        (tag := false) (fun h => by contradiction) fixed))
    have charge : price marked [.two i j] = (if (Reader.two i j).hits marked = 0 then 1 else 0) := by
      by_cases h : (Reader.two i j).hits marked = 0 <;> simp [price, h]
    change Build B ((if (Reader.two i j).hits marked = 0 then 1 else 0) +
      (rest.budget (extend false marked)).remaining) _
    simpa only [charge, values_prepend, values, Schedule.projected] using built
  | block p rest ih =>
    let f x := p.exit (values xs x)
    have head : p.constantTop marked = true → Const f := by
      intro flag
      let zero : Assignment m := fun _ => false
      refine ⟨f zero, fun x => p.constantTop_agrees marked _ _ ?_ flag⟩
      intro i hi
      obtain ⟨v,h⟩ := fixed i hi
      exact (h x).trans (h zero).symm
    have built := bind (top_exit av fixed p) (fun D keep haveF =>
      bind (ih (available_prepend haveF (fun i => keep _ (av i))) (fixed_prepend head fixed))
        (fun E keep' body => block_guard (fun i => keep' _ (keep _ (av i))) fixed p _ body))
    have bill : (p.budget marked).remaining = price marked p.left.readers +
        price marked p.right.readers + price marked (Path.controlReaders p.top) +
        price marked (Reader.parity (Path.affineSources p.top)) := by
      rw [← price_append, ← price_append, ← price_append, price_eq]
      change p.templateCost - _ = p.readers.length - _
      rw [p.readers_count]
      rfl
    change Build B ((p.budget marked).remaining + _) _
    rw [bill]
    simpa only [values_prepend, Schedule.projected, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using built

/-- The actual projected Boolean function is computed by a single signed
binary residual circuit within precisely the prior reader-count budget.
All original side and exit references may be used more than once. -/
theorem compile_projected (s : Schedule w) :
    ∃ c : Residual w, c.size ≤ (s.budget (fun _ => false)).remaining ∧
      ∀ x, c.eval x = [s.projected x] := by
  let start : Bank w := ⟨w, id⟩
  let xs (i : Fin w) (x : Assignment w) := x i
  have av : Available start xs := by
    intro i; exact ⟨.wire i false, fun x => by simp [Literal.value, start, xs]⟩
  obtain ⟨D,k,add,cost,lit,eval⟩ := schedule av (marked := fun _ => false)
    (fun _ h => by contradiction) s
  obtain ⟨c, count, result⟩ := add.physical (.outputs [lit])
  refine ⟨c, by simpa [Residual.size] using Nat.le_trans (Nat.le_of_eq count) (by simpa [Residual.size] using cost), ?_⟩
  intro x
  have identity : values xs x = x := rfl
  exact (result x).trans (by simp [Residual.eval, eval, identity])

/-- The exit-incidence saving now applies to a physical residual, with
the explicit accepting lift and all singleton anchors retained. -/
theorem compiled_savings {ι : Type} (s : Schedule w) (x : ι → Assignment w)
    (raw : ι → s.Inputs) (single : ∀ i, s.singletonAt (x i) (raw i)) (vary : s.varyingAt raw)
    (lost : Nat) (incidence : 2*(s.budget (fun _ => false)).constantExits ≤
      (s.budget (fun _ => false)).oldSlots + lost) :
    ∃ c : Residual w, (∀ z, c.eval z = [s.projected z]) ∧
      (∀ i, c.eval (x i) = [s.original (x i) (raw i)]) ∧
      (∀ z, c.eval z = [true] → s.original z (s.recover z) = true) ∧
      2*c.size + 4*(s.budget (fun _ => false)).leaves ≤ 2*(s.budget (fun _ => false)).old + lost := by
  obtain ⟨c,hc,eq⟩ := compile_projected s
  have bound := s.savings_of_exit_incidence x raw single vary lost incidence
  refine ⟨c,eq,fun i => (eq _).trans (congrArg List.singleton (s.preserves_anchor _ _ (single i))),
    fun z h => s.recover_accept z (by simpa [eq] using h), by omega⟩

end PnpResearch.PrivateTemplateCompiler
