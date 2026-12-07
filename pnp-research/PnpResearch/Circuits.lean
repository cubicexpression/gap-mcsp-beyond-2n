import Std

/-!
# A small, concrete Boolean circuit model

A circuit is a straight-line program. Every gate reads already available
wires, indexed by `Fin n`, and adds its output at index 0; older wires move
to their successor indices. `size` counts all gates (including constants),
but not input wires or the final output selector. Fan-in is at most two;
fan-out is unrestricted. This is a DAG model, not a formula model.
-/

namespace PnpResearch

abbrev Assignment (n : Nat) := Fin n → Bool
abbrev BoolFunction (n : Nat) := Assignment n → Bool

inductive Gate (n : Nat) where
  | const : Bool → Gate n
  | neg : Fin n → Gate n
  | conj : Fin n → Fin n → Gate n
  | disj : Fin n → Fin n → Gate n
  deriving DecidableEq

def Gate.eval {n : Nat} (g : Gate n) (x : Assignment n) : Bool :=
  match g with
  | .const b => b
  | .neg i => !(x i)
  | .conj i j => x i && x j
  | .disj i j => x i || x j

def Gate.rename {n m : Nat} (g : Gate n) (ρ : Fin n → Fin m) : Gate m :=
  match g with
  | .const b => .const b
  | .neg i => .neg (ρ i)
  | .conj i j => .conj (ρ i) (ρ j)
  | .disj i j => .disj (ρ i) (ρ j)

theorem Gate.eval_rename {n m : Nat} (g : Gate n)
    (ρ : Fin n → Fin m) (x : Assignment m) :
    (g.rename ρ).eval x = g.eval (fun i => x (ρ i)) := by
  cases g <;> rfl

inductive Circuit : Nat → Type where
  | output {n : Nat} : Fin n → Circuit n
  | gate {n : Nat} : Gate n → Circuit (n + 1) → Circuit n

def Circuit.size {n : Nat} : Circuit n → Nat
  | .output _ => 0
  | .gate _ c => c.size + 1

def extend {n : Nat} (b : Bool) (x : Assignment n) : Assignment (n + 1) :=
  Fin.cases b x

def Circuit.eval {n : Nat} : Circuit n → BoolFunction n
  | .output i => fun x => x i
  | .gate g c => fun x => c.eval (extend (g.eval x) x)

def liftRename {n m : Nat} (ρ : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.cases 0 (fun i => (ρ i).succ)

def Circuit.rename {n m : Nat} (c : Circuit n) (ρ : Fin n → Fin m) : Circuit m :=
  match c with
  | .output i => .output (ρ i)
  | .gate g c => .gate (g.rename ρ) (c.rename (liftRename ρ))

theorem extend_liftRename {n m : Nat} (ρ : Fin n → Fin m)
    (b : Bool) (x : Assignment m) :
    (fun i => extend b x (liftRename ρ i)) = extend b (fun i => x (ρ i)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem Circuit.size_rename {n m : Nat} (c : Circuit n)
    (ρ : Fin n → Fin m) : (c.rename ρ).size = c.size := by
  induction c generalizing m with
  | output i => rfl
  | gate g c ih => simp only [rename, size, ih]

theorem Circuit.eval_rename {n m : Nat} (c : Circuit n)
    (ρ : Fin n → Fin m) (x : Assignment m) :
    (c.rename ρ).eval x = c.eval (fun i => x (ρ i)) := by
  induction c generalizing m with
  | output i => rfl
  | gate g c ih =>
    simp only [rename, eval, ih, Gate.eval_rename, extend_liftRename]

def Circuit.constant {n : Nat} (b : Bool) : Circuit n :=
  .gate (.const b) (.output 0)

theorem Circuit.eval_constant {n : Nat} (b : Bool) (x : Assignment n) :
    (constant b).eval x = b := rfl

def Circuit.negate {n : Nat} (c : Circuit n) : Circuit n :=
  match c with
  | .output i => .gate (.neg i) (.output 0)
  | .gate g c => .gate g c.negate

theorem Circuit.eval_negate {n : Nat} (c : Circuit n) (x : Assignment n) :
    c.negate.eval x = !(c.eval x) := by
  induction c with
  | output i => rfl
  | gate g c ih => exact ih _

theorem Circuit.size_negate {n : Nat} (c : Circuit n) :
    c.negate.size = c.size + 1 := by
  induction c with
  | output i => rfl
  | gate g c ih => simp only [negate, size, ih]

def Circuit.andInput {n : Nat} (c : Circuit n) (i : Fin n) : Circuit n :=
  match c with
  | .output j => .gate (.conj i j) (.output 0)
  | .gate g c => .gate g (c.andInput i.succ)

def Circuit.orInput {n : Nat} (c : Circuit n) (i : Fin n) : Circuit n :=
  match c with
  | .output j => .gate (.disj i j) (.output 0)
  | .gate g c => .gate g (c.orInput i.succ)

theorem Circuit.eval_andInput {n : Nat} (c : Circuit n)
    (i : Fin n) (x : Assignment n) :
    (c.andInput i).eval x = (x i && c.eval x) := by
  induction c with
  | output j => rfl
  | gate g c ih => exact ih _ _

theorem Circuit.eval_orInput {n : Nat} (c : Circuit n)
    (i : Fin n) (x : Assignment n) :
    (c.orInput i).eval x = (x i || c.eval x) := by
  induction c with
  | output j => rfl
  | gate g c ih => exact ih _ _

theorem Circuit.size_andInput {n : Nat} (c : Circuit n) (i : Fin n) :
    (c.andInput i).size = c.size + 1 := by
  induction c with
  | output j => rfl
  | gate g c ih => simp only [andInput, size, ih]

theorem Circuit.size_orInput {n : Nat} (c : Circuit n) (i : Fin n) :
    (c.orInput i).size = c.size + 1 := by
  induction c with
  | output j => rfl
  | gate g c ih => simp only [orInput, size, ih]

def Circuit.andCircuit {n : Nat} (c d : Circuit n) : Circuit n :=
  match c with
  | .output i => d.andInput i
  | .gate g c => .gate g (c.andCircuit (d.rename Fin.succ))

def Circuit.orCircuit {n : Nat} (c d : Circuit n) : Circuit n :=
  match c with
  | .output i => d.orInput i
  | .gate g c => .gate g (c.orCircuit (d.rename Fin.succ))

theorem Circuit.eval_andCircuit {n : Nat} (c d : Circuit n) (x : Assignment n) :
    (c.andCircuit d).eval x = (c.eval x && d.eval x) := by
  induction c with
  | output i => exact eval_andInput _ _ _
  | gate g c ih =>
    simp only [andCircuit, eval, ih, eval_rename]
    rfl

theorem Circuit.eval_orCircuit {n : Nat} (c d : Circuit n) (x : Assignment n) :
    (c.orCircuit d).eval x = (c.eval x || d.eval x) := by
  induction c with
  | output i => exact eval_orInput _ _ _
  | gate g c ih =>
    simp only [orCircuit, eval, ih, eval_rename]
    rfl

theorem Circuit.size_andCircuit {n : Nat} (c d : Circuit n) :
    (c.andCircuit d).size = c.size + d.size + 1 := by
  induction c with
  | output i => simp only [andCircuit, size, size_andInput, Nat.zero_add]
  | gate g c ih => simp only [andCircuit, size, ih, size_rename]; omega

theorem Circuit.size_orCircuit {n : Nat} (c d : Circuit n) :
    (c.orCircuit d).size = c.size + d.size + 1 := by
  induction c with
  | output i => simp only [orCircuit, size, size_orInput, Nat.zero_add]
  | gate g c ih => simp only [orCircuit, size, ih, size_rename]; omega

/-- Every Boolean function is represented by a finite circuit in this basis. -/
theorem circuit_complete (n : Nat) (f : BoolFunction n) :
    ∃ c : Circuit n, ∀ x, c.eval x = f x := by
  induction n with
  | zero =>
    refine ⟨Circuit.constant (f (fun i => Fin.elim0 i)), ?_⟩
    intro x
    simp only [Circuit.eval_constant]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    obtain ⟨c0, h0⟩ := ih (fun x => f (extend false x))
    obtain ⟨c1, h1⟩ := ih (fun x => f (extend true x))
    let v : Circuit (n + 1) := .output 0
    let a := v.negate.andCircuit (c0.rename Fin.succ)
    let b := v.andCircuit (c1.rename Fin.succ)
    refine ⟨a.orCircuit b, ?_⟩
    intro x
    have hx : extend (x 0) (fun i => x i.succ) = x := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    simp only [a, b, v, Circuit.eval_orCircuit, Circuit.eval_andCircuit,
      Circuit.eval_negate, Circuit.eval_rename, Circuit.eval]
    rw [h0, h1]
    cases h : x 0
    · simp only [Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false]
      exact congrArg f (by simpa only [h] using hx)
    · simp only [Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_or]
      exact congrArg f (by simpa only [h] using hx)

/-- A size bound refers to an actual circuit, not an uninterpreted cost. -/
def HasCircuitSize {n : Nat} (f : BoolFunction n) (s : Nat) : Prop :=
  ∃ c : Circuit n, c.size ≤ s ∧ ∀ x, c.eval x = f x

theorem hasCircuitSize_mono {n s t : Nat} {f : BoolFunction n}
    (hst : s ≤ t) (h : HasCircuitSize f s) : HasCircuitSize f t := by
  obtain ⟨c, hc, he⟩ := h
  exact ⟨c, Nat.le_trans hc hst, he⟩

theorem hasCircuitSize_exists {n : Nat} (f : BoolFunction n) :
    ∃ s, HasCircuitSize f s := by
  obtain ⟨c, hc⟩ := circuit_complete n f
  exact ⟨c.size, c, Nat.le_refl _, hc⟩

/-- Input projections (including variable identification) cost no extra gates. -/
theorem hasCircuitSize_projection {n m s : Nat} {f : BoolFunction n}
    (ρ : Fin n → Fin m) (h : HasCircuitSize f s) :
    HasCircuitSize (fun x => f (fun i => x (ρ i))) s := by
  obtain ⟨c, hc, he⟩ := h
  refine ⟨c.rename ρ, ?_, ?_⟩
  · simpa only [Circuit.size_rename] using hc
  · intro x
    rw [Circuit.eval_rename, he]

end PnpResearch
