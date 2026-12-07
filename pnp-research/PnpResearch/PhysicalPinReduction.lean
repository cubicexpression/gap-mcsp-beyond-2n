import PnpResearch.PinMatchingAudit

namespace PnpResearch.PhysicalPinReduction

/-- Free signed wires and constants, including at the final selector.
Every physical binary gate in the residual schedule is still charged. -/
inductive Literal (w : Nat) where
  | fixed (b : Bool)
  | wire (i : Fin w) (sign : Bool)

def Literal.value (x : Assignment w) : Literal w → Bool
  | .fixed b => b
  | .wire i sign => x i ^^ sign

def Literal.known : Literal w → Option Bool
  | .fixed b => some b
  | .wire .. => none

private def Literal.lift : Literal w → Literal (w+1)
  | .fixed b => .fixed b
  | .wire i s => .wire i.succ s

/-- Unary Boolean truth tables either propagate a bit, propagate its
complement, or propagate a constant. -/
private def applyUnary (f : Bool → Bool) (j : Fin w) (sign : Bool) : Literal w :=
  if f false = f true then .fixed (f false) else .wire j (sign ^^ f false)

private def unaryKnown (f : Bool → Bool) : Option Bool :=
  if f false = f true then some (f false) else none

private theorem unary_value (f : Bool → Bool) (j : Fin w) (s : Bool) (x : Assignment w) :
    (applyUnary f j s).value x = f (x j ^^ s) := by
  cases a : f false <;> cases b : f true <;> cases k : x j <;> cases s <;>
    simp [applyUnary, Literal.value, a, b, k]

private theorem unary_known (f : Bool → Bool) (j : Fin w) (s : Bool) :
    (applyUnary f j s).known = unaryKnown f := by
  by_cases h : f false = f true <;> simp [applyUnary, unaryKnown, h, Literal.known]

/-- Constant propagation only claims a constant when a known operand
justifies it. Gates with two remaining nonconstant operands are kept. -/
def nextKnown (f : Bool → Bool → Bool) : Option Bool → Option Bool → Option Bool
  | some a, some b => some (f a b)
  | some a, none => unaryKnown (f a)
  | none, some b => unaryKnown (fun a => f a b)
  | none, none => none

/-- A forcing value gives the same constant for every possible state of
the other operand, including if that operand was simplified earlier. -/
theorem forcing_known (f : Bool → Bool → Bool) (a c : Bool) (side : Option Bool)
    (force : ∀ b, f a b = c) : nextKnown f (some a) side = some c := by
  cases side <;> simp [nextKnown, unaryKnown, force]

theorem forcing_known_right (f : Bool → Bool → Bool) (b c : Bool) (side : Option Bool)
    (force : ∀ a, f a b = c) : nextKnown f side (some b) = some c := by
  cases side <;> simp [nextKnown, unaryKnown, force]

/-- Number of gates whose restricted binary truth table has at most one
remaining input. Counts each original gate once in topological order. -/
def eliminated (s : CutSchedule w) (env : Fin w → Option Bool) : Nat :=
  match s with
  | .outputs _ => 0
  | .gate f i j _ rest =>
    eliminated rest (Fin.cases (nextKnown f (env i) (env j)) env) +
      ((env i).isSome || (env j).isSome).toNat

inductive Residual : Nat → Type where
  | outputs (xs : List (Literal w)) : Residual w
  | gate (f : Bool → Bool → Bool) (i j : Fin w) (rest : Residual (w+1)) : Residual w

def Residual.size : Residual w → Nat
  | .outputs _ => 0
  | .gate _ _ _ s => s.size + 1

def Residual.eval (s : Residual w) (x : Assignment w) : List Bool :=
  match s with
  | .outputs xs => xs.map (Literal.value x)
  | .gate f i j rest => rest.eval (extend (f (x i) (x j)) x)

/-- All unary gate deletions coexist in a single actual binary residual.
The input map may pin any rows and maps each other row to a signed
surviving physical wire. Fan-out and output multiplicity are unrestricted. -/
theorem simultaneous_deletions (s : CutSchedule m) (inputs : Fin m → Literal w) :
    ∃ c : Residual w, c.size + eliminated s (fun i => (inputs i).known) = PinMatchingAudit.gates s ∧
      ∀ x, c.eval x = (s.observe (fun i => (inputs i).value x)).2 := by
  induction s generalizing w with
  | outputs xs => exact ⟨.outputs (xs.map inputs), rfl, fun _ => by simp [Residual.eval, CutSchedule.observe]⟩
  | gate f i j cut rest ih =>
    have close (out : Literal w) (hKnown : out.known = nextKnown f (inputs i).known (inputs j).known)
        (hElim : ((inputs i).known.isSome || (inputs j).known.isSome) = true)
        (val : ∀ x, out.value x = f ((inputs i).value x) ((inputs j).value x)) :
        ∃ c : Residual w, c.size + eliminated (.gate f i j cut rest) (fun t => (inputs t).known) =
          PinMatchingAudit.gates (.gate f i j cut rest) ∧ ∀ x, c.eval x =
          ((CutSchedule.gate f i j cut rest).observe (fun i => (inputs i).value x)).2 := by
      let next (t : Fin (_+1)) : Literal w := Fin.cases out inputs t
      obtain ⟨c, hc, ec⟩ := ih next
      have hc' : (fun t => (next t).known) =
          Fin.cases (nextKnown f (inputs i).known (inputs j).known) (fun i => (inputs i).known) := by
        funext t; exact Fin.cases hKnown (fun _ => rfl) t
      have charge : c.size + eliminated (.gate f i j cut rest) (fun t => (inputs t).known) =
          PinMatchingAudit.gates (.gate f i j cut rest) := by
        rw [hc'] at hc
        simp only [eliminated, hElim, Bool.toNat_true, PinMatchingAudit.gates]
        omega
      have obs (x) : c.eval x = ((CutSchedule.gate f i j cut rest).observe
          (fun i => (inputs i).value x)).2 := by
        rw [ec]
        have eq : (fun t => (next t).value x) =
            extend (f ((inputs i).value x) ((inputs j).value x)) (fun t => (inputs t).value x) := by
          funext t; exact Fin.cases (val x) (fun _ => rfl) t
        rw [eq]; cases cut <;> rfl
      exact Exists.intro c (And.intro charge obs)
    cases h : inputs i with
    | fixed a =>
      cases k : inputs j with
      | fixed b =>
        exact close (.fixed (f a b)) (by rw [h,k]; rfl)
          (by rw [h,k]; rfl) (fun _ => by rw [h,k]; rfl)
      | wire b t =>
        exact close (applyUnary (f a) b t) (by rw [h,k]; exact unary_known ..)
          (by rw [h,k]; rfl) (fun x => by rw [h,k]; exact unary_value ..)
    | wire a u =>
      cases k : inputs j with
      | fixed b =>
        exact close (applyUnary (fun a => f a b) a u) (by rw [h,k]; exact unary_known ..)
          (by rw [h,k]; rfl) (fun x => by rw [h,k]; exact unary_value ..)
      | wire b v =>
        let op (x y : Bool) := f (x ^^ u) (y ^^ v)
        let next (t : Fin (_+1)) : Literal (w+1) :=
          Fin.cases (.wire 0 false) (fun p => (inputs p).lift) t
        obtain ⟨c,hc,ec⟩ := ih next
        have flags : (fun t => (next t).known) = Fin.cases none (fun p => (inputs p).known) := by
          funext t
          refine Fin.cases rfl (fun p => ?_) t
          change (inputs p).lift.known = (inputs p).known
          cases inputs p <;> rfl
        refine ⟨.gate op a b c, ?_, ?_⟩
        · rw [flags] at hc
          simp only [eliminated, h, k]
          change c.size + 1 + (eliminated rest (Fin.cases none (fun p => (inputs p).known)) + 0) =
            PinMatchingAudit.gates rest + 1
          omega
        · intro x
          rw [Residual.eval, ec]
          have eq : (fun t => (next t).value (extend (op (x a) (x b)) x)) =
              extend (op (x a) (x b)) (fun t => (inputs t).value x) := by
            funext t
            refine Fin.cases ?_ (fun p => ?_) t
            · simp [next, Literal.value, extend]
            · cases e : inputs p <;> simp [next, e, Literal.value, Literal.lift, extend]
          rw [eq]; cases cut <;> simp [CutSchedule.observe, op, h, k, Literal.value]

end PnpResearch.PhysicalPinReduction
