import PnpResearch.Encoding
import PnpResearch.Ladder

/-!
# A concrete finite-state Turing-machine statement of P versus NP

The tape is two-sided and blank outside a finite represented region. The
alphabet is {blank, bit(false), bit(true), separator}. The transition table
has finite domain `Fin states × Symbol` and cannot inspect the whole input.
A time step is one transition-table lookup, one write, and at most one move.
`run` is structurally recursive in fuel and returns `none` on fuel exhaustion.

P uses binary words. NP uses a deterministic verifier on `x#y`, requires a
polynomial witness bound, and requires the verifier to halt within a
polynomial bound for every input/witness pair. The machine and polynomial
constants precede the quantifiers over input lengths and inputs.

This file STATES the standard problem for this explicit machine model.
The equivalence to other standard machine models, P ⊆ NP, Cook–Levin, and
the polynomial-time-to-circuit simulation are not formalized here.
-/

namespace PnpResearch.TM

inductive Symbol where
  | blank
  | bit : Bool → Symbol
  | separator
  deriving DecidableEq, Repr

inductive Direction where
  | left
  | stay
  | right
  deriving DecidableEq, Repr

structure Tape where
  left : List Symbol
  head : Symbol
  right : List Symbol
  deriving Repr

def Tape.write (t : Tape) (s : Symbol) : Tape := { t with head := s }

def Tape.move (t : Tape) (d : Direction) : Tape :=
  match d with
  | .stay => t
  | .left =>
    match t.left with
    | [] => ⟨[], .blank, t.head :: t.right⟩
    | a :: rest => ⟨rest, a, t.head :: t.right⟩
  | .right =>
    match t.right with
    | [] => ⟨t.head :: t.left, .blank, []⟩
    | a :: rest => ⟨t.head :: t.left, a, rest⟩

def Tape.ofList : List Symbol → Tape
  | [] => ⟨[], .blank, []⟩
  | a :: rest => ⟨[], a, rest⟩

inductive Instruction (states : Nat) where
  | halt : Bool → Instruction states
  | step : Fin states → Symbol → Direction → Instruction states

structure Machine where
  states : Nat
  initial : Fin states
  transition : Fin states → Symbol → Instruction states

structure Configuration (M : Machine) where
  state : Fin M.states
  tape : Tape

def initialConfiguration (M : Machine) (input : List Symbol) : Configuration M :=
  ⟨M.initial, Tape.ofList input⟩

def run (M : Machine) : Nat → Configuration M → Option Bool
  | 0, _ => none
  | fuel + 1, c =>
    match M.transition c.state c.tape.head with
    | .halt b => some b
    | .step q s d => run M fuel ⟨q, (c.tape.write s).move d⟩

def runOn (M : Machine) (fuel : Nat) (input : List Symbol) : Option Bool :=
  run M fuel (initialConfiguration M input)

def word {n : Nat} (x : Assignment n) : List Bool := List.ofFn x

def binaryInput {n : Nat} (x : Assignment n) : List Symbol :=
  (word x).map Symbol.bit

def verifierInput {n : Nat} (x : Assignment n) (witness : List Bool) : List Symbol :=
  binaryInput x ++ (.separator :: witness.map Symbol.bit)

theorem binaryInput_length {n : Nat} (x : Assignment n) :
    (binaryInput x).length = n := by
  simp only [binaryInput, word, List.length_map, List.length_ofFn]

theorem verifierInput_length {n : Nat} (x : Assignment n) (witness : List Bool) :
    (verifierInput x witness).length = n + witness.length + 1 := by
  simp only [verifierInput, List.length_append, binaryInput_length,
    List.length_cons, List.length_map]
  omega

def polynomialBound (c k n : Nat) : Nat := c * (n + 1) ^ k

def P (L : Language) : Prop :=
  ∃ M : Machine, ∃ c k : Nat,
    ∀ n (x : Assignment n),
      runOn M (polynomialBound c k n) (binaryInput x) = some (L n x)

def VerifierTotal (M : Machine) (c k : Nat) : Prop :=
  ∀ n (x : Assignment n) (witness : List Bool),
    ∃ b, runOn M (polynomialBound c k (n + witness.length + 1))
      (verifierInput x witness) = some b

def VerifierAccepts (M : Machine) (c k : Nat)
    {n : Nat} (x : Assignment n) (witness : List Bool) : Prop :=
  runOn M (polynomialBound c k (n + witness.length + 1))
    (verifierInput x witness) = some true

def NP (L : Language) : Prop :=
  ∃ M : Machine, ∃ witnessC witnessK timeC timeK : Nat,
    VerifierTotal M timeC timeK ∧
    ∀ n (x : Assignment n),
      L n x = true ↔ ∃ witness : List Bool,
        witness.length ≤ polynomialBound witnessC witnessK n ∧
        VerifierAccepts M timeC timeK x witness

/-- The actual open problem in the explicit machine model above. -/
def PEqualsNP : Prop := ClassesEqual P NP

def PNotEqualsNP : Prop := ¬ PEqualsNP

/-- Unproved infrastructure obligation, deliberately not an axiom. -/
def PolynomialTimeCircuitSimulation : Prop := ClassIncluded P PPoly

/-- Stronger sufficient target, deliberately not an axiom. -/
def NPCircuitLowerBound : Prop := NPLowerBound NP

/-- This is conditional; neither input theorem is supplied by this project. -/
theorem concrete_lower_bound_ladder
    (simulation : PolynomialTimeCircuitSimulation)
    (lowerBound : NPCircuitLowerBound) : PNotEqualsNP := by
  exact np_lower_bound_implies_p_ne_np P NP simulation lowerBound

/-- A small model sanity check: the always-halting accepting machine. -/
def acceptMachine : Machine :=
  { states := 1, initial := 0, transition := fun _ _ => .halt true }

theorem acceptMachine_run (fuel : Nat) (input : List Symbol) :
    runOn acceptMachine (fuel + 1) input = some true := rfl

theorem trueLanguage_in_P : P (fun _ _ => true) := by
  refine ⟨acceptMachine, 1, 0, ?_⟩
  intro n x
  rfl

/-- An asymptotic lower bound includes constants, length cutoffs, and a valid gap. -/
def GapNotInCircuitSize (low high budget : Nat → Nat) : Prop :=
  ∀ c n₀ : Nat, ∃ n, n₀ ≤ n ∧ low n < high n ∧
    GapCircuitLowerBound n (low n) (high n) (c * budget n)

/-- Source-specific magnification remains a named theorem obligation. -/
def ConcreteMagnification (low high budget : Nat → Nat) : Prop :=
  GapNotInCircuitSize low high budget → NPCircuitLowerBound

theorem concrete_gap_magnification_ladder (low high budget : Nat → Nat)
    (simulation : PolynomialTimeCircuitSimulation)
    (magnification : ConcreteMagnification low high budget)
    (lowerBound : GapNotInCircuitSize low high budget) : PNotEqualsNP := by
  exact concrete_lower_bound_ladder simulation (magnification lowerBound)

end PnpResearch.TM
