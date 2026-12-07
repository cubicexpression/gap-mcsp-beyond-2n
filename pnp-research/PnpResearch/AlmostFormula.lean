import PnpResearch.Machines

/-!
# A concrete intermediate target with bounded sharing

`uses` counts wire-edge occurrences, including the final output selector.
`sharedGateCount` counts internal gate outputs with more than one use;
external input wires are not counted. Both are syntactic measures of an
actual DAG. This avoids silently treating a circuit as a formula.

`AlmostFormulaSeed` specifies the bounded-sharing lower bound at explicit
thresholds. CandidateAFromShrinkage derives it from a mean bound for
random restrictions of small formulas. The general-circuit magnification
premise appears separately in the research ladder.
-/

namespace PnpResearch

def Gate.uses {n : Nat} (g : Gate n) (wire : Fin n) : Nat :=
  match g with
  | .const _ => 0
  | .neg i => if wire = i then 1 else 0
  | .conj i j => (if wire = i then 1 else 0) + (if wire = j then 1 else 0)
  | .disj i j => (if wire = i then 1 else 0) + (if wire = j then 1 else 0)

def Circuit.uses {n : Nat} (c : Circuit n) (wire : Fin n) : Nat :=
  match c with
  | .output i => if wire = i then 1 else 0
  | .gate g rest => g.uses wire + rest.uses wire.succ

def Circuit.sharedGateCount {n : Nat} (c : Circuit n) : Nat :=
  match c with
  | .output _ => 0
  | .gate _ rest => rest.sharedGateCount + if 1 < rest.uses 0 then 1 else 0

theorem Circuit.sharedGateCount_le_size {n : Nat} (c : Circuit n) :
    c.sharedGateCount ≤ c.size := by
  induction c with
  | output i => exact Nat.le_refl _
  | gate g rest ih =>
    simp only [sharedGateCount, size]
    split <;> omega

/-- N = 2^n; sharing at most (log2 N)^2; size at most c*N^(3/2). -/
def AlmostFormulaLowerBound (low high : Nat → Nat) : Prop :=
  ∀ c n₀ : Nat, ∃ n, n₀ ≤ n ∧ low n < high n ∧
    ∀ D : Circuit (2 ^ n),
      D.sharedGateCount ≤ n ^ 2 →
      D.size ^ 2 ≤ c ^ 2 * (2 ^ n) ^ 3 →
      ¬ D.decidesGap (low n) (high n)

def seedLow (n : Nat) : Nat := 2 ^ (Nat.sqrt n) / (10 * n)
def seedHigh (n : Nat) : Nat := 2 ^ (Nat.sqrt n)

/-- The Candidate A target with literal floor and division conventions. -/
def AlmostFormulaSeed : Prop := AlmostFormulaLowerBound seedLow seedHigh

/-- Three-bit parity, implemented with eight gates and one shared internal gate. -/
def parityThree : Circuit 3 :=
  .gate (.disj 0 1)
    (.gate (.conj 1 2)
      (.gate (.neg 0)
        (.gate (.conj 2 0)
          (.gate (.disj 0 6)
            (.gate (.conj 1 7)
              (.gate (.neg 0)
                (.gate (.conj 2 0) (.output 0))))))))

theorem parityThree_size : parityThree.size = 8 := rfl

theorem parityThree_sharedGateCount : parityThree.sharedGateCount = 1 := by decide

theorem parityThree_correct (x : Assignment 3) :
    parityThree.eval x = Bool.xor (Bool.xor (x 0) (x 1)) (x 2) := by
  change ((((x 0 || x 1) && !(x 0 && x 1)) || x 2) &&
    !(((x 0 || x 1) && !(x 0 && x 1)) && x 2)) = _
  cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

end PnpResearch
