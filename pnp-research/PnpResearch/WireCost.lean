import PnpResearch.AlmostFormula

/-! Weighted uses of the existing wires of a circuit, including the output
selector. Reading one wire through both gate ports incurs its weight twice. -/

namespace PnpResearch

private def sumCosts : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, w => w 0 + sumCosts n (fun i => w i.succ)

private theorem sumCosts_zero (n : Nat) : sumCosts n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [sumCosts] using ih

private theorem sumCosts_add (n : Nat) (u w : Fin n → Nat) :
    sumCosts n (fun i => u i + w i) = sumCosts n u + sumCosts n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumCosts]
    rw [ih (fun i => u i.succ) (fun i => w i.succ)]
    omega

private theorem sumCosts_oneWire {n : Nat} (i : Fin n) (w : Fin n → Nat) :
    sumCosts n (fun j => (if j = i then 1 else 0) * w j) = w i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [sumCosts, Fin.succ_ne_zero, sumCosts_zero]
    · simpa [sumCosts, Ne.symm (Fin.succ_ne_zero k)] using ih k (fun j => w j.succ)

def gateCostMass {n : Nat} (g : Gate n) (w : Fin n → Nat) : Nat :=
  match g with
  | .const _ => 0
  | .neg i => w i
  | .conj i j | .disj i j => w i + w j

private theorem gate_weighted_uses {n : Nat} (g : Gate n) (w : Fin n → Nat) :
    sumCosts n (fun i => g.uses i * w i) = gateCostMass g w := by
  cases g <;> simp only [Gate.uses, gateCostMass, Nat.zero_mul, sumCosts_zero,
    Nat.add_mul, sumCosts_add, sumCosts_oneWire]

def wireCostMass {n : Nat} (c : Circuit n) (w : Fin n → Nat) : Nat :=
  sumCosts n (fun i => c.uses i * w i)

theorem wireCostMass_output {n : Nat} (i : Fin n) (w : Fin n → Nat) :
    wireCostMass (.output i) w = w i := sumCosts_oneWire i w

/-- Peel off the first gate and charge each use of its new wire its weight. -/
theorem wireCostMass_gate {n : Nat} (g : Gate n) (rest : Circuit (n+1))
    (w : Fin n → Nat) (t : Nat) :
    wireCostMass rest (Fin.cases t w) + gateCostMass g w =
      wireCostMass (.gate g rest) w + rest.uses 0 * t := by
  change (rest.uses 0 * t + sumCosts n (fun i => rest.uses i.succ * w i)) +
    gateCostMass g w =
    sumCosts n (fun i => (g.uses i + rest.uses i.succ) * w i) + rest.uses 0 * t
  rw [show sumCosts n (fun i => (g.uses i + rest.uses i.succ) * w i) =
    gateCostMass g w + sumCosts n (fun i => rest.uses i.succ * w i) by
      simp only [Nat.add_mul, sumCosts_add, gate_weighted_uses]]
  omega

theorem wireCostMass_zero {n : Nat} (c : Circuit n) :
    wireCostMass c (fun _ => 0) = 0 := by simp [wireCostMass, sumCosts_zero]

end PnpResearch
