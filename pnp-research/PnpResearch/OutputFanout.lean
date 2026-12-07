import PnpResearch.AlmostFormula

namespace PnpResearch.Circuit

/-- Number of gate operand ports reading this wire. Naming the final output
incurs no fan-out in this convention. -/
def operandUses {n : Nat} : Circuit n → Fin n → Nat
  | .output _, _ => 0
  | .gate g rest, i => g.uses i + rest.operandUses i.succ

def operandSharedCount {n : Nat} : Circuit n → Nat
  | .output _ => 0
  | .gate _ rest => rest.operandSharedCount + if 1 < rest.operandUses 0 then 1 else 0

private theorem operandUses_le_uses {n : Nat} (D : Circuit n) (i : Fin n) :
    D.operandUses i ≤ D.uses i := by
  induction D with
  | output => exact Nat.zero_le _
  | gate g rest ih => exact Nat.add_le_add_left (ih i.succ) _

theorem operandSharedCount_le_sharedGateCount {n : Nat} (D : Circuit n) :
    D.operandSharedCount ≤ D.sharedGateCount := by
  induction D with
  | output => exact Nat.le_refl _
  | gate g rest ih =>
    apply Nat.add_le_add ih
    by_cases reused : 1 < rest.operandUses 0
    · simp [reused, Nat.lt_of_lt_of_le reused (rest.operandUses_le_uses 0)]
    · simp [reused]

private def prependToOutput {n : Nat} (g : Gate n) : Circuit (n+1) → Circuit n
  | .output i => Fin.cases (.gate g (.output 0)) (fun j => .output j) i
  | tail@(.gate ..) => .gate g tail

/-- Keep the prefix ending at the gate designated as output. A circuit
selecting a primary input needs no gates. -/
def trimAtOutput {n : Nat} : Circuit n → Circuit n
  | .output i => .output i
  | .gate g rest => prependToOutput g rest.trimAtOutput

private theorem eval_prepend {n : Nat} (g : Gate n) (rest : Circuit (n+1)) (x : Assignment n) :
    (prependToOutput g rest).eval x = rest.eval (extend (g.eval x) x) := by
  cases rest with
  | output i => exact Fin.cases rfl (fun _ => rfl) i
  | gate => rfl

theorem eval_trimAtOutput {n : Nat} (D : Circuit n) (x : Assignment n) :
    D.trimAtOutput.eval x = D.eval x := by
  induction D with
  | output => rfl
  | gate g rest ih => simpa only [trimAtOutput, eval_prepend, eval] using ih (extend (g.eval x) x)

private theorem trim_bounds {n : Nat} (D : Circuit n) :
    D.trimAtOutput.size ≤ D.size ∧ D.trimAtOutput.sharedGateCount ≤ D.operandSharedCount ∧
    ∀ i, D.trimAtOutput.uses i ≤ D.operandUses i ∨ D.trimAtOutput = .output i := by
  induction D with
  | output j =>
    refine ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
    intro i
    by_cases eq : i = j <;> simp [trimAtOutput, uses, operandUses, eq]
  | gate g rest ih =>
    obtain ⟨sz, shared, wires⟩ := ih
    cases tail : rest.trimAtOutput with
    | output i =>
      refine Fin.cases (motive := fun i => rest.trimAtOutput = .output i → _) ?_ ?_ i tail
      · intro h
        refine ⟨?_, ?_, ?_⟩
        · simp [trimAtOutput, h, prependToOutput, size]
        · simp [trimAtOutput, h, prependToOutput, sharedGateCount, uses, operandSharedCount]
        · intro j
          left
          simp [trimAtOutput, h, prependToOutput, uses, operandUses, Fin.succ_ne_zero]
      · intro j h
        refine ⟨?_, ?_, ?_⟩
        · simp [trimAtOutput, h, prependToOutput, size]
        · simp [trimAtOutput, h, prependToOutput, sharedGateCount]
        · intro i
          by_cases eq : i = j <;> simp [trimAtOutput, h, prependToOutput, uses, eq]
    | gate a r =>
      have bound (j) : (.gate a r : Circuit (_+1)).uses j ≤ rest.operandUses j := by
        simpa only [tail, reduceCtorEq, or_false] using wires j
      simp only [trimAtOutput, tail, prependToOutput, size, sharedGateCount, operandSharedCount]
      refine ⟨?_, ?_, ?_⟩
      · simpa only [tail, size] using Nat.add_le_add_right sz 1
      · have atZero := bound 0
        rw [tail, sharedGateCount] at shared
        apply Nat.add_le_add shared
        by_cases reused : 1 < (gate a r).uses 0
        · simp [reused, Nat.lt_of_lt_of_le reused atZero]
        · simp [reused]
      · intro i
        exact Or.inl (Nat.add_le_add_left (bound i.succ) (g.uses i))

theorem trimAtOutput_budgets {n : Nat} (D : Circuit n) :
    D.trimAtOutput.size ≤ D.size ∧ D.trimAtOutput.sharedGateCount ≤ D.operandSharedCount :=
  ⟨(trim_bounds D).1, (trim_bounds D).2.1⟩

end PnpResearch.Circuit

namespace PnpResearch

/-- Candidate A for ordinary fan-out measured only at gate input ports. -/
theorem AlmostFormulaLowerBound.operand_fanout {low high : Nat → Nat}
    (bound : AlmostFormulaLowerBound low high) (c cutoff : Nat) :
    ∃ n ≥ cutoff, low n < high n ∧ ∀ D : Circuit (2^n),
      D.operandSharedCount ≤ n^2 → D.size^2 ≤ c^2*(2^n)^3 → ¬D.decidesGap (low n) (high n) := by
  obtain ⟨n, large, gap, hard⟩ := bound c cutoff
  refine ⟨n, large, gap, ?_⟩
  intro D reuse size correct
  obtain ⟨cost, fanout⟩ := D.trimAtOutput_budgets
  apply hard D.trimAtOutput (Nat.le_trans fanout reuse) (Nat.le_trans (Nat.pow_le_pow_left cost _) size)
  simpa only [Circuit.decidesGap, Circuit.eval_trimAtOutput] using correct

end PnpResearch
