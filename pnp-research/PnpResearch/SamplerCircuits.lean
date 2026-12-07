import PnpResearch.RestrictionFiller
import PnpResearch.RestrictionRegular

namespace PnpResearch

private def xorInput {n : Nat} (d : Circuit n) (i : Fin n) : Circuit n :=
  match d with
  | .output j => .gate (.disj i j) (.gate (.conj i.succ j.succ)
      (.gate (.neg 0) (.gate (.conj 0 2) (.output 0))))
  | .gate g d => .gate g (xorInput d i.succ)

private theorem xorInput_spec {n : Nat} (d : Circuit n) (i : Fin n) :
    (xorInput d i).size = d.size + 4 ∧
    ∀ x, (xorInput d i).eval x = (x i ^^ d.eval x) := by
  induction d with
  | output j =>
    refine ⟨rfl, fun x => ?_⟩
    change (!(x i && x j) && (x i || x j)) = (x i ^^ x j)
    cases x i <;> cases x j <;> rfl
  | gate g d ih =>
    obtain ⟨size, eval⟩ := ih i.succ
    exact ⟨by simp [xorInput, Circuit.size, size],
      fun x => eval (extend (g.eval x) x)⟩

private def xorCircuit {n : Nat} (c d : Circuit n) : Circuit n :=
  match c with
  | .output i => xorInput d i
  | .gate g c => .gate g (xorCircuit c (d.rename Fin.succ))

/-- The inner DAG pays for each input circuit once and four gates for XOR. -/
theorem hasCircuitSize_xor {n s t : Nat} {f g : BoolFunction n}
    (hf : HasCircuitSize f s) (hg : HasCircuitSize g t) :
    HasCircuitSize (fun x => f x ^^ g x) (s+t+4) := by
  have spec {m} (c d : Circuit m) : (xorCircuit c d).size = c.size + d.size + 4 ∧
      ∀ x, (xorCircuit c d).eval x = (c.eval x ^^ d.eval x) := by
    induction c with
    | output i => simpa [xorCircuit, Circuit.size, Circuit.eval] using xorInput_spec d i
    | gate g c ih =>
      obtain ⟨size, eval⟩ := ih (d.rename Fin.succ)
      refine ⟨by simp [xorCircuit, Circuit.size, size, Circuit.size_rename]; omega, ?_⟩
      intro x
      simpa [xorCircuit, Circuit.eval, Circuit.eval_rename, extend] using eval (extend (g.eval x) x)
  obtain ⟨c,hc,ce⟩ := hf
  obtain ⟨d,hd,de⟩ := hg
  exact ⟨xorCircuit c d, by rw [(spec c d).1]; omega, fun x => by rw [(spec c d).2, ce, de]⟩

/-- A signed conjunction on d address bits costs at most 2d+1 gates,
including a constant for the empty conjunction. -/
theorem matchesPins_hasCircuitSize {n : Nat} (pins : List (Fin n × Bool)) :
    HasCircuitSize (matchesPins pins) (2*pins.length+1) := by
  induction pins with
  | nil => exact ⟨Circuit.constant true, Nat.le_refl _, fun _ => rfl⟩
  | cons p pins ih =>
    obtain ⟨d,hd,he⟩ := ih
    let lit : Circuit n := if p.2 then .output p.1 else (Circuit.output p.1).negate
    have cost : lit.size ≤ 1 := by cases hp : p.2 <;> simp [lit,hp,Circuit.size,Circuit.size_negate]
    have val (x : Assignment n) : lit.eval x = (x p.1 == p.2) := by
      cases hp : p.2 <;> cases h : x p.1 <;> simp [lit,hp,h,Circuit.eval_negate,Circuit.eval]
    exact ⟨lit.andCircuit d, by rw [Circuit.size_andCircuit, List.length_cons]; omega,
      fun x => by simp [matchesPins, Circuit.eval_andCircuit, val, he]⟩

namespace RestrictionIteration

/-- Encoding a round by its star predicate and fixed-one predicate lets the
hardwired address circuit evaluate the filler only once. -/
theorem fillRound_hasCircuitSize {n s t u : Nat} (row : RowRestriction (2^n))
    (x : Assignment (2^n))
    (star : HasCircuitSize (decodeTruthTable (fun i => (row i).isNone)) s)
    (one : HasCircuitSize (decodeTruthTable (fun i => (row i).getD false)) t)
    (bits : HasCircuitSize (decodeTruthTable x) u) :
    HasCircuitSize (decodeTruthTable (fillRound row x)) (u+(s+t+2)) := by
  obtain ⟨c,hc,ce⟩ := star
  obtain ⟨d,hd,de⟩ := one
  obtain ⟨z,hz,ze⟩ := bits
  refine ⟨(c.andCircuit z).orCircuit d, by rw [Circuit.size_orCircuit, Circuit.size_andCircuit]; omega, ?_⟩
  intro a
  simp only [Circuit.eval_orCircuit, Circuit.eval_andCircuit, ce, de, ze, decodeTruthTable, fillRound]
  cases row (assignmentIndex a) with
  | none => simp
  | some b => simp

/-- Every address table produced by hardwiring a history and a filler
costs the filler circuit plus the sum of the per-round gate budgets. -/
theorem fillAt_hasCircuitSize {n s t u : Nat} (row : σ → RowRestriction (2^n))
    (history : List σ) (x : Assignment (2^n))
    (roundCost : ∀ r ∈ history,
      HasCircuitSize (decodeTruthTable (fun i => (row r i).isNone)) s ∧
      HasCircuitSize (decodeTruthTable (fun i => (row r i).getD false)) t)
    (bits : HasCircuitSize (decodeTruthTable x) u) :
    HasCircuitSize (decodeTruthTable (fillAt (fun r => fillRound (row r)) history x))
      (u+history.length*(s+t+2)) := by
  induction history generalizing x u with
  | nil => simpa [fillAt] using bits
  | cons r hist ih =>
    obtain ⟨star,one⟩ := roundCost r (by simp)
    have acc := fillRound_hasCircuitSize (row r) x star one bits
    have bound := ih (fillRound (row r) x) (fun i hi => roundCost i (by simp [hi])) acc
    simpa only [fillAt, List.length_cons, Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm,
      Nat.add_comm] using bound

end RestrictionIteration
end PnpResearch
