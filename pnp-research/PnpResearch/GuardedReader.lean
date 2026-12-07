import PnpResearch.CriticalPathOrientation

/-! Local semantics of the two private-reader rewrites in the fixed-surplus
argument. The context may use the computed side and the reader any number
of times. Other input values are held fixed when instantiating the context. -/

namespace PnpResearch.GuardedReader

/-- If the side enables a signed AND, every downstream observation sees
the same pair after the reader is replaced by the signed raw. -/
theorem nonlinear_context {α : Type} (observe : Bool → Bool → α)
    (raw side rawSign sideSign outSign : Bool) (enabled : (side ^^ sideSign) = true) :
    observe side (raw ^^ rawSign ^^ outSign) =
      observe side ((SignedPathGate.andGate rawSign sideSign outSign).eval raw side) := by
  simp [SignedPathGate.eval, enabled]

/-- The tested simplification accepts exactly the old acceptances for which
the enabling literal is true. -/
theorem nonlinear_accepts_iff (body : Bool → Bool → Bool)
    (raw side rawSign sideSign outSign : Bool) :
    ((side ^^ sideSign) && body side (raw ^^ rawSign ^^ outSign)) = true ↔
      (side ^^ sideSign) = true ∧
      body side ((SignedPathGate.andGate rawSign sideSign outSign).eval raw side) = true := by
  cases h : side ^^ sideSign <;> simp [SignedPathGate.eval, h]

/-- When the private signed XOR has its specified value, other uses of its
computed side can be driven by a signed raw and its readers by that value. -/
theorem xor_context {α : Type} (observe : Bool → Bool → α)
    (raw side outSign fixed : Bool)
    (guard : (SignedPathGate.xorGate outSign).eval raw side = fixed) :
    observe (raw ^^ fixed ^^ outSign) fixed =
      observe side ((SignedPathGate.xorGate outSign).eval raw side) := by
  have recover : (raw ^^ fixed ^^ outSign) = side := by
    rw [← guard]
    cases raw <;> cases side <;> cases outSign <;> rfl
  rw [recover, guard]

/-- Checking the retained XOR as a guard makes the guarded rewiring exact
on every passing input, including inputs outside the menu. -/
theorem xor_accepts_iff (body : Bool → Bool → Bool) (raw side outSign fixed : Bool) :
    let g := (SignedPathGate.xorGate outSign).eval raw side
    ((g == fixed) && body (raw ^^ fixed ^^ outSign) fixed) = true ↔
      g = fixed ∧ body side g = true := by
  dsimp only
  rw [Bool.and_eq_true, beq_iff_eq]
  exact and_congr_right (fun h => by rw [xor_context body raw side outSign fixed h])

/-- Replacing a unary alias by its source removes at least one source
port and transfers at most the former alias uses, including output taps. -/
theorem alias_excess_le {before removed transferred uses : Nat}
    (lost : 1 ≤ removed) (redirected : transferred ≤ uses) :
    (before - removed + transferred - 1) ≤ (before - 1) + (uses - 1) := by
  omega

/-- After the XOR rewrite the side and the retained XOR each have at most
one use. The old output acquires one guard port in place of its selector. -/
theorem xor_excess_drops {sideUses xorUses newSide newXor others newOthers : Nat}
    (shared : 2 ≤ sideUses) (side : newSide ≤ 1) (reader : newXor ≤ 1)
    (rest : newOthers ≤ others) :
    newOthers + (newSide - 1) + (newXor - 1) <
      others + (sideUses - 1) + (xorUses - 1) := by omega

/-- Combine the finite slot and private-reader inequalities before taking
asymptotic errors. Here surplus bounds gates minus twice the raw width. -/
theorem internal_excess_bound
    {width gates slots excess surplus unused privateRows predictors privateError exclusiveError : Nat}
    (size : gates ≤ 2*width + surplus) (ports : slots + excess = gates + 1)
    (degrees : 2*width ≤ slots + privateRows + 2*unused)
    (privateBound : privateRows ≤ predictors + surplus + privateError)
    (exclusive : predictors ≤ 4*surplus + exclusiveError) :
    excess ≤ 6*surplus + 2*unused + privateError + exclusiveError + 1 := by omega

/-- Both gate-count hypotheses concern the same circuit. Keep both additive
errors in the final integer inequality. -/
theorem fixed_surplus_count {width surplus excess pinError portError : Nat}
    (pinning : width ≤ 2^20*surplus + 1024*excess + pinError)
    (ports : excess ≤ 6*surplus + portError) :
    width ≤ 1054720*surplus + 1024*portError + pinError := by omega

/-- Combining the unrounded pinning coefficient gives the tighter factor
735000. The errors are in the units of their respective hypotheses. -/
theorem fixed_surplus_count_refined {width surplus excess pinError portError : Nat}
    (pinning : 584*width ≤ 426424000*surplus + 469040*excess + pinError)
    (ports : excess ≤ 6*surplus + portError) :
    584*width ≤ (584*735000)*surplus + 469040*portError + pinError := by omega

/-- The six-primary suffix estimate and the two port counts imply the
coefficient 53. Moving the excess to the left preserves the signed saving
even when the number of nonlinear raw ports is below twice the excess. -/
theorem hereditary_pin_count
    {width surplus excess mixed nonlinear rawPair constantXor suffixError mixedError portError : Nat}
    (suffix : 2*width + excess ≤ 9*surplus + 9*mixed + 18*rawPair + suffixError)
    (mixedBound : mixed ≤ surplus + excess + 2*nonlinear + mixedError)
    (ports : excess ≤ 2*surplus + constantXor + portError) :
    2*width + 36*excess ≤ 2*53*surplus + 44*constantXor + 18*(nonlinear + rawPair) +
      suffixError + 9*mixedError + 44*portError := by omega

/-- Count a simultaneous substitution on a trimmed cone with fixed output.
Fixed gates have zero, one or two fixed operands. Retain the zero-operand
gates as tests, remove unary aliases and conjoin the tests. When no test
remains, the conjunction costs zero and one unit of slot credit is lost. -/
theorem constant_wire_gate_count
    {gates reduced fixed tests oneFixed twoFixed aliases rawSlots excess : Nat}
    (partition : fixed = tests + oneFixed + twoFixed)
    (slots : fixed + excess + rawSlots = 1 + oneFixed + 2*twoFixed + aliases)
    (template : reduced + (fixed - tests) + aliases ≤ gates + (tests - 1)) :
    reduced + rawSlots + excess + oneFixed ≤ gates + (if tests = 0 then 1 else 0) := by
  split <;> omega

end PnpResearch.GuardedReader
