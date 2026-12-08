import PnpResearch.ReedMuller

open PnpResearch ReedMuller

-- Two address bits: XOR has degree one; AND has degree two.
example : IsMember 2 1 (encodeTruthTable (fun x => x 0 ^^ x 1)) := by
  change DegreeLE 1 (decodeTruthTable _)
  rw [decode_encode_truthTable]
  exact (var_degree 0).xor (var_degree 1)

example : ¬ IsMember 2 1 (encodeTruthTable (fun x => x 0 && x 1)) := by
  change ¬ (ANF.ofFunction (decodeTruthTable _)).degree ≤ 1
  rw [decode_encode_truthTable]
  decide

-- A concrete consequence using only the public statement.
example : ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ c : ExactMCSP.Circuit (2^n),
    (∀ x, c.eval x = true ↔ IsMember n n.log2 x) →
    72 * 2^n ≤ 35 * c.gates.length :=
  lower_bound 72 35 (by decide) (Or.inr (by decide))
