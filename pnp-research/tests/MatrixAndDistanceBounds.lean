import PnpResearch.MatrixAndDistanceBounds

open PnpResearch MatrixRank HammingNeighborhood

private def identity₂ : Assignment 4 := fun i => i == 0 || i == 3

-- With one factor, true diagonal entries force both off-diagonal entries true.
example : ¬ RankLE 1 1 identity₂ := by
  rintro ⟨ts, size, computes⟩
  obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp size
  have at00 := congrFun computes 0
  have at01 := congrFun computes 1
  have at11 := congrFun computes 3
  change ((t.1 0 && t.2 0) ^^ false) = true at at00
  change ((t.1 0 && t.2 1) ^^ false) = false at at01
  change ((t.1 1 && t.2 1) ^^ false) = true at at11
  simp_all

-- The same matrix is one changed entry away from rank one.
example : Within 1 (RankLE 1 1) identity₂ := by
  let ts : List (Factor 1) := [(fun i => i == 0, fun j => j == 0)]
  exact ⟨factorTable 1 ts, ⟨ts, rfl, rfl⟩, by decide⟩

-- A nonlinear two-variable table is one changed entry from an affine codeword.
example : Within 1 (ReedMuller.IsMember 2 1) (encodeTruthTable (fun x => x 0 && x 1)) := by
  refine ⟨encodeTruthTable (fun _ => false), ?_, by decide⟩
  change ReedMuller.DegreeLE 1 (decodeTruthTable _)
  rw [decode_encode_truthTable]
  exact (ReedMuller.const_degree false).mono (by decide)

example : ∃ l₀ : Nat, ∀ l ≥ l₀, ∀ c : ExactMCSP.Circuit (2^(2*l)),
    (∀ x, c.eval x = true ↔ Within (2^(2*l)).sqrt (RankLE l (2^l).sqrt) x) →
    72 * 2^(2*l) ≤ 35 * c.gates.length :=
  rigidity_decision_lower_bound 72 35 (by decide) (Or.inr (by decide))
