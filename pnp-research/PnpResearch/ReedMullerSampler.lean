import PnpResearch.KaratsubaSampler
import PnpResearch.ReedMullerDegree

/-! Algebraic degree of the finite-field base tables in the fixed YES list. -/
namespace PnpResearch.ReedMuller

open TrinomialField KaratsubaSampler

/-- Taking an arbitrary XOR of columns preserves a common degree bound. -/
theorem xorFamily_degree {n d : Nat} (cols : List (Assignment (2 ^ n)))
    (hc : ∀ c ∈ cols, DegreeLE d (decodeTruthTable c)) {y : Assignment (2 ^ n)}
    (hy : y ∈ ConjunctionSampler.xorFamily cols) : DegreeLE d (decodeTruthTable y) := by
  induction cols generalizing y with
  | nil =>
    obtain rfl := List.mem_singleton.mp hy
    exact (const_degree false).mono (Nat.zero_le d)
  | cons c cs ih =>
    have ht {u} (hu : u ∈ ConjunctionSampler.xorFamily cs) := ih (fun t hm => hc t (.tail _ hm)) hu
    rcases List.mem_append.mp hy with h | h
    · exact ht h
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      exact ((ht hu).xor (hc c (.head _))).mono (by omega)

private theorem index_bit_degree (n i : Nat) :
    DegreeLE 1 (fun x : Assignment n => (assignmentIndex x).val.testBit i) := by
  simp only [assignmentIndex_testBit]
  split
  · exact var_degree _
  · exact (const_degree false).mono (by decide)

/-- Multiplying the j-th power of the binary address by a fixed field element
and reading a fixed coordinate has Boolean degree at most j. -/
private theorem power_bit_degree (n r j c bit : Nat) :
    DegreeLE j (fun x : Assignment n =>
      (mulMod (trinomial r) c (powMod (trinomial r) (assignmentIndex x).val j)).testBit bit) := by
  induction j generalizing c with
  | zero => simp only [powMod]; exact const_degree _
  | succ j ih =>
    let z (x : Assignment n) := (assignmentIndex x).val
    let v (x : Assignment n) := mulMod (trinomial r) c (powMod (trinomial r) (z x) j)
    have aux (width : Nat) :
        DegreeLE (j+1) (fun x => (xorBasisMulAux r (z x) (v x) width).testBit bit) := by
      induction width with
      | zero => simp only [xorBasisMulAux, Nat.zero_testBit]; exact (const_degree false).mono (Nat.zero_le _)
      | succ i hi =>
        have basis : DegreeLE j (fun x => (mulMod (trinomial r) (2^i) (v x)).testBit bit) := by
          simpa only [v, z, ← mulMod_assoc _ _ _ _ (trinomial_ne_zero r)] using
            ih (mulMod (trinomial r) (2^i) c)
        have term := (index_bit_degree n i).and basis
        have add := hi.xor term
        have eqn (x : Assignment n) :
            (xorBasisMulAux r (z x) (v x) (i+1)).testBit bit =
              ((xorBasisMulAux r (z x) (v x) i).testBit bit ^^
              ((z x).testBit i && (mulMod (trinomial r) (2^i) (v x)).testBit bit)) := by
          simp only [xorBasisMulAux, Nat.testBit_xor]
          cases (z x).testBit i <;> simp
        simp only [eqn]
        exact add.mono (by omega)
    have heq (x : Assignment n) :
        mulMod (trinomial r) c (powMod (trinomial r) (z x) (j+1)) =
          xorBasisMulAux r (z x) (v x) n := by
      rw [← mulMod_eq_xorBasisMul _ _ _ _ (assignmentIndex x).isLt]
      unfold v
      rw [powMod, ← mulMod_assoc _ c _ _ (trinomial_ne_zero r),
        mulMod_comm _ c (z x), mulMod_assoc _ _ _ _ (trinomial_ne_zero r)]
    simpa only [← heq, z] using aux n

/-- Every table in the actual Karatsuba population, including every member
selected by empirical thinning, has algebraic degree at most K−1. -/
theorem karatsuba_degree {n K : Nat} {y : Assignment (2 ^ n)}
    (hy : y ∈ KaratsubaSampler.sampler n K) : DegreeLE (K-1) (decodeTruthTable y) := by
  apply xorFamily_degree (polyCols n K) _ hy
  intro c hc
  obtain ⟨j, hj, hm⟩ := List.mem_flatMap.mp hc
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hm
  exact (power_bit_degree n (rankFor n) j (2^l) 0).mono (by
    have := List.mem_range.mp hj
    omega)

end PnpResearch.ReedMuller
