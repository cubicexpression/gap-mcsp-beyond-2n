import PnpResearch.ReedMuller

namespace PnpResearch.SparseRecognition

open IsolationDescent

/-- Select fixed descent parameters sufficient for the requested rational slope. -/
private theorem parameters (a b : Nat) (hb : 0 < b)
    (slope : a ≤ 2*b ∨ 2^(14*a-26*b) < 7^b) :
    ∃ P : Params, ∀ N s : Nat, (26*P.q+P.p)*N ≤ 14*P.q*s → a*N ≤ b*s := by
  by_cases low : a ≤ 2*b
  · refine ⟨⟨14, 5, by decide, by decide, by decide⟩, fun N s h => ?_⟩
    change 144*N ≤ 70*s at h
    have two : 2*N ≤ s := by omega
    exact Nat.le_trans (Nat.mul_le_mul_right N low) (by
      rw [Nat.mul_comm 2 b, Nat.mul_assoc]; exact Nat.mul_le_mul_left b two)
  · refine ⟨⟨14*a-26*b, b, hb, by omega, slope.resolve_left low⟩, fun N s h => ?_⟩
    change (26*b + (14*a-26*b))*N ≤ 14*b*s at h
    rw [show 26*b + (14*a-26*b) = 14*a by omega, Nat.mul_assoc, Nat.mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left h (by decide)

/-- Any predicate containing all degree-D tables inherits the lower bound
when its accepting set fits the catalog budget. D and the starting width
depend on the slope and k, and are fixed before choosing the predicate. -/
theorem lower_bound (a b k : Nat) (hb : 0 < b)
    (slope : a ≤ 2*b ∨ 2^(14*a-26*b) < 7^b) (hk : 0 < k) :
    ∃ D n₀ : Nat, ∀ n ≥ n₀, ∀ L : Assignment (2^n) → Prop,
      (∀ x, ReedMuller.DegreeLE D (decodeTruthTable x) → L x) →
      ∀ cat : List (Assignment (2^n)), (∀ x, L x → x ∈ cat) →
      cat.length ≤ circuitCountBound n (2^(n-n/k)) →
      ∀ c : ExactMCSP.Circuit (2^n), (∀ x, c.eval x = true ↔ L x) →
      a * 2^n ≤ b * c.gates.length := by
  obtain ⟨P, sufficient⟩ := parameters a b hb slope
  obtain ⟨n₀, family⟩ := IsolationGapBound.sparse_language_test_family_with_support P k hk
  refine ⟨ReedMuller.menuDegree P, n₀, fun n hn L easy cat covers small c correct => ?_⟩
  obtain ⟨menu, _, _, support, lower⟩ := family n hn
  have spec := GateListIR.compileGates_spec _ c.gates c.output c.valid
  apply sufficient
  rw [← spec.1]
  apply lower _ (Nat.le_refl _) _ spec.2.1 (fun bits => bits = [true]) _ cat _ small
  · intro x hx
    rw [(spec.2.2.1 x).1]
    exact congrArg List.singleton ((correct x).mpr (easy x (ReedMuller.menu_degree P (support hx))))
  · intro x accepted
    rw [(spec.2.2.1 x).1] at accepted
    exact covers x ((correct x).mp (List.cons.inj accepted).1)

end PnpResearch.SparseRecognition
