import PnpResearch.ReedMullerMasks
import PnpResearch.ReedMullerCount
import PnpResearch.ExactMCSP

/-! Unrestricted deterministic circuit size of exact membership in the binary
Reed–Muller code of length 2^n and order floor(log₂ n). -/
namespace PnpResearch.ReedMuller

open IsolationDescent ParametricSampler

/-- The degree bound depends on the target slope but not on the address width. -/
def menuDegree (P : Params) := max (P.K_base - 1) 1 + P.depth * P.h_pin

/-- Every word obtainable from the prescribed bases and masks has bounded
degree, including every word retained in the empirical YES list. -/
theorem menu_degree (P : Params) {n} {x : Assignment (2^n)}
    (hx : x ∈ menuList (maskPop n P.h_pin)
      ((fun _ => false) :: (fun _ => true) :: KaratsubaSampler.sampler n P.K_base) P.depth id) :
    DegreeLE (menuDegree P) (decodeTruthTable x) := by
  obtain ⟨b, hb, rs, hr, len, rfl⟩ := (mem_menuList_iff ..).mp hx
  have base : DegreeLE (P.K_base - 1) (decodeTruthTable b) := by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (const_degree false).mono (Nat.zero_le _)
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (const_degree true).mono (Nat.zero_le _)
    exact karatsuba_degree hb
  exact (overlay_degree base rs hr).mono
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _)

/-- Exact membership on a table with 2^n entries, using its unique
multilinear polynomial over the two-element field. -/
def IsMember (n r : Nat) (x : Assignment (2^n)) : Prop :=
  DegreeLE r (decodeTruthTable x)

private theorem witness_bound (P : Params) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ c : ExactMCSP.Circuit (2^n),
      (∀ x, c.eval x = true ↔ IsMember n n.log2 x) →
      (26 * P.q + P.p) * 2^n ≤ 14 * P.q * c.gates.length := by
  obtain ⟨n₁, families⟩ := IsolationGapBound.sparse_language_test_family_with_support P 2 (by decide)
  obtain ⟨n₂, count⟩ := catalog_size_eventually
  refine ⟨max (2^(menuDegree P)) (max n₁ n₂), fun n hn c dec => ?_⟩
  have room : 2^(menuDegree P) ≤ n := Nat.le_trans (Nat.le_max_left ..) hn
  have positive := Nat.two_pow_pos (menuDegree P)
  have deg := (Nat.le_log2 (by omega : n ≠ 0)).mpr room
  obtain ⟨menu, _, _, support, lower⟩ := families n (by omega)
  have spec := GateListIR.compileGates_spec _ c.gates c.output c.valid
  rw [← spec.1]
  apply lower _ (Nat.le_refl _) _ spec.2.1 (fun bits => bits = [true]) _ (catalog n n.log2) _ (count n (by omega))
  · intro x hx
    rw [(spec.2.2.1 x).1]
    exact congrArg List.singleton ((dec x).mpr ((menu_degree P (support hx)).mono deg))
  · intro x accepted
    rw [(spec.2.2.1 x).1] at accepted
    exact mem_catalog ((dec x).mp (List.cons.inj accepted).1)

/-- Every rational a/b strictly below 2 + (log₂ 7 − 2)/14 is an eventual
lower bound in gates per table bit for exact membership in RM(floor(log₂ n),n).
The outer circuit is a single-output DAG with arbitrary binary gates. -/
theorem lower_bound (a b : Nat) (hb : 0 < b)
    (slope : a ≤ 2*b ∨ 2^(14*a - 26*b) < 7^b) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ c : ExactMCSP.Circuit (2^n),
      (∀ x, c.eval x = true ↔ IsMember n n.log2 x) →
      a * 2^n ≤ b * c.gates.length := by
  by_cases low : a ≤ 2*b
  · obtain ⟨n₀, bound⟩ := witness_bound ⟨14, 5, by decide, by decide, by decide⟩
    refine ⟨n₀, fun n hn c correct => ?_⟩
    have h := bound n hn c correct
    change 144 * 2^n ≤ 70 * c.gates.length at h
    have h₂ : 2 * 2^n ≤ c.gates.length := by omega
    exact Nat.le_trans (Nat.mul_le_mul_right _ low) (by
      rw [Nat.mul_comm 2 b, Nat.mul_assoc]; exact Nat.mul_le_mul_left b h₂)
  · have above := slope.resolve_left low
    let P : Params := ⟨14*a-26*b, b, hb, by omega, above⟩
    obtain ⟨n₀, bound⟩ := witness_bound P
    refine ⟨n₀, fun n hn c correct => ?_⟩
    have h := bound n hn c correct
    change (26*b + (14*a-26*b)) * 2^n ≤ 14*b*c.gates.length at h
    rw [show 26*b + (14*a-26*b) = 14*a by omega, Nat.mul_assoc, Nat.mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left h (by decide)

end PnpResearch.ReedMuller
