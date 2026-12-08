import PnpResearch.SparseRecognition
import PnpResearch.MatrixRankCount
import PnpResearch.HammingNeighborhood

/-! Deterministic unrestricted circuit lower bounds for binary matrix rank
and for exact decisions about Hamming distance to two sparse families. -/
namespace PnpResearch

open HammingNeighborhood (Within)

/-- Enlarging a family by up to radius bit changes preserves every required
YES word. List multiplicities are charged in the enlarged catalog bound. -/
theorem SparseRecognition.distance_lower_bound (a b k : Nat) (hb : 0 < b)
    (slope : a ≤ 2*b ∨ 2^(14*a-26*b) < 7^b) (hk : 0 < k) :
    ∃ D n₀ : Nat, ∀ n ≥ n₀, ∀ (L : Assignment (2^n) → Prop) (radius : Nat),
      (∀ x, ReedMuller.DegreeLE D (decodeTruthTable x) → L x) →
      ∀ centers : List (Assignment (2^n)), (∀ x, L x → x ∈ centers) →
      centers.length * (2^n+1)^radius ≤ circuitCountBound n (2^(n-n/k)) →
      ∀ c : ExactMCSP.Circuit (2^n), (∀ x, c.eval x = true ↔ Within radius L x) →
      a * 2^n ≤ b * c.gates.length := by
  obtain ⟨D, n₀, bound⟩ := SparseRecognition.lower_bound a b k hb slope hk
  refine ⟨D, n₀, fun n hn L radius easy centers cover fits => ?_⟩
  apply bound n hn _ (fun x hx => HammingNeighborhood.within_self radius (easy x hx))
    (HammingNeighborhood.catalog centers radius) (fun _ hx => HammingNeighborhood.mem_catalog cover hx)
  rwa [HammingNeighborhood.catalog_length]

namespace MatrixRank

/-- On 2^(2*l) input wires, decide whether the binary 2^l by 2^l matrix
has GF(2) rank at most floor(sqrt(2^l)). -/
theorem lower_bound (a b : Nat) (hb : 0 < b)
    (slope : a ≤ 2*b ∨ 2^(14*a-26*b) < 7^b) :
    ∃ l₀ : Nat, ∀ l ≥ l₀, ∀ c : ExactMCSP.Circuit (2^(2*l)),
      (∀ x, c.eval x = true ↔ RankLE l (2^l).sqrt x) →
      a * 2^(2*l) ≤ b * c.gates.length := by
  obtain ⟨D, n₀, bound⟩ := SparseRecognition.lower_bound a b 8 hb slope (by decide)
  obtain ⟨l₁, rank⟩ := degree_rank_eventually D
  obtain ⟨l₂, budget⟩ := matrix_budget_eventually
  refine ⟨max n₀ (max l₁ l₂), fun l hl => ?_⟩
  apply bound (2*l) (by omega) _ (rank l (by omega)) _ (fun _ hx => mem_catalog hx)
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _) : 0 < (2^(2*l)+1)^((2^(2*l)).sqrt)))
    (budget l (by omega))

/-- The YES predicate is the decision version of matrix rigidity: at most
floor(sqrt(N)) entry changes suffice to reach the indicated rank. -/
theorem rigidity_decision_lower_bound (a b : Nat) (hb : 0 < b)
    (slope : a ≤ 2*b ∨ 2^(14*a-26*b) < 7^b) :
    ∃ l₀ : Nat, ∀ l ≥ l₀, ∀ c : ExactMCSP.Circuit (2^(2*l)),
      (∀ x, c.eval x = true ↔ Within (2^(2*l)).sqrt (RankLE l (2^l).sqrt) x) →
      a * 2^(2*l) ≤ b * c.gates.length := by
  obtain ⟨D, n₀, bound⟩ := SparseRecognition.distance_lower_bound a b 8 hb slope (by decide)
  obtain ⟨l₁, rank⟩ := degree_rank_eventually D
  obtain ⟨l₂, budget⟩ := matrix_budget_eventually
  refine ⟨max n₀ (max l₁ l₂), fun l hl => ?_⟩
  exact bound (2*l) (by omega) _ _ (rank l (by omega)) _ (fun _ hx => mem_catalog hx)
    (budget l (by omega))

end MatrixRank

/-- Decide whether changing at most floor(sqrt(N)) bits yields a word
of RM(floor(log₂ n), n), where N = 2^n. -/
theorem ReedMuller.distance_lower_bound (a b : Nat) (hb : 0 < b)
    (slope : a ≤ 2*b ∨ 2^(14*a-26*b) < 7^b) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ c : ExactMCSP.Circuit (2^n),
      (∀ x, c.eval x = true ↔ Within (2^n).sqrt (ReedMuller.IsMember n n.log2) x) →
      a * 2^n ≤ b * c.gates.length := by
  obtain ⟨D, n₀, bound⟩ := SparseRecognition.distance_lower_bound a b 8 hb slope (by decide)
  obtain ⟨n₁, budget⟩ := MatrixRank.rm_budget_eventually
  refine ⟨max (2^D) (max n₀ n₁), fun n hn => ?_⟩
  have room : 2^D ≤ n := Nat.le_trans (Nat.le_max_left ..) hn
  have positive := Nat.two_pow_pos D
  have deg := (Nat.le_log2 (by omega : n ≠ 0)).mpr room
  exact bound n (by omega) _ _ (fun _ hx => hx.mono deg) _ (fun _ hx => ReedMuller.mem_catalog hx)
    (budget n (by omega))

end PnpResearch
