import PnpResearch.MatrixRank
import PnpResearch.ReedMullerCount

/-! Counts of binary low-rank matrices and of the Hamming neighborhoods of
low-rank matrices and Reed–Muller codewords. -/
namespace PnpResearch.MatrixRank

open RestrictionIteration

private def vectors (m : Nat) : List (Assignment m) :=
  (List.finRange (2^m)).map (indexAssignment m)

private theorem vector_mem (x : Assignment m) : x ∈ vectors m :=
  List.mem_map.mpr ⟨assignmentIndex x, List.mem_finRange _, indexAssignment_assignmentIndex _ _⟩

private def factors (l : Nat) : List (Factor l) :=
  (vectors (2^l)).flatMap fun u => (vectors (2^l)).map fun v => (u,v)

/-- Enumerate all products of an m-by-r and an r-by-m binary matrix. -/
def catalog (l r : Nat) : List (Assignment (2^(2*l))) :=
  (histories (factors l) r).map (factorTable l)

theorem mem_catalog (rank : RankLE l r x) : x ∈ catalog l r := by
  obtain ⟨ts, rfl, rfl⟩ := rank
  apply List.mem_map_of_mem
  induction ts with
  | nil => simp [histories]
  | cons t ts ih =>
    have ht : t ∈ factors l := List.mem_flatMap_of_mem (vector_mem t.1)
      (List.mem_map_of_mem (f := fun v => (t.1, v)) (vector_mem t.2))
    exact List.mem_flatMap_of_mem ih (List.mem_map_of_mem ht)

theorem catalog_length (l r : Nat) : (catalog l r).length = 2^(2 * 2^l * r) := by
  unfold catalog factors
  rw [List.length_map, length_histories]
  have len (m : Nat) : (vectors m).length = 2^m := by simp [vectors]
  simp only [List.length_flatMap, List.length_map, List.map_const', List.sum_replicate_nat, len]
  rw [← Nat.pow_add, ← Nat.pow_mul, Nat.two_mul]

private theorem sqrt_pow (n : Nat) : (2^n).sqrt ≤ 2^(n - n/2) := by
  apply Nat.le_of_not_gt
  intro h
  have big := Nat.mul_self_lt_mul_self h
  have small := Nat.sqrt_le (2^n)
  rw [← Nat.pow_add] at big
  have joined : 2^n ≤ 2^(n-n/2+(n-n/2)) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private theorem power_budget (n t : Nat) : 2^t ≤ circuitCountBound n t := by
  have base : 2 ≤ 16*(n+t+2)^2 := by
    have := Nat.pow_pos (n := 2) (show 0 < n+t+2 by omega)
    omega
  exact Nat.le_trans (Nat.pow_le_pow_left base t)
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega : 0<t+1) (by omega : 0<n+t+2)))

private theorem noise_budget : ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ s : Nat,
    s ≤ 2^(2^(n - n/4 + 1)) →
    s * (2^n+1)^(2^n).sqrt ≤ circuitCountBound n (2^(n-n/8)) := by
  obtain ⟨n₀, poly⟩ := IsolationGapBound.poly_le_two_pow 1 1 8 (by decide)
  refine ⟨max n₀ 32, fun n hn s hs => ?_⟩
  have coeff : n+1 ≤ 2^(n/8) := by simpa using poly n (by omega)
  have hrad : (n+1) * (2^n).sqrt ≤ 2^(n - n/4 + 1) := calc
    _ ≤ 2^(n/8) * 2^(n-n/2) := Nat.mul_le_mul coeff (sqrt_pow n)
    _ ≤ _ := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have noise : (2^n+1)^(2^n).sqrt ≤ 2^(2^(n-n/4+1)) := calc
    _ ≤ (2^(n+1))^(2^n).sqrt := Nat.pow_le_pow_left (by rw [Nat.pow_succ]; have := Nat.two_pow_pos n; omega) _
    _ ≤ _ := by rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) hrad
  apply Nat.le_trans (Nat.mul_le_mul hs noise)
  apply Nat.le_trans _ (power_budget n _)
  rw [← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [← Nat.mul_two, ← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem rm_budget_eventually : ∃ n₀ : Nat, ∀ n ≥ n₀,
    (ReedMuller.catalog n n.log2).length * (2^n+1)^(2^n).sqrt ≤ circuitCountBound n (2^(n-n/8)) := by
  obtain ⟨n₁, room⟩ := ReedMuller.catalog_power_eventually
  obtain ⟨n₂, noise⟩ := noise_budget
  refine ⟨max n₁ n₂, fun n hn => noise n (by omega) _ (Nat.le_trans (room n (by omega)) ?_)⟩
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))

theorem matrix_budget_eventually : ∃ l₀ : Nat, ∀ l ≥ l₀,
    (catalog l (2^l).sqrt).length * (2^(2*l)+1)^(2^(2*l)).sqrt ≤
      circuitCountBound (2*l) (2^(2*l - (2*l)/8)) := by
  obtain ⟨n₀, noise⟩ := noise_budget
  refine ⟨n₀, fun l hl => noise (2*l) (by omega) _ ?_⟩
  rw [catalog_length]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ (2 * 2^l) * 2^(l-l/2) := Nat.mul_le_mul_left _ (sqrt_pow l)
    _ = 2^((l+1)+(l-l/2)) := by rw [Nat.mul_comm 2 (2^l), ← Nat.pow_succ, ← Nat.pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end PnpResearch.MatrixRank
