import PnpResearch.AlmostFormula
import PnpResearch.QueryTree
import PnpResearch.AffineQueryTree

/-! A quantitative consequence of counting at the literal seed thresholds. -/

namespace PnpResearch

private theorem quadratic_le_pow (r : Nat) :
    10 * ((16 + r) + 1) * ((16 + r) + 1) + 2 ≤ 2 ^ (16 + r) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [show 2 ^ (16 + (r+1)) = 2 ^ (16+r) * 2 from Nat.pow_succ ..]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one] at ih ⊢
    omega

theorem seed_estimates {n : Nat} (hn : 256 ≤ n) :
    10 * n + 2 ≤ seedHigh n ∧ 2 * Nat.sqrt n + 6 ≤ seedHigh n := by
  let k := Nat.sqrt n
  have hroot : n < (k+1)*(k+1) := Nat.lt_succ_sqrt n
  have hk : 16 ≤ k := by
    apply Nat.le_of_not_gt
    intro h
    have ht := Nat.mul_le_mul (show k+1 ≤ 16 by omega) (show k+1 ≤ 16 by omega)
    omega
  have equality : 16 + (k - 16) = k := by omega
  have hpow := quadratic_le_pow (k - 16)
  rw [equality] at hpow
  change 10*n+2 ≤ 2^k ∧ 2*k+6 ≤ 2^k
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at hroot hpow
  rw [Nat.mul_assoc 10 k k] at hpow
  constructor <;> omega

/-- The constant-zero table costs one gate and belongs to YES at these lengths. -/
theorem seed_zero_yes {n : Nat} (hn : 256 ≤ n) :
    GapYes (seedLow n) (fun _ : Assignment n => false) := by
  have hs := (seed_estimates hn).1
  have hlow : 1 ≤ seedLow n :=
    (Nat.one_le_div_iff (by omega : 0 < 10*n)).mpr (show 10*n ≤ seedHigh n by omega)
  exact circuitComplexity_le_iff.mpr
    ⟨Circuit.constant false, hlow, fun _ => rfl⟩

theorem seed_strict_gap {n : Nat} (hn : 256 ≤ n) : seedLow n < seedHigh n :=
  Nat.div_lt_self (Nat.two_pow_pos _) (by omega)

/-- For n ≥ 256, keeping b² degrees of freedom is sufficient for the
counting argument, where b = 2^⌊√n⌋ is the seed's inclusive NO floor. -/
theorem seed_circuit_count_lt {n : Nat} (hn : 256 ≤ n) :
    circuitCountBound n (seedHigh n - 1) < 2 ^ (seedHigh n ^ 2) := by
  let k := Nat.sqrt n
  let b := 2^k
  let t := b - 1
  obtain ⟨hs, hk⟩ := seed_estimates hn
  change 10*n+2 ≤ b at hs
  change 2*k+6 ≤ b at hk
  have hb : t + 1 = b := by dsimp [t]; omega
  have hwidth : n+t+2 ≤ 2^(k+1) := by rw [Nat.pow_succ]; change n+t+2 ≤ b*2; omega
  have hgate : 16 * (n+t+2)^2 ≤ 2^(4+(k+1)*2) := by
    rw [Nat.pow_add, Nat.pow_mul]
    exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hwidth 2)
  have hexp : k + (k+1) + (4+(k+1)*2)*t < b^2 := by
    have hm := Nat.mul_le_mul_right t (show 4+(k+1)*2 ≤ b by omega)
    have he : b*t+b = b*b := by
      calc
        b*t+b = b*(t+1) := (Nat.mul_succ b t).symm
        _ = b*b := by rw [hb]
    rw [Nat.pow_two]
    omega
  change (t+1)*(n+t+2)*(16*(n+t+2)^2)^t < 2^(b^2)
  calc
    _ ≤ (2^k * 2^(k+1)) * (2^(4+(k+1)*2))^t :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_eq hb) hwidth) (Nat.pow_le_pow_left hgate t)
    _ = 2^(k+(k+1)+(4+(k+1)*2)*t) := by rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) hexp

/-- At every n ≥ 256 a correct coordinate query tree has depth greater
than N − b² whenever b² ≤ N. The additive form avoids natural subtraction. -/
theorem seed_query_depth {n : Nat} (hn : 256 ≤ n) (tree : RowQueryTree (2^n))
    (hD : DecidesGap (seedLow n) (seedHigh n) (fun f => tree.eval (encodeTruthTable f))) :
    2^n < tree.depth + seedHigh n ^ 2 := by
  apply Nat.lt_of_not_ge
  intro hsmall
  have hc : circuitCountBound n (seedHigh n - 1) <
      2^((List.finRange (2^n)).length - tree.depth) := by
    rw [List.length_finRange]
    exact Nat.lt_of_lt_of_le (seed_circuit_count_lt hn) (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨_, _, _, _, hbad⟩ := bounded_query_tree_collision (seed_strict_gap hn)
    tree _ (seed_zero_yes hn) (List.finRange _) (List.nodup_finRange _) hc
  exact hbad hD

/-- Even the single path taken on the all-zero table needs this many
independent parity observations. Each query may involve any subset of rows. -/
theorem seed_affine_path_rank {n : Nat} (hn : 256 ≤ n) (tree : AffineQueryTree (2^n))
    (hD : DecidesGap (seedLow n) (seedHigh n) (fun f => tree.eval (encodeTruthTable f))) :
    2^n < tree.pathRank (fun _ => false) (List.finRange _) + seedHigh n ^ 2 := by
  apply Nat.lt_of_not_ge
  intro hsmall
  have hc : circuitCountBound n (seedHigh n - 1) <
      2^((List.finRange (2^n)).length - tree.pathRank (fun _ => false) (List.finRange _)) := by
    rw [List.length_finRange]
    exact Nat.lt_of_lt_of_le (seed_circuit_count_lt hn) (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨_, _, _, _, hbad⟩ := affine_query_path_collision (seed_strict_gap hn)
    tree _ (seed_zero_yes hn) (List.finRange _) (List.nodup_finRange _) hc
  exact hbad hD

theorem seed_affine_query_depth {n : Nat} (hn : 256 ≤ n) (tree : AffineQueryTree (2^n))
    (hD : DecidesGap (seedLow n) (seedHigh n) (fun f => tree.eval (encodeTruthTable f))) :
    2^n < tree.depth + seedHigh n ^ 2 := by
  have hr : tree.pathRank (fun _ => false) (List.finRange _) ≤ tree.depth :=
    Nat.le_trans (columnRank_le_outputs _ _ (List.nodup_finRange _)) (tree.pathMasks_length_le _)
  exact Nat.lt_of_lt_of_le (seed_affine_path_rank hn tree hD) (Nat.add_le_add_right hr _)

end PnpResearch
