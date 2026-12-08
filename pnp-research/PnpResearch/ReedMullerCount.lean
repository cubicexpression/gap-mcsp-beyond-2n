import PnpResearch.BranchPath
import PnpResearch.SeedRestrictionBudget
import PnpResearch.Encoding

/-! Counting exact Reed–Muller codewords by the square-free decomposition
`p = a + x₀ b`. For degree at most `r+1`, the two coefficient polynomials
have degree at most `r+1` and `r`, respectively. -/
namespace PnpResearch.ReedMuller

private def polynomials : (n r : Nat) → List (ANF n)
  | 0, _ => [.const false, .const true]
  | n+1, 0 => (polynomials n 0).map (fun p => .node p (ANF.constantPoly n false))
  | n+1, r+1 => (polynomials n (r+1)).flatMap fun a =>
      (polynomials n r).map fun b => .node a b

private theorem mem_polynomials {n} (p : ANF n) (r : Nat) (hp : p.degree ≤ r) :
    p ∈ polynomials n r := by
  induction p generalizing r with
  | const v => cases v <;> simp [polynomials]
  | node a b ia ib =>
    have ha := Nat.le_trans (Nat.le_max_left ..) hp
    cases r with
    | zero =>
      have hz : b.isZero = true := by
        cases hb : b.isZero <;> simp [ANF.degree, hb] at hp ⊢
      have he : b = ANF.constantPoly _ false := by
        rw [← ANF.ofFunction_eval b, ← ANF.ofFunction_eval (ANF.constantPoly _ false)]
        exact congrArg _ (funext fun x => (ANF.eval_zero b hz x).trans (ANF.eval_constantPoly false x).symm)
      exact List.mem_map.mpr ⟨a, ia _ ha, by rw [he]⟩
    | succ r =>
      have hb : b.degree ≤ r := by
        cases hz : b.isZero with
        | true => simp [ANF.degree_eq_zero_of_isZero b hz]
        | false => simpa [ANF.degree, hz] using (Nat.le_trans (Nat.le_max_right _ _) hp : (if b.isZero then 0 else b.degree+1) ≤ r+1)
      exact List.mem_flatMap_of_mem (ia _ ha) (List.mem_map.mpr ⟨b, ib _ hb, rfl⟩)

/-- The catalog contains evaluation tables of square-free polynomials. -/
def catalog (n r : Nat) : List (Assignment (2^n)) :=
  (polynomials n r).map fun p => encodeTruthTable p.eval

theorem mem_catalog {n r : Nat} {x : Assignment (2^n)}
    (h : (ANF.ofFunction (decodeTruthTable x)).degree ≤ r) : x ∈ catalog n r := by
  refine List.mem_map.mpr ⟨_, mem_polynomials _ r h, ?_⟩
  rw [show (ANF.ofFunction (decodeTruthTable x)).eval = decodeTruthTable x from
    funext (ANF.eval_ofFunction _), encode_decode_truthTable]

private theorem polynomial_count (n r : Nat) :
    (polynomials n r).length ≤ 2^((n+1)^r) := by
  induction n generalizing r with
  | zero => simp [polynomials]
  | succ n ih =>
    cases r with
    | zero => simpa [polynomials] using ih 0
    | succ r =>
      have count (xs : List (ANF n)) :
          (xs.flatMap fun a => (polynomials n r).map fun b => ANF.node a b).length =
            xs.length * (polynomials n r).length := by
        induction xs with
        | nil => simp
        | cons a xs ihx => simp only [List.flatMap_cons, List.length_append, List.length_map, ihx, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      have exponent : (n+1)^(r+1) + (n+1)^r ≤ (n+2)^(r+1) := calc
        _ = (n+1)^r * (n+2) := by rw [Nat.pow_succ, ← Nat.mul_succ]
        _ ≤ _ := by rw [Nat.pow_succ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      simp only [polynomials, count]
      exact Nat.le_trans (Nat.mul_le_mul (ih (r+1)) (ih r)) (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) exponent)

/-- The binary logarithm of the catalog length eventually fits 2^⌈n/2⌉. -/
theorem catalog_power_eventually : ∃ n₀ : Nat, ∀ n ≥ n₀,
    (catalog n n.log2).length ≤ 2^(2^(n - n/2)) := by
  obtain ⟨cutoff, room⟩ := seed_eventually_quasipolynomial_cheap 1 1
  refine ⟨max cutoff 4, fun n hn => ?_⟩
  obtain ⟨hc, hn⟩ := Nat.max_le.mp hn
  have lg : n.log2 ≤ (n+1).log2 := (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega : n ≠ 0)) (by omega))
  have hsmall : (n+1)^n.log2 ≤ 2^n.sqrt := calc
    _ ≤ (n+1)^((n+1).log2+1+1) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ seedLow n := by simpa only [Nat.one_mul] using room n hc
    _ ≤ _ := Nat.div_le_self ..
  have half : n.sqrt ≤ n - n/2 := by
    by_cases h : n.sqrt ≤ 1
    · omega
    · have twice := Nat.mul_le_mul_right n.sqrt (show 2 ≤ n.sqrt by omega)
      have := Nat.sqrt_le n
      omega
  let t := 2^(n - n/2)
  have expLe : (n+1)^n.log2 ≤ t := Nat.le_trans hsmall (Nat.pow_le_pow_right (by decide) half)
  exact Nat.le_trans (by simpa [catalog] using polynomial_count n n.log2)
    (Nat.pow_le_pow_right (by decide : 0 < 2) expLe)

/-- At degree floor(log₂ n) the entire code fits the fixed-list theorem's
catalog budget with k = 2. -/
theorem catalog_size_eventually : ∃ n₀ : Nat, ∀ n ≥ n₀,
    (catalog n n.log2).length ≤ circuitCountBound n (2^(n - n/2)) := by
  obtain ⟨n₀, room⟩ := catalog_power_eventually
  refine ⟨n₀, fun n hn => ?_⟩
  let t := 2^(n - n/2)
  have tpos : 0 < t := Nat.two_pow_pos _
  have base : 2 ≤ 16*(n+t+2)^2 := by
    have := Nat.pow_pos (n := 2) (show 0 < n+t+2 by omega)
    omega
  have factor : 0 < (t+1)*(n+t+2) := Nat.mul_pos (by omega) (by omega)
  calc
    (catalog n n.log2).length ≤ 2^t := room n hn
    _ ≤ (16*(n+t+2)^2)^t := Nat.pow_le_pow_left base _
    _ ≤ circuitCountBound n t := Nat.le_mul_of_pos_left _ factor

end PnpResearch.ReedMuller
