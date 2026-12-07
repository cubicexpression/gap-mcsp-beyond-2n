import PnpResearch.Circuits

/-!
# Exact circuit complexity and the Gap-MCSP promise

The YES threshold is inclusive (`C(f) ≤ low`), and the NO threshold is
inclusive (`high ≤ C(f)`). Disjointness therefore requires `low < high`.
The interval `low < C(f) < high` is outside the promise. A gap decider is
only required to answer on the promise.

These are semantic truth tables. The circuit model and exact minimum are
concrete. No polynomial-time machine model or input encoding is assumed.
-/

namespace PnpResearch

theorem exists_least_nat (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  classical
  have bounded : ∀ n, (∃ k, k ≤ n ∧ P k) → ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
    intro n
    induction n with
    | zero =>
      rintro ⟨k, hk, hp⟩
      have hk0 : k = 0 := by omega
      subst k
      exact ⟨0, hp, fun _ _ => Nat.zero_le _⟩
    | succ n ih =>
      intro hex
      by_cases hsmall : ∃ k, k ≤ n ∧ P k
      · exact ih hsmall
      · obtain ⟨k, hk, hp⟩ := hex
        have hkn : k = n + 1 := by
          have hnle : ¬ k ≤ n := fun hle => hsmall ⟨k, hle, hp⟩
          omega
        subst k
        refine ⟨n + 1, hp, ?_⟩
        intro k hpk
        have hnle : ¬ k ≤ n := fun hle => hsmall ⟨k, hle, hpk⟩
        omega
  obtain ⟨n, hn⟩ := h
  exact bounded n ⟨n, Nat.le_refl _, hn⟩

private theorem minimum_exists {n : Nat} (f : BoolFunction n) :
    ∃ s, HasCircuitSize f s ∧ ∀ t, HasCircuitSize f t → s ≤ t :=
  exists_least_nat (HasCircuitSize f) (hasCircuitSize_exists f)

/-- Exact minimum gate count; existence follows from Shannon completeness. -/
noncomputable def circuitComplexity {n : Nat} (f : BoolFunction n) : Nat :=
  Classical.choose (minimum_exists f)

theorem circuitComplexity_spec {n : Nat} (f : BoolFunction n) :
    HasCircuitSize f (circuitComplexity f) ∧
      ∀ t, HasCircuitSize f t → circuitComplexity f ≤ t :=
  Classical.choose_spec (minimum_exists f)

theorem circuitComplexity_le_iff {n s : Nat} {f : BoolFunction n} :
    circuitComplexity f ≤ s ↔ HasCircuitSize f s := by
  constructor
  · intro h
    exact hasCircuitSize_mono h (circuitComplexity_spec f).1
  · exact (circuitComplexity_spec f).2 s

theorem circuitComplexity_projection {n m : Nat} (f : BoolFunction n)
    (ρ : Fin n → Fin m) :
    circuitComplexity (fun x => f (fun i => x (ρ i))) ≤ circuitComplexity f := by
  exact circuitComplexity_le_iff.mpr
    (hasCircuitSize_projection ρ (circuitComplexity_spec f).1)

def GapYes {n : Nat} (low : Nat) (f : BoolFunction n) : Prop :=
  circuitComplexity f ≤ low

def GapNo {n : Nat} (high : Nat) (f : BoolFunction n) : Prop :=
  high ≤ circuitComplexity f

def GapPromise {n : Nat} (low high : Nat) (f : BoolFunction n) : Prop :=
  GapYes low f ∨ GapNo high f

def DecidesGap {n : Nat} (low high : Nat) (D : BoolFunction n → Bool) : Prop :=
  (∀ f, GapYes low f → D f = true) ∧
  (∀ f, GapNo high f → D f = false)

theorem gap_disjoint {n low high : Nat} (hgap : low < high) (f : BoolFunction n) :
    ¬ (GapYes low f ∧ GapNo high f) := by
  intro h
  unfold GapYes GapNo at h
  omega

/-- Explicit translation between `C(f) > t` and the inclusive NO convention. -/
theorem noAbove_iff_gapNo {n t : Nat} (f : BoolFunction n) :
    t < circuitComplexity f ↔ GapNo (t + 1) f := by
  unfold GapNo
  omega

/-- A concrete collision of one YES and one NO input refutes a proposed decider. -/
theorem gap_collision_refutes {n low high : Nat} {D : BoolFunction n → Bool}
    {yes no : BoolFunction n} (hyes : GapYes low yes) (hno : GapNo high no)
    (hcollision : D yes = D no) : ¬ DecidesGap low high D := by
  intro hD
  have hy : D yes = true := hD.1 yes hyes
  have hn : D no = false := hD.2 no hno
  rw [hy, hn] at hcollision
  exact Bool.noConfusion hcollision

/-- Fixing every underlying variable makes any truth table constant. -/
def fixAll {n : Nat} (f : BoolFunction n) (x : Assignment n) : BoolFunction 0 :=
  fun _ => f x

theorem fixed_function_small {n : Nat} (f : BoolFunction n) (x : Assignment n) :
    HasCircuitSize (fixAll f x) 1 := by
  exact ⟨Circuit.constant (f x), Nat.le_refl _, fun _ => rfl⟩

/-- Hence underlying-variable restrictions do not automatically preserve NO. -/
theorem fixed_function_not_no {n high : Nat} (hhigh : 1 < high)
    (f : BoolFunction n) (x : Assignment n) :
    ¬ GapNo high (fixAll f x) := by
  have hc : circuitComplexity (fixAll f x) ≤ 1 :=
    circuitComplexity_le_iff.mpr (fixed_function_small f x)
  unfold GapNo
  omega

end PnpResearch
