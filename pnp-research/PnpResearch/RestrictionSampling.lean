import Std

namespace PnpResearch

private theorem count_union_le (samples : List σ) (p q : σ → Bool) :
    samples.countP (fun s => p s || q s) ≤ samples.countP p + samples.countP q := by
  induction samples with
  | nil => simp
  | cons s rest ih =>
    cases hp : p s <;> cases hq : q s <;> simp [hp, hq] <;> omega

/-- A union bound for events on the same finite multiset of sampled outcomes. -/
theorem scaled_union_le (samples : List σ) (labels : List ι)
    (bad : ι → σ → Bool) (scale error : Nat)
    (h : ∀ j ∈ labels, samples.countP (bad j) * scale ≤ error) :
    samples.countP (fun s => labels.any (fun j => bad j s)) * scale ≤ labels.length * error := by
  induction labels with
  | nil => simp
  | cons i js ih =>
    have hi := h i (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    have hu := Nat.mul_le_mul_right scale
      (count_union_le samples (bad i) (fun s => js.any (fun j => bad j s)))
    simp only [List.any_cons, List.length_cons, Nat.succ_mul]
    rw [Nat.add_mul] at hu
    omega

private theorem sum_live_le (samples : List σ) (live : σ → Nat) (bad : σ → Bool)
    (width cutoff : Nat) (hwidth : ∀ s ∈ samples, live s ≤ width)
    (hsmall : ∀ s ∈ samples, bad s = false → live s ≤ cutoff) :
    (samples.map live).sum ≤ samples.length * cutoff + samples.countP bad * width := by
  induction samples with
  | nil => simp
  | cons s rest ih =>
    have tail := ih (fun t ht => hwidth t (by simp [ht]))
      (fun t ht => hsmall t (by simp [ht]))
    have widthBound := hwidth s (by simp)
    cases e : bad s with
    | false =>
      have := hsmall s (by simp) e
      simp [e, Nat.succ_mul]
      omega
    | true =>
      simp [e, Nat.succ_mul]
      omega

/-- Finite form of the simultaneous-transcript averaging argument.
Repeated seeds give multiset weights. The live count and every failure
event may depend on the same outcome. Cross multiplication keeps rare
probabilities exact even when a single outcome has substantial weight. -/
theorem exists_common_restriction (samples : List σ) (labels : List ι)
    (live : σ → Nat) (bad : ι → σ → Bool) (width cutoff scale error : Nat)
    (hwidth : ∀ s ∈ samples, live s ≤ width)
    (hbad : ∀ j ∈ labels, samples.countP (bad j) * scale ≤ error)
    (room : samples.length * cutoff * scale + labels.length * error * width <
      (samples.map live).sum * scale) :
    ∃ s ∈ samples, cutoff < live s ∧ ∀ j ∈ labels, bad j s = false := by
  classical
  apply Classical.byContradiction
  intro hnone
  let fails (s : σ) := labels.any (fun j => bad j s)
  have small (s) (hs : s ∈ samples) (he : fails s = false) : live s ≤ cutoff := by
    apply Nat.le_of_not_gt
    intro hlarge
    apply hnone
    refine ⟨s, hs, hlarge, ?_⟩
    intro j hj
    cases eb : bad j s with
    | false => rfl
    | true =>
      have yes : fails s = true := List.any_eq_true.mpr ⟨j, hj, eb⟩
      simp [he] at yes
  have total := Nat.mul_le_mul_right scale (sum_live_le samples live fails width cutoff hwidth small)
  have loss := Nat.mul_le_mul_right width (scaled_union_le samples labels bad scale error hbad)
  change samples.countP fails * scale * width ≤ _ at loss
  rw [Nat.add_mul, Nat.mul_right_comm (samples.countP fails) width scale] at total
  omega

end PnpResearch
