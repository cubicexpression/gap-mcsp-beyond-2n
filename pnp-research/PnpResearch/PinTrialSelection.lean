import PnpResearch.PhysicalPinSavings

namespace PnpResearch.PinTrialSelection

open PhysicalPinCredit PhysicalPinSavings

/-- One entry for each pair of distinct positions. -/
def pairs : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x,y)) ++ pairs xs

private theorem endpoints [DecidableEq α] {xs : List α} (hd : xs.Nodup) {z : α × α}
    (h : z ∈ pairs xs) : z.1 ∈ xs ∧ z.2 ∈ xs ∧ z.1 ≠ z.2 := by
  induction xs with
  | nil => simp [pairs] at h
  | cons x xs ih =>
    obtain ⟨notin,tail⟩ := List.nodup_cons.mp hd
    rcases List.mem_append.mp h with left | right
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp left
      exact ⟨.head _,.tail _ hy,fun (e : x=y) => notin (e ▸ hy)⟩
    · obtain ⟨a,b,ab⟩ := ih tail right; exact ⟨.tail _ a,.tail _ b,ab⟩

private theorem twice_pair_count (xs : List α) (f : α → Bool) :
    2*(pairs xs).countP (fun z => f z.1 && f z.2) + xs.countP f = (xs.countP f)^2 := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    cases e : f x <;> simp [pairs,e,List.countP_map,Function.comp_def] <;> grind

private theorem twice_length (xs : List α) : 2*(pairs xs).length + xs.length = xs.length^2 := by
  simpa using twice_pair_count xs (fun _ => true)

private theorem total_bound (xs : List α) (f : α → Nat) {c : Nat}
    (bound : ∀ x ∈ xs, f x ≤ c) : total xs f ≤ xs.length*c := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have head := bound x (.head _)
    have tail := ih (fun y hy => bound y (.tail _ hy))
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    change f x + total xs f ≤ _
    omega

private theorem tail_cost (trials : List α) (p : α → Bool) (cost : α → Nat) {c : Nat}
    (costly : ∀ z ∈ trials, p z = true → c ≤ cost z) :
    trials.countP p * c ≤ total trials cost := by
  induction trials with
  | nil => simp [total]
  | cons z zs ih =>
    have tail := ih (fun y hy => costly y (.tail _ hy))
    have head := costly z (.head _)
    cases e : p z <;> simp [total,e,Nat.add_mul] at * <;> omega

/-- Finite empirical upper tail. Distinct rows in a mask need only a
common upper bound on their simultaneous pin count across trials. -/
theorem heavy_trial_bound (trials : List Mask) (m h pairCap : Nat)
    (joint : ∀ i j, i < m → j < m → i ≠ j →
      trials.countP (fun z => pinned z i && pinned z j) ≤ pairCap) :
    trials.countP (fun z => decide (h ≤ (List.range m).countP (pinned z))) * (h*(h-1)) ≤
      m*(m-1)*pairCap := by
  let rows := List.range m
  let ps := pairs rows
  let both (z : Mask) (v : Nat × Nat) := pinned z v.1 && pinned z v.2
  have swap := swap_counts trials ps both
  have cap := total_bound ps (fun v => trials.countP (fun z => both z v)) (c:=pairCap) (by
    intro v hv
    have ⟨a,b,ab⟩ := endpoints (List.nodup_range (n:=m)) hv
    exact joint v.1 v.2 (List.mem_range.mp a) (List.mem_range.mp b) ab)
  have scale (zs : List Mask) : total zs (fun z => 2*ps.countP (both z)) =
      2*total zs (fun z => ps.countP (both z)) := by
    induction zs with
    | nil => rfl
    | cons z zs ih => simp only [total,List.map_cons,List.sum_cons] at *; omega
  have lower := tail_cost trials (fun z => decide (h ≤ rows.countP (pinned z)))
    (fun z => 2*ps.countP (both z)) (c:=h*(h-1)) (by
      intro z _ step
      have threshold := of_decide_eq_true step
      have tally := twice_pair_count rows (pinned z)
      have hm := Nat.mul_le_mul threshold (Nat.sub_le_sub_right threshold 1)
      change _ ≤ 2*(pairs rows).countP (fun v => pinned z v.1 && pinned z v.2)
      cases e : rows.countP (pinned z) with
      | zero => simp [e] at hm; omega
      | succ n => simp [e,Nat.pow_two] at *; grind)
  rw [scale,swap] at lower
  have length := twice_length rows
  change 2*ps.length + rows.length = rows.length^2 at length
  have len : rows.length = m := List.length_range
  rw [len] at length
  have actual : 2*ps.length = m*(m-1) := by cases m <;> simp_all [Nat.pow_two] <;> grind
  calc
    _ ≤ 2*total ps (fun v => trials.countP (fun z => both z v)) := lower
    _ ≤ 2*(ps.length*pairCap) := Nat.mul_le_mul_left 2 cap
    _ = _ := by rw [← Nat.mul_assoc,actual]

/-- Select one actual wide trial with an improved size/width ratio.
Multiplying by positive common denominators puts arbitrary rational drops
in these units. A bad trial may contribute its entire parent gate budget. -/
theorem ratio_witness (trials : List α) (width size : α → Nat) (M S D B : Nat)
    (subwidth : ∀ z ∈ trials, width z ≤ M)
    (credit : D*M*total trials size + B*M*total trials width +
        D*S*M*(trials.countP (fun z => decide (2*width z < M))) < D*S*total trials width) :
    ∃ z ∈ trials, M ≤ 2*width z ∧ D*M*size z + B*M*width z < D*S*width z := by
  apply Classical.byContradiction
  intro no
  suffices le : D*S*total trials width ≤ D*M*total trials size + B*M*total trials width +
      D*S*M*trials.countP (fun z => decide (2*width z < M)) by omega
  clear credit
  induction trials with
  | nil => simp [total]
  | cons z zs ih =>
    have tail := ih (fun y hy => subwidth y (.tail _ hy))
      (fun ⟨y,hy,hp⟩ => no ⟨y,.tail _ hy,hp⟩)
    have sizeBound := Nat.mul_le_mul_left (D*S) (subwidth z (.head _))
    by_cases bad : 2*width z < M
    · simp [total,bad,Nat.mul_add] at *; omega
    · have h : D*S*width z ≤ D*M*size z+B*M*width z := Nat.le_of_not_gt
        (fun h => no ⟨z,.head _,by omega,h⟩)
      simp [total,bad,Nat.mul_add] at *; omega

end PnpResearch.PinTrialSelection
