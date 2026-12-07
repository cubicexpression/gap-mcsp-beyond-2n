import Std

namespace PnpResearch.RestrictionTail

private def total (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

private theorem total_add (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x+g x) + total xs (fun i => f i+g i) = (f x+total xs f) + (g x+total xs g)
    rw [ih]
    omega

private theorem total_mul (xs : List α) (c : Nat) (f : α → Nat) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change c*f x + total xs (fun i => c*f i) = c*(f x + total xs f)
    rw [ih, Nat.mul_add]

private theorem total_mono (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem total_swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [total,List.map_const', List.sum_replicate_nat]
  | cons x xs ih =>
    change total ys (f x) + _ = total ys (fun y => f x y + _)
    change total ys (f x) + total xs (fun z => total ys (f z)) =
      total ys (fun y => f x y + total xs (fun z => f z y))
    rw [total_add, ih]

/-- Ordered samples without replacement among block indices. -/
private def picks [DecidableEq α] (xs : List α) : Nat → List (List α)
  | 0 => [[]]
  | k+1 => xs.flatMap (fun x => (picks (xs.erase x) k).map (x :: ·))

private theorem picks_spec [DecidableEq α] {xs : List α} (nd : xs.Nodup) {k} {u : List α}
    (hu : u ∈ picks xs k) : u.Nodup ∧ u ⊆ xs ∧ u.length = k := by
  induction k generalizing xs u with
  | zero =>
    have eq : u = [] := by simpa [picks] using hu
    simp [eq]
  | succ k ih =>
    obtain ⟨x,hx,hh⟩ := List.mem_flatMap.mp hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hh
    obtain ⟨nv,sub,len⟩ := ih (nd.erase x) hv
    exact ⟨List.nodup_cons.mpr ⟨fun hm => nd.not_mem_erase (sub hm),nv⟩,
      List.cons_subset.mpr ⟨hx,fun _ h => List.mem_of_mem_erase (sub h)⟩,by simp [len]⟩

private theorem picks_length [DecidableEq α] (xs : List α) (k : Nat) :
    (picks xs k).length ≤ xs.length^k := by
  induction k generalizing xs with
  | zero => simp [picks]
  | succ k ih =>
    have count (x : α) : (picks (xs.erase x) k).length ≤ xs.length^k :=
      Nat.le_trans (ih _) (Nat.pow_le_pow_left (List.length_erase_le ..) _)
    have le := total_mono xs (fun x => (picks (xs.erase x) k).length)
      (fun _ => xs.length^k) (fun x _ => count x)
    simpa [total, picks, List.length_flatMap, List.map_const', List.sum_replicate_nat,
      Nat.pow_succ, Nat.mul_comm] using le

private def volume [DecidableEq α] (xs : List α) (r : Nat) (f : α → Nat) :=
  total (picks xs r) (fun u => (u.map f).prod)

private theorem volume_next [DecidableEq α] (xs : List α) (r : Nat) (f : α → Nat) :
    volume xs (r+1) f = total xs (fun x => f x * volume (xs.erase x) r f) := by
  unfold volume
  generalize xs = pool
  rw [picks]
  have expand (ys : List α) :
      total (ys.flatMap fun x => (picks (pool.erase x) r).map (x :: ·)) (fun u => (u.map f).prod) =
      total ys (fun x => f x * total (picks (pool.erase x) r) (fun u => (u.map f).prod)) := by
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      simp only [total, List.flatMap_cons, List.map_append, List.sum_append_nat, List.map_cons,
        List.sum_cons, List.map_map, Function.comp_def, List.prod_cons] at ih ⊢
      rw [ih]
      exact congrArg (· + _) (total_mul (picks (pool.erase x) r) (f x) (fun u => (u.map f).prod))
  exact expand pool

/-- If total mass exceeds T+rB, even after deleting the rows previously
chosen each stage has at least T units left to extend an ordered tuple. -/
private theorem large_volume [DecidableEq α] (xs : List α) (r B T : Nat) (f : α → Nat)
    (cap : ∀ i ∈ xs, f i ≤ B) (big : T+r*B ≤ total xs f) :
    T^r ≤ volume xs r f := by
  induction r generalizing xs with
  | zero => simp [volume,picks,total]
  | succ r ih =>
    have next (i) (hi : i ∈ xs) : T^r ≤ volume (xs.erase i) r f := by
      have eq := ((List.perm_cons_erase hi).map f).sum_nat
      change total xs f = f i + total (xs.erase i) f at eq
      exact ih _ (fun j hj => cap j (List.mem_of_mem_erase hj)) (by
        have := cap i hi
        rw [Nat.succ_mul] at big
        omega)
    rw [volume_next, Nat.pow_succ]
    calc
      T^r*T ≤ T^r * total xs f := Nat.mul_le_mul_left _ (by omega)
      _ = total xs (fun i => T^r * f i) := (total_mul ..).symm
      _ ≤ _ := total_mono xs _ _ (fun i hi => by
        rw [Nat.mul_comm (f i)]
        exact Nat.mul_le_mul_right _ (next i hi))

private theorem total_markov (samples : List σ) (bad : σ → Bool) (cost : σ → Nat) (T : Nat)
    (expensive : ∀ s ∈ samples, bad s = true → T ≤ cost s) :
    samples.countP bad * T ≤ total samples cost := by
  induction samples with
  | nil => simp [total]
  | cons s ss ih =>
    have tail := ih (fun a ha => expensive a (List.mem_cons_of_mem _ ha))
    cases h : bad s with
    | false =>
      simp [h, total] at tail ⊢
      omega
    | true =>
      have one := expensive s (by simp) h
      simp [h, total, Nat.succ_mul] at tail ⊢
      omega

/-- A bounded-independence upper tail for integer-valued block sizes.
For every ordered tuple of r distinct blocks, its product mean need only
be bounded by a^r. Independence of these blocks and individual means at
most a imply this condition. The returned failure fraction is at most 2⁻ʳ. -/
theorem block_sum_tail [DecidableEq α] (samples : List σ) (blocks : List α)
    (value : σ → α → Nat) (r B a : Nat) (nd : blocks.Nodup)
    (bounded : ∀ s ∈ samples, ∀ i ∈ blocks, value s i ≤ B)
    (moment : ∀ u : List α, u.Nodup → u ⊆ blocks → u.length = r →
      (samples.map (fun s => (u.map (value s)).prod)).sum ≤ samples.length * a^r) :
    samples.countP (fun s => decide (2*(blocks.length*a+1)+r*B ≤ (blocks.map (value s)).sum)) *
      2^r ≤ samples.length := by
  let M := blocks.length*a+1
  let bad (s : σ) := decide (2*M+r*B ≤ total blocks (value s))
  have lower := total_markov samples bad (fun s => volume blocks r (value s)) ((2*M)^r)
    (fun s hs hb => large_volume blocks r B (2*M) (value s) (bounded s hs) (of_decide_eq_true hb))
  have upper : total samples (fun s => volume blocks r (value s)) ≤ samples.length * M^r := by
    unfold volume
    rw [total_swap]
    have bound := total_mono (picks blocks r) _ (fun _ => samples.length*a^r) (by
      intro u hu
      obtain ⟨hd,hs,hl⟩ := picks_spec nd hu
      exact moment u hd hs hl)
    apply Nat.le_trans bound
    simp only [total,List.map_const',List.sum_replicate_nat]
    calc
      (picks blocks r).length*(samples.length*a^r) ≤ blocks.length^r*(samples.length*a^r) :=
        Nat.mul_le_mul_right _ (picks_length blocks r)
      _ = samples.length*(blocks.length*a)^r := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [M]; omega) _)
  have both := Nat.le_trans lower upper
  rw [Nat.mul_pow, ← Nat.mul_assoc] at both
  exact Nat.le_of_mul_le_mul_right both (Nat.pow_pos (by dsimp [M]; omega))

end PnpResearch.RestrictionTail
