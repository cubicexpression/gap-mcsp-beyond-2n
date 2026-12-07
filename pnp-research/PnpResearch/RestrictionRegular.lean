import PnpResearch.RestrictionIteration

namespace PnpResearch.RestrictionIteration

/-- Each row of a physical restriction is fixed to a bit, or left live. -/
abbrev RowRestriction (w : Nat) := Fin w → Option Bool

def fillRound {w : Nat} (r : RowRestriction w) (x : Assignment w) : Assignment w :=
  fun j => (r j).getD (x j)

/-- The mask pins exactly the coordinates on which a nonempty donor list agrees. -/
def unanimityMask {w : Nat} (first : Assignment w) (rest : List (Assignment w)) :
    RowRestriction w := fun i =>
  if rest.all (fun x => x i == first i) then some (first i) else none

theorem unanimityMask_donor {w : Nat} (first : Assignment w) (rest : List (Assignment w))
    (donor : Assignment w) (mem : donor ∈ first :: rest) :
    fillRound (unanimityMask first rest) donor = donor := by
  funext i
  simp only [fillRound, unanimityMask]
  split
  next h =>
    have agree : ∀ x ∈ rest, x i = first i := by simpa using h
    rcases List.mem_cons.mp mem with rfl | hmem
    · rfl
    · exact (agree donor hmem).symm
  next => rfl

/-- Every live coordinate has a donor for each requested bit. -/
theorem unanimityMask_free_iff {w : Nat} (first : Assignment w) (rest : List (Assignment w))
    (i : Fin w) : unanimityMask first rest i = none ↔
    ∀ b : Bool, ∃ donor ∈ first :: rest, donor i = b := by
  constructor
  · intro free b
    have mismatch : (rest.all fun x => x i == first i) = false := by
      cases h : rest.all (fun x => x i == first i) <;> simp_all [unanimityMask]
    obtain ⟨x, hx, ne⟩ := List.all_eq_false.mp mismatch
    by_cases h : first i = b
    · exact ⟨first, List.mem_cons_self, h⟩
    · refine ⟨x, List.mem_cons_of_mem _ hx, ?_⟩
      cases e : first i <;> cases b <;> cases f : x i <;> simp_all
  · intro both
    cases e : unanimityMask first rest i with
    | none => rfl
    | some b =>
      obtain ⟨donor, hmem, opposite⟩ := both (!b)
      have h := congrFun (unanimityMask_donor first rest donor hmem) i
      simp [fillRound, e, opposite] at h

/-- Histories are newest first. An earlier fixed value takes priority. -/
def firstFixed {w : Nat} (row : σ → RowRestriction w) : List σ → RowRestriction w
  | [], _ => none
  | r :: old, i => match firstFixed row old i with
    | some b => some b
    | none => row r i

def freeRows {w : Nat} (row : σ → RowRestriction w) (h : List σ) : List (Fin w) :=
  (List.finRange w).filter fun i => (firstFixed row h i).isNone

theorem freeRows_nodup {w : Nat} (row : σ → RowRestriction w) (h : List σ) :
    (freeRows row h).Nodup := (List.nodup_finRange w).filter _

def fixedRows {w : Nat} (row : σ → RowRestriction w) (h : List σ) : Assignment w :=
  fun i => (firstFixed row h i).getD false

/-- Independent-round iteration uses exactly the physical face described
by its free rows and first assigned values, for every possible filler. -/
theorem fillAt_eq_fillRows {w : Nat} (row : σ → RowRestriction w) (h : List σ) (x : Assignment w) :
    fillAt (fun r => fillRound (row r)) h x = fillRows (freeRows row h) (fixedRows row h) x := by
  have point (hist : List σ) (z : Assignment w) (i : Fin w) :
      fillAt (fun r => fillRound (row r)) hist z i = (firstFixed row hist i).getD (z i) := by
    induction hist generalizing z with
    | nil => rfl
    | cons r old ih =>
      simp only [fillAt, ih, firstFixed, fillRound]
      cases firstFixed row old i <;> rfl
  funext i
  rw [point]
  cases eq : firstFixed row h i <;> simp [fillRows, freeRows, fixedRows, eq]

private theorem firstFixed_isNone {w : Nat} (row : σ → RowRestriction w) (h : List σ) (i : Fin w) :
    (firstFixed row h i).isNone = h.all (fun r => (row r i).isNone) := by
  induction h with
  | nil => rfl
  | cons r old ih =>
    simp only [firstFixed,List.all_cons,← ih]
    cases firstFixed row old i <;> simp

theorem weighted_count (xs : List α) (p : α → Bool) (z : Nat) :
    (xs.map (fun x => if p x then z else 0)).sum = xs.countP p * z := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases eq : p x <;> simp [eq, ih, Nat.succ_mul, Nat.add_comm]

theorem count_surviving_histories (rounds : List σ) (steps : Nat) (live : σ → Bool) :
    (histories rounds steps).countP (fun h => h.all live) = (rounds.countP live)^steps := by
  induction steps with
  | zero => simp [histories]
  | succ steps ih =>
    have step (h : List σ) :
        ((rounds.map (fun r => r :: h)).countP (fun a => a.all live)) =
        (if h.all live then rounds.countP live else 0) := by
      cases eq : h.all live <;> simp [List.countP_map, Function.comp_def, eq]
    simp only [histories,List.countP_flatMap, Function.comp_def]
    rw [List.map_congr_left (fun h _ => step h), weighted_count, ih, Nat.pow_succ]

theorem swap_counts (xs : List α) (ys : List β) (hit : α → β → Bool) :
    (xs.map fun x => ys.countP (hit x)).sum =
      (ys.map fun y => xs.countP (fun x => hit x y)).sum := by
  induction xs with
  | nil => simp [List.map_const', List.sum_replicate_nat]
  | cons x xs ih =>
    have insert (zs : List β) : zs.countP (hit x) +
        (zs.map fun y => xs.countP (fun a => hit a y)).sum =
        (zs.map fun y => (x::xs).countP (fun a => hit a y)).sum := by
      induction zs with
      | nil => simp
      | cons y ys rest =>
        simp only [List.countP_cons, List.map_cons, List.sum_cons] at rest ⊢
        omega
    simpa only [List.map_cons, List.sum_cons, ih] using insert ys

private theorem sum_scaled (xs : List α) (f : α → Nat) (den out : Nat)
    (h : ∀ x ∈ xs, f x * den = out) : (xs.map f).sum * den = xs.length * out := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.succ_mul]
    rw [h x (by simp), ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), Nat.add_comm]

/-- If each row survives one round with probability num/den, its expected
contribution after `steps` independent rounds is (num/den)^steps. The
identity also permits dependence between different rows in the same round. -/
theorem sum_freeRows_histories {w : Nat} (rounds : List σ) (row : σ → RowRestriction w)
    (steps num den : Nat)
    (regular : ∀ i, rounds.countP (fun r => (row r i).isNone) * den = rounds.length * num) :
    ((histories rounds steps).map (fun h => (freeRows row h).length)).sum * den^steps =
      (histories rounds steps).length * (w * num^steps) := by
  have per (i : Fin w) :
      (histories rounds steps).countP (fun h => (firstFixed row h i).isNone) * den^steps =
      (rounds.length * num)^steps := by
    simp only [firstFixed_isNone, count_surviving_histories, ← Nat.mul_pow, regular]
  simp only [freeRows, ← List.countP_eq_length_filter]
  rw [swap_counts, sum_scaled _ _ _ _ (fun i _ => per i), List.length_finRange,
    length_histories, Nat.mul_pow]
  ac_rfl

end PnpResearch.RestrictionIteration
