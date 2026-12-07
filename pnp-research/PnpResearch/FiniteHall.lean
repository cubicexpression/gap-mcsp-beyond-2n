import Std

namespace PnpResearch.FiniteHall

/-- Distinct candidate targets in the given right-hand universe. -/
def neighbors (right : List Nat) (edge : Nat → Nat → Bool) (left : List Nat) : List Nat :=
  right.filter fun y => left.any fun x => edge x y

theorem mem_neighbors {right left : List Nat} {edge : Nat → Nat → Bool} {y : Nat} :
    y ∈ neighbors right edge left ↔ y ∈ right ∧ ∃ x ∈ left, edge x y = true := by
  simp [neighbors]

private theorem split_union (right a b : List Nat) (edge : Nat → Nat → Bool) :
    (neighbors right edge (a ++ b)).length = (neighbors right edge a).length +
    (neighbors (right.filter fun y => !(a.any fun x => edge x y)) edge b).length := by
  induction right with
  | nil => rfl
  | cons y ys ih =>
    cases h : a.any (fun x => edge x y) <;> cases k : b.any (fun x => edge x y) <;>
      simp [neighbors, List.any_append, h, k] at * <;> omega

private theorem right_split (right z : List Nat) (edge : Nat → Nat → Bool) (y : Nat) :
    (neighbors right edge z).length =
    ((neighbors right edge z).filter (· == y)).length +
    (neighbors (right.filter (· != y)) edge z).length := by
  induction right with
  | nil => rfl
  | cons v vs ih =>
    by_cases k : v = y
    · subst v; cases h : z.any (fun x => edge x y) <;> simp [neighbors, h] at * <;> omega
    · cases h : z.any (fun x => edge x v) <;> simp [neighbors, h, k] at * <;> omega

/-- A representative for each left vertex, with membership and injection
required only on the given finite list. -/
def Represents (left right : List Nat) (edge : Nat → Nat → Bool) (f : Nat → Nat) : Prop :=
  (∀ x ∈ left, f x ∈ right ∧ edge x (f x) = true) ∧
    ∀ x ∈ left, ∀ z ∈ left, f x = f z → x = z

/-- Finite Hall's marriage theorem. Split off a proper tight set if one
exists. Otherwise one neighbor can be reserved for the first vertex. -/
theorem matching (left right : List Nat) (edge : Nat → Nat → Bool)
    (distinct : left.Nodup) (targets : right.Nodup)
    (hall : ∀ z : List Nat, z.Nodup → z ⊆ left → z.length ≤ (neighbors right edge z).length) :
    ∃ f, Represents left right edge f := by
  induction width : left.length using Nat.strongRecOn generalizing left right with
  | ind n ih =>
    cases left with
    | nil => exact ⟨fun _ => 0, by simp [Represents]⟩
    | cons a as =>
      let full := a :: as
      have ih' (l r : List Nat) (sm : l.length < full.length)
          (hl : l.Nodup) (hr : r.Nodup)
          (h : ∀ z : List Nat, z.Nodup → z ⊆ l → z.length ≤ (neighbors r edge z).length) :
          ∃ f, Represents l r edge f :=
        ih l.length (width ▸ sm) l r hl hr h rfl
      by_cases tight : ∃ u : List Nat, u.Nodup ∧ u ⊆ full ∧ 0 < u.length ∧
          u.length < full.length ∧ u.length = (neighbors right edge u).length
      · obtain ⟨u, hu, sub, nonempty, small, eq⟩ := tight
        let remL := full.filter fun x => decide (x ∉ u)
        let remR := right.filter fun y => !(u.any fun x => edge x y)
        obtain ⟨f, hf, injf⟩ := ih' u right small hu targets
          (fun z hz subz => hall z hz (List.Subset.trans subz sub))
        have smaller : remL.length < full.length := by
          have ⟨x, hx⟩ := List.length_pos_iff_exists_mem.mp nonempty
          exact List.length_filter_lt_length_iff_exists.mpr ⟨x, sub hx, by simp [hx]⟩
        obtain ⟨g, hg, injg⟩ := ih' remL remR smaller (distinct.filter _) (targets.filter _) (by
          intro z hz subz
          have separate : ∀ x ∈ u, ∀ y ∈ z, x ≠ y := by
            intro x hx y hy e
            have ny : y ∉ u := by simpa [remL] using (List.mem_filter.mp (subz hy)).2
            exact ny (e ▸ hx)
          have comb := hall (u ++ z) (List.nodup_append.mpr ⟨hu, hz, separate⟩)
            (List.append_subset.mpr ⟨sub, fun _ h => (List.mem_filter.mp (subz h)).1⟩)
          rw [List.length_append, split_union] at comb
          change z.length ≤ (neighbors (right.filter _) edge z).length
          omega)
        let pick (x : Nat) := if x ∈ u then f x else g x
        have rest {x} (hx : x ∈ full) (hn : x ∉ u) : x ∈ remL := by simp [remL, hx, hn]
        have disjoint {x y} (hx : x ∈ u) (hy : y ∈ remL) : f x ≠ g y := by
          intro e
          have no := (List.mem_filter.mp (hg y hy).1).2
          have yes : u.any (fun i => edge i (g y)) = true :=
            List.any_eq_true.mpr ⟨x, hx, e ▸ (hf x hx).2⟩
          simp [yes] at no
        refine ⟨pick, ?_, ?_⟩
        · intro x hx
          by_cases h : x ∈ u
          · simpa [pick, h] using hf x h
          · obtain ⟨inside, hit⟩ := hg x (rest hx h)
            simpa [pick, h] using And.intro (List.mem_filter.mp inside).1 hit
        · intro x hx y hy e
          by_cases h : x ∈ u <;> by_cases k : y ∈ u <;> simp [pick, h, k] at e
          · exact injf _ h _ k e
          · exact False.elim (disjoint h (rest hy k) e)
          · exact False.elim (disjoint k (rest hx h) e.symm)
          · exact injg _ (rest hx h) _ (rest hy k) e
      · have h1 := hall [a] (by simp) (by simp)
        obtain ⟨y, hy⟩ := List.length_pos_iff_exists_mem.mp (show 0 < (neighbors right edge [a]).length by
          change 1 ≤ (neighbors right edge [a]).length at h1
          omega)
        have ⟨hyR, hya⟩ := mem_neighbors.mp hy
        have ay : edge a y = true := by simpa using hya
        let r := right.filter (· != y)
        obtain ⟨g, hg, inj⟩ := ih' as r (by simp [full]) distinct.tail (targets.filter _) (by
          intro z hz subz
          by_cases empty : z = []
          · simp [empty]
          have sub : z ⊆ full := fun _ h => List.mem_cons_of_mem _ (subz h)
          have sm : z.length < full.length := by
            have h := hz.length_le_of_subset subz
            simp [full]; omega
          have lt : z.length < (neighbors right edge z).length :=
            Nat.lt_of_le_of_ne (hall z hz sub) (fun e => tight
              ⟨z, hz, sub, List.length_pos_iff.mpr empty, sm, e⟩)
          have cut := right_split right z edge y
          have one : ((neighbors right edge z).filter (· == y)).length ≤ [y].length := by
            apply List.Nodup.length_le_of_subset ((targets.filter _).filter _)
            intro k hk
            simpa using (List.mem_filter.mp hk).2
          change z.length ≤ (neighbors (right.filter (· != y)) edge z).length
          simp only [List.length_singleton] at one
          omega)
        let pick (x : Nat) := if x = a then y else g x
        have avoid {x} (hx : x ∈ as) : g x ≠ y := by
          simpa [r] using (List.mem_filter.mp (hg x hx).1).2
        have other {x} (h : x ∈ as) : x ≠ a := fun e => (List.nodup_cons.mp distinct).1 (e ▸ h)
        refine ⟨pick, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with e | k
          · subst x; simpa [pick] using And.intro hyR ay
          · obtain ⟨inside, hit⟩ := hg _ k
            simpa [pick, other k] using And.intro (List.mem_filter.mp inside).1 hit
        · intro x hx v hv e
          rcases List.mem_cons.mp hx with ex | k <;> rcases List.mem_cons.mp hv with ev | l
          · exact ex.trans ev.symm
          · subst x; simp [pick, other l] at e; exact False.elim (avoid l e.symm)
          · subst v; simp [pick, other k] at e; exact False.elim (avoid k e)
          · exact inj _ k _ l (by simpa [pick, other k, other l] using e)

end PnpResearch.FiniteHall
