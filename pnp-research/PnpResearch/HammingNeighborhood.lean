import PnpResearch.Circuits

/-! Hamming neighborhoods of arbitrary languages of binary words. A catalog
with repetitions suffices for the circuit bound, so each edit slot may
specify a wire or leave the word alone. -/
namespace PnpResearch.HammingNeighborhood

/-- Number of input coordinates on which the two words disagree. -/
def distance (x y : Assignment w) : Nat :=
  ((List.finRange w).filter (fun i => x i != y i)).length

/-- The observed word differs in at most `radius` coordinates from some
word satisfying `P`. -/
def Within (radius : Nat) (P : Assignment w → Prop) (x : Assignment w) : Prop :=
  ∃ y, P y ∧ distance x y ≤ radius

theorem within_self {P : Assignment w → Prop} {x : Assignment w}
    (radius : Nat) (hx : P x) : Within radius P x :=
  ⟨x, hx, by
    have empty : (List.finRange w).filter (fun i => x i != x i) = [] :=
      List.filter_eq_nil_iff.mpr (by simp)
    rw [distance, empty]
    exact Nat.zero_le radius⟩

private def edits (w : Nat) : Nat → List (List (Fin w))
  | 0 => [[]]
  | r+1 =>
    let rest := edits w r
    rest ++ (List.finRange w).flatMap (fun i => rest.map (i :: ·))

private theorem mem_edits (is : List (Fin w)) (r : Nat) (h : is.length ≤ r) :
    is ∈ edits w r := by
  induction r generalizing is with
  | zero => simp_all [edits]
  | succ r ih =>
    cases is with
    | nil => exact List.mem_append_left _ (ih [] (Nat.zero_le _))
    | cons i is =>
      exact List.mem_append_right _ (List.mem_flatMap_of_mem (List.mem_finRange i)
        (List.mem_map_of_mem (ih is (Nat.le_of_succ_le_succ h)) (f := (i :: ·))))

private theorem edits_length (w r : Nat) : (edits w r).length = (w+1)^r := by
  induction r with
  | zero => simp [edits]
  | succ r ih =>
    simp [edits, List.length_flatMap, List.map_const', List.sum_replicate_nat,
      ih, Nat.pow_succ, Nat.mul_comm]
    rw [Nat.succ_mul, Nat.add_comm]

private def changeAt (y : Assignment w) (is : List (Fin w)) : Assignment w :=
  fun i => if i ∈ is then !y i else y i

/-- A catalog for the radius-r Hamming neighborhood of a list of centers. -/
def catalog (centers : List (Assignment w)) (radius : Nat) : List (Assignment w) :=
  centers.flatMap (fun y => (edits w radius).map (changeAt y))

theorem mem_catalog {P : Assignment w → Prop} {centers : List (Assignment w)}
    {radius : Nat} {x : Assignment w} (cover : ∀ y, P y → y ∈ centers)
    (hx : Within radius P x) : x ∈ catalog centers radius := by
  obtain ⟨y, hy, dist⟩ := hx
  let is := (List.finRange w).filter (fun i => x i != y i)
  refine List.mem_flatMap_of_mem (cover y hy) (List.mem_map.mpr ⟨is, mem_edits is radius dist, ?_⟩)
  funext i
  cases h : x i <;> cases j : y i <;> simp [changeAt, is, h, j]

theorem catalog_length (centers : List (Assignment w)) (radius : Nat) :
    (catalog centers radius).length = centers.length * (w+1)^radius := by
  simp [catalog, List.length_flatMap, List.map_const', List.sum_replicate_nat,
    edits_length]

end PnpResearch.HammingNeighborhood
