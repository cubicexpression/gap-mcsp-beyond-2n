import PnpResearch.AffineCardinality

namespace PnpResearch.AffineSampleCounts

open scoped Classical

private theorem uniform_cap [DecidableEq α] (xs allowed : List α) (cap : Nat)
    (h : ∀ x∈allowed, xs.count x ≤ cap) :
    xs.countP allowed.contains ≤ allowed.length*cap := by
  induction allowed with
  | nil => simp
  | cons a tail ih =>
    have head := h a (.head _)
    have rest := ih (fun x hx => h x (.tail _ hx))
    have uni (zs : List α) : zs.countP (a::tail).contains ≤ zs.count a + zs.countP tail.contains := by
      induction zs with
      | nil => simp
      | cons z zs ih =>
        by_cases e : z=a <;> by_cases mem : z∈tail <;>
          simp [List.countP_cons,e,mem] at * <;> omega
    have both := uni xs
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- On a list of sampled m-bit words, every one of the reachable patterns
of q independent affine observations has frequency at most 2^(m-q)
times the largest frequency of a raw m-bit pattern. Each observation may
be a parity or a complemented parity. -/
theorem affine_count (col : Fin m → Assignment q) (offset : Assignment q)
    (rank : columnRank col (List.finRange m) = q) (sample : List (Assignment m))
    (D : Nat) (bounded : ∀ x, sample.count x ≤ D) (a : Assignment m) :
    sample.countP (fun x => decide (affineTranscript col (List.finRange m) offset x =
      affineTranscript col (List.finRange m) offset a)) ≤ 2^(m-q) * D := by
  classical
  obtain ⟨fiber,_,size,mem⟩ := affine_fiber_cardinality col _ (List.nodup_finRange m) offset a a
  have obs (x : Assignment m) : (x ∈ fiber) ↔ affineTranscript col (List.finRange m) offset x =
      affineTranscript col (List.finRange m) offset a := by simpa using mem x
  have eq : (fun x => decide (affineTranscript col (List.finRange m) offset x =
      affineTranscript col (List.finRange m) offset a)) = fiber.contains := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [obs]
  rw [eq]
  have bounded' := uniform_cap sample fiber D (fun x _ => bounded x)
  simpa only [size,List.length_finRange,rank] using bounded'

/-- The multiplicative raw-frequency error passes unchanged to a
surjective local affine projection. No joint independence between pieces
is needed. -/
theorem relative_frequency (col : Fin m → Assignment q) (offset : Assignment q)
    (rank : columnRank col (List.finRange m) = q) (sample : List (Assignment m))
    (D den num : Nat) (bounded : ∀ x, sample.count x ≤ D)
    (empirical : 2^m*D*den ≤ sample.length*num) (a : Assignment m) :
    let C := sample.countP (fun x => decide (affineTranscript col (List.finRange m) offset x =
      affineTranscript col (List.finRange m) offset a))
    C*2^q*den ≤ sample.length*num := by
  have cap := affine_count col offset rank sample D bounded a
  have split := (splitColumns_perm col (List.finRange m)).length_eq
  have qm : q ≤ m := by
    change ((splitColumns col (List.finRange m)).1).length = q at rank
    simp only [List.length_finRange,List.length_append] at split
    omega
  apply Nat.le_trans (Nat.mul_le_mul_right den (Nat.mul_le_mul_right (2^q) cap))
  have eq : (2^(m-q)*D)*2^q = 2^m*D := by
    rw [Nat.mul_right_comm,← Nat.pow_add,Nat.sub_add_cancel qm]
  rwa [eq]

end PnpResearch.AffineSampleCounts
