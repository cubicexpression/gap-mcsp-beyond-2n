import Std

namespace PnpResearch.SixBitFiber

abbrev Point := BitVec 6

/-- Three distinct points x,a,b span the affine plane with fourth point x XOR a XOR b. -/
def NoPlaneAt (S : List Point) (x : Point) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, x ≠ a → x ≠ b → a ≠ b → x ^^^ a ^^^ b ∉ S

/-- With low points listed first, this enumerates one difference per
unordered pair incident to a low point. -/
def differences : List Point → List Point → List Point
  | [], _ => []
  | x :: xs, ys => (xs ++ ys).map (x ^^^ ·) ++ differences xs ys

private theorem difference_endpoints {xs ys : List Point} (hd : (xs ++ ys).Nodup)
    {v : Point} (hv : v ∈ differences xs ys) :
    ∃ a ∈ xs ++ ys, ∃ b ∈ xs ++ ys, a ≠ b ∧ a ^^^ b = v := by
  induction xs with
  | nil => simp [differences] at hv
  | cons x xs ih =>
    have ⟨hn, ht⟩ := List.nodup_cons.mp hd
    rcases List.mem_append.mp hv with h | h
    · obtain ⟨b, hb, hv⟩ := List.mem_map.mp h
      exact ⟨x, by simp, b, List.mem_cons_of_mem _ hb, fun e => hn (e ▸ hb), hv⟩
    · obtain ⟨a, ha, b, hb, hab, he⟩ := ih ht h
      exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hab, he⟩

private theorem differences_nodup {S xs ys : List Point} (hd : (xs ++ ys).Nodup)
    (inside : xs ++ ys ⊆ S) (low : ∀ x ∈ xs, NoPlaneAt S x) :
    (differences xs ys).Nodup := by
  induction xs with
  | nil => simp [differences]
  | cons x xs ih =>
    have ⟨hn, ht⟩ := List.nodup_cons.mp hd
    have sub : xs ++ ys ⊆ S := fun _ h => inside (List.mem_cons_of_mem _ h)
    apply List.nodup_append.mpr
    refine ⟨List.Pairwise.map _ (fun a b hab e => hab ((BitVec.xor_right_inj x).mp e)) ht,
      ih ht sub (fun a ha => low a (.tail _ ha)), ?_⟩
    intro u hu v hv same
    obtain ⟨z, hz, hzu⟩ := List.mem_map.mp hu
    obtain ⟨a, ha, b, hb, hab, habv⟩ := difference_endpoints ht hv
    have hxa : x ≠ a := fun e => hn (e ▸ ha)
    have hxb : x ≠ b := fun e => hn (e ▸ hb)
    have fourth : x ^^^ a ^^^ b = z := by
      have h : x ^^^ z = a ^^^ b := hzu.trans (same.trans habv.symm)
      rw [BitVec.xor_assoc, ← h, ← BitVec.xor_assoc, BitVec.xor_self]
      simp
    exact low x (.head _) a (sub ha) b (sub hb) hxa hxb hab (fourth ▸ sub hz)

private def allPoints : List Point := (List.finRange 64).map BitVec.ofFin

private theorem mem_universe (x : Point) : x ∈ allPoints :=
  List.mem_map.mpr ⟨x.toFin, List.mem_finRange _, rfl⟩

/-- The 63 possible nonzero differences bound all pairs touching a point
through which the fiber contains no affine plane. -/
theorem difference_capacity {xs ys : List Point} (hd : (xs ++ ys).Nodup)
    (low : ∀ x ∈ xs, NoPlaneAt (xs ++ ys) x) : (differences xs ys).length ≤ 63 := by
  have dup := differences_nodup hd (fun _ h => h) low
  have sub : differences xs ys ⊆ allPoints.erase 0 := by
    intro v hv
    obtain ⟨a, _, b, _, hab, he⟩ := difference_endpoints hd hv
    have hn : v ≠ 0 := by
      intro h
      have : a ^^^ b = b ^^^ b := by simp [he, h]
      exact hab ((BitVec.xor_left_inj b).mp this)
    exact (List.mem_erase_of_ne hn).mpr (mem_universe v)
  exact dup.length_le_of_subset sub

private theorem twice_pair_count (xs ys : List Point) :
    2*(differences xs ys).length + xs.length = xs.length*(2*ys.length + xs.length) := by
  induction xs with
  | nil => simp [differences]
  | cons x xs ih => simp [differences]; grind

/-- Integer Kraft bound. Each low point is charged 1/11 and every other
point 1/128. For a nonsingleton fiber, these dominate the weights
2^(-7j/2) at affine dimensions j = 1 and j ≥ 2 respectively. -/
theorem kraft_bound {xs ys : List Point} (hd : (xs ++ ys).Nodup)
    (low : ∀ x ∈ xs, NoPlaneAt (xs ++ ys) x) :
    128*xs.length + 11*ys.length ≤ 1408 := by
  have universeBound := hd.length_le_of_subset (l₂ := allPoints) (fun v _ => mem_universe v)
  have U : allPoints.length = 64 := by decide
  simp only [List.length_append, U] at universeBound
  have cap := difference_capacity hd low
  have eqn := twice_pair_count xs ys
  have table : ∀ l h : Fin 65, l.val + h.val ≤ 64 →
      l.val*(2*h.val + l.val) ≤ 126 + l.val → 128*l.val + 11*h.val ≤ 1408 := by
    decide
  exact table ⟨xs.length, by omega⟩ ⟨ys.length, by omega⟩ universeBound (by
    change xs.length*(2*ys.length + xs.length) ≤ 126 + xs.length
    omega)

end PnpResearch.SixBitFiber
