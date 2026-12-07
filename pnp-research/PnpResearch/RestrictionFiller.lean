import PnpResearch.RestrictionTree

namespace PnpResearch

/-- A cylinder fixes the indicated row values in a sampled filling. -/
def matchesPins {m : Nat} (pins : List (Fin m × Bool)) (x : Assignment m) : Bool :=
  pins.all fun pin => x pin.1 == pin.2

/-- Two finite multisets have the same marginals on every set of at most
`k` distinct coordinates. Counts are normalized by cross multiplication. -/
def MarginalsAgree {m : Nat} (k : Nat) (xs ys : List (Assignment m)) : Prop :=
  ∀ pins : List (Fin m × Bool), (pins.map Prod.fst).Nodup → pins.length ≤ k →
    xs.countP (matchesPins pins) * ys.length = ys.countP (matchesPins pins) * xs.length

private theorem matchesPins_iff {m : Nat} (pins : List (Fin m × Bool)) (x : Assignment m) :
    matchesPins pins x = true ↔ ∀ pin ∈ pins, x pin.1 = pin.2 := by
  simp [matchesPins]

/-- Contradictory paths have zero mass under both distributions. For a
consistent path, its cylinder can be specified by one value per distinct row. -/
private theorem agree_repeated_pins {m k : Nat} {xs ys : List (Assignment m)}
    (h : MarginalsAgree k xs ys) (pins : List (Fin m × Bool)) (hlen : pins.length ≤ k) :
    xs.countP (matchesPins pins) * ys.length = ys.countP (matchesPins pins) * xs.length := by
  classical
  by_cases inhabited : ∃ z : Assignment m, matchesPins pins z = true
  · obtain ⟨z, hz⟩ := inhabited
    let rows := (List.finRange m).filter (fun i => decide (i ∈ pins.map Prod.fst))
    let fresh := rows.map (fun i => (i, z i))
    have rowsNodup : rows.Nodup := List.Pairwise.filter _ (List.nodup_finRange m)
    have memRows (i : Fin m) : i ∈ rows ↔ i ∈ pins.map Prod.fst := by simp [rows]
    have rowsLen : rows.length ≤ (pins.map Prod.fst).length :=
      rowsNodup.length_le_of_subset (fun _ hi => (memRows _).mp hi)
    have fn : (fresh.map Prod.fst).Nodup := by simpa [fresh, List.map_map, Function.comp_def] using rowsNodup
    have fl : fresh.length ≤ k := by
      simp [fresh]
      simpa using Nat.le_trans rowsLen (by simpa using hlen : (pins.map Prod.fst).length ≤ k)
    have same : matchesPins pins = matchesPins fresh := by
      funext x
      apply Bool.eq_iff_iff.mpr
      rw [matchesPins_iff, matchesPins_iff]
      constructor
      · intro hx p hp
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
        obtain ⟨old, ho, he⟩ := List.mem_map.mp ((memRows _).mp hi)
        change x i = z i
        rw [← he]
        exact (hx old ho).trans (((matchesPins_iff pins z).mp hz) old ho).symm
      · intro hx p hp
        have hm : (p.1, z p.1) ∈ fresh :=
          List.mem_map_of_mem ((memRows _).mpr (List.mem_map_of_mem hp))
        exact (hx _ hm).trans (((matchesPins_iff pins z).mp hz) p hp)
    rw [same]
    exact h fresh fn fl
  · have never : matchesPins pins = fun _ => false := by
      funext x
      cases e : matchesPins pins x with
      | false => rfl
      | true => exact False.elim (inhabited ⟨x, e⟩)
    simp [never]

private def reachedCount {m : Nat} (xs : List (Assignment m))
    (pins : List (Fin m × Bool)) (t : RowQueryTree m) : Nat :=
  xs.countP fun x => matchesPins pins x && t.eval x

private theorem split_reachedCount {m : Nat} (xs : List (Assignment m))
    (pins : List (Fin m × Bool)) (i : Fin m) (child : Bool → RowQueryTree m) :
    reachedCount xs pins (.query i child) =
      reachedCount xs ((i,false)::pins) (child false) +
      reachedCount xs ((i,true)::pins) (child true) := by
  induction xs with
  | nil => simp [reachedCount]
  | cons x xs ih =>
    have step : (if matchesPins pins x && (RowQueryTree.query i child).eval x then 1 else 0) =
        (if matchesPins ((i,false)::pins) x && (child false).eval x then 1 else 0) +
        (if matchesPins ((i,true)::pins) x && (child true).eval x then 1 else 0) := by
      cases ei : x i <;> simp [RowQueryTree.eval, matchesPins, ei]
    simp only [reachedCount, List.countP_cons] at ih ⊢
    omega

/-- Adaptive reads up to depth `k` distinguish no pair of distributions
with identical `k`-coordinate marginals. A coordinate may be queried again. -/
theorem RowQueryTree.count_eq_of_marginals {m k : Nat} (t : RowQueryTree m)
    {xs ys : List (Assignment m)} (h : MarginalsAgree k xs ys) (hd : t.depth ≤ k) :
    xs.countP t.eval * ys.length = ys.countP t.eval * xs.length := by
  suffices under : ∀ pins : List (Fin m × Bool), pins.length + t.depth ≤ k →
      reachedCount xs pins t * ys.length = reachedCount ys pins t * xs.length by
    simpa [reachedCount, matchesPins] using under [] (by simpa using hd)
  clear hd
  induction t with
  | leaf v =>
    intro pins hlen
    cases v
    · simp [reachedCount, RowQueryTree.eval]
    · simpa [reachedCount, RowQueryTree.eval] using
        agree_repeated_pins h pins (by simpa [RowQueryTree.depth] using hlen)
  | query i child ih =>
    intro pins hlen
    simp only [RowQueryTree.depth] at hlen
    have left := ih false ((i,false)::pins) (by simp; omega)
    have right := ih true ((i,true)::pins) (by simp; omega)
    rw [split_reachedCount, split_reachedCount, Nat.add_mul, Nat.add_mul, left, right]

/-- Uniform reference distribution, using the project's bijection between
binary assignments and natural indices. Each assignment appears exactly once. -/
def uniformFillings (m : Nat) : List (Assignment m) :=
  (List.finRange (2^m)).map (indexAssignment m)

/-- On distinct rows each specified pattern has probability two to the
negative number of specified rows. Repeated samples are counted with multiplicity. -/
def KwiseUnbiased {m : Nat} (k : Nat) (xs : List (Assignment m)) : Prop :=
  ∀ pins : List (Fin m × Bool), (pins.map Prod.fst).Nodup → pins.length ≤ k →
    xs.countP (matchesPins pins) * 2^pins.length = xs.length

private theorem flip_preserves_uniform {m : Nat} (i : Fin m) :
    let flip (x : Assignment m) (j : Fin m) := if j = i then !x j else x j
    ((uniformFillings m).map flip).Perm (uniformFillings m) := by
  intro flip
  have twice (x : Assignment m) : flip (flip x) = x := by
    funext j
    by_cases eq : j = i <;> simp [flip, eq]
  have nodup : (uniformFillings m).Nodup :=
    (List.nodup_finRange (2^m)).map (indexAssignment m) (fun a b ne eq => ne (by
      simpa [assignmentIndex_indexAssignment] using congrArg assignmentIndex eq))
  have mem (x : Assignment m) : x ∈ uniformFillings m :=
    List.mem_map.mpr ⟨assignmentIndex x, List.mem_finRange _, indexAssignment_assignmentIndex m x⟩
  apply (List.perm_ext_iff_of_nodup (nodup.map flip (fun a b ne eq => ne (by
    simpa [twice] using congrArg flip eq))) nodup).mpr
  intro x
  exact ⟨fun _ => mem x, fun _ => List.mem_map.mpr ⟨flip x, mem _, twice _⟩⟩

theorem uniformFillings_kwise (m k : Nat) : KwiseUnbiased k (uniformFillings m) := by
  intro pins
  induction pins with
  | nil => simp [matchesPins]
  | cons pin pins ih =>
    intro nd hlen
    obtain ⟨i,b⟩ := pin
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have old := ih tail (by simp at hlen; omega)
    let flip (x : Assignment m) (j : Fin m) := if j = i then !x j else x j
    have invariant (x : Assignment m) : matchesPins pins (flip x) = matchesPins pins x := by
      apply Bool.eq_iff_iff.mpr
      rw [matchesPins_iff, matchesPins_iff]
      have val (p : Fin m × Bool) (hp : p ∈ pins) : flip x p.1 = x p.1 := by
        have neq : p.1 ≠ i := by
          intro he
          have hm : p.1 ∈ pins.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
          exact fresh (he ▸ hm)
        simp [flip, neq]
      exact ⟨fun hv p hp => (val p hp).symm.trans (hv p hp),
        fun hv p hp => (val p hp).trans (hv p hp)⟩
    have swap : matchesPins ((i,b)::pins) ∘ flip = matchesPins ((i,!b)::pins) := by
      funext x
      change ((flip x i == b) && matchesPins pins (flip x)) = ((x i == !b) && matchesPins pins x)
      rw [invariant]
      cases ei : x i <;> cases b <;> simp [flip, ei]
    have same := (flip_preserves_uniform i).countP_eq (matchesPins ((i,b)::pins))
    change (List.map flip _).countP _ = _ at same
    rw [List.countP_map, swap] at same
    have split (xs : List (Assignment m)) :
        xs.countP (matchesPins pins) =
        xs.countP (matchesPins ((i,b)::pins)) + xs.countP (matchesPins ((i,!b)::pins)) := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        have step : (if matchesPins pins x then 1 else 0) =
            (if (x i == b) && matchesPins pins x then 1 else 0) +
            (if (x i == !b) && matchesPins pins x then 1 else 0) := by
          cases x i <;> cases b <;> cases matchesPins pins x <;> decide
        simp only [List.countP_cons]
        change _ + _ = (_ + (if (x i == b) && matchesPins pins x then 1 else 0)) +
          (_ + (if (x i == !b) && matchesPins pins x then 1 else 0))
        omega
    rw [split, same, ← Nat.two_mul] at old
    simpa only [List.length_cons, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm] using old

/-- Failure depends on the path alone, even when a successful formula
leaf reads arbitrarily many bits. The two integers encode exact probabilities. -/
theorem RestrictionTree.failure_count_eq_uniform {m k : Nat} (t : RestrictionTree m)
    {xs : List (Assignment m)} (hunbiased : KwiseUnbiased k xs) (hd : t.depth ≤ k) :
    xs.countP (fun x => (t.eval x).isNone) * (uniformFillings m).length =
    (uniformFillings m).countP (fun x => (t.eval x).isNone) * xs.length := by
  have agree : MarginalsAgree k xs (uniformFillings m) := by
    intro pins nd hl
    rw [←uniformFillings_kwise m k pins nd hl, ←hunbiased pins nd hl]
    ac_rfl
  have h := t.failureTree.count_eq_of_marginals agree (t.depth_failureTree ▸ hd)
  rw [show t.failureTree.eval = (fun x => (t.eval x).isNone) from funext t.eval_failureTree] at h
  exact h

end PnpResearch
