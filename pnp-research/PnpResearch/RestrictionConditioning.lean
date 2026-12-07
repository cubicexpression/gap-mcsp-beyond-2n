import Std

namespace PnpResearch.RestrictionConditioning

/-- A cylinder of observations of any decidable row alphabet, including a
restriction symbol paired with the independent uniform filler bit. -/
def rowMatches [DecidableEq α] (pins : List (Fin w × α)) (world : Fin w → α) : Bool :=
  pins.all fun p => decide (world p.1 = p.2)

def mass [DecidableEq α] (sample : List (Fin w → α)) (pins : List (Fin w × α)) : Nat :=
  sample.countP (rowMatches pins)

/-- The sample agrees with a reference law on up to k distinct row symbols. -/
def MatchesReference [DecidableEq α] (k : Nat) (sample reference : List (Fin w → α)) : Prop :=
  ∀ pins : List (Fin w × α), (pins.map Prod.fst).Nodup → pins.length ≤ k →
    mass sample pins * reference.length = mass reference pins * sample.length

private theorem mass_filter [DecidableEq α] (xs : List (Fin w → α))
    (prior fresh : List (Fin w × α)) :
    mass (xs.filter (rowMatches prior)) fresh = mass xs (prior ++ fresh) := by
  simp only [mass, List.countP_filter]
  congr 1
  funext x
  simp [rowMatches, Bool.and_comm]

/-- After observing d distinct complete row symbols, up to k−d new row
symbols still have their original product law. Factorization is needed
only in the reference distribution, on these two disjoint cylinders.
Cross multiplication also handles histories of zero sampled mass. -/
theorem fresh_count_after_observations [DecidableEq α] {k : Nat}
    {sample reference : List (Fin w → α)} (same : MatchesReference k sample reference)
    (positive : 0 < reference.length) (prior fresh : List (Fin w × α))
    (distinct : ((prior ++ fresh).map Prod.fst).Nodup) (length : prior.length + fresh.length ≤ k)
    (product : mass reference (prior ++ fresh) * reference.length =
      mass reference prior * mass reference fresh) :
    mass (sample.filter (rowMatches prior)) fresh * reference.length =
      mass reference fresh * (sample.filter (rowMatches prior)).length := by
  have pr := (List.nodup_append.mp (by simpa only [List.map_append] using distinct)).1
  have joint := same (prior ++ fresh) distinct (by simpa using length)
  have first := same prior pr (by omega)
  rw [mass_filter]
  change mass sample (prior ++ fresh) * reference.length =
    mass reference fresh * (sample.filter (rowMatches prior)).length
  rw [← List.countP_eq_length_filter]
  change mass sample (prior ++ fresh) * reference.length = mass reference fresh * mass sample prior
  apply Nat.eq_of_mul_eq_mul_right positive
  calc
    mass sample (prior ++ fresh) * reference.length * reference.length =
        mass reference (prior ++ fresh) * reference.length * sample.length := by rw [joint]; ac_rfl
    _ = mass reference fresh * (mass reference prior * sample.length) := by rw [product]; ac_rfl
    _ = mass reference fresh * mass sample prior * reference.length := by rw [← first]; ac_rfl

private theorem events_of_point_counts [DecidableEq β] (xs ys : List β) (a b : Nat)
    (same : ∀ v, xs.count v * a = ys.count v * b) (p : β → Bool) :
    xs.countP p * a = ys.countP p * b := by
  have perm : (List.replicate a xs).flatten.Perm (List.replicate b ys).flatten := by
    apply List.perm_iff_count.mpr
    intro v
    simpa [List.count_flatten, List.sum_replicate_nat, Nat.mul_comm] using same v
  simpa [List.countP_flatten, List.sum_replicate_nat, Nat.mul_comm] using perm.countP_eq p

private theorem count_test_of_cylinders [DecidableEq α] (sample reference : List (Fin w → α))
    (a b : Nat) (base : Fin w → α) (rows : List (Fin w))
    (same : ∀ pins : List (Fin w × α), pins.map Prod.fst = rows →
      mass sample pins * a = mass reference pins * b)
    (test : (Fin w → α) → Bool)
    (locality : ∀ x y : Fin w → α, (∀ i ∈ rows, x i = y i) → test x = test y) :
    sample.countP test * a = reference.countP test * b := by
  classical
  let key (x : Fin w → α) (i : {i // i ∈ rows}) := x i.val
  let restore (v : {i // i ∈ rows} → α) (i : Fin w) :=
    if hi : i ∈ rows then v ⟨i,hi⟩ else base i
  have projected (v : {i // i ∈ rows} → α) :
      (sample.map key).count v * a = (reference.map key).count v * b := by
    let pins := rows.attach.map fun i => (i.val, v i)
    have ids : pins.map Prod.fst = rows := by simp [pins, List.map_map, Function.comp_def]
    have event (xs : List (Fin w → α)) : (xs.map key).count v = mass xs pins := by
      simp only [List.count_eq_countP, List.countP_map, mass]
      apply List.countP_congr
      intro x _
      simp only [Function.comp_apply, beq_iff_eq, rowMatches, List.all_eq_true, decide_eq_true_eq]
      constructor
      · intro h p hp
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
        exact congrFun h j
      · intro h
        funext j
        exact h (j.val,v j) (List.mem_map.mpr ⟨j, List.mem_attach .., rfl⟩)
    rw [event, event]
    exact same pins ids
  have total := events_of_point_counts _ _ _ _ projected (fun v => test (restore v))
  have recover : (fun v => test (restore v)) ∘ key = test := by
    funext x
    apply locality
    intro i hi
    simp [restore, key, hi]
  simpa only [List.countP_map, recover] using total

/-- Equal cylinder marginals fool any observation determined by those rows. -/
theorem count_test_of_matchesReference [DecidableEq α] {k : Nat}
    {sample reference : List (Fin w → α)} (same : MatchesReference k sample reference)
    (base : Fin w → α) (rows : List (Fin w)) (nd : rows.Nodup) (len : rows.length ≤ k)
    (test : (Fin w → α) → Bool)
    (locality : ∀ x y : Fin w → α, (∀ i ∈ rows, x i = y i) → test x = test y) :
    sample.countP test * reference.length = reference.countP test * sample.length := by
  apply count_test_of_cylinders _ _ _ _ base rows _ test locality
  intro pins ids
  have size := congrArg List.length ids
  exact same pins (ids ▸ nd) (by simpa using Nat.le_trans (by simpa using Nat.le_of_eq size) len)

/-- Conditioning may reveal only a function of previously inspected row
symbols, as when a path records the filled bit instead of the full
(restriction,filler) pair. This sums over all compatible exact row values. -/
theorem fresh_count_after_test [DecidableEq α] {k : Nat}
    {sample reference : List (Fin w → α)} (same : MatchesReference k sample reference)
    (positive : 0 < reference.length) (base : Fin w → α)
    (rows : List (Fin w)) (fresh : List (Fin w × α))
    (distinct : (rows ++ fresh.map Prod.fst).Nodup) (length : rows.length + fresh.length ≤ k)
    (product : ∀ pins : List (Fin w × α), pins.map Prod.fst = rows →
      mass reference (pins ++ fresh) * reference.length = mass reference pins * mass reference fresh)
    (keep : (Fin w → α) → Bool)
    (locality : ∀ x y : Fin w → α, (∀ i ∈ rows, x i = y i) → keep x = keep y) :
    mass (sample.filter keep) fresh * reference.length =
      mass reference fresh * (sample.filter keep).length := by
  have condition (pins : List (Fin w × α)) (ids : pins.map Prod.fst = rows) :
      mass (sample.filter (rowMatches fresh)) pins * reference.length =
        mass sample pins * mass reference fresh := by
    have len : pins.length = rows.length := by simpa using congrArg List.length ids
    have bound := fresh_count_after_observations same positive pins fresh
      (by simpa only [List.map_append, ids] using distinct) (by simpa [len] using length)
      (product pins ids)
    have swap : mass (sample.filter (rowMatches fresh)) pins =
        mass (sample.filter (rowMatches pins)) fresh := by simp [mass, List.countP_filter, Bool.and_comm]
    rw [swap]
    simpa only [mass, List.countP_eq_length_filter, Nat.mul_comm] using bound
  have total := count_test_of_cylinders _ _ _ _ base rows condition keep locality
  simpa only [mass, List.countP_filter, Bool.and_comm, ← List.countP_eq_length_filter,
    Nat.mul_comm] using total

end PnpResearch.RestrictionConditioning
