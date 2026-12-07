import PnpResearch.PhysicalPinMatching

namespace PnpResearch.PhysicalPinCredit

abbrev Event := Nat × Bool
abbrev Mask := Nat → Option Bool

/-- Every event is tagged by the nonlinear reader that it pins to a constant. -/
abbrev Origin := Nat × Event

def fires (z : Mask) (e : Event) : Bool := z e.1 == some e.2

def pinned (z : Mask) (x : Nat) : Bool := (z x).isSome

/-- The only numerical hypotheses used from the empirical mask library.
All four quantities are counts on actual trials, with rounding or
empirical errors allowed in their respective directions. -/
structure Frequencies (width : Nat) (trials : List Mask) (pinLow bothPin fireLow bothFire : Nat) : Prop where
  pin : ∀ x, x < width → pinLow ≤ trials.countP (fun z => pinned z x)
  pair : ∀ x y, x < width → y < width → x ≠ y → trials.countP (fun z => pinned z x && pinned z y) ≤ bothPin
  hit : ∀ e : Event, e.1 < width → fireLow ≤ trials.countP (fun z => fires z e)
  freeHit : ∀ (e : Event) x, e.1 < width → x < width → e.1 ≠ x →
    fireLow ≤ trials.countP (fun z => !pinned z x && fires z e)
  pairHit : ∀ e f : Event, e.1 < width → f.1 < width → e.1 ≠ f.1 →
    trials.countP (fun z => fires z e && fires z f) ≤ bothFire

private theorem opposite (z : Mask) {e f : Event} (row : e.1 = f.1) (ne : e ≠ f) :
    (fires z e && fires z f) = false := by
  obtain ⟨x,a⟩ := e
  obtain ⟨y,b⟩ := f
  simp only at row
  subst y
  cases a <;> cases b <;> cases z x <;> simp_all [fires]

private theorem count_le (l : List α) (p q : α → Bool) (h : ∀ x, p x = true → q x = true) :
    l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := h a
    cases h₁ : p a <;> cases h₂ : q a <;> simp_all <;> omega

private theorem counts_union (l : List α) (p q : α → Bool) :
    l.countP p + l.countP q =
    l.countP (fun x => p x || q x) + l.countP (fun x => p x && q x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> cases k : q a <;> simp [h, k] <;> omega

private theorem count_partition (l : List α) (p q : α → Bool) :
    l.countP p + l.countP (fun z => !p z && q z) = l.countP (fun z => p z || q z) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> cases k : q a <;> simp [h, k] <;> omega

private theorem union_upper (xs : List β) (l : List α) (test : α → β → Bool) (cap : Nat)
    (one : ∀ i ∈ xs, l.countP (fun z => test z i) ≤ cap) :
    l.countP (fun z => xs.any (test z)) ≤ xs.length*cap := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have tail := ih (fun i hi => one i (.tail _ hi))
    have head := one a (.head _)
    have add := counts_union l (fun z => test z a) (fun z => xs.any (test z))
    simpa only [List.any_cons, List.length_cons, Nat.add_mul, Nat.one_mul] using
      (show l.countP (fun z => test z a || xs.any (test z)) ≤ (xs.length+1)*cap by
        rw [Nat.add_mul, Nat.one_mul]; omega)

private def pairCount : Nat → Nat
  | 0 => 0
  | n+1 => pairCount n + n

private theorem union_lower (xs : List β) (l : List α) (test : α → β → Bool) (unit cap : Nat)
    (nd : xs.Nodup) (first : ∀ i ∈ xs, unit ≤ l.countP (fun z => test z i))
    (second : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j →
      l.countP (fun z => test z i && test z j) ≤ cap) :
    xs.length*unit ≤ l.countP (fun z => xs.any (test z)) + pairCount xs.length * cap := by
  induction xs with
  | nil => simp [pairCount]
  | cons a xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
    have tail := ih rest (fun i h => first i (.tail _ h))
      (fun i h j k => second i (.tail _ h) j (.tail _ k))
    have head := first a (.head _)
    have add := counts_union l (fun z => test z a) (fun z => xs.any (test z))
    have overlaps := union_upper xs l (fun z i => test z a && test z i) cap
      (fun i hi => second a (.head _) i (.tail _ hi) (fun e => fresh (e ▸ hi)))
    have both : l.countP (fun z => test z a && xs.any (test z)) ≤ xs.length*cap := by
      refine Nat.le_trans (count_le _ _ _ ?_) overlaps
      intro z h
      simp_all
    simp only [List.length_cons, pairCount, Nat.add_mul, Nat.one_mul, List.any_cons]
    omega

/-- The wire-ID incidence used at this boundary of the physical proof.
Each returned raw or predecessor corresponds to one operand port. -/
structure Incidence where
  width : Nat
  raw : Nat → List Nat
  pred : Nat → List Nat
  keys : Nat → List Event
  arity : ∀ g, (raw g).length + (pred g).length ≤ 2
  rawRange : ∀ g x, x ∈ raw g → x < width
  distinctRaw : ∀ g, (raw g).Nodup
  keyRows : ∀ g, (keys g).map Prod.fst ⊆ raw g
  distinctKeyRows : ∀ g, ((keys g).map Prod.fst).Nodup
  separated : ∀ g p, p ∈ pred g → ∀ x ∈ raw p, x ∉ raw g

/-- A collection of port origins with actual incident Hall representatives.
Injection is required only *within* each fixed (row, forcing bit) group. -/
structure Assignment (net : Incidence) where
  origins : List Origin
  distinct : origins.Nodup
  send : Origin → Nat
  valid : ∀ o ∈ origins, o.2 ∈ net.keys o.1
  physical : ∀ o ∈ origins, o.1 ∈ net.pred (send o)
  group : ∀ o ∈ origins, ∀ a ∈ origins, o.2 = a.2 → send o = send a → o.1 = a.1

namespace Assignment

def atGate (d : Assignment net) (g : Nat) := d.origins.filter (fun o => d.send o == g)
def labels (d : Assignment net) (g : Nat) := (d.atGate g).map Prod.snd

private theorem members (d : Assignment net) {g o} (h : o ∈ d.atGate g) :
    o ∈ d.origins ∧ d.send o = g := by simpa [atGate] using h

theorem labels_distinct (d : Assignment net) (g : Nat) : (d.labels g).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem (R := fun x y : Origin => x ≠ y) ?_ (d.distinct.filter _)
  intro x y hx hy ne eq
  have ⟨hx₁,hx₂⟩ := d.members hx
  have ⟨hy₁,hy₂⟩ := d.members hy
  exact ne (Prod.ext (d.group _ hx₁ _ hy₁ eq (hx₂.trans hy₂.symm)) eq)

private theorem key_two (net : Incidence) (g : Nat) : (net.keys g).length ≤ 2 := by
  have length := (net.distinctKeyRows g).length_le_of_subset (net.keyRows g)
  simp only [List.length_map] at length
  have arity := net.arity g
  omega

theorem labels_capacity (d : Assignment net) (g : Nat) :
    (d.labels g).length ≤ 2*(net.pred g).length := by
  have subset : d.labels g ⊆ (net.pred g).flatMap net.keys := by
    intro e he
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp he
    obtain ⟨orig, sent⟩ := d.members ho
    exact List.mem_flatMap.mpr ⟨o.1, sent ▸ d.physical o orig, d.valid o orig⟩
  have cap (ps : List Nat) : (ps.flatMap net.keys).length ≤ 2*ps.length := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have two := key_two net p
      simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega
  exact Nat.le_trans ((d.labels_distinct g).length_le_of_subset subset) (cap _)

theorem labels_fresh (d : Assignment net) {g e} (h : e ∈ d.labels g) :
    e.1 ∉ net.raw g := by
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp h
  obtain ⟨orig,sent⟩ := d.members ho
  exact net.separated _ _ (sent ▸ d.physical _ orig) _ (net.keyRows _
    (List.mem_map.mpr ⟨o.2, d.valid _ orig, rfl⟩))

/-- The Hall choices for different groups need no cross-group coordination. -/
noncomputable def ofRepresentatives (net : Incidence) (os : List Origin) (unique : os.Nodup)
    (valid : ∀ o ∈ os, o.2 ∈ net.keys o.1)
    (reps : ∀ e : Event, ∃ f : Nat → Nat,
      (∀ i, (i,e) ∈ os → i ∈ net.pred (f i)) ∧
      ∀ i, (i,e) ∈ os → ∀ j, (j,e) ∈ os → f i = f j → i = j) : Assignment net where
  origins := os
  distinct := unique
  valid := valid
  send o := Classical.choose (reps o.2) o.1
  physical o ho := (Classical.choose_spec (reps o.2)).1 _ ho
  group := by
    intro ⟨i,e⟩ hi ⟨j,f⟩ hj eq same
    change e = f at eq
    subst f
    exact (Classical.choose_spec (reps e)).2 i hi j hj same

def direct (net : Incidence) (g : Nat) (z : Mask) := (net.raw g).any (pinned z)

/-- One Boolean per physical gate, even when several triggers fire. -/
def removed (d : Assignment net) (g : Nat) (z : Mask) : Bool :=
  direct net g z || (d.labels g).any (fires z)

private theorem any_guard (xs : List α) (guard : Bool) (f : α → Bool) :
    (xs.any fun i => guard && f i) = (guard && xs.any f) := by
  cases guard <;> simp [List.any_eq_false]

/-- Finite form of the direct and indirect credit at one physical receiver. -/
theorem gate_credit (d : Assignment net) (g : Nat) (trials : List Mask)
    (law : Frequencies net.width trials pinLow bothPin fireLow bothFire) :
    (net.raw g).length*pinLow + (d.labels g).length*fireLow ≤
    trials.countP (d.removed g) + ((net.raw g).length == 2).toNat*bothPin + 6*bothFire := by
  have ar := net.arity g
  have cap := d.labels_capacity g
  have directPins := union_lower (net.raw g) trials pinned pinLow bothPin (net.distinctRaw g)
    (fun i hi => law.pin i (net.rawRange _ _ hi))
    (fun i hi j hj ne => law.pair i j (net.rawRange _ _ hi) (net.rawRange _ _ hj) ne)
  have directPairs : pairCount (net.raw g).length = ((net.raw g).length == 2).toNat := by
    have cases : (net.raw g).length = 0 ∨ (net.raw g).length = 1 ∨ (net.raw g).length = 2 := by omega
    rcases cases with h | h | h <;> rw [h] <;> rfl
  rw [directPairs] at directPins
  let fire (z : Mask) (e : Event) := !(direct net g z) && fires z e
  have inRange (e) (he : e ∈ d.labels g) : e.1 < net.width := by
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp he
    exact net.rawRange _ _ (net.keyRows _ (List.mem_map.mpr ⟨_, d.valid _ (d.members ho).1, rfl⟩))
  have first (e) (he : e ∈ d.labels g) : fireLow ≤ trials.countP (fun z => fire z e) := by
    have someLabel := List.length_pos_of_mem he
    have one : (net.raw g).length ≤ 1 := by omega
    cases h : net.raw g with
    | nil => simpa [fire, direct, h] using law.hit e (inRange e he)
    | cons x xs =>
      have nil : xs = [] := by simpa [h] using one
      have ne : e.1 ≠ x := by simpa [h, nil] using d.labels_fresh he
      simpa [fire, direct, h, nil] using law.freeHit e x (inRange e he) (net.rawRange g x (by simp [h])) ne
  have second (e f) (he : e ∈ d.labels g) (hf : f ∈ d.labels g) (ne : e ≠ f) :
      trials.countP (fun z => fire z e && fire z f) ≤ bothFire := by
    refine Nat.le_trans (count_le _ _ (fun z => fires z e && fires z f) ?_) ?_
    · intro z h
      simp_all [fire]
    · by_cases h : e.1 = f.1
      · simp [opposite _ h ne]
      · exact law.pairHit e f (inRange e he) (inRange f hf) h
  have triggers := union_lower (d.labels g) trials fire fireLow bothFire (d.labels_distinct g)
    first (fun e he f hf ne => second e f he hf ne)
  have maxPairs : pairCount (d.labels g).length ≤ 6 := by
    have bound : (d.labels g).length ≤ 4 := by omega
    have : ∀ k : Fin 5, pairCount k.val ≤ 6 := by decide
    exact this ⟨_, by omega⟩
  have scaled := Nat.mul_le_mul_right bothFire maxPairs
  have split : trials.countP (direct net g) + trials.countP (fun z => (d.labels g).any (fire z)) =
      trials.countP (d.removed g) := by
    change _ = trials.countP (fun z => direct net g z || (d.labels g).any (fires z))
    simpa only [fire, any_guard] using
      count_partition trials (direct net g) (fun z => (d.labels g).any (fires z))
  change (net.raw g).length*pinLow ≤ trials.countP (direct net g) + _ at directPins
  omega

end Assignment

/-- Sum a count over the physical IDs, or over trial occurrences. -/
def total (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

private theorem total_add (xs : List α) (f g : α → Nat) :
    total xs (fun i => f i + g i) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [total] at *; omega

private theorem total_units (xs : List α) (f : α → Bool) :
    total xs (fun x => (f x).toNat) = xs.countP f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : f a <;> simp [total, h] at * <;> omega

private theorem total_swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [total, List.map_const', List.sum_replicate_nat]
  | cons a xs ih =>
    change total ys (f a) + total xs (fun x => total ys (f x)) =
      total ys (fun y => f a y + total xs (fun x => f x y))
    rw [total_add, ih]

theorem swap_counts (xs : List α) (ys : List β) (f : α → β → Bool) :
    total xs (fun x => ys.countP (f x)) = total ys (fun y => xs.countP (fun x => f x y)) := by
  simpa only [total_units] using total_swap xs ys (fun x y => (f x y).toNat)

namespace Assignment

/-- Each eligible physical port is charged to exactly one of the listed
receivers, even when distinct ports of one source have different groups. -/
theorem counted_once (d : Assignment net) (gs : List Nat) (nd : gs.Nodup)
    (within : ∀ o ∈ d.origins, d.send o ∈ gs) :
    total gs (fun g => (d.labels g).length) = d.origins.length := by
  have flip := swap_counts gs d.origins (fun g o => d.send o == g)
  simp only [labels, List.length_map, atGate, ← List.countP_eq_length_filter]
  rw [flip]
  unfold total
  have equal : d.origins.map (fun o => gs.countP (fun g => d.send o == g)) =
      d.origins.map (fun _ => 1) := by
    apply List.map_congr_left
    intro o ho
    have eq : (fun g => d.send o == g) = (· == d.send o) := by funext g; exact BEq.comm
    rw [eq, ← List.count_eq_countP]
    exact nd.count_of_mem (within o ho)
  rw [equal]
  simp [List.map_const', List.sum_replicate_nat]

/-- Finite aggregate corresponding to (2). Direct two-raw collisions are
charged once per raw-pair gate; at most six indirect pair collisions are
charged per physical gate. Each gate contributes at most once per mask. -/
theorem physical_pin_credit (d : Assignment net) (gs : List Nat) (nd : gs.Nodup)
    (within : ∀ o ∈ d.origins, d.send o ∈ gs) (trials : List Mask)
    (law : Frequencies net.width trials pinLow bothPin fireLow bothFire) :
    total gs (fun g => (net.raw g).length)*pinLow + d.origins.length*fireLow ≤
      total trials (fun z => gs.countP (fun g => d.removed g z)) +
      gs.countP (fun g => (net.raw g).length == 2)*bothPin + gs.length*(6*bothFire) := by
  rw [← d.counted_once gs nd within, ← swap_counts gs trials (fun g z => d.removed g z)]
  clear within nd
  induction gs with
  | nil => simp [total]
  | cons g gs ih =>
    have localBound := d.gate_credit g trials law
    change total gs (fun x => (net.raw x).length)*pinLow + total gs (fun x => (d.labels x).length)*fireLow ≤
      total gs (fun x => trials.countP (d.removed x)) + _ + _ at ih
    change ((net.raw g).length + total gs (fun x => (net.raw x).length))*pinLow +
      ((d.labels g).length + total gs (fun x => (d.labels x).length))*fireLow ≤
      trials.countP (d.removed g) + total gs (fun x => trials.countP (d.removed x)) + _ + _
    simp only [List.countP_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    cases h : ((net.raw g).length == 2) <;> simp [h] at localBound ⊢ <;> omega

end Assignment
/-- List each eligible (source ID, signed raw port) once. -/
def Incidence.origins (net : Incidence) (gs : List Nat) : List Origin :=
  gs.flatMap fun g => (net.keys g).map (fun k => (g,k))

theorem Incidence.origins_distinct (net : Incidence) (gs : List Nat) (nd : gs.Nodup) :
    (net.origins gs).Nodup := by
  induction gs with
  | nil => simp [origins]
  | cons g gs ih =>
    rw [origins, List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih nd.tail, ?_⟩
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp ?_ (List.pairwise_map.mp (net.distinctKeyRows g))
      intro a b ne e
      exact ne (congrArg Prod.fst (Prod.mk.inj e).2)
    · intro x hx y hy eq
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, hj, el⟩ := List.mem_flatMap.mp hy
      obtain ⟨k', _, rfl⟩ := List.mem_map.mp el
      exact (List.nodup_cons.mp nd).1 ((Prod.mk.inj eq).1 ▸ hj)

private theorem origins_valid {net : Incidence} {gs : List Nat} {o : Origin} (h : o ∈ net.origins gs) :
    o.2 ∈ net.keys o.1 := by
  obtain ⟨g, _, inside⟩ := List.mem_flatMap.mp h
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp inside
  exact hk

/-- Start from a *single* minimum physical circuit. The grouped DAG views
must preserve that circuit's size and behavior and identify the same
source/receiver IDs. Hall supplies the representative functions internally. -/
noncomputable def Assignment.fromMinimalGroups {w : Nat}
    (net : Incidence) (gs : List Nat) (distinct : gs.Nodup) (base : CutSchedule w)
    (minimum : ∀ c : CutSchedule w, (∀ x, (c.observe x).2 = (base.observe x).2) →
      PinMatchingAudit.gates base ≤ PinMatchingAudit.gates c)
    (view : Event → PinMatchingAudit.MarkedDAG w) (raw : Event → Fin w)
    (size : ∀ e, PinMatchingAudit.gates ((view e).physical (raw e) e.2) = PinMatchingAudit.gates base)
    (eval : ∀ e x, (((view e).physical (raw e) e.2).observe x).2 = (base.observe x).2)
    (eligible : ∀ o ∈ net.origins gs, o.1 ∈ (view o.2).eligible)
    (nonoutput : ∀ e i, i ∈ (view e).eligible → (view e).edge i 0 = false)
    (incidence : ∀ e i j, i ∈ (view e).eligible → 0 < j → (view e).edge i j = true → i ∈ net.pred j) :
    Assignment net :=
  Assignment.ofRepresentatives net (net.origins gs) (net.origins_distinct gs distinct)
    (fun _ h => origins_valid h) (by
      intro e
      have minimal c (hc : ∀ x, (CutSchedule.observe c x).2 = (((view e).physical (raw e) e.2).observe x).2) :
          PinMatchingAudit.gates ((view e).physical (raw e) e.2) ≤ PinMatchingAudit.gates c := by
        rw [size]
        exact minimum c (fun x => (hc x).trans (eval e x))
      obtain ⟨f, incident, inj⟩ := (view e).nonoutput_successor_matching (raw e) e.2 minimal (nonoutput e)
      refine ⟨f, ?_, ?_⟩
      · intro i hi
        have he := eligible (i,e) hi
        have hj := incident i he
        exact incidence _ _ _ he hj.1 hj.2.2
      · intro i hi j hj
        exact inj i (eligible (i,e) hi) j (eligible (j,e) hj))

/-- `G+Q` counts all nonlinear raw ports with multiplicity. Removing the
one possible output gate discards at most two. -/
theorem Incidence.origin_census (net : Incidence) (gs : List Nat) (nd : gs.Nodup)
    (nonlinear : Nat → Bool) (out : Nat)
    (records : ∀ g ∈ gs, (net.keys g).length =
      (if g = out then 0 else if nonlinear g then (net.raw g).length else 0)) :
    gs.countP (fun g => nonlinear g && !(net.raw g).isEmpty) +
      gs.countP (fun g => nonlinear g && ((net.raw g).length == 2)) ≤ (net.origins gs).length + 2 := by
  suffices (gs.countP (fun g => nonlinear g && !(net.raw g).isEmpty) +
      gs.countP (fun g => nonlinear g && ((net.raw g).length == 2)) ≤
      (net.origins gs).length + 2*gs.count out) by
    have once := nd.count (a := out)
    split at once <;> omega
  clear nd
  induction gs with
  | nil => simp [origins]
  | cons g gs ih =>
    have prev := ih (fun i hi => records i (.tail _ hi))
    have here := records g (.head _)
    have ar := net.arity g
    have len : (net.raw g).length = 0 ∨ (net.raw g).length = 1 ∨ (net.raw g).length = 2 := by omega
    have emp : (net.raw g).isEmpty = ((net.raw g).length == 0) := by cases net.raw g <;> rfl
    change _ ≤ ((net.keys g).map (fun k => (g,k)) ++ net.origins gs).length + _
    simp only [List.countP_cons, List.count_cons, List.length_append, List.length_map]
    by_cases hg : g = out
    · subst g
      rcases len with h | h | h <;> cases h' : nonlinear out <;>
        simp [emp, h] at here ⊢ <;> omega
    · rcases len with h | h | h <;> cases h' : nonlinear g <;>
        simp [emp, h, h', hg] at here ⊢ <;> omega

end PnpResearch.PhysicalPinCredit
