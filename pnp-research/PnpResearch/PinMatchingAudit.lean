import PnpResearch.PrincipalInnovations
import PnpResearch.CriticalPathOrientation

namespace PnpResearch.PinMatchingAudit

/-- A set of marked readers of the same raw at the same forcing bit.
On the other bit each marked reader is a signed copy of its other port.
Ordinary gates may compute any binary truth function. -/
inductive MarkedDAG : Nat → Type where
  | output (i : Fin w) : MarkedDAG w
  | source (other : Fin w) (sign forced : Bool) (rest : MarkedDAG (w+1)) : MarkedDAG w
  | gate (op : Bool → Bool → Bool) (i j : Fin w) (rest : MarkedDAG (w+1)) : MarkedDAG w

/-- Either raw port of a nonlinear normalized gate has the required form. -/
theorem signed_source (left right out rawOnLeft raw side : Bool) :
    (SignedPathGate.andGate left right out).restrict rawOnLeft raw side =
      if raw = (if rawOnLeft then left else right) then out
      else side ^^ ((if rawOnLeft then right else left) ^^ out) := by
  rw [SignedPathGate.restrict_nonlinear]
  cases rawOnLeft <;> cases raw <;> cases left <;> cases right <;> rfl

namespace MarkedDAG

def eval (s : MarkedDAG w) (cold : Bool) (x : Assignment w) : Bool :=
  match s with
  | .output i => x i
  | .source i sign forced rest =>
    rest.eval cold (extend (if cold then forced else x i ^^ sign) x)
  | .gate op i j rest => rest.eval cold (extend (op (x i) (x j)) x)

def size : MarkedDAG w → Nat
  | .output _ => 0
  | .source _ _ _ s | .gate _ _ _ s => s.size + 1

def sources : MarkedDAG w → Nat
  | .output _ => 0
  | .source _ _ _ s => s.sources + 1
  | .gate _ _ _ s => s.sources

/-- Count distinct immediate successor gates. The final selector also
counts once if it directly observes a selected source. For a subset of
nonoutput readers this extra term is zero. -/
def boundary (s : MarkedDAG w) (marked : Fin w → Bool) : Nat :=
  match s with
  | .output i => (marked i).toNat
  | .source i _ _ rest => rest.boundary (extend true marked) + (marked i).toNat
  | .gate _ i j rest => rest.boundary (extend false marked) + (marked i || marked j).toNat

end MarkedDAG

/-- The physical number of gate nodes in a full-binary-basis schedule. -/
def gates : CutSchedule w → Nat
  | .outputs _ => 0
  | .gate _ _ _ _ rest => gates rest + 1

/-- A delayed source has a forced bit on the cold branch and a signed
physical wire on the hot branch. Each ordinary wire is exact on both. -/
private inductive Wire (w : Nat) where
  | plain (i : Fin w)
  | delayed (i : Fin w) (sign forced : Bool)

private def Wire.marked : Wire w → Bool
  | .plain _ => false
  | .delayed .. => true

private def Wire.value (cold : Bool) (x : Assignment w) : Wire w → Bool
  | .plain i => x i
  | .delayed i sign c => if cold then c else x i ^^ sign

private def Wire.rename (f : Fin w → Fin v) : Wire w → Wire v
  | .plain i => .plain (f i)
  | .delayed i s c => .delayed (f i) s c

private def Wire.delay (s c : Bool) : Wire w → Wire w
  | .plain i => .delayed i s c
  | .delayed i t _ => .delayed i (t ^^ s) c

private theorem Wire.delay_value (a : Wire w) (cold s c : Bool) (x : Assignment w) :
    (a.delay s c).value cold x = (if cold then c else a.value cold x ^^ s) := by
  cases a <;> cases cold <;> simp [delay, value]

/-- One original gate followed or preceded by at most one restore gate. -/
private inductive Block (w : Nat) : Nat → Type where
  | one (f : Bool → Bool → Bool) (i j : Fin w) : Block w (w+1)
  | two (f : Bool → Bool → Bool) (i j : Fin w) (h : Bool → Bool → Bool)
      (k l : Fin (w+1)) : Block w (w+2)

private def Block.count (b : Block w v) : Nat :=
  match b with | .one .. => 1 | .two .. => 2

private def Block.old (b : Block w v) (i : Fin w) : Fin v :=
  match b with | .one .. => i.succ | .two .. => i.succ.succ

private def Block.top (b : Block w v) : Fin v :=
  match b with | .one .. => 0 | .two .. => 0

private def Block.run (b : Block w v) (x : Assignment w) : Assignment v :=
  match b with
  | .one f i j => extend (f (x i) (x j)) x
  | .two f i j h k l =>
    let y := extend (f (x i) (x j)) x
    extend (h (y k) (y l)) y

private theorem Block.keep (b : Block w v) (x : Assignment w) (i : Fin w) :
    b.run x (b.old i) = x i := by cases b <;> rfl

private def Block.prepend (b : Block w v) (s : CutSchedule v) : CutSchedule w :=
  match b with
  | .one f i j => .gate f i j false s
  | .two f i j h k l => .gate f i j false (.gate h k l false s)

private theorem Block.prepend_size (b : Block w v) (s : CutSchedule v) :
    gates (b.prepend s) = gates s + b.count := by cases b <;> simp [prepend, count, gates]

private theorem Block.prepend_eval (b : Block w v) (s : CutSchedule v) (x : Assignment w) :
    ((b.prepend s).observe x).2 = (s.observe (b.run x)).2 := by cases b <;> rfl

private def restore (b sign forced raw side : Bool) : Bool :=
  if raw = b then forced else side ^^ sign

private def reader (raw : Fin w) (b : Bool) (op : Bool → Bool → Bool)
    (l r : Wire w) : (v : Nat) × Block w v :=
  match l, r with
  | .plain i, .plain j => ⟨_, .one op i j⟩
  | .delayed i s c, .plain j => ⟨_, .two (restore b s c) raw i op 0 j.succ⟩
  | .plain i, .delayed j t d => ⟨_, .two (restore b t d) raw j op i.succ 0⟩
  | .delayed i s c, .delayed j t d =>
    ⟨_, .two (fun a e => op (a ^^ s) (e ^^ t)) i j
      (fun a e => if a = b then op c d else e) raw.succ 0⟩

private theorem reader_size (raw : Fin w) (b : Bool) (op : Bool → Bool → Bool) (l r : Wire w) :
    (reader raw b op l r).2.count = 1 + (l.marked || r.marked).toNat := by
  cases l <;> cases r <;> rfl

private theorem reader_value (raw : Fin w) (b : Bool) (op : Bool → Bool → Bool)
    (l r : Wire w) (x : Assignment w) :
    let q := (reader raw b op l r).2
    q.run x q.top = op (l.value (x raw == b) x) (r.value (x raw == b) x) := by
  cases l <;> cases r <;> by_cases h : x raw = b <;>
    simp [reader, Block.run, Block.top, Wire.value, restore, extend, h]

private theorem compile_aux (s : MarkedDAG m) (raw : Fin w) (b : Bool) (env : Fin m → Wire w) :
    ∃ c : CutSchedule w,
      gates c + s.sources ≤ s.size + s.boundary (fun i => (env i).marked) ∧
      ∀ x, (c.observe x).2 = [s.eval (x raw == b) (fun i => (env i).value (x raw == b) x)] := by
  induction s generalizing w with
  | output i =>
    cases h : env i with
    | plain j => exact ⟨.outputs [j], by simp [gates, MarkedDAG.sources, MarkedDAG.size,
        MarkedDAG.boundary, h, Wire.marked], by simp [CutSchedule.observe, MarkedDAG.eval, h, Wire.value]⟩
    | delayed j sign forced =>
      refine ⟨.gate (restore b sign forced) raw j false (.outputs [0]), ?_, ?_⟩
      · simp [gates, MarkedDAG.sources, MarkedDAG.size, MarkedDAG.boundary, h, Wire.marked]
      · intro x
        by_cases hx : x raw = b <;>
          simp [CutSchedule.observe, MarkedDAG.eval, restore, Wire.value, extend, h, hx]
  | source i sign forced rest ih =>
    let next (k : Fin (_+1)) : Wire w := Fin.cases ((env i).delay sign forced) env k
    obtain ⟨c, size, eval⟩ := ih raw next
    have flags : (fun t => (next t).marked) = extend true (fun t => (env t).marked) := by
      funext t
      refine Fin.cases ?_ (fun _ => rfl) t
      cases h : env i <;> simp [next, h, Wire.delay, Wire.marked, extend]
    refine ⟨c, ?_, ?_⟩
    · rw [flags] at size
      simp only [MarkedDAG.size, MarkedDAG.sources, MarkedDAG.boundary]
      omega
    · intro x
      rw [eval]
      apply congrArg (fun y => [rest.eval (x raw == b) y])
      funext t
      exact Fin.cases ((env i).delay_value ..) (fun _ => rfl) t
  | gate op i j rest ih =>
    let q := (reader raw b op (env i) (env j)).2
    let next (k : Fin (_+1)) : Wire _ := Fin.cases (Wire.plain q.top) (fun t => (env t).rename q.old) k
    obtain ⟨tail, size, eval⟩ := ih (q.old raw) next
    have flags : (fun t => (next t).marked) = extend false (fun t => (env t).marked) := by
      funext t
      refine Fin.cases rfl (fun k => ?_) t
      cases h : env k <;> simp [next, h, Wire.rename, Wire.marked, extend]
    refine ⟨q.prepend tail, ?_, ?_⟩
    · rw [flags] at size
      rw [Block.prepend_size]
      have count : q.count = 1 + ((env i).marked || (env j).marked).toNat := reader_size ..
      simp only [MarkedDAG.size, MarkedDAG.sources, MarkedDAG.boundary]
      omega
    · intro x
      rw [Block.prepend_eval, eval, Block.keep]
      apply congrArg (fun y => [rest.eval (x raw == b) y])
      funext t
      refine Fin.cases (reader_value raw b op (env i) (env j) x) (fun k => ?_) t
      cases h : env k <;> simp [next, h, Wire.value, Wire.rename, extend, Block.keep]

/-- A simultaneous physical rewrite with unrestricted fan-out and arbitrary
indirect overlaps. All gates are paid in the full binary basis. -/
theorem compile_subset (s : MarkedDAG w) (raw : Fin w) (b : Bool) :
    ∃ c : CutSchedule w, gates c + s.sources ≤ s.size + s.boundary (fun _ => false) ∧
      ∀ x, (c.observe x).2 = [s.eval (x raw == b) x] :=
  compile_aux s raw b Wire.plain

/-- Exact size minimality implies the Hall neighborhood inequality for
every choice of selected readers encoded by the marked schedule. -/
theorem neighborhood_of_minimal (s : MarkedDAG w) (raw : Fin w) (b : Bool)
    (minimum : ∀ c : CutSchedule w, (∀ x, (c.observe x).2 = [s.eval (x raw == b) x]) →
      s.size ≤ gates c) : s.sources ≤ s.boundary (fun _ => false) := by
  obtain ⟨c, budget, eq⟩ := compile_subset s raw b
  have lower := minimum c eq
  omega

/-- Restore the original schedule with exactly one ordinary binary gate
for each marked or unmarked gate. The distinguished raw stays physical. -/
def MarkedDAG.physical (s : MarkedDAG w) (raw : Fin w) (b : Bool) : CutSchedule w :=
  match s with
  | .output i => .outputs [i]
  | .source i sign forced rest =>
    .gate (restore b sign forced) raw i false (rest.physical raw.succ b)
  | .gate op i j rest => .gate op i j false (rest.physical raw.succ b)

theorem physical_size (s : MarkedDAG w) (raw : Fin w) (b : Bool) :
    gates (s.physical raw b) = s.size := by
  induction s with
  | output => rfl
  | source _ _ _ _ ih | gate _ _ _ _ ih => simp only [MarkedDAG.physical, gates, MarkedDAG.size, ih]

theorem physical_eval (s : MarkedDAG w) (raw : Fin w) (b : Bool) (x : Assignment w) :
    ((s.physical raw b).observe x).2 = [s.eval (x raw == b) x] := by
  induction s with
  | output => rfl
  | gate _ _ _ _ ih => exact ih _ _
  | source i sign forced rest ih =>
    simp only [MarkedDAG.physical, CutSchedule.observe, Bool.false_eq_true, ite_false, ih, MarkedDAG.eval]
    by_cases hx : x raw = b <;> simp [restore, extend, hx]

/-- Choose any subset of the eligible readers by original chronological
gate position. Unselected readers become ordinary gates on the same ports. -/
def MarkedDAG.subset (s : MarkedDAG w) (raw : Fin w) (b : Bool) (chosen : Nat → Bool) : MarkedDAG w :=
  match s with
  | .output i => .output i
  | .source i sign forced rest =>
    let tail := rest.subset raw.succ b (fun k => chosen (k+1))
    if chosen 0 then .source i sign forced tail else .gate (restore b sign forced) raw i tail
  | .gate op i j rest =>
    .gate op i j (rest.subset raw.succ b (fun k => chosen (k+1)))

theorem subset_physical (s : MarkedDAG w) (raw : Fin w) (b : Bool) (chosen : Nat → Bool) :
    (s.subset raw b chosen).physical raw b = s.physical raw b := by
  induction s generalizing chosen with
  | output => rfl
  | source i sign forced rest ih =>
    cases hx : chosen 0 <;> simp [MarkedDAG.subset, hx, MarkedDAG.physical, ih]
  | gate op i j rest ih => simp [MarkedDAG.subset, MarkedDAG.physical, ih]

/-- The same minimum physical circuit satisfies all Hall inequalities
simultaneously. Rechoosing a subset preserves the original physical DAG,
including all original sharing and the output selector. -/
theorem all_subset_neighborhoods (s : MarkedDAG w) (raw : Fin w) (b : Bool)
    (minimum : ∀ c : CutSchedule w,
      (∀ x, (c.observe x).2 = ((s.physical raw b).observe x).2) →
      gates (s.physical raw b) ≤ gates c) (chosen : Nat → Bool) :
    let z := s.subset raw b chosen
    z.sources ≤ z.boundary (fun _ => false) := by
  apply neighborhood_of_minimal _ raw b
  intro c eq
  rw [← physical_size (s.subset raw b chosen) raw b, subset_physical]
  apply minimum c
  intro x
  rw [eq, ← physical_eval, subset_physical]

/-- Pointwise union credit for the at most four events at one successor.
If a raw port is present, its directly pinned cases are excluded by
`rawFree`. Unconditional overlaps still suffice for the deductions. -/
theorem four_trigger_credit (rawFree a b c d : Bool) :
    (rawFree && a).toNat + (rawFree && b).toNat +
      (rawFree && c).toNat + (rawFree && d).toNat ≤
    (rawFree && (a || b || c || d)).toNat +
      (a && b).toNat + (a && c).toNat + (a && d).toNat +
      (b && c).toNat + (b && d).toNat + (c && d).toNat := by
  revert rawFree a b c d
  decide

end PnpResearch.PinMatchingAudit
