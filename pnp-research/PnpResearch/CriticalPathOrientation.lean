import Std

namespace PnpResearch

/-- The ten binary truth functions essential in both operands. An AND with
signed inputs and output covers all eight nonlinear functions. -/
inductive SignedPathGate where
  | xorGate (outputSign : Bool)
  | andGate (leftSign rightSign outputSign : Bool)

namespace SignedPathGate

def eval : SignedPathGate → Bool → Bool → Bool
  | .xorGate out, x, y => (x ^^ y) ^^ out
  | .andGate l r out, x, y => ((x ^^ l) && (y ^^ r)) ^^ out

/-- The signed forms cover arbitrary normalized gates of the full binary basis. -/
theorem exists_for_essential (f : Bool → Bool → Bool)
    (left : ∃ y, f false y ≠ f true y) (right : ∃ x, f x false ≠ f x true) :
    ∃ g : SignedPathGate, ∀ x y, g.eval x y = f x y := by
  let table (a b c d x y : Bool) := if x then (if y then d else c) else (if y then b else a)
  have classify : ∀ a b c d : Bool,
      (∃ y, table a b c d false y ≠ table a b c d true y) →
      (∃ x, table a b c d x false ≠ table a b c d x true) →
      ∃ affine l r out : Bool, ∀ x y,
        (if affine then xorGate out else andGate l r out).eval x y = table a b c d x y := by
    decide
  have reconstruct (x y : Bool) :
      table (f false false) (f false true) (f true false) (f true true) x y = f x y := by
    cases x <;> cases y <;> rfl
  obtain ⟨affine, l, r, out, h⟩ := classify (f false false) (f false true) (f true false)
    (f true true) (by simpa only [reconstruct] using left) (by simpa only [reconstruct] using right)
  exact ⟨if affine then xorGate out else andGate l r out, fun x y => (h x y).trans (reconstruct x y)⟩

/-- Restrict the opposite operand, allowing the path to enter either port. -/
def restrict (g : SignedPathGate) (pathOnRight side input : Bool) : Bool :=
  if pathOnRight then g.eval side input else g.eval input side

theorem restrict_nonlinear (l r out pathOnRight side input : Bool) :
    (andGate l r out).restrict pathOnRight side input =
      if side ^^ (if pathOnRight then l else r) then
        input ^^ ((if pathOnRight then r else l) ^^ out) else out := by
  revert l r out pathOnRight side input
  decide

theorem restrict_affine (out pathOnRight side input : Bool) :
    (xorGate out).restrict pathOnRight side input = (input ^^ (side ^^ out)) := by
  revert out pathOnRight side input
  decide

/-- Two nonlinear gates on the sides incident to the same triangle vertex
can both be disabled by fixing the two other source bits. The opposite
gate may compute any Boolean function. -/
theorem triangle_collision (l₁ r₁ o₁ l₂ r₂ o₂ : Bool) (opposite : Bool → Bool → Bool) :
    ∃ y z : Bool, ∀ x : Bool,
      ((andGate l₁ r₁ o₁).eval x y, opposite y z, (andGate l₂ r₂ o₂).eval z x) =
        (o₁, opposite y z, o₂) := by
  exact ⟨r₁, l₂, fun x => by simp [eval]⟩

/-- One assignment disables every nonlinear gate incident to a star center.
Each gate may use either port for the center. Only the distinct physical
neighbor rows are overwritten in the supplied background. -/
theorem star_collision {ι ρ : Type} [DecidableEq ρ] (ports : List ι) (neighbor : ι → ρ)
    (pathOnRight left right out : ι → Bool) (background : ρ → Bool)
    (distinct : (ports.map neighbor).Nodup) :
    ∃ values : ρ → Bool, (∀ r, r ∉ ports.map neighbor → values r = background r) ∧
      ∀ i ∈ ports, ∀ x, (andGate (left i) (right i) (out i)).restrict
        (pathOnRight i) (values (neighbor i)) x = out i := by
  induction ports with
  | nil => exact ⟨background, by simp, by simp⟩
  | cons i ps ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp distinct
    obtain ⟨tailValues, keep, disable⟩ := ih rest
    let values (r : ρ) := if r = neighbor i then
      (if pathOnRight i then left i else right i) else tailValues r
    refine ⟨values, ?_, ?_⟩
    · intro r h
      have hr : r ≠ neighbor i ∧ r ∉ ps.map neighbor := by simpa using h
      simpa only [values, ite_eq_right hr.1] using keep r hr.2
    · intro j hj x
      rcases List.mem_cons.mp hj with h | h
      · subst j
        simp [values, restrict_nonlinear]
      · have ne : neighbor j ≠ neighbor i := by
          intro eq
          apply fresh
          rw [← eq]
          exact List.mem_map.mpr ⟨j, h, rfl⟩
        simpa only [values, ite_eq_right ne] using disable j h x

end SignedPathGate

structure CriticalPathStep where
  gate : SignedPathGate
  pathOnRight : Bool
  side : Bool

namespace CriticalPathStep

def enabled (s : CriticalPathStep) : Bool :=
  match s.gate with
  | .xorGate _ => true
  | .andGate l r _ => s.side ^^ (if s.pathOnRight then l else r)

def sign (s : CriticalPathStep) : Bool :=
  match s.gate with
  | .xorGate out => s.side ^^ out
  | .andGate l r out => (if s.pathOnRight then r else l) ^^ out

private theorem eval_at (s : CriticalPathStep) (x : Bool) :
    s.gate.restrict s.pathOnRight s.side x = if s.enabled then x ^^ s.sign
      else s.gate.restrict s.pathOnRight s.side false := by
  obtain ⟨g, right, side⟩ := s
  cases g with
  | xorGate out => exact SignedPathGate.restrict_affine ..
  | andGate l r out =>
    simp only [enabled, sign, SignedPathGate.restrict_nonlinear]
    cases right <;> cases side <;> cases l <;> cases r <;> rfl

end CriticalPathStep

namespace CriticalPath

/-- Evaluate a chronological path using its recorded side operands. -/
def eval : List CriticalPathStep → Bool → Bool
  | [], x => x
  | s :: rest, x => eval rest (s.gate.restrict s.pathOnRight s.side x)

/-- XOR of the fixed nonlinear signs, affine output signs and affine side bits. -/
def sign : List CriticalPathStep → Bool
  | [] => false
  | s :: rest => s.sign ^^ sign rest

theorem eval_orientation (path : List CriticalPathStep) (x : Bool) :
    eval path x = if path.all CriticalPathStep.enabled then x ^^ sign path else eval path false := by
  induction path generalizing x with
  | nil => cases x <;> rfl
  | cons s rest ih =>
    have hx := CriticalPathStep.eval_at s x
    cases hs : s.enabled with
    | false =>
      simp [hs] at hx
      simpa [eval, hs] using congrArg (eval rest) hx
    | true =>
      simp [hs] at hx
      cases hr : rest.all CriticalPathStep.enabled with
      | false =>
        have collapse (v) : eval rest v = eval rest false := by simpa [hr] using ih v
        simp [eval, hs, hr, hx]
        exact (collapse _).trans (collapse _).symm
      | true =>
        simpa [eval, sign, hs, hr, hx, Bool.xor_assoc] using ih (x ^^ s.sign)

theorem nonconstant_iff_enabled (path : List CriticalPathStep) :
    eval path false ≠ eval path true ↔ path.all CriticalPathStep.enabled = true := by
  cases h : path.all CriticalPathStep.enabled
  · have ht := eval_orientation path true
    simp [h] at ht
    simp [ht]
  · have hf := eval_orientation path false
    have ht := eval_orientation path true
    simp [h] at hf ht
    rw [hf, ht]
    cases sign path <;> decide

end CriticalPath
end PnpResearch
