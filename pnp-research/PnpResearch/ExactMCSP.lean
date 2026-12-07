import PnpResearch.IsolationGapBound
import PnpResearch.GateListIR

/-! Read through `lower_bound` for the statement. The local lemma below it
identifies gate-list circuits with the representation used in the proof. -/
namespace PnpResearch.ExactMCSP

/-- A gate names its output wire, an arbitrary two-input Boolean function,
and two operand wires. The same wire may be read any number of times. -/
abbrev Gate := AffineFrontExtraction.Gate

/-- A single-output Boolean circuit in topological order. Inputs have names
0 through w−1. Gate names are fresh, each operand is already available, and
the output names an available wire (possibly an input). -/
structure Circuit (w : Nat) where
  gates : List Gate
  output : Nat
  valid : GateListIR.WellFormed w gates output

/-- Evaluate the gates in order and read the output wire. -/
def Circuit.eval (c : Circuit w) (x : Fin w → Bool) : Bool :=
  GateListIR.evalGates w c.gates x c.output

/-- A table is a YES instance exactly when a circuit of at most s gates
computes its value on every row. Both circuits use the full binary basis. -/
def IsYes (n s : Nat) (table : Fin (2 ^ n) → Bool) : Prop :=
  ∃ inner : Circuit n, inner.gates.length ≤ s ∧
    ∀ x, inner.eval x = table (assignmentIndex x)

/-- For any rational a/b below 2 + (log₂ 7 − 2)/14 (written exactly in
natural numbers), every exact MCSP decider in the stated threshold range
eventually needs at least (a/b)·2^n gates. -/
theorem lower_bound (a b k : Nat) (hb : 0 < b)
    (slope : a ≤ 2*b ∨ 2^(14*a - 26*b) < 7^b) (hk : 2 ≤ k) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ s : Nat, n^5 ≤ s^3 → s ≤ 2^(n - n/k) →
      ∀ outer : Circuit (2^n),
        (∀ table, outer.eval table = true ↔ IsYes n s table) →
        a * 2^n ≤ b * outer.gates.length := by
  obtain ⟨n₀, bound⟩ := IsolationGapBound.binary_exact_mcsp_5_3_slope_eventually
    a b k ⟨hb, slope⟩ (by omega)
  refine ⟨n₀, fun n hn s lo hi c correct => ?_⟩
  have spec := GateListIR.compileGates_spec _ c.gates c.output c.valid
  rw [← spec.1]
  apply bound n hn s lo hi _ spec.2.1 (fun bits => bits = [true])
  intro f
  rw [(spec.2.2.1 _).1]
  simpa [Circuit.eval] using (correct (encodeTruthTable f)).trans (isYes_iff f s)
where
  isYes_iff {n : Nat} (f : BoolFunction n) (s : Nat) :
      IsYes n s (encodeTruthTable f) ↔ BinaryBasisCatalog.Fits f s := by
    have row (x : Assignment n) : encodeTruthTable f (assignmentIndex x) = f x :=
      congrFun (decode_encode_truthTable f) x
    constructor
    · rintro ⟨c, size, computes⟩
      have spec := GateListIR.compileGates_spec n c.gates c.output c.valid
      exact ⟨_, spec.1 ▸ size, fun x => (spec.2.2.1 x).1.trans
        (congrArg List.singleton ((computes x).trans (row x)))⟩
    · rintro ⟨d, size, computes⟩
      have one := AnchorProjection.output_length d (fun _ => false)
      rw [computes] at one
      have spec := GateListIR.ordered_spec d one.symm
      have length {w} (e : CutSchedule w) (i : Nat) (name : Fin w → Nat) :
          (AffineFrontExtraction.ordered e i name).length = PinMatchingAudit.gates e := by
        induction e generalizing i with
        | outputs => rfl
        | gate _ _ _ _ _ ih => simp [AffineFrontExtraction.ordered, PinMatchingAudit.gates, ih, Nat.add_comm]
      refine ⟨⟨_, _, spec.1⟩, by simpa only [length] using size, fun x => ?_⟩
      exact (List.cons.inj ((spec.2.1 x).1.symm.trans (computes x))).1.trans (row x).symm

end PnpResearch.ExactMCSP
