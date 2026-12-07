import PnpResearch.SharingSimulation
import PnpResearch.BranchCompletion

/-! For each guess at the shared wire values, check the defining gates and the
final output in one formula. Each unshared defining gate is inlined. Replacing
each shared value by a constant in later gates keeps the leaf bound linear. -/

namespace PnpResearch

private def checkTranscript {n m : Nat} (D : Circuit n) (env : Fin n → Formula m)
    (bits : List Bool) : Formula m :=
  match D with
  | .output i => if bits.isEmpty then env i else .constant false
  | .gate g rest =>
    let guard := gateFormula g env
    if 1 < rest.uses 0 then
      match bits with
      | [] => .constant false
      | b :: bs => .conj (if b then guard else guard.dual)
          (checkTranscript rest (Fin.cases (.constant b) env) bs)
    else checkTranscript rest (Fin.cases guard env) bits

private theorem eval_checkTranscript {n m : Nat} (D : Circuit n) (env : Fin n → Formula m)
    (bits : List Bool) (x : Assignment m) :
    (checkTranscript D env bits).eval x = true ↔
      D.sharedAnswers (fun i => (env i).eval x) = bits ∧
      D.eval (fun i => (env i).eval x) = true := by
  induction D generalizing bits with
  | output i => cases bits <;> simp [checkTranscript, Circuit.sharedAnswers, Circuit.eval, Formula.eval]
  | gate g rest ih =>
    have envEval (f : Formula m) :
        (fun i => (Fin.cases (motive := fun _ => Formula m) f env i).eval x) =
          extend (f.eval x) (fun i => (env i).eval x) :=
      map_cases (fun t : Formula m => t.eval x) f env
    by_cases h : 1 < rest.uses 0
    · cases bits with
      | nil => simp [checkTranscript, h, Circuit.sharedAnswers, Formula.eval]
      | cons b bs =>
        cases b <;> cases hv : g.eval (fun i => (env i).eval x) <;>
          simp [checkTranscript, h, Circuit.sharedAnswers, Circuit.eval, Formula.eval,
            Formula.eval_dual, ih, envEval, eval_gateFormula, hv]
    · simp only [checkTranscript, h, ↓reduceIte, ih, envEval, eval_gateFormula,
        Circuit.sharedAnswers, Circuit.eval]

private theorem forks_checkTranscript {n m : Nat} (D : Circuit n) (env : Fin n → Formula m)
    (bits : List Bool) :
    (checkTranscript D env bits).forks ≤
      D.size + D.sharedGateCount + wireCostMass D (fun i => (env i).forks) := by
  induction D generalizing bits with
  | output i =>
    cases bits <;> simp [checkTranscript, Formula.forks, Circuit.size, Circuit.sharedGateCount,
      wireCostMass_output]
  | gate g rest ih =>
    let w := fun i => (env i).forks
    let guard := gateFormula g env
    have hg : guard.forks ≤ gateCostMass g w + 1 := forks_gateFormula g env
    by_cases h : 1 < rest.uses 0
    · cases bits with
      | nil => simp [checkTranscript, h, Formula.forks]
      | cons b bs =>
        have hb := ih (Fin.cases (.constant b) env) bs
        rw [map_cases] at hb
        have hm := wireCostMass_gate g rest w 0
        simp only [Nat.mul_zero, Nat.add_zero] at hm
        have hguard : (if b then guard else guard.dual).forks = guard.forks := by
          cases b <;> simp [Formula.forks_dual]
        change _ ≤ _ + _ + wireCostMass (.gate g rest) w
        simp only [checkTranscript, h, ↓reduceIte, Formula.forks, Circuit.size, Circuit.sharedGateCount]
        change (if b then guard else guard.dual).forks + _ + 1 ≤ _
        rw [hguard]
        change (checkTranscript rest (Fin.cases (.constant b) env) bs).forks ≤
          rest.size + rest.sharedGateCount + wireCostMass rest (Fin.cases 0 w) at hb
        omega
    · have hm := wireCostMass_gate g rest w guard.forks
      have hone : rest.uses 0 * guard.forks ≤ guard.forks := by
        simpa using Nat.mul_le_mul_right guard.forks (show rest.uses 0 ≤ 1 by omega)
      have hb := ih (Fin.cases guard env) bits
      rw [map_cases] at hb
      change _ ≤ rest.size + rest.sharedGateCount + wireCostMass rest (Fin.cases guard.forks w) at hb
      change _ ≤ _ + _ + wireCostMass (.gate g rest) w
      simp only [checkTranscript, h, ↓reduceIte, Circuit.size, Circuit.sharedGateCount, Nat.add_zero]
      change (checkTranscript rest (Fin.cases guard env) bits).forks ≤ _
      omega

def Circuit.transcriptFormula {n : Nat} (D : Circuit n) (bits : List Bool) : Formula n :=
  checkTranscript D (fun i => .literal i true) bits

theorem Circuit.eval_transcriptFormula {n : Nat} (D : Circuit n) (bits : List Bool)
    (x : Assignment n) :
    (D.transcriptFormula bits).eval x = true ↔ D.sharedAnswers x = bits ∧ D.eval x = true := by
  exact eval_checkTranscript D (fun i => .literal i true) bits x

theorem Circuit.leaves_transcriptFormula {n : Nat} (D : Circuit n) (bits : List Bool) :
    (D.transcriptFormula bits).leaves ≤ D.size + D.sharedGateCount + 1 := by
  rw [Formula.leaves_eq]
  apply Nat.add_le_add_right
  simpa only [Circuit.transcriptFormula, Formula.forks, wireCostMass_zero, Nat.add_zero] using
    forks_checkTranscript D (fun i => .literal i true) bits

theorem Circuit.length_sharedAnswers {n : Nat} (D : Circuit n) (x : Assignment n) :
    (D.sharedAnswers x).length = D.sharedGateCount := by
  induction D with
  | output => rfl
  | gate g rest ih =>
    by_cases h : 1 < rest.uses 0 <;> simp [sharedAnswers, sharedGateCount, h, ih]

/-- The accepting tables have a cover by exactly one indexed literal formula
per possible transcript. On an accepted input the actual transcript is forced. -/
theorem Circuit.exists_transcript_formulas {n : Nat} (D : Circuit n) (hn : 0 < n) :
    ∃ F : Fin (2 ^ D.sharedGateCount) → Formula n,
      (∀ j, (F j).LiteralOnly ∧ (F j).leaves ≤ 2 * (D.size + D.sharedGateCount + 1) ∧
        ∀ x, (F j).eval x = true ↔
          D.sharedAnswers x = List.ofFn (indexAssignment D.sharedGateCount j) ∧ D.eval x = true) ∧
      ∀ x, D.eval x = true ↔ ∃ j, (F j).eval x = true := by
  let bits := fun j => List.ofFn (indexAssignment D.sharedGateCount j)
  have witnesses (j) := (D.transcriptFormula (bits j)).exists_literal_only ⟨0, hn⟩
  let F := fun j => Classical.choose (witnesses j)
  have spec (j) := Classical.choose_spec (witnesses j)
  have semantics (j) (x) : (F j).eval x = true ↔ D.sharedAnswers x = bits j ∧ D.eval x = true := by
    rw [show (F j).eval x = _ from (spec j).2.1 x]
    exact D.eval_transcriptFormula _ x
  refine ⟨F, fun j => ⟨(spec j).1,
    Nat.le_trans (spec j).2.2 (Nat.mul_le_mul_left _ (D.leaves_transcriptFormula _)),
    semantics j⟩, ?_⟩
  intro x
  constructor
  · intro accepted
    let actual : Assignment D.sharedGateCount := fun i =>
      (D.sharedAnswers x).get (i.cast (D.length_sharedAnswers x).symm)
    refine ⟨assignmentIndex actual, (semantics _ x).mpr ⟨?_, accepted⟩⟩
    simp only [bits, indexAssignment_assignmentIndex]
    apply List.ext_getElem <;> simp [actual, D.length_sharedAnswers]
  · rintro ⟨j, hj⟩
    exact ((semantics j x).mp hj).2

end PnpResearch
