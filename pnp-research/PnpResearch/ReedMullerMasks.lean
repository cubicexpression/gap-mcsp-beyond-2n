import PnpResearch.ReedMullerSampler
import PnpResearch.ParametricSampler

namespace PnpResearch.ReedMuller

open RestrictionIteration ParametricSampler

private theorem pins_degree {n} (pins : List (Fin n × Bool)) :
    DegreeLE pins.length (matchesPins pins) := by
  induction pins with
  | nil => exact const_degree true
  | cons p ps ih =>
    have lit : DegreeLE 1 (fun x : Assignment n => x p.1 == p.2) := by
      cases p with
      | mk i bit =>
        cases bit
        · simpa using (var_degree i).not
        · simpa using var_degree i
    have eqn : matchesPins (p :: ps) = fun x => (x p.1 == p.2) && matchesPins ps x := by
      funext x; simp [matchesPins]
    rw [eqn]
    simpa only [List.length_cons, Nat.add_comm 1] using lit.and ih

private theorem maskBit_degree {b : Assignment (2^n)} (hb : b ∈ maskBits n) :
    DegreeLE 1 (decodeTruthTable b) := by
  apply xorFamily_degree _ _ hb
  intro col hc
  obtain ⟨pins, hp, rfl⟩ := List.mem_map.mp hc
  rw [decode_encode_truthTable]
  exact (pins_degree pins).mono ((ConjunctionSampler.mem_terms _).mp hp)

private theorem flag_degree {n} (fs : List (Assignment (2^n))) (sub : fs ⊆ maskBits n) :
    DegreeLE fs.length (decodeTruthTable (DyadicRestriction.star fs)) := by
  induction fs with
  | nil => exact const_degree true
  | cons a fs ih =>
    have h := (maskBit_degree (sub (.head _))).and (ih (fun _ hx => sub (.tail _ hx)))
    have eqn : decodeTruthTable (DyadicRestriction.star (a :: fs)) =
        fun x => decodeTruthTable a x && decodeTruthTable (DyadicRestriction.star fs) x := by
      funext x; simp [decodeTruthTable, DyadicRestriction.star]
    rw [eqn]
    exact h.mono (by simp [Nat.add_comm])

/-- A round selects an affine replacement on the product of h affine flags.
Over GF(2) the result is prior + flag * (prior + replacement). -/
theorem overlay_degree {n h R} {b : Assignment (2^n)} (hb : DegreeLE R (decodeTruthTable b))
    (rs : List (RowRestriction (2^n))) (sub : rs ⊆ maskPop n h) :
    DegreeLE (max R 1 + rs.length * h) (decodeTruthTable (HereditaryMenu.overlay rs b)) := by
  induction rs with
  | nil => exact hb.mono (by simpa using Nat.le_max_left R 1)
  | cons r rs ih =>
    have prior := ih (fun _ hx => sub (.tail _ hx))
    obtain ⟨fs, hf, member⟩ := List.mem_flatMap.mp (sub (List.Mem.head _))
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp member
    have flag := flag_degree fs (history_subset hf)
    rw [history_length hf] at flag
    have combined := prior.xor (flag.and (prior.xor (maskBit_degree hv)))
    rw [HereditarySampler.overlay_cons]
    have eqn : decodeTruthTable (fillRound (HereditarySampler.pinRow fs v) (HereditaryMenu.overlay rs b)) =
        (fun x => decodeTruthTable (HereditaryMenu.overlay rs b) x ^^
          (decodeTruthTable (DyadicRestriction.star fs) x &&
          (decodeTruthTable (HereditaryMenu.overlay rs b) x ^^ decodeTruthTable v x))) := by
      funext x
      simp only [decodeTruthTable, fillRound, HereditarySampler.pinRow]
      cases DyadicRestriction.star fs (assignmentIndex x) <;>
        cases HereditaryMenu.overlay rs b (assignmentIndex x) <;> cases v (assignmentIndex x) <;> rfl
    rw [eqn]
    apply combined.mono
    simp only [List.length_cons, Nat.succ_mul]
    omega

end PnpResearch.ReedMuller
