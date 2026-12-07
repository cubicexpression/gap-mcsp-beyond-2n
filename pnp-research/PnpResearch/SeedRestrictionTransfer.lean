import PnpResearch.RestrictionTransfer
import PnpResearch.SamplerCircuits
import PnpResearch.SeedRestrictionBudget

namespace PnpResearch

open RestrictionIteration

/-- A one-round restriction distribution and a generator for the remaining
bits. None of these data depend on the putative outer circuit. The only
simplification hypothesis concerns one application to one partial tree. -/
structure SeedRoundSampler (n c : Nat) where
  rounds : List (RowRestriction (2^n))
  fillers : List (Assignment (2^n))
  steps : Nat
  denominator : Nat
  starCost : Nat
  oneCost : Nat
  fillerCost : Nat
  depthBudget : Nat → Nat
  leafBudget : Nat → Nat
  choose : Nat → RowRestriction (2^n) → RestrictionTree (2^n) → RestrictionTree (2^n)
  rounds_pos : 0 < rounds.length
  fillers_pos : 0 < fillers.length
  denominator_pos : 0 < denominator
  num_steps : steps ≤ n
  regular : ∀ i, rounds.countP (fun r => (r i).isNone) * denominator = rounds.length
  live_budget : denominator^steps * 2^(n/3) ≤ 2^n
  independent : KwiseUnbiased (depthBudget steps) fillers
  round_cost : ∀ r ∈ rounds,
    HasCircuitSize (decodeTruthTable (fun i => (r i).isNone)) starCost ∧
    HasCircuitSize (decodeTruthTable (fun i => (r i).getD false)) oneCost
  filler_cost : ∀ x ∈ fillers, HasCircuitSize (decodeTruthTable x) fillerCost
  cheap_budget : fillerCost + steps * (starCost + oneCost + 2) ≤ seedLow n
  initial_budget : ∀ S r : Nat, S^2 ≤ c^2*(2^n)^3 → r ≤ n^2 → 2*(S+r+1) ≤ leafBudget 0
  final_budget : 2*(depthBudget steps + leafBudget steps + (seedHigh n)^2) ≤ 2^(n/3)
  one_round : OneRound rounds (uniformFillings (2^n)) fillRound choose
    depthBudget leafBudget steps 1 (2^(2*n^2))

/-- At this length the concrete sampler laws suffice against every physical
circuit in the Candidate A size and sharing bounds, including all gates
whose restricted computations are nonlinear. -/
theorem SeedRoundSampler.refutes {n c : Nat} (A : SeedRoundSampler n c) (hn : 256 ≤ n)
    (D : Circuit (2^n)) (hr : D.sharedGateCount ≤ n^2) (hs : D.size^2 ≤ c^2*(2^n)^3) :
    ¬ D.decidesGap (seedLow n) (seedHigh n) := by
  let H := histories A.rounds A.steps
  let E : RestrictionExperiment (2^n) (List (RowRestriction (2^n))) :=
    ⟨H, freeRows id, fixedRows id, A.fillers, uniformFillings (2^n)⟩
  have pos : 0 < H.length := by
    simpa [H, length_histories] using Nat.pow_pos A.rounds_pos (n := A.steps)
  have marginal : MarginalsAgree (A.depthBudget A.steps) E.fillers E.reference := by
    intro pins nd h
    rw [show E.fillers = A.fillers from rfl, show E.reference = uniformFillings (2^n) from rfl,
      ←uniformFillings_kwise _ _ pins nd h, ←A.independent pins nd h]
    ac_rfl
  have live : H.length * 2^(n/3) ≤ (H.map (fun h => (freeRows id h).length)).sum := by
    apply Nat.le_of_mul_le_mul_right (hc := Nat.pow_pos A.denominator_pos (n := A.steps))
    have eq := sum_freeRows_histories A.rounds id A.steps 1 A.denominator
      (fun i => by simpa using A.regular i)
    simp only [Nat.one_pow, Nat.mul_one] at eq
    rw [show (H.map (fun h => (freeRows id h).length)).sum * A.denominator^A.steps = _ from eq]
    calc
      _ = H.length * (A.denominator^A.steps * 2^(n/3)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ A.live_budget
  apply E.refutes_gap (K := (seedHigh n)^2) (depth := A.depthBudget A.steps)
    (leaves := A.leafBudget A.steps) (scale := 2^(2*n^2)) (error := A.steps)
    D (Nat.two_pow_pos _) (fun r _ => freeRows_nodup id r) ?_ marginal A.fillers_pos
    (by simp [E, uniformFillings, Nat.two_pow_pos]) ?_ (seed_circuit_count_lt hn)
    (seed_restriction_room hn hr A.num_steps pos A.final_budget live)
  · intro h hh x hx
    have hc := fillAt_hasCircuitSize id h x
      (fun r rh => A.round_cost r (history_subset hh rh)) (A.filler_cost x hx)
    rw [fillAt_eq_fillRows, history_length hh] at hc
    exact circuitComplexity_le_iff.mpr (hasCircuitSize_mono A.cheap_budget hc)
  · intro f _ hf
    have cap : (RestrictionTree.leaf f).maxLeaves ≤ A.leafBudget 0 :=
      Nat.le_trans hf (A.initial_budget _ _ hs hr)
    let trees := treeAt A.choose (.leaf f)
    refine ⟨trees, ?_, ?_⟩
    · intro h hh
      obtain ⟨hd, hl, sound⟩ := iterate_sound A.one_round (.leaf f) (Nat.zero_le _) cap
        (Nat.le_refl A.steps) hh
      refine ⟨hd, hl, fun x b hv => ?_⟩
      have eq := sound x b hv
      change some (f.eval (fillAt (fun r => fillRound (id r)) h x)) = some b at eq
      rw [fillAt_eq_fillRows] at eq
      exact Option.some.inj eq
    · have he := iterate_error A.one_round (.leaf f) (Nat.zero_le _) cap (Nat.le_refl A.steps)
      simpa [E, H, trees, RestrictionExperiment.failureCount, failures, RestrictionTree.eval,
        Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using he

/-- Source-transfer endpoint. Constructing the stated independent rounds
and proving their one-round simplification law would discharge this premise. -/
theorem almostFormulaSeed_of_round_samplers
    (supply : ∀ c cutoff : Nat, ∃ n ≥ cutoff, 256 ≤ n ∧ Nonempty (SeedRoundSampler n c)) :
    AlmostFormulaSeed := by
  intro c cutoff
  obtain ⟨n, large, hn, ⟨A⟩⟩ := supply c cutoff
  exact ⟨n, large, seed_strict_gap hn, A.refutes hn⟩

end PnpResearch
