import PnpResearch.TranscriptFormula
import PnpResearch.RestrictionFiller
import PnpResearch.RestrictionSampling
import PnpResearch.SeedQueryBound

namespace PnpResearch

/-- Each restriction history is paired with every filling, independently.
The reference population is the one on which a simplification bound was proved. -/
structure RestrictionExperiment (w : Nat) (ρ : Type) where
  histories : List ρ
  free : ρ → List (Fin w)
  fixed : ρ → Assignment w
  fillers : List (Assignment w)
  reference : List (Assignment w)

namespace RestrictionExperiment

def failureCount {w : Nat} (histories : List ρ) (xs : List (Assignment w))
    (trees : ρ → RestrictionTree w) : Nat :=
  (histories.map fun r => xs.countP (fun x => ((trees r).eval x).isNone)).sum

/-- The restriction theorem supplies a small, pointwise correct partial tree
for every history and bounds the failure probability averaged over histories
and reference fillings. -/
def Simplifies {w : Nat} (E : RestrictionExperiment w ρ) (f : Formula w)
    (depth leaves scale error : Nat) : Prop :=
  ∃ trees : ρ → RestrictionTree w,
    (∀ r ∈ E.histories, (trees r).depth ≤ depth ∧ (trees r).maxLeaves ≤ leaves ∧
      ∀ x b, (trees r).eval x = some b → f.eval (fillRows (E.free r) (E.fixed r) x) = b) ∧
    failureCount E.histories E.reference trees * scale ≤
      E.histories.length * E.reference.length * error

private def pairs (rs : List ρ) (xs : List α) : List (ρ × α) :=
  rs.flatMap (fun r => xs.map (fun x => (r,x)))

private theorem mem_pairs {rs : List ρ} {xs : List α} {r : ρ} {x : α} :
    (r,x) ∈ pairs rs xs ↔ r ∈ rs ∧ x ∈ xs := by simp [pairs]

private theorem length_pairs (rs : List ρ) (xs : List α) :
    (pairs rs xs).length = rs.length * xs.length := by
  induction rs with
  | nil => simp [pairs]
  | cons r rs ih => simpa [pairs, Nat.succ_mul, Nat.add_comm] using ih

private theorem sum_pairs (rs : List ρ) (xs : List α) (live : ρ → Nat) :
    ((pairs rs xs).map (fun s => live s.1)).sum = (rs.map live).sum * xs.length := by
  induction rs with
  | nil => simp [pairs]
  | cons r rs ih =>
    change (((xs.map (fun x => (r,x))) ++ pairs rs xs).map _).sum = _
    simp [List.map_map, Function.comp_def, List.map_const', List.sum_replicate_nat,
      ih, Nat.mul_add, Nat.mul_comm]

private theorem failures_pairs {w : Nat} (rs : List ρ) (xs : List (Assignment w))
    (trees : ρ → RestrictionTree w) :
    (pairs rs xs).countP (fun s => ((trees s.1).eval s.2).isNone) = failureCount rs xs trees := by
  simp [pairs, failureCount, List.countP_flatMap, Function.comp_def]

private theorem failureCount_transfer {w k : Nat} (rs : List ρ)
    {xs ys : List (Assignment w)} (h : MarginalsAgree k xs ys) (trees : ρ → RestrictionTree w)
    (hd : ∀ r ∈ rs, (trees r).depth ≤ k) :
    failureCount rs xs trees * ys.length = failureCount rs ys trees * xs.length := by
  induction rs with
  | nil => simp [failureCount]
  | cons r rs ih =>
    have step := (trees r).failureTree.count_eq_of_marginals h
      (by simpa [RestrictionTree.depth_failureTree] using hd r (by simp))
    rw [show (trees r).failureTree.eval = (fun x => ((trees r).eval x).isNone) from
      funext (trees r).eval_failureTree] at step
    have tail := ih (fun s hs => hd s (by simp [hs]))
    simp only [failureCount, List.map_cons, List.sum_cons, Nat.add_mul] at tail ⊢
    omega

/-- A bound stated on one reference population also holds for independent
cheap fillers with the same marginals through the trees' decision depth. -/
theorem failureCount_le_of_marginals {w k scale error : Nat} (E : RestrictionExperiment w ρ)
    (trees : ρ → RestrictionTree w) (h : MarginalsAgree k E.fillers E.reference)
    (hn : 0 < E.reference.length) (hd : ∀ r ∈ E.histories, (trees r).depth ≤ k)
    (hb : failureCount E.histories E.reference trees * scale ≤
      E.histories.length * E.reference.length * error) :
    failureCount E.histories E.fillers trees * scale ≤ E.histories.length * E.fillers.length * error := by
  apply Nat.le_of_mul_le_mul_right (hc := hn)
  have transfer := failureCount_transfer E.histories h trees hd
  calc
    _ = (failureCount E.histories E.fillers trees * E.reference.length) * scale := by ac_rfl
    _ = (failureCount E.histories E.reference trees * scale) * E.fillers.length := by
        rw [transfer]; ac_rfl
    _ ≤ (E.histories.length * E.reference.length * error) * E.fillers.length :=
      Nat.mul_le_mul_right _ hb
    _ = _ := by ac_rfl

/-- Finite transfer from low-error formula simplification to the actual
Gap-MCSP circuit. All costs and failure estimates precede the choice of its
accepting transcript. The conclusion uses the local inclusive NO threshold. -/
theorem refutes_gap {n a b depth leaves scale error K : Nat} (E : RestrictionExperiment (2^n) ρ)
    (D : Circuit (2^n)) (hb : 0 < b) (nd : ∀ r ∈ E.histories, (E.free r).Nodup)
    (cheap : ∀ r ∈ E.histories, ∀ x ∈ E.fillers,
      GapYes a (decodeTruthTable (fillRows (E.free r) (E.fixed r) x)))
    (hm : MarginalsAgree depth E.fillers E.reference)
    (hx : 0 < E.fillers.length) (hy : 0 < E.reference.length)
    (simplify : ∀ f : Formula (2^n), f.LiteralOnly → f.leaves ≤ 2*(D.size+D.sharedGateCount+1) →
      E.Simplifies f depth leaves scale error)
    (count : circuitCountBound n (b-1) < 2^K)
    (room : E.histories.length * (depth + leaves + K) * scale +
      2^D.sharedGateCount * (E.histories.length * error) * 2^n <
      (E.histories.map fun r => (E.free r).length).sum * scale) :
    ¬ D.decidesGap a b := by
  classical
  intro correct
  obtain ⟨F, spec, cover⟩ := D.exists_transcript_formulas (Nat.two_pow_pos _)
  have models j := simplify (F j) (spec j).1 (spec j).2.1
  let tree j := Classical.choose (models j)
  have model j := Classical.choose_spec (models j)
  let labels := List.finRange (2^D.sharedGateCount)
  let outcomes := pairs E.histories E.fillers
  let live (s : ρ × Assignment (2^n)) := (E.free s.1).length
  let cutoff := depth + leaves + K
  let bad j (s : ρ × Assignment (2^n)) := (((tree j s.1).eval s.2).isNone)
  have hwidth (s) (hs : s ∈ outcomes) : live s ≤ 2^n := by
    obtain ⟨r,x⟩ := s
    have h := (nd r (mem_pairs.mp hs).1).length_le_of_subset (fun i _ => List.mem_finRange i)
    simpa [live] using h
  have hbad (j) (_ : j ∈ labels) :
      outcomes.countP (bad j) * scale ≤ E.histories.length * E.fillers.length * error := by
    rw [show outcomes.countP (bad j) = failureCount E.histories E.fillers (tree j)
      from failures_pairs ..]
    exact E.failureCount_le_of_marginals (tree j) hm hy
      (fun r hr => ((model j).1 r hr).1) (model j).2
  have room' := Nat.mul_lt_mul_of_pos_right room hx
  have space : outcomes.length * cutoff * scale +
      labels.length * (E.histories.length * E.fillers.length * error) * 2^n <
      (outcomes.map live).sum * scale := by
    have mass := sum_pairs E.histories E.fillers (fun r => (E.free r).length)
    change (outcomes.map live).sum = _ at mass
    rw [mass]
    simp only [outcomes, labels, cutoff, length_pairs, List.length_finRange]
    simpa only [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using room'
  obtain ⟨⟨r,x⟩, inside, plenty, good⟩ := exists_common_restriction outcomes labels live bad
    (2^n) cutoff scale _ hwidth hbad space
  have ⟨hr,hx'⟩ := mem_pairs.mp inside
  let y := fillRows (E.free r) (E.fixed r) x
  have accepts : D.eval y = true := by
    simpa [encode_decode_truthTable] using correct.1 _ (cheap r hr x hx')
  obtain ⟨j,hj⟩ := (cover y).mp accepts
  obtain ⟨hdepth, hleaves, sound⟩ := (model j).1 r hr
  have ht : (tree j r).eval x = some true := by
    have hgood := good j (List.mem_finRange j)
    change ((tree j r).eval x).isNone = false at hgood
    cases h : (tree j r).eval x with
    | none => simp [h] at hgood
    | some b =>
      have eq := sound x b h
      exact congrArg some (eq.symm.trans hj)
  apply (tree j r).accepting_leaf_refutes_gap hb D (E.free r) (nd r hr) (E.fixed r) x ht
    (fun z hz => ((spec j).2.2 _ |>.mp (sound z true hz)).2) _ correct
  apply Nat.lt_of_lt_of_le count
  apply Nat.pow_le_pow_right (by decide)
  change depth + leaves + K < (E.free r).length at plenty
  change (tree j r).depth ≤ depth at hdepth
  change (tree j r).maxLeaves ≤ leaves at hleaves
  omega

end RestrictionExperiment
end PnpResearch
