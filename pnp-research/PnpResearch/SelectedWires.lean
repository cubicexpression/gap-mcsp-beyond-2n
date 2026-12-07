import PnpResearch.BranchCompletion

/-! A selected transcript records only the chosen shared wires. Describe
the output on that transcript by any agreeing total Boolean polynomial. -/

namespace PnpResearch
namespace Circuit

/-- The next gate in a circuit with `m` available wires creates absolute wire
`m`. The selection is read only for a genuinely shared gate. -/
def selectedAnswers {m : Nat} (D : Circuit m) (keep : Nat → Bool) (x : Assignment m) :
    List Bool :=
  match D with
  | .output _ => []
  | .gate g rest =>
    let v := g.eval x
    let tail := rest.selectedAnswers keep (extend v x)
    if 1 < rest.uses 0 ∧ keep m = true then v :: tail else tail

theorem selectedAnswers_all {m : Nat} (D : Circuit m) (x : Assignment m) :
    D.selectedAnswers (fun _ => true) x = D.sharedAnswers x := by
  induction D with
  | output => rfl
  | gate g rest ih => simp [selectedAnswers, sharedAnswers, ih]

theorem selectedAnswers_none {m : Nat} (D : Circuit m) (x : Assignment m) :
    D.selectedAnswers (fun _ => false) x = [] := by
  induction D with
  | output => rfl
  | gate g rest ih => simp [selectedAnswers, ih]

def selectedBranch {m : Nat} (D : Circuit m) (keep : Nat → Bool) (x : Assignment m) :
    List Bool × Bool := (D.selectedAnswers keep x, D.eval x)

def transcriptIndicator {m : Nat} (D : Circuit m) (keep : Nat → Bool) (base : Assignment m)
    (rows : List (Fin m)) (w : Assignment rows.length) : ANF rows.length :=
  ANF.ofFunction fun z => decide (D.selectedAnswers keep (writePattern rows z base) =
    D.selectedAnswers keep (writePattern rows w base))

def selectedBranchIndicator {m : Nat} (D : Circuit m) (keep : Nat → Bool) (base : Assignment m)
    (rows : List (Fin m)) (w : Assignment rows.length) : ANF rows.length :=
  ANF.ofFunction fun z => decide (D.selectedBranch keep (writePattern rows z base) =
    D.selectedBranch keep (writePattern rows w base))

/-- Off-transcript values of the extension are arbitrary, including values
at promised inputs. On-transcript agreement covers off-promise inputs too. -/
def residualAgrees {m : Nat} (D : Circuit m) (keep : Nat → Bool) (base : Assignment m)
    (rows : List (Fin m)) (w : Assignment rows.length) (q : ANF rows.length) : Prop :=
  ∀ z, D.selectedAnswers keep (writePattern rows z base) =
    D.selectedAnswers keep (writePattern rows w base) → q.eval z = D.eval (writePattern rows z base)

theorem selectedBranchIndicator_spec {m : Nat} (D : Circuit m) (keep : Nat → Bool)
    (base : Assignment m) (rows : List (Fin m)) (w z : Assignment rows.length) :
    (D.selectedBranchIndicator keep base rows w).eval z = true ↔
      D.selectedBranch keep (writePattern rows z base) = D.selectedBranch keep (writePattern rows w base) := by
  simp [selectedBranchIndicator, ANF.eval_ofFunction]

/-- Boolean multiplication by the transcript indicator makes the choice of
an off-transcript extension irrelevant, including after ANF cancellation. -/
theorem selectedBranchIndicator_factor {m : Nat} (D : Circuit m) (keep : Nat → Bool)
    (base : Assignment m) (rows : List (Fin m)) (w : Assignment rows.length)
    (q : ANF rows.length) (hq : D.residualAgrees keep base rows w q) :
    D.selectedBranchIndicator keep base rows w =
      (D.transcriptIndicator keep base rows w).mul
        (DegreeQueryTree.answerFactor q (D.eval (writePattern rows w base))) := by
  unfold selectedBranchIndicator
  rw [← ANF.ofFunction_eval ((D.transcriptIndicator keep base rows w).mul _)]
  apply congrArg ANF.ofFunction
  funext z
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, selectedBranch, Prod.mk.injEq, ANF.eval_mul,
    Bool.and_eq_true_iff, transcriptIndicator, ANF.eval_ofFunction, DegreeQueryTree.eval_factor]
  exact ⟨fun ⟨hs, ho⟩ => ⟨hs, (hq z hs).trans ho⟩,
    fun ⟨hs, hq'⟩ => ⟨hs, (hq z hs).symm.trans hq'⟩⟩

theorem selectedBranch_degree_le {m : Nat} (D : Circuit m) (keep : Nat → Bool)
    (base : Assignment m) (rows : List (Fin m)) (w : Assignment rows.length)
    (q : ANF rows.length) (hq : D.residualAgrees keep base rows w q) :
    (D.selectedBranchIndicator keep base rows w).degree ≤
      (D.transcriptIndicator keep base rows w).degree + q.degree := by
  rw [D.selectedBranchIndicator_factor keep base rows w q hq]
  exact Nat.le_trans (ANF.degree_mul_le _ _)
    (Nat.add_le_add_left (DegreeQueryTree.degree_answerFactor_le _ _) _)

/-- Use the exact joint degree for `d`, or use `selectedBranch_degree_le`
with a residual description. The completions agree on the chosen wires and
on the actual circuit output, and respect the fixed rows of the face. -/
theorem selected_degree_collision {n a b s₀ d : Nat} (hn : 0 < n) (hg : a < b)
    (D : Circuit (2^n)) (keep : Nat → Bool) (base : BoolFunction n) (hb : HasCircuitSize base s₀)
    (rows : List (Fin (2^n))) (hd : rows.Nodup) (hzero : ∀ i ∈ rows, encodeTruthTable base i = false)
    (w : Assignment rows.length) (hdeg : (D.selectedBranchIndicator keep (encodeTruthTable base) rows w).degree ≤ d)
    (hp : s₀ + 2*n*d ≤ a) (hc : circuitCountBound n (b-1) < 2^(rows.length-d)) :
    ∃ yes no : BoolFunction n, GapYes a yes ∧ GapNo b no ∧
      (∀ f ∈ [yes, no], (∀ i, i ∉ rows → encodeTruthTable f i = encodeTruthTable base i) ∧
        D.selectedBranch keep (encodeTruthTable f) = D.selectedBranch keep (writePattern rows w (encodeTruthTable base))) ∧
      ¬ D.decidesGap a b := by
  let p := D.selectedBranchIndicator keep (encodeTruthTable base) rows w
  have hit := (D.selectedBranchIndicator_spec keep (encodeTruthTable base) rows w w).mpr rfl
  obtain ⟨yes, no, hy, hno, both⟩ := branch_degree_completion_dichotomy hn hg base hb rows hd
    hzero p ⟨w, hit⟩ (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hdeg) s₀) hp)
    (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hdeg rows.length)))
  have spec (f) (hf : f ∈ [yes,no]) :
      (∀ i, i ∉ rows → encodeTruthTable f i = encodeTruthTable base i) ∧
      D.selectedBranch keep (encodeTruthTable f) = D.selectedBranch keep (writePattern rows w (encodeTruthTable base)) := by
    obtain ⟨z, hz, he⟩ := both f hf
    rw [he]
    exact ⟨fun i hi => by simp [writePattern, hi], (D.selectedBranchIndicator_spec keep _ _ w z).mp hz⟩
  exact ⟨yes, no, hy, hno, spec, gap_collision_refutes hy hno
    (congrArg Prod.snd ((spec yes (by simp)).2.trans (spec no (by simp)).2.symm))⟩

/-- The selected branch through an actual cheap base needs only a count
certificate. The base need not be zero on the free rows. -/
theorem selected_degree_at_base {n a b d : Nat} (hg : a < b)
    (D : Circuit (2^n)) (keep : Nat → Bool) (base : BoolFunction n) (hb : GapYes a base)
    (rows : List (Fin (2^n))) (hd : rows.Nodup)
    (hdeg : (D.selectedBranchIndicator keep (encodeTruthTable base) rows
      (encodeTruthTable base ∘ rows.get)).degree ≤ d)
    (hc : circuitCountBound n (b-1) < 2^(rows.length-d)) :
    ∃ no : BoolFunction n, GapNo b no ∧
      (∀ i, i ∉ rows → encodeTruthTable no i = encodeTruthTable base i) ∧
      D.selectedBranch keep (encodeTruthTable no) = D.selectedBranch keep (encodeTruthTable base) ∧
      ¬ D.decidesGap a b := by
  let table := encodeTruthTable base
  let w := table ∘ rows.get
  let p := D.selectedBranchIndicator keep table rows w
  have same : writePattern rows w table = table := by
    funext i
    by_cases hi : i ∈ rows
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hi
      exact writePattern_get rows hd w table j
    · simp [writePattern, hi]
  have hit := (D.selectedBranchIndicator_spec keep table rows w w).mpr rfl
  obtain ⟨no, hno, z, hz, he⟩ := branch_degree_hard_completion (by omega) table rows hd p
    ⟨w, hit⟩ (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hdeg rows.length)))
  have eq : D.selectedBranch keep (encodeTruthTable no) = D.selectedBranch keep table := by
    simpa only [he, same] using (D.selectedBranchIndicator_spec keep table rows w z).mp hz
  exact ⟨no, hno, fun i hi => by simp [he, writePattern, hi, table], eq,
    gap_collision_refutes hb hno (congrArg Prod.snd eq.symm)⟩

/-- On the full-cube zero transcript, every correct seed separator must pay
near-full total degree, whatever shared wires it keeps. The output extension
only needs to agree on this selected transcript. -/
theorem seed_selected_degree_tradeoff {n : Nat} (hn : 256 ≤ n) (D : Circuit (2^n))
    (correct : D.decidesGap (seedLow n) (seedHigh n)) (keep : Nat → Bool)
    (q : ANF (List.finRange (2^n)).length)
    (hq : D.residualAgrees keep (fun _ => false) (List.finRange _) (fun _ => false) q) :
    2^n < (D.transcriptIndicator keep (fun _ => false) (List.finRange _) (fun _ => false)).degree +
      q.degree + seedHigh n ^ 2 := by
  apply Nat.lt_of_not_ge
  intro small
  let rows := List.finRange (2^n)
  let d := (D.transcriptIndicator keep (fun _ => false) rows (fun _ => false)).degree + q.degree
  change d + seedHigh n ^ 2 ≤ 2^n at small
  have count : circuitCountBound n (seedHigh n - 1) < 2^(rows.length - d) := by
    have le : seedHigh n ^ 2 ≤ rows.length - d := by simp only [rows, List.length_finRange]; omega
    exact Nat.lt_of_lt_of_le (seed_circuit_count_lt hn) (Nat.pow_le_pow_right (by decide) le)
  obtain ⟨_, _, _, _, bad⟩ := D.selected_degree_at_base (seed_strict_gap hn) keep
    (fun _ => false) (seed_zero_yes hn) rows (List.nodup_finRange _)
    (D.selectedBranch_degree_le keep _ _ _ q hq) count
  exact bad correct

end Circuit
end PnpResearch
