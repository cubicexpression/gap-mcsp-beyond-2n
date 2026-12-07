import PnpResearch.Completion
import PnpResearch.SharingSimulation

namespace PnpResearch

/-- A separator cannot have too few relevant rows on a face which contains
a cheap table. Rows may be read several times and may lie outside the face. -/
theorem live_rows_le_reads {n a b K : Nat} (hgap : a < b)
    (outer : BoolFunction (2^n))
    (hD : DecidesGap a b (fun f => outer (encodeTruthTable f)))
    (base : BoolFunction n) (hyes : GapYes a base)
    (free reads : List (Fin (2^n))) (hd : free.Nodup)
    (hstable : ∀ table : Assignment (2^n),
      (∀ i, i ∉ free → table i = encodeTruthTable base i) →
      (∀ i ∈ reads, table i = encodeTruthTable base i) →
      outer table = outer (encodeTruthTable base))
    (hc : circuitCountBound n (b-1) < 2^K) :
    free.length ≤ reads.length + (K-1) := by
  let live := free.filter (fun i => decide (i ∉ reads))
  have memLive (i) : i ∈ live ↔ i ∈ free ∧ i ∉ reads := by simp [live]
  have hlen : free.length ≤ live.length + reads.length := by
    rw [← List.length_append]
    apply hd.length_le_of_subset
    intro i hi
    by_cases hr : i ∈ reads
    · exact List.mem_append_right _ hr
    · exact List.mem_append_left _ ((memLive i).mpr ⟨hi, hr⟩)
  apply Nat.le_of_not_gt
  intro h
  have hk : K ≤ live.length := by omega
  obtain ⟨no, hno, hagree⟩ := hard_completion_on_face (by omega) (encodeTruthTable base)
    live (List.Pairwise.filter _ hd)
    (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) hk))
  have hsame := hstable (encodeTruthTable no)
    (fun i hi => hagree i (fun hl => hi ((memLive i).mp hl).1))
    (fun i hi => hagree i (fun hl => ((memLive i).mp hl).2 hi))
  exact gap_collision_refutes hyes hno hsame.symm hD

/-- Sum the pointwise inequality over a finite multiset of sampler seeds.
This integer form also covers nonuniform rational distributions by repetition. -/
theorem sum_live_rows_le_reads {n a b K : Nat} {σ : Type}
    (hgap : a < b) (outer : BoolFunction (2^n))
    (hD : DecidesGap a b (fun f => outer (encodeTruthTable f)))
    (seeds : List σ) (base : σ → BoolFunction n)
    (free reads : σ → List (Fin (2^n)))
    (hs : ∀ s ∈ seeds, GapYes a (base s) ∧ (free s).Nodup ∧
      ∀ table : Assignment (2^n),
        (∀ i, i ∉ free s → table i = encodeTruthTable (base s) i) →
        (∀ i ∈ reads s, table i = encodeTruthTable (base s) i) →
        outer table = outer (encodeTruthTable (base s)))
    (hc : circuitCountBound n (b-1) < 2^K) :
    (seeds.map (fun s => (free s).length)).sum ≤
      (seeds.map (fun s => (reads s).length)).sum + seeds.length * (K-1) := by
  induction seeds with
  | nil => simp
  | cons s rest ih =>
    obtain ⟨hy, hd, hstable⟩ := hs s (by simp)
    have hhead := live_rows_le_reads hgap outer hD (base s) hy (free s) (reads s) hd hstable hc
    have htail := ih (fun r hr => hs r (List.mem_cons_of_mem _ hr))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

def Formula.readRows {m : Nat} : Formula m → List (Fin m)
  | .literal i _ => [i]
  | .constant _ => []
  | .conj x y | .disj x y => Formula.readRows x ++ Formula.readRows y

theorem Formula.readRows_length_le {m : Nat} (f : Formula m) :
    (Formula.readRows f).length ≤ f.leaves := by
  induction f <;> simp [Formula.readRows, Formula.leaves, *] <;> omega

private theorem eval_on_reads {m : Nat} (f : Formula m) (x y : Assignment m)
    (h : ∀ i ∈ Formula.readRows f, x i = y i) : f.eval x = f.eval y := by
  induction f with
  | literal i p => simp only [Formula.eval, h i (by simp [Formula.readRows])]
  | constant _ => rfl
  | conj a b ha hb | disj a b ha hb =>
    have h₁ := ha (fun i hi => h i (List.mem_append_left _ hi))
    have h₂ := hb (fun i hi => h i (List.mem_append_right _ hi))
    simp only [Formula.eval, h₁, h₂]

/-- A list of at most one row per leaf determines the formula on all inputs. -/
theorem Formula.exists_read_certificate {m : Nat} (f : Formula m) :
    ∃ reads : List (Fin m), reads.length ≤ f.leaves ∧
      ∀ x y : Assignment m, (∀ i ∈ reads, x i = y i) → f.eval x = f.eval y :=
  ⟨Formula.readRows f, Formula.readRows_length_le f, eval_on_reads f⟩

/-- Finite-averaging step of the formula lower bound. Any residual formula
equivalent on the sampled face is allowed, including a minimum-leaf one.
The sampler must provide cheap bases and enough shrinkage to contradict this bound. -/
theorem sum_live_rows_le_formula_leaves {n a b K : Nat} {σ : Type}
    (hgap : a < b) (outer : BoolFunction (2^n))
    (hD : DecidesGap a b (fun f => outer (encodeTruthTable f)))
    (seeds : List σ) (base : σ → BoolFunction n)
    (free : σ → List (Fin (2^n))) (residual : σ → Formula (2^n))
    (hs : ∀ s ∈ seeds, GapYes a (base s) ∧ (free s).Nodup ∧
      ∀ table : Assignment (2^n),
        (∀ i, i ∉ free s → table i = encodeTruthTable (base s) i) →
        (residual s).eval table = outer table)
    (hc : circuitCountBound n (b-1) < 2^K) :
    (seeds.map (fun s => (free s).length)).sum ≤
      (seeds.map (fun s => (residual s).leaves)).sum + seeds.length * (K-1) := by
  apply Nat.le_trans (sum_live_rows_le_reads hgap outer hD seeds base free
    (fun s => Formula.readRows (residual s)) ?_ hc)
  · apply Nat.add_le_add_right
    clear hs
    induction seeds with
    | nil => exact Nat.le_refl _
    | cons s rest ih => exact Nat.add_le_add (Formula.readRows_length_le _) ih
  · intro s hmem
    obtain ⟨hy, hd, he⟩ := hs s hmem
    refine ⟨hy, hd, ?_⟩
    intro table hfixed hreads
    exact (he table hfixed).symm.trans
      ((eval_on_reads (residual s) _ _ hreads).trans (he _ (fun _ _ => rfl)))

end PnpResearch
