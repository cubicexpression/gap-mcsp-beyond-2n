import PnpResearch.BranchCompletion

namespace PnpResearch

/-- One computation for each shared gate and one for the selected output.
Earlier shared wires carry their actual values at the base. Unshared wires
remain functions of the input table. -/
def Circuit.principalComputationsAt {m n : Nat} (D : Circuit n)
    (env : Assignment m → Assignment n) (base : Assignment m) : List (BoolFunction m) :=
  match D with
  | .output i => [fun x => env x i]
  | .gate g rest =>
    let value := fun x => g.eval (env x)
    if 1 < rest.uses 0 then
      value :: rest.principalComputationsAt (fun x => extend (value base) (env x)) base
    else rest.principalComputationsAt (fun x => extend (value x) (env x)) base

theorem Circuit.principalComputationsAt_length {m n : Nat} (D : Circuit n)
    (env : Assignment m → Assignment n) (base : Assignment m) :
    (D.principalComputationsAt env base).length = D.sharedGateCount + 1 := by
  induction D with
  | output => rfl
  | gate g rest ih =>
    by_cases shared : 1 < rest.uses 0 <;>
      simp [principalComputationsAt, sharedGateCount, shared, ih]

/-- Agreement on these individual base-specialized computations is equivalent
to agreement on every actual shared answer and the physical output. -/
theorem Circuit.principalComputationsAt_agree_iff {m n : Nat} (D : Circuit n)
    (env : Assignment m → Assignment n) (base x : Assignment m) :
    (∀ f ∈ D.principalComputationsAt env base, f x = f base) ↔
      D.branch (env x) = D.branch (env base) := by
  induction D with
  | output i => simp [principalComputationsAt, branch, sharedAnswers, eval]
  | gate g rest ih =>
    by_cases shared : 1 < rest.uses 0
    · simp only [principalComputationsAt, shared, ↓reduceIte, List.forall_mem_cons,
        branch, sharedAnswers, eval, Prod.mk.injEq, List.cons.injEq]
      rw [ih]
      by_cases head : g.eval (env x) = g.eval (env base) <;> simp [head, branch]
    · simpa only [principalComputationsAt, shared, ↓reduceIte, branch, sharedAnswers, eval]
        using ih (fun t => extend (g.eval (env t)) (env t))

/-- The free rows exclude all pins used by local certificates. Additional
global affine answers cost their joint rank on just those rows. Certificates
are needed only for the computations reached at this cheap base. -/
theorem Circuit.principal_affine_collision {n a b k : Nat} (gap : a < b)
    (D : Circuit (2^n)) (base : BoolFunction n) (cheap : GapYes a base)
    (free : List (Fin (2^n))) (distinct : free.Nodup)
    (col : Fin (2^n) → Assignment k) (offset : Assignment k)
    (certifies : ∀ f ∈ D.principalComputationsAt id (encodeTruthTable base),
      ∀ t, (∀ i, i ∉ free → t i = encodeTruthTable base i) →
        affineTranscript col free offset t = affineTranscript col free offset (encodeTruthTable base) →
        f t = f (encodeTruthTable base))
    (room : circuitCountBound n (b-1) < 2^(free.length - columnRank col free)) :
    ∃ no : BoolFunction n, GapNo b no ∧
      (∀ i, i ∉ free → encodeTruthTable no i = encodeTruthTable base i) ∧
      affineTranscript col free offset (encodeTruthTable no) =
        affineTranscript col free offset (encodeTruthTable base) ∧
      D.branch (encodeTruthTable no) = D.branch (encodeTruthTable base) ∧
      ¬ D.decidesGap a b := by
  obtain ⟨no, _, hard, fixed, affine⟩ :=
    affine_completion_at_base gap base cheap free distinct col offset room
  have branch := (D.principalComputationsAt_agree_iff id (encodeTruthTable base)
    (encodeTruthTable no)).mp (fun f hf => certifies f hf _ fixed affine)
  exact ⟨no, hard, fixed, affine, branch, gap_collision_refutes cheap hard (congrArg Prod.snd branch.symm)⟩

/-- A table-only summary for a fixed row class and bit value. -/
def rowClassHasBit {ι κ : Type} [DecidableEq κ] (rows : List ι) (classOf : ι → κ)
    (j : κ) (table : ι → Bool) (bit : Bool) : Bool :=
  (rows.filter fun i => decide (classOf i = j)).any fun i => decide (table i = bit)

/-- A scan with a common history-dependent predicate within each row class
factors through the two table-only summaries of each class. -/
theorem rowScan_eq_classSummaries {ι κ η : Type} [DecidableEq κ]
    (rows : List ι) (classes : List κ) (classOf : ι → κ)
    (cover : ∀ i ∈ rows, classOf i ∈ classes) (P : κ → η → Bool → Bool)
    (h : η) (table : ι → Bool) :
    (rows.any fun i => P (classOf i) h (table i)) =
      (classes.any fun j =>
        (P j h false && rowClassHasBit rows classOf j table false) ||
        (P j h true && rowClassHasBit rows classOf j table true)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, rowClassHasBit,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, hit⟩
    refine ⟨classOf i, cover i hi, ?_⟩
    cases bit : table i with
    | false => exact Or.inl ⟨bit ▸ hit, i, ⟨hi, rfl⟩, bit⟩
    | true => exact Or.inr ⟨bit ▸ hit, i, ⟨hi, rfl⟩, bit⟩
  · rintro ⟨j, _, branch⟩
    rcases branch with ⟨hit, i, ⟨hi, same⟩, bit⟩ | ⟨hit, i, ⟨hi, same⟩, bit⟩ <;>
      exact ⟨i, hi, by simpa only [same, bit] using hit⟩

end PnpResearch
