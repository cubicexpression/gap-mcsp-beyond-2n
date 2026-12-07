import PnpResearch.GuardPacking
import PnpResearch.FacePolynomial
import PnpResearch.ParityObstruction

/-! A guard may require many fixed rows but have a large algebraic fiber.
Charge fixed rows and Boolean degree together, on the same accepting case. -/

namespace PnpResearch

/-- The polynomial cuts out a sufficient part of the guard through this
anchor. Its behavior outside the signed term and the additional fixed rows
is immaterial. -/
def GuardedCase.algebraicCertificateAt {m : Nat} (c : GuardedCase m)
    (base : Assignment m) (k d : Nat) : Prop :=
  ∃ fixed : List (Fin m), fixed.length ≤ k ∧ ∃ f : ANF m,
    f.degree ≤ d ∧ f.eval base = true ∧
    ∀ y, c.spine.holds y → (∀ i ∈ fixed, y i = base i) → f.eval y = true → c.guard y

def GuardedCase.algebraicallyCertified {m : Nat} (c : GuardedCase m) (k d : Nat) : Prop :=
  ∀ p : Fin m × Fin m, c.holds (pairTable p) → c.algebraicCertificateAt (pairTable p) k d

namespace ANF

/-- The indicator of the specified answers, including any cancellations. -/
def jointAnswers {m : Nat} : List (ANF m × Bool) → ANF m
  | [] => constantPoly m true
  | (f,b) :: rest => (DegreeQueryTree.answerFactor f b).mul (jointAnswers rest)

theorem jointAnswers_spec {m : Nat} (tests : List (ANF m × Bool)) :
    (jointAnswers tests).degree ≤ (tests.map (fun t => t.1.degree)).sum ∧
    ∀ x, (jointAnswers tests).eval x = true ↔ ∀ t ∈ tests, t.1.eval x = t.2 := by
  induction tests with
  | nil => simp [jointAnswers, degree_constantPoly, eval_constantPoly]
  | cons t rest ih =>
    obtain ⟨f,b⟩ := t
    exact ⟨Nat.le_trans (degree_mul_le ..)
      (Nat.add_le_add (DegreeQueryTree.degree_answerFactor_le f b) ih.1),
      fun x => by simp only [jointAnswers, eval_mul, Bool.and_eq_true_iff,
        DegreeQueryTree.eval_factor, ih.2, List.forall_mem_cons]⟩

def parityOfRows {m : Nat} : List (Fin m) → ANF m
  | [] => constantPoly m false
  | i :: rest => (variableAt i).add (parityOfRows rest)

theorem parityOfRows_spec {m : Nat} (rows : List (Fin m)) :
    (parityOfRows rows).degree ≤ 1 ∧ ∀ x, (parityOfRows rows).eval x = rowParity rows x := by
  induction rows with
  | nil => simp [parityOfRows, degree_constantPoly, eval_constantPoly, rowParity, columnSum]
  | cons i rest ih =>
    exact ⟨Nat.le_trans (degree_add_le ..) (Nat.max_le.mpr ⟨(variableAt_spec i).1, ih.1⟩),
      fun x => by simp [parityOfRows, eval_add, (variableAt_spec i).2, ih.2, rowParity, columnSum]⟩

end ANF

/-- Add any list of algebraic observations to a structurally certified
case. Polynomial answer lists may differ between accepting paths. -/
def GuardedCase.withAnswers {m : Nat} (c : GuardedCase m) (tests : List (ANF m × Bool)) :
    GuardedCase m := ⟨c.spine, fun x => c.guard x ∧ ∀ t ∈ tests, t.1.eval x = t.2⟩

theorem GuardedCase.withAnswers_certified_at {m k : Nat} (c : GuardedCase m)
    (tests : List (ANF m × Bool)) (base : Assignment m)
    (answers : ∀ t ∈ tests, t.1.eval base = t.2)
    (pins : ∃ fixed : List (Fin m), fixed.length ≤ k ∧
      ∀ y, c.spine.holds y → (∀ i ∈ fixed, y i = base i) → c.guard y) :
    (c.withAnswers tests).algebraicCertificateAt base k (ANF.jointAnswers tests).degree := by
  obtain ⟨fixed, cost, stable⟩ := pins
  exact ⟨fixed, cost, ANF.jointAnswers tests, Nat.le_refl _,
    ((ANF.jointAnswers_spec tests).2 _).mpr answers,
    fun y term agree hit => ⟨stable y term agree, ((ANF.jointAnswers_spec tests).2 y).mp hit⟩⟩

theorem GuardedCase.withAnswers_certified {m k : Nat} (c : GuardedCase m)
    (h : c.certified k) (tests : List (ANF m × Bool)) :
    (c.withAnswers tests).algebraicallyCertified k (ANF.jointAnswers tests).degree :=
  fun p hp => c.withAnswers_certified_at tests (pairTable p) hp.2.2 (h p ⟨hp.1, hp.2.1⟩)

private theorem readBack {m : Nat} (rows : List (Fin m)) (hd : rows.Nodup)
    (x : Assignment m) : writePattern rows (x ∘ rows.get) x = x := by
  funext i
  by_cases h : i ∈ rows
  · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp h
    exact writePattern_get rows hd _ _ j
  · simp [writePattern, h]

theorem GuardedCase.algebraic_completion_at {n b q k d : Nat} (c : GuardedCase (2^n))
    (hb : 0 < b) (count : circuitCountBound n (b-1) < 2^q) (base : Assignment (2^n))
    (hp : c.holds base) (cert : c.algebraicCertificateAt base k d)
    (wide : q+k+d ≤ c.spine.freeRows.length) :
    ∃ no, GapNo b no ∧ c.holds (encodeTruthTable no) := by
  obtain ⟨fixed, cost, f, deg, hit, stable⟩ := cert
  let free := c.spine.freeRows
  let live := free.filter fun i => decide (i ∉ fixed)
  let used := free.filter fun i => decide (i ∈ fixed)
  have nd : free.Nodup := (List.nodup_finRange _).filter _
  have hnd : live.Nodup := nd.filter _
  have sub : used ⊆ fixed := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have used_le := List.Nodup.length_le_of_subset (show used.Nodup from nd.filter _) sub
  have len : used.length + live.length = free.length := by
    simpa [used, live] using (List.filter_append_perm (fun i => decide (i ∈ fixed)) free).length_eq
  obtain ⟨r, le, spec⟩ := f.restrict_to_rows live base
  have reach : r.eval (base ∘ live.get) = true := by rw [spec, readBack live hnd, hit]
  have room : q ≤ live.length-r.degree := by change q+k+d ≤ free.length at wide; omega
  obtain ⟨no, hno, z, yes, eq⟩ := branch_degree_hard_completion hb base live hnd r
    ⟨_, reach⟩ (Nat.lt_of_lt_of_le count (Nat.pow_le_pow_right (by decide) room))
  have unchanged i (h : i ∉ live) : encodeTruthTable no i = base i := by simp [eq, writePattern, h]
  have spine : c.spine.holds (encodeTruthTable no) := by
    intro l hl
    apply (unchanged l.1 ?_).trans (hp.1 l hl)
    intro mem
    have outside := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp mem).1).2
    exact outside (List.mem_map_of_mem hl)
  refine ⟨no, hno, spine, stable _ spine (fun i hi => unchanged i (by simp [live, hi])) ?_⟩
  simpa only [eq, ← spec z] using yes

theorem GuardedCase.algebraic_hard_completion {n b q k d : Nat} (c : GuardedCase (2^n))
    (hb : 0 < b) (count : circuitCountBound n (b-1) < 2^q)
    (model : c.algebraicallyCertified k d) (p : Fin (2^n) × Fin (2^n))
    (hp : c.holds (pairTable p)) (wide : q+k+d ≤ c.spine.freeRows.length) :
    ∃ no, GapNo b no ∧ c.holds (encodeTruthTable no) :=
  c.algebraic_completion_at hb count _ hp (model p hp) wide

/-- Only cases covering an accepted sparse anchor need be counted. Each
counted case must force acceptance throughout its domain. -/
theorem algebraic_guard_pair_outcome {n a b q k d : Nat} (hn : 0 < n) (hg : a < b)
    (cheap : 4*n-1 ≤ a) (count : circuitCountBound n (b-1) < 2^q) (D : Circuit (2^n))
    (cases : List (GuardedCase (2^n)))
    (cover : ∀ p, D.eval (pairTable p) = true → ∃ c ∈ cases, c.holds (pairTable p))
    (sound : ∀ c ∈ cases, ∀ x, c.holds x → D.eval x = true)
    (models : ∀ c ∈ cases, c.algebraicallyCertified k d)
    (room : cases.length*(q+k+d+1)^2 < (2^n)^2) :
    ∃ p : Fin (2^n) × Fin (2^n), GapYes a (decodeTruthTable (pairTable p)) ∧
      (D.eval (pairTable p) = false ∨ ∃ c ∈ cases, c.holds (pairTable p) ∧
          ∃ no, GapNo b no ∧ c.holds (encodeTruthTable no)) ∧ ¬ D.decidesGap a b := by
  obtain ⟨p, outcome⟩ := guarded_pair_witness cases room
  have hy : GapYes a (decodeTruthTable (pairTable p)) := Nat.le_trans (pairTable_cheap hn p) cheap
  refine ⟨p, hy, ?_⟩
  rcases outcome with misses | ⟨c, hc, hp, wide⟩
  · have rejected : D.eval (pairTable p) = false := by
      cases e : D.eval (pairTable p) with
      | false => rfl
      | true => obtain ⟨c, hc, hit⟩ := cover p e; exact (misses c hc hit).elim
    refine ⟨Or.inl rejected, fun correct => ?_⟩
    have hit := correct.1 _ hy
    simp [encode_decode_truthTable, rejected] at hit
  · obtain ⟨no, hno, same⟩ := c.algebraic_hard_completion (by omega) count (models c hc) p hp wide
    refine ⟨Or.inr ⟨c, hc, hp, no, hno, same⟩, gap_collision_refutes hy hno ?_⟩
    change D.eval (encodeTruthTable (decodeTruthTable (pairTable p))) = D.eval (encodeTruthTable no)
    rw [encode_decode_truthTable, sound c hc _ hp, sound c hc _ same]

theorem algebraic_guard_pair_lower_bound {n a b q k d : Nat} (hn : 0 < n) (hg : a < b)
    (cheap : 4*n-1 ≤ a) (count : circuitCountBound n (b-1) < 2^q) (D : Circuit (2^n))
    (cases : List (GuardedCase (2^n))) (repr : ∀ x, D.eval x = true ↔ ∃ c ∈ cases, c.holds x)
    (models : ∀ c ∈ cases, c.algebraicallyCertified k d) (correct : D.decidesGap a b) :
    (2^n)^2 ≤ cases.length*(q+k+d+1)^2 := by
  apply Nat.le_of_not_gt
  intro room
  obtain ⟨_, _, _, bad⟩ := algebraic_guard_pair_outcome hn hg cheap count D cases
    (fun _ => (repr _).mp) (fun c hc x hx => (repr x).mpr ⟨c, hc, hx⟩) models room
  exact bad correct

theorem seed_algebraic_guard_lower_bound {n C k d : Nat} (hn : (C+64)^2 ≤ n)
    (cost : k+d ≤ seedHigh n ^ 2) (D : Circuit (2^n)) (cases : List (GuardedCase (2^n)))
    (repr : ∀ x, D.eval x = true ↔ ∃ c ∈ cases, c.holds x)
    (models : ∀ c ∈ cases, c.algebraicallyCertified k d)
    (size : cases.length^2 ≤ C^2*(2^n)^3) : ¬ D.decidesGap (seedLow n) (seedHigh n) := by
  intro correct
  obtain ⟨large, cheap, coeff⟩ := guarded_seed_budgets n C hn
  have lower := algebraic_guard_pair_lower_bound (by omega) (seed_strict_gap large) cheap
    (seed_circuit_count_lt large) D cases repr models correct
  have room := guarded_packing_room (Nat.two_pow_pos n) size coeff
  have exp : seedHigh n ^ 2 + k + d + 1 ≤ 2*(seedHigh n^2)+1 := by omega
  have upper := Nat.mul_le_mul_left cases.length (Nat.pow_le_pow_left exp 2)
  omega

end PnpResearch
