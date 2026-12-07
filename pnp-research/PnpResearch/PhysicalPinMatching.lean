import PnpResearch.PinMatchingAudit
import PnpResearch.FiniteHall

namespace PnpResearch.PinMatchingAudit
namespace MarkedDAG

/-- Reverse topological ID: 1 is the last actual gate and 0 is the selector. -/
def eligible : MarkedDAG w → List Nat
  | .output _ => []
  | .source _ _ _ s => (s.size+1) :: s.eligible
  | .gate _ _ _ s => s.eligible

private theorem eligible_bound (s : MarkedDAG w) {k} (h : k ∈ s.eligible) : k ≤ s.size := by
  induction s with
  | output => simp [eligible] at h
  | source _ _ _ s ih =>
    rcases List.mem_cons.mp h with rfl | mem
    · exact Nat.le_refl _
    · exact Nat.le_succ_of_le (ih mem)
  | gate _ _ _ _ ih => exact Nat.le_succ_of_le (ih h)

private theorem eligible_distinct (s : MarkedDAG w) : s.eligible.Nodup := by
  induction s with
  | output => simp [eligible]
  | source _ _ _ s ih =>
    exact List.nodup_cons.mpr ⟨fun h => by have := s.eligible_bound h; omega, ih⟩
  | gate _ _ _ _ ih => exact ih

/-- At a specified target, test its immediate ports for the selected IDs.
Sources read the common raw and their other operand. The common raw starts
unmarked and stays unmarked throughout. -/
def hit (s : MarkedDAG w) (mark : Nat → Bool) (env : Fin w → Bool) (target : Nat) : Bool :=
  match s with
  | .output i => (target == 0) && env i
  | .source i _ _ rest =>
    if target = rest.size+1 then env i else rest.hit mark (extend (mark (rest.size+1)) env) target
  | .gate _ i j rest =>
    if target = rest.size+1 then env i || env j else rest.hit mark (extend false env) target

def edge (s : MarkedDAG w) (source target : Nat) : Bool :=
  s.hit (· == source) (fun _ => false) target

private theorem count_top (k : Nat) (pred : Nat → Bool) (head : Bool) :
    (List.range (k+1)).countP (fun i => if i = k then head else pred i) =
    (List.range k).countP pred + head.toNat := by
  rw [List.range_succ, List.countP_append]
  have tail : (List.range k).countP (fun i => if i = k then head else pred i) =
      (List.range k).countP pred := by
    apply List.countP_congr
    intro i hi
    have h := List.mem_range.mp hi
    simp [show i ≠ k by omega]
  rw [tail]
  cases head <;> simp

private theorem same_flags (s : MarkedDAG w) (raw : Fin w) (b : Bool) (mark : Nat → Bool)
    (env : Fin w → Bool) (rawClear : env raw = false) :
    let z := s.subset raw b (fun k => mark (s.size-k))
    z.sources = s.eligible.countP mark ∧
      z.boundary env = (List.range (s.size+1)).countP (s.hit mark env) := by
  induction s with
  | output i => simp [size, subset, sources, eligible, boundary, hit, List.range_succ]; cases env i <;> rfl
  | source i sign forced s ih =>
    have tail := ih raw.succ (extend (mark (s.size+1)) env) rawClear
    have cnt := count_top (s.size+1) (s.hit mark (extend (mark (s.size+1)) env)) (env i)
    cases hc : mark (s.size+1) <;>
      simp [size, subset, sources, eligible, boundary, hit, hc, rawClear] at * <;> omega
  | gate op i j s ih =>
    have tail := ih raw.succ (extend false env) rawClear
    have cnt := count_top (s.size+1) (s.hit mark (extend false env)) (env i || env j)
    simp [size, subset, sources, eligible, boundary, hit] at * <;> omega

private theorem join_flags (s : MarkedDAG w) (z : List Nat) (f : Nat → Fin w → Bool) (j : Nat) :
    s.hit (fun i => decide (i ∈ z)) (fun k => z.any fun i => f i k) j =
    z.any fun i => s.hit (· == i) (f i) j := by
  induction s with
  | output i =>
    cases h : (j == 0) <;> simp [hit, h, List.any_eq_false]
  | source i sign forced s ih =>
    by_cases h : j = s.size+1
    · simp [hit, h]
    · have tail := ih (fun t => extend (s.size+1 == t) (f t))
      have envEq : (fun k => z.any fun t => extend (s.size+1 == t) (f t) k) =
          extend (decide (s.size+1 ∈ z)) (fun k => z.any fun i => f i k) := by
        funext k
        refine Fin.cases ?_ (fun _ => rfl) k
        apply Bool.eq_iff_iff.mpr
        simp [extend]
      simpa [hit, h, envEq] using tail
  | gate op i k s ih =>
    by_cases h : j = s.size+1
    · apply Bool.eq_iff_iff.mpr
      simp [hit, h]
      grind
    · have tail := ih (fun t => extend false (f t))
      have envEq : (fun k => z.any fun t => extend false (f t) k) =
          extend false (fun k => z.any fun i => f i k) := by
        funext k
        refine Fin.cases ?_ (fun _ => rfl) k
        simp [extend]
      simpa [hit, h, envEq] using tail

/-- Size minimality gives an injection from the entire eligible group to
its actual immediate successors. The output selector has ID zero; it is
never used when the eligible group omits the selected output gate. -/
theorem successor_matching (s : MarkedDAG w) (raw : Fin w) (b : Bool)
    (minimum : ∀ c : CutSchedule w,
      (∀ x, (c.observe x).2 = ((s.physical raw b).observe x).2) →
      gates (s.physical raw b) ≤ gates c) :
    ∃ f, FiniteHall.Represents s.eligible (List.range (s.size+1)) s.edge f := by
  apply FiniteHall.matching _ _ _ s.eligible_distinct List.nodup_range
  intro z distinct sub
  let mask (k : Nat) := decide (k ∈ z)
  have packed := all_subset_neighborhoods s raw b minimum (fun k => mask (s.size-k))
  have flags := s.same_flags raw b mask (fun _ => false) rfl
  dsimp only at packed flags
  rw [flags.1, flags.2] at packed
  have count : z.length ≤ s.eligible.countP mask := by
    rw [List.countP_eq_length_filter]
    exact distinct.length_le_of_subset (fun x hx => List.mem_filter.mpr ⟨sub hx, by simp [mask, hx]⟩)
  apply Nat.le_trans count
  refine Nat.le_trans packed ?_
  rw [FiniteHall.neighbors, ← List.countP_eq_length_filter]
  apply Nat.le_of_eq
  apply List.countP_congr
  intro j _
  have empty : (z.any fun _ => false) = false := List.any_eq_false.mpr (by simp)
  exact Bool.eq_iff_iff.mp (by simpa only [empty, mask, edge] using s.join_flags z (fun _ _ => false) j)

/-- Excluding the selected output from the marked group gives distinct
actual gates (IDs 1 through the original gate count) for every reader. -/
theorem nonoutput_successor_matching (s : MarkedDAG w) (raw : Fin w) (b : Bool)
    (minimum : ∀ c : CutSchedule w,
      (∀ x, (c.observe x).2 = ((s.physical raw b).observe x).2) →
      gates (s.physical raw b) ≤ gates c)
    (nonoutput : ∀ i ∈ s.eligible, s.edge i 0 = false) :
    ∃ f : Nat → Nat, (∀ i ∈ s.eligible, 0 < f i ∧ f i ≤ s.size ∧ s.edge i (f i) = true) ∧
      ∀ i ∈ s.eligible, ∀ j ∈ s.eligible, f i = f j → i = j := by
  obtain ⟨f, good, injective⟩ := s.successor_matching raw b minimum
  refine ⟨f, ?_, injective⟩
  intro i hi
  obtain ⟨mem, hit⟩ := good i hi
  have top := List.mem_range.mp mem
  have nz : f i ≠ 0 := fun h => by simp [h, nonoutput i hi] at hit
  exact ⟨by omega, by omega, hit⟩

end MarkedDAG
end PnpResearch.PinMatchingAudit
