import PnpResearch.PairPacking

/-! Pack ordered addresses through accepting cases with a fixed signed term
and a guard. A guard may use a different short certificate at each pair. -/

namespace PnpResearch

structure GuardedCase (m : Nat) where
  spine : RowTerm m
  guard : Assignment m → Prop

def GuardedCase.holds {m : Nat} (c : GuardedCase m) (x : Assignment m) : Prop :=
  c.spine.holds x ∧ c.guard x

/-- Additional rows suffice to preserve the guard, on the case's own term.
Only accepted one- or two-address tables need certificates. -/
def GuardedCase.certified {m : Nat} (c : GuardedCase m) (k : Nat) : Prop :=
  ∀ p : Fin m × Fin m, c.holds (pairTable p) →
    ∃ rows : List (Fin m), rows.length ≤ k ∧
      ∀ y, c.spine.holds y → (∀ i ∈ rows, y i = pairTable p i) → c.guard y

/-- Subtract the narrow spines from the grid of ordered pairs. Any remaining
accepted pair must be covered by a wide spine and its actual guard. -/
theorem guarded_pair_witness {m r : Nat} (cases : List (GuardedCase m))
    (room : cases.length * (r+1)^2 < m^2) :
    ∃ p : Fin m × Fin m, (∀ c ∈ cases, ¬ c.holds (pairTable p)) ∨
      ∃ c ∈ cases, c.holds (pairTable p) ∧ r ≤ c.spine.freeRows.length := by
  let narrow := cases.filter (fun c => decide (c.spine.freeRows.length < r))
  let ts := narrow.map GuardedCase.spine
  have len : ts.length ≤ cases.length := by
    simpa only [ts, List.length_map] using List.length_filter_le
      (fun c : GuardedCase m => decide (c.spine.freeRows.length < r)) cases
  obtain ⟨p, missed | ⟨t, ht, _, wide⟩⟩ := pair_dnf_witness ts
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ len) room)
  · refine ⟨p, ?_⟩
    by_cases hit : ∃ c ∈ cases, c.holds (pairTable p)
    · obtain ⟨c, hc, hp⟩ := hit
      refine Or.inr ⟨c, hc, hp, Nat.le_of_not_gt fun small => ?_⟩
      exact missed _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hc, decide_eq_true small⟩)) hp.1
    · exact Or.inl fun c hc hp => hit ⟨c, hc, hp⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ht
    exact False.elim ((Nat.not_lt_of_ge wide) (of_decide_eq_true (List.mem_filter.mp hc).2))

/-- For a negative-only spine both addresses of each satisfying pair are
already free. A spine of width less than r in the free coordinates therefore
covers at most (r−1)² ordered pairs, without adding the anchor addresses. -/
theorem negative_guarded_pair_witness {m r : Nat} (cases : List (GuardedCase m))
    (negative : ∀ c ∈ cases, ∀ l ∈ c.spine, l.2 = false)
    (room : cases.length * (r-1)^2 < m^2) :
    ∃ p : Fin m × Fin m, (∀ c ∈ cases, ¬ c.holds (pairTable p)) ∨
      ∃ c ∈ cases, c.holds (pairTable p) ∧ r ≤ c.spine.freeRows.length := by
  let narrow := cases.filter fun c => decide (c.spine.freeRows.length < r)
  let pools := narrow.map fun c => c.spine.freeRows
  have len : pools.length ≤ cases.length := by
    simpa only [pools, List.length_map] using List.length_filter_le
      (fun c : GuardedCase m => decide (c.spine.freeRows.length < r)) cases
  have small (u) (hu : u ∈ pools) : u.length ≤ r-1 := by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hu
    have lt : c.spine.freeRows.length < r := of_decide_eq_true (List.mem_filter.mp hc).2
    omega
  obtain ⟨p, outside⟩ := pair_outside_pools pools small
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ len) room)
  refine ⟨p, ?_⟩
  by_cases hit : ∃ c ∈ cases, c.holds (pairTable p)
  · obtain ⟨c, hc, hp⟩ := hit
    refine Or.inr ⟨c, hc, hp, Nat.le_of_not_gt fun short => ?_⟩
    have member (i) (one : pairTable p i = true) : i ∈ c.spine.freeRows := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_finRange _, decide_eq_true (fun h => ?_)⟩
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
      exact Bool.noConfusion (one.symm.trans ((hp.1 l hl).trans (negative c hc l hl)))
    exact outside _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hc, decide_eq_true short⟩))
      ⟨member _ (by simp [pairTable]), member _ (by simp [pairTable])⟩
  · exact Or.inl fun c hc hp => hit ⟨c, hc, hp⟩

theorem guarded_completion_at {n b q k : Nat} (hb : 0 < b)
    (count : circuitCountBound n (b-1) < 2^q) (c : GuardedCase (2^n)) (base : Assignment (2^n))
    (hp : c.holds base) (certificate : ∃ rows : List (Fin (2^n)), rows.length ≤ k ∧
      ∀ y, c.spine.holds y → (∀ i ∈ rows, y i = base i) → c.guard y)
    (wide : q+k ≤ c.spine.freeRows.length) :
    ∃ no, GapNo b no ∧ c.holds (encodeTruthTable no) := by
  obtain ⟨rows, short, stable⟩ := certificate
  let free := c.spine.freeRows
  let live := free.filter fun i => decide (i ∉ rows)
  let used := free.filter fun i => decide (i ∈ rows)
  have hd : free.Nodup := (List.nodup_finRange _).filter _
  have sub : used ⊆ rows := fun _ hi => of_decide_eq_true (List.mem_filter.mp hi).2
  have paid : used.length ≤ rows.length := List.Nodup.length_le_of_subset (show used.Nodup from hd.filter _) sub
  have partition : used.length + live.length = free.length := by
    simpa [used, live] using (List.filter_append_perm (fun i => decide (i ∈ rows)) free).length_eq
  have enough : q ≤ live.length := by change q+k ≤ free.length at wide; omega
  obtain ⟨no, hno, fixed⟩ := hard_completion_on_face hb base live (hd.filter _)
    (Nat.lt_of_lt_of_le count (Nat.pow_le_pow_right (by decide) enough))
  have keeps : c.spine.holds (encodeTruthTable no) := by
    intro l hl
    apply (fixed l.1 ?_).trans (hp.1 l hl)
    intro hlive
    have hfree := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hlive).1).2
    exact hfree (List.mem_map_of_mem hl)
  exact ⟨no, hno, keeps, stable _ keeps fun i hi =>
    fixed i (fun h => (of_decide_eq_true (List.mem_filter.mp h).2) hi)⟩

theorem guarded_hard_completion {n b q k : Nat} (hb : 0 < b)
    (count : circuitCountBound n (b-1) < 2^q) (c : GuardedCase (2^n)) (cert : c.certified k)
    (p : Fin (2^n) × Fin (2^n)) (hp : c.holds (pairTable p))
    (wide : q+k ≤ c.spine.freeRows.length) :
    ∃ no, GapNo b no ∧ c.holds (encodeTruthTable no) :=
  guarded_completion_at hb count c (pairTable p) hp (cert p hp) wide

theorem guarded_packing_outcome {n a b q k : Nat} (hn : 0 < n) (hg : a < b)
    (cheap : 4*n-1 ≤ a) (count : circuitCountBound n (b-1) < 2^q)
    (D : Circuit (2^n)) (cases : List (GuardedCase (2^n)))
    (repr : ∀ x, D.eval x = true ↔ ∃ c ∈ cases, c.holds x)
    (cert : ∀ c ∈ cases, c.certified k)
    (found : ∃ p : Fin (2^n) × Fin (2^n), (∀ c ∈ cases, ¬ c.holds (pairTable p)) ∨
      ∃ c ∈ cases, c.holds (pairTable p) ∧ q+k ≤ c.spine.freeRows.length) :
    ∃ p : Fin (2^n) × Fin (2^n), GapYes a (decodeTruthTable (pairTable p)) ∧
      (D.eval (pairTable p) = false ∨ ∃ c ∈ cases, c.holds (pairTable p) ∧
          ∃ no, GapNo b no ∧ c.holds (encodeTruthTable no)) ∧ ¬ D.decidesGap a b := by
  obtain ⟨p, miss | ⟨c, hc, hp, wide⟩⟩ := found
  · have hy := Nat.le_trans (pairTable_cheap hn p) cheap
    have rejected : D.eval (pairTable p) = false := by
      cases hd : D.eval (pairTable p) with
      | false => rfl
      | true =>
        obtain ⟨c, hc, hh⟩ := (repr _).mp hd
        exact (miss c hc hh).elim
    refine ⟨p, hy, Or.inl rejected, fun correct => ?_⟩
    have yesOut := correct.1 _ hy
    simp [encode_decode_truthTable, rejected] at yesOut
  · have hy := Nat.le_trans (pairTable_cheap hn p) cheap
    obtain ⟨no, hno, hh⟩ := guarded_hard_completion (by omega) count c (cert c hc) p hp wide
    refine ⟨p, hy, Or.inr ⟨c, hc, hp, no, hno, hh⟩, gap_collision_refutes hy hno ?_⟩
    change D.eval (encodeTruthTable (decodeTruthTable (pairTable p))) = D.eval (encodeTruthTable no)
    rw [encode_decode_truthTable, (repr _).mpr ⟨c, hc, hp⟩, (repr _).mpr ⟨c, hc, hh⟩]

theorem guarded_pair_collision_or_rejection {n a b q k : Nat} (hn : 0 < n) (hg : a < b)
    (cheap : 4*n-1 ≤ a) (count : circuitCountBound n (b-1) < 2^q)
    (D : Circuit (2^n)) (cases : List (GuardedCase (2^n)))
    (repr : ∀ x, D.eval x = true ↔ ∃ c ∈ cases, c.holds x)
    (cert : ∀ c ∈ cases, c.certified k)
    (room : cases.length * (q+k+1)^2 < (2^n)^2) :
    ∃ p : Fin (2^n) × Fin (2^n), GapYes a (decodeTruthTable (pairTable p)) ∧
      (D.eval (pairTable p) = false ∨ ∃ c ∈ cases, c.holds (pairTable p) ∧
          ∃ no, GapNo b no ∧ c.holds (encodeTruthTable no)) ∧ ¬ D.decidesGap a b :=
  guarded_packing_outcome hn hg cheap count D cases repr cert (guarded_pair_witness cases room)

theorem guarded_pair_lower_bound {n a b q k : Nat} (hn : 0 < n) (hg : a < b)
    (cheap : 4*n-1 ≤ a) (count : circuitCountBound n (b-1) < 2^q)
    (D : Circuit (2^n)) (cases : List (GuardedCase (2^n)))
    (repr : ∀ x, D.eval x = true ↔ ∃ c ∈ cases, c.holds x)
    (cert : ∀ c ∈ cases, c.certified k) (correct : D.decidesGap a b) :
    (2^n)^2 ≤ cases.length * (q+k+1)^2 := by
  apply Nat.le_of_not_gt
  intro room
  obtain ⟨_, _, _, bad⟩ := guarded_pair_collision_or_rejection hn hg cheap count D cases repr cert room
  exact bad correct

theorem negative_guarded_pair_lower_bound {n a b q k : Nat} (hn : 0 < n) (hg : a < b)
    (cheap : 4*n-1 ≤ a) (count : circuitCountBound n (b-1) < 2^q)
    (D : Circuit (2^n)) (cases : List (GuardedCase (2^n)))
    (repr : ∀ x, D.eval x = true ↔ ∃ c ∈ cases, c.holds x)
    (cert : ∀ c ∈ cases, c.certified k)
    (negative : ∀ c ∈ cases, ∀ l ∈ c.spine, l.2 = false)
    (correct : D.decidesGap a b) : (2^n)^2 ≤ cases.length * (q+k-1)^2 := by
  apply Nat.le_of_not_gt
  intro room
  obtain ⟨_, _, _, bad⟩ := guarded_packing_outcome hn hg cheap count D cases repr cert
    (negative_guarded_pair_witness cases negative room)
  exact bad correct

/-- The seed remains hard for c N^(3/2) cases even when the additional
certificate at each accepted pair costs as many as b² coordinates. -/
theorem seed_guarded_cases_lower_bound {n c k : Nat} (large : (c+64)^2 ≤ n)
    (D : Circuit (2^n)) (cases : List (GuardedCase (2^n)))
    (repr : ∀ x, D.eval x = true ↔ ∃ g ∈ cases, g.holds x)
    (cert : ∀ g ∈ cases, g.certified k) (cost : k ≤ seedHigh n^2)
    (size : cases.length^2 ≤ c^2 * (2^n)^3) : ¬ D.decidesGap (seedLow n) (seedHigh n) := by
  obtain ⟨hn, patch, coeff⟩ := guarded_seed_budgets n c large
  have le : seedHigh n^2 + k + 1 ≤ 2*(seedHigh n^2) + 1 := by omega
  have bound := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (c^2)
    (Nat.pow_le_pow_left (Nat.pow_le_pow_left le 2) 2)) coeff
  obtain ⟨_, _, _, bad⟩ := guarded_pair_collision_or_rejection (by omega) (seed_strict_gap hn)
    patch (seed_circuit_count_lt hn) D cases repr cert (guarded_packing_room (Nat.two_pow_pos n) size bound)
  exact bad

end PnpResearch
