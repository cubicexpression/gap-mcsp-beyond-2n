import PnpResearch.AffineBasis
import PnpResearch.FormulaCircuit
import PnpResearch.TermQueryTree

/-! A balanced parity formula has small size, while every coordinate
certificate on the full cube includes all of its designated rows. -/

namespace PnpResearch

/-- The XOR of the table entries at the listed rows. -/
def rowParity {m : Nat} (rows : List (Fin m)) (x : Assignment m) : Bool :=
  columnSum (fun _ (_ : Fin 1) => true) rows x 0

private theorem dual_size_literal {m : Nat} (f : Formula m) :
    f.dual.leaves = f.leaves ∧ (f.LiteralOnly → f.dual.LiteralOnly) := by
  induction f with
  | literal i p => exact ⟨rfl, fun _ => True.intro⟩
  | constant b => exact ⟨rfl, id⟩
  | conj a b ha hb | disj a b ha hb =>
    exact ⟨by simp [Formula.dual, Formula.leaves, ha.1, hb.1],
      fun h => ⟨ha.2 h.1, hb.2 h.2⟩⟩

/-- Pair equal-length halves using a four-subformula expansion of XOR. -/
theorem exists_balanced_parity_formula {m : Nat} (k : Nat) (rows : List (Fin m))
    (hlen : rows.length = 2^k) :
    ∃ f : Formula m, f.LiteralOnly ∧ f.leaves = 2^(2*k) ∧ ∀ x, f.eval x = rowParity rows x := by
  induction k generalizing rows with
  | zero =>
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hlen
    exact ⟨.literal i true, True.intro, rfl, fun x => by simp [Formula.eval, rowParity, columnSum]⟩
  | succ k ih =>
    have hsize : rows.length = 2^k + 2^k := by simpa [Nat.pow_succ, Nat.mul_two] using hlen
    obtain ⟨a, ha, hla, hea⟩ := ih (rows.take (2^k)) (by simp [hsize])
    obtain ⟨b, hb, hlb, heb⟩ := ih (rows.drop (2^k)) (by simp [hsize])
    refine ⟨.disj (.conj a b.dual) (.conj a.dual b),
      ⟨⟨ha, (dual_size_literal b).2 hb⟩, ⟨(dual_size_literal a).2 ha, hb⟩⟩, ?_, ?_⟩
    · simp only [Formula.leaves, (dual_size_literal a).1, (dual_size_literal b).1, hla, hlb,
        Nat.mul_succ, Nat.pow_add]
      omega
    · intro x
      have append := congrFun (columnSum_append (fun _ (_ : Fin 1) => true)
        (rows.take (2^k)) (rows.drop (2^k)) x) 0
      simp only [List.take_append_drop] at append
      change rowParity rows x = _ at append
      rw [append]
      simp only [Formula.eval, Formula.eval_dual, hea, heb, rowParity]
      generalize columnSum (fun _ (_ : Fin 1) => true) (rows.take (2^k)) x 0 = l
      generalize columnSum (fun _ (_ : Fin 1) => true) (rows.drop (2^k)) x 0 = r
      cases l <;> cases r <;> rfl

/-- On the all-free domain a certificate for either parity value must include
every designated row. The list of certificate rows may have duplicates. -/
theorem rowParity_certificate_subset {m : Nat} (rows cert : List (Fin m))
    (hd : rows.Nodup) (x : Assignment m)
    (fixed : ∀ y, (∀ i ∈ cert, y i = x i) → rowParity rows y = rowParity rows x) :
    rows ⊆ cert := by
  intro i hi
  apply Classical.byContradiction
  intro missing
  let y := fun j => if j = i then !(x j) else x j
  have same := fixed y (fun j hj => ite_eq_right (fun e : j = i => missing (e ▸ hj)))
  let col := fun (_ : Fin m) (_ : Fin 1) => true
  have tail := columnSum_congr col (rows.erase i) (u := y) (v := x)
    (fun j hj => ite_eq_right ((hd.mem_erase_iff.mp hj).1))
  change columnSum col rows y 0 = columnSum col rows x 0 at same
  rw [columnSum_perm col (List.perm_cons_erase hi) y,
    columnSum_perm col (List.perm_cons_erase hi) x] at same
  simp only [columnSum, tail, col, Bool.and_true, y, ite_eq_left rfl, Bool.not_xor] at same
  exact (Bool.not_eq_self _).mp same

/-- Width times depth must cover the designated rows when the tree computes
their parity on every input, irrespective of the number of terms per query. -/
theorem rowParity_le_term_tree_budget {m w : Nat} (rows : List (Fin m)) (hd : rows.Nodup)
    (tree : TermQueryTree m w) (h : ∀ x, tree.eval x = rowParity rows x) :
    rows.length ≤ tree.depth*w := by
  obtain ⟨x, _, cert, hlen, hcert⟩ := tree.favorable_certificate (fun _ => True)
    ⟨fun _ => false, True.intro⟩
  apply Nat.le_trans (hd.length_le_of_subset (rowParity_certificate_subset rows cert hd x ?_)) hlen
  intro y agree
  simpa only [h] using (hcert y True.intro agree).2

/-- At every outer truth-table width there is a zero-sharing circuit of at
most twice that width for which an exact term tree needs an exponential
depth-times-width budget in the inner width. The domain here is the full cube. -/
theorem unshared_parity_term_obstruction (n : Nat) :
    ∃ c : Circuit (2^n), c.sharedGateCount = 0 ∧ c.size ≤ 2 * 2^n ∧
      (∀ x, c.eval x = rowParity ((List.finRange (2^n)).take (2^(n/2))) x) ∧
      ∀ (w : Nat) (tree : TermQueryTree (2^n) w),
        (∀ x, tree.eval x = c.eval x) → 2^(n/2) ≤ tree.depth*w := by
  let rows := (List.finRange (2^n)).take (2^(n/2))
  have cap := Nat.pow_le_pow_right (by decide : 0 < 2) (show n/2 ≤ n by omega)
  have hlen : rows.length = 2^(n/2) := by simp [rows, Nat.min_eq_left cap]
  obtain ⟨f, _, hf, heval⟩ := exists_balanced_parity_formula (n/2) rows hlen
  obtain ⟨c, hz, hs, he⟩ := f.exists_unshared_circuit
  have hsize := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*(n/2) ≤ n by omega)
  rw [hf] at hs
  refine ⟨c, hz, Nat.le_trans hs (Nat.mul_le_mul_left 2 hsize), fun x => (he x).trans (heval x), ?_⟩
  intro w tree ht
  rw [← hlen]
  exact rowParity_le_term_tree_budget rows (List.nodup_finRange _).take tree
    (fun x => (ht x).trans ((he x).trans (heval x)))

end PnpResearch
