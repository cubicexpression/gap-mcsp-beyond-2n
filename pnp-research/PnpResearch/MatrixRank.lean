import PnpResearch.ReedMullerDegree
import PnpResearch.IsolationGapBound

/-! Binary matrix rank in the factorization convention. A length-2^(2l)
table is read with l high address bits for the row and l low bits for the
column. A factor is a column of a left matrix and a row of a right matrix. -/
namespace PnpResearch.MatrixRank

abbrev Factor (l : Nat) := Assignment (2^l) × Assignment (2^l)

def rowBits (x : Assignment (2*l)) : Assignment l := fun i => x ⟨i.val, by omega⟩
def colBits (x : Assignment (2*l)) : Assignment l := fun i => x ⟨l+i.val, by omega⟩

/-- Concatenate the row and column addresses without changing any input bits. -/
def joinBits (row col : Assignment l) (k : Fin (2*l)) : Bool :=
  if h : k.val < l then row ⟨k.val,h⟩ else col ⟨k.val-l,by omega⟩

@[simp] theorem row_join (row col : Assignment l) : rowBits (joinBits row col) = row := by
  funext i
  simp [rowBits, joinBits, i.isLt]

@[simp] theorem col_join (row col : Assignment l) : colBits (joinBits row col) = col := by
  funext i
  simp [colBits, joinBits, show ¬ l + i.val < l by omega]

@[simp] theorem join_split (x : Assignment (2*l)) : joinBits (rowBits x) (colBits x) = x := by
  funext k
  unfold joinBits
  split
  · rfl
  · simp [colBits, Nat.add_sub_of_le (show l ≤ k.val by omega)]

/-- Sum of rank-one outer products; addition is XOR and multiplication is AND. -/
def productEntry (terms : List (Factor l)) (i j : Fin (2^l)) : Bool :=
  match terms with
  | [] => false
  | t :: rest => (t.1 i && t.2 j) ^^ productEntry rest i j

def factorTable (l : Nat) (terms : List (Factor l)) : Assignment (2^(2*l)) :=
  encodeTruthTable fun x => productEntry terms (assignmentIndex (rowBits x)) (assignmentIndex (colBits x))

/-- The selected table wire carries exactly the (i,j) entry of the product. -/
theorem factorTable_entry (l : Nat) (ts : List (Factor l)) (i j : Fin (2^l)) :
    factorTable l ts (assignmentIndex (joinBits (indexAssignment l i) (indexAssignment l j))) =
      productEntry ts i j := by
  simp [factorTable, encodeTruthTable, indexAssignment_assignmentIndex, assignmentIndex_indexAssignment]

/-- Rank at most r over GF(2), witnessed by an m-by-r times r-by-m
factorization, with m=2^l. Zero columns permit padding to exactly r factors. -/
def RankLE (l r : Nat) (x : Assignment (2^(2*l))) : Prop :=
  ∃ terms : List (Factor l), terms.length = r ∧ factorTable l terms = x

private abbrev Side (l : Nat) := Sum (Assignment (2^l)) (Assignment (2^l))

private def sideEval (v : Side l) (i j : Fin (2^l)) : Bool :=
  v.elim (· i) (· j)

/-- Multiplying a separated term by a variable on either side preserves rank one. -/
private def scale (v : Side l) (t : Factor l) : Factor l :=
  match v with
  | .inl f => (fun i => f i && t.1 i, t.2)
  | .inr g => (t.1, fun j => g j && t.2 j)

private theorem entry_scale (v : Side l) (ts : List (Factor l)) (i j : Fin (2^l)) :
    productEntry (ts.map (scale v)) i j = (sideEval v i j && productEntry ts i j) := by
  induction ts with
  | nil => simp [productEntry]
  | cons t ts ih =>
    simp only [List.map_cons, productEntry, ih, Bool.and_xor_distrib_left]
    congr 1
    cases v <;> simp [scale, sideEval, Bool.and_assoc, Bool.and_left_comm]

private theorem entry_append (a b : List (Factor l)) (i j : Fin (2^l)) :
    productEntry (a ++ b) i j = (productEntry a i j ^^ productEntry b i j) := by
  induction a with
  | nil => simp [productEntry]
  | cons t ts ih => simp [productEntry, ih]

/-- In p = a + x b, append the separated terms for a to those for b, scaled
on the side containing x. A zero derivative contributes no terms. -/
private theorem factor_polynomial {n} (p : ANF n) (d : Nat) (deg : p.degree ≤ d)
    (vars : Fin n → Side l) :
    ∃ ts : List (Factor l), ts.length ≤ (n+1)^d ∧
      ∀ i j, productEntry ts i j = p.eval (fun k => sideEval (vars k) i j) := by
  induction p generalizing d with
  | const bit =>
    exact ⟨[(fun _ => bit, fun _ => true)], by simp, fun i j => by simp [productEntry, ANF.eval]⟩
  | @node n a b ia ib =>
    let tail := vars ∘ Fin.succ
    have ha : a.degree ≤ d := Nat.le_trans (Nat.le_max_left ..) deg
    obtain ⟨as, alen, aeval⟩ := ia d ha tail
    by_cases hb : b.isZero = true
    · refine ⟨as, Nat.le_trans alen (Nat.pow_le_pow_left (by omega) d), fun i j => ?_⟩
      simpa [ANF.eval, ANF.eval_zero b hb, tail, Function.comp_def] using aeval i j
    · have hbd : b.degree+1 ≤ d := by
        simpa [hb] using (Nat.le_trans (Nat.le_max_right ..) deg :
          (if b.isZero then 0 else b.degree+1) ≤ d)
      obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      obtain ⟨bs, blen, beval⟩ := ib e (by omega) tail
      refine ⟨as ++ bs.map (scale (vars 0)), ?_, fun i j => ?_⟩
      · simp only [List.length_append, List.length_map]
        apply Nat.le_trans (Nat.add_le_add alen blen)
        calc
          (n+1)^(e+1) + (n+1)^e = (n+1)^e * (n+2) := by rw [Nat.pow_succ, ← Nat.mul_succ]
          _ ≤ _ := by rw [Nat.pow_succ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) e)
      · rw [entry_append, entry_scale, aeval, beval]
        rfl

private def coordinate (k : Fin (2*l)) : Side l :=
  if h : k.val < l then .inl (fun i => indexAssignment l i ⟨k.val,h⟩)
  else .inr (fun j => indexAssignment l j ⟨k.val-l,by omega⟩)

private theorem coordinate_spec (x : Assignment (2*l)) (k : Fin (2*l)) :
    sideEval (coordinate k) (assignmentIndex (rowBits x)) (assignmentIndex (colBits x)) = x k := by
  unfold coordinate
  split
  · simp [sideEval, indexAssignment_assignmentIndex, rowBits]
  · simp [sideEval, indexAssignment_assignmentIndex, colBits, Nat.add_sub_of_le (show l ≤ k.val by omega)]

private theorem pad_zero (s : Nat) (i j : Fin (2^l)) :
    productEntry (List.replicate s ((fun _ => false, fun _ => false) : Factor l)) i j = false := by
  induction s with
  | zero => rfl
  | succ s ih => simp [List.replicate_succ, productEntry, ih]

/-- A Boolean polynomial of degree d has at most (2l+1)^d monomials.
Each factors across the two l-bit halves of its address. -/
theorem rank_of_degree {l d r : Nat} {x : Assignment (2^(2*l))}
    (hd : ReedMuller.DegreeLE d (decodeTruthTable x)) (room : (2*l+1)^d ≤ r) :
    RankLE l r x := by
  let p := ANF.ofFunction (decodeTruthTable x)
  obtain ⟨ts, size, repr⟩ := factor_polynomial p d hd coordinate
  refine ⟨ts ++ List.replicate (r-ts.length) (fun _ => false, fun _ => false), by simp; omega, ?_⟩
  apply funext
  intro i
  let a := indexAssignment (2*l) i
  have addr : (fun k => sideEval (coordinate k) (assignmentIndex (rowBits a))
      (assignmentIndex (colBits a))) = a := funext (coordinate_spec a)
  change productEntry _ (assignmentIndex (rowBits a)) (assignmentIndex (colBits a)) = x i
  rw [entry_append, pad_zero, Bool.xor_false, repr, addr, ANF.eval_ofFunction]
  exact congrArg x (assignmentIndex_indexAssignment _ i)

/-- At any fixed degree the rank bound eventually fits floor(sqrt(2^l)). -/
theorem degree_rank_eventually (D : Nat) : ∃ l₀, ∀ l ≥ l₀,
    ∀ x : Assignment (2^(2*l)), ReedMuller.DegreeLE D (decodeTruthTable x) →
      RankLE l (2^l).sqrt x := by
  obtain ⟨l₀, bound⟩ := IsolationGapBound.poly_le_two_pow 1 D 4 (by decide)
  refine ⟨l₀, fun l hl x hx => rank_of_degree hx ?_⟩
  have h : (2*l+1)^D ≤ 2^((2*l)/4) := by simpa using bound (2*l) (by omega)
  apply Nat.le_trans h
  apply Nat.le_of_not_gt
  intro lt
  have upper := Nat.lt_succ_sqrt (2^l)
  have bigger := Nat.mul_self_le_mul_self (show (2^l).sqrt+1 ≤ 2^((2*l)/4) by omega)
  have hsq : 2^((2*l)/4) * 2^((2*l)/4) ≤ 2^l := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (Nat.not_lt_of_ge (Nat.le_trans bigger hsq)) upper

end PnpResearch.MatrixRank
