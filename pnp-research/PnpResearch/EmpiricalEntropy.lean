import PnpResearch.SixBitFiberAudit

namespace PnpResearch.EmpiricalEntropy

private theorem perm_sum_prod {xs ys : List Rat} (p : xs.Perm ys) :
    xs.sum = ys.sum ∧ xs.prod = ys.prod := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih.1, ih.2]
  | swap => simp only [List.sum_cons, List.prod_cons]; grind
  | trans _ _ ha hb => exact ⟨ha.1.trans hb.1, ha.2.trans hb.2⟩

private theorem prod_nonneg {xs : List Rat} (pos : ∀ a ∈ xs, 0 ≤ a) : 0 ≤ xs.prod := by
  induction xs with
  | nil => decide
  | cons a xs ih => exact Rat.mul_nonneg (pos a (.head _)) (ih (fun x hx => pos x (.tail _ hx)))

private theorem small_product {xs : List Rat} (pos : ∀ a ∈ xs, 0 ≤ a)
    (small : ∀ a ∈ xs, a ≤ 1) : xs.prod ≤ 1 := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    have tail := ih (fun x hx => pos x (.tail _ hx)) (fun x hx => small x (.tail _ hx))
    have le := Rat.mul_le_mul_of_nonneg_left tail (pos a (.head _))
    simpa using Rat.le_trans le (by simpa using small a (.head _))

private theorem sum_gt_length (a : Rat) (xs : List Rat) (ha : 1 < a)
    (above : ∀ x ∈ xs, 1 ≤ x) : ((a::xs).length : Rat) < (a::xs).sum := by
  suffices h : (xs.length : Rat) ≤ xs.sum by
    simp only [List.length_cons, Rat.natCast_add, List.sum_cons]
    grind
  clear ha
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have := ih (fun y hy => above y (.tail _ hy))
    have := above x (.head _)
    simp only [List.length_cons, Rat.natCast_add, List.sum_cons]
    grind

/-- Rational AM-GM in the normalization needed for a Kraft bound.
Absorb one below-average and one above-average observation into a single
nonnegative observation, with weakly larger product. -/
theorem product_le_one (xs : List Rat) (pos : ∀ a ∈ xs, 0 ≤ a)
    (mass : xs.sum ≤ (xs.length : Rat)) : xs.prod ≤ 1 := by
  classical
  by_cases small : ∀ a ∈ xs, a ≤ 1
  · exact small_product pos small
  · obtain ⟨a,ha,hn⟩ : ∃ a ∈ xs, 1 < a := by grind
    let tail := xs.erase a
    have pa : xs.Perm (a :: tail) := List.perm_cons_erase ha
    obtain ⟨b,hb,low⟩ : ∃ b ∈ tail, b < 1 := by
      apply Classical.byContradiction
      intro hx
      have above : ∀ y ∈ tail, 1 ≤ y := by grind
      have impossible := sum_gt_length a tail hn above
      rw [← pa.length_eq, ← (perm_sum_prod pa).1] at impossible
      grind
    let rest := tail.erase b
    have pb : tail.Perm (b::rest) := List.perm_cons_erase hb
    have perm := pa.trans (pb.cons a)
    have split := perm_sum_prod perm
    simp only [List.sum_cons,List.prod_cons] at split
    have len := perm.length_eq
    simp only [List.length_cons] at len
    have hlen : (xs.length : Rat) = (rest.length : Rat) + 1 + 1 := by
      simp [len, Rat.natCast_add]
    have hbpos : 0 ≤ b := pos b (perm.mem_iff.mpr (by simp))
    have restpos : ∀ y ∈ rest, 0 ≤ y := fun y hy => pos y (perm.mem_iff.mpr (by simp [hy]))
    let c := a+b-1
    have cpos : 0 ≤ c := by dsimp [c]; grind
    have covered : (c::rest).sum ≤ ((c::rest).length : Rat) := by
      simp only [List.sum_cons,List.length_cons,Rat.natCast_add]
      dsimp [c]; grind
    have shorter : (c :: rest).length < xs.length := by simp [len]
    have recur := product_le_one (c::rest)
      (fun y hy => by rcases List.mem_cons.mp hy with rfl | h; exact cpos; exact restpos y h) covered
    have hpos := Rat.mul_nonneg (show 0 ≤ a-1 by grind) (show 0 ≤ 1-b by grind)
    have htwo : a*b ≤ c := by dsimp [c]; grind
    have saved := Rat.mul_le_mul_of_nonneg_right htwo (prod_nonneg restpos)
    simp only [List.prod_cons] at recur
    grind
termination_by xs.length
decreasing_by assumption

private theorem sum_copies (n : Nat) (x : Rat) :
    (List.replicate n x).sum = (n:Rat)*x := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.replicate_succ,List.sum_cons,ih,Rat.natCast_add]; grind

/-- A symbol of frequency f and Kraft weight w contributes f copies
of w/(f/T) to the product. Zero frequencies contribute the empty product. -/
def ratios (T : Nat) (cells : List (Nat × Rat)) : List Rat :=
  cells.flatMap fun (f,w) => List.replicate f ((T:Rat)*w/f)

private theorem ratio_sum (T : Nat) (cells : List (Nat × Rat))
    (pos : ∀ cell ∈ cells, 0 ≤ cell.2) :
    (ratios T cells).sum ≤ (T:Rat)*(cells.map Prod.snd).sum := by
  induction cells with
  | nil => simp [ratios]
  | cons cell cells ih =>
    obtain ⟨f,w⟩ := cell
    have tail := ih (fun c hc => pos c (.tail _ hc))
    have head := Rat.mul_nonneg (Rat.natCast_nonneg (a:=T)) (pos (f,w) (.head _))
    simp only [ratios,List.flatMap_cons,List.sum_append,sum_copies,List.map_cons,List.sum_cons] at *
    by_cases hz : f = 0
    · subst f; simp; grind
    · have hf : (f:Rat) ≠ 0 := fun e => hz (Rat.natCast_eq_zero_iff.mp e)
      have eqn := Rat.div_mul_cancel (a:=(T:Rat)*w) hf
      grind

/-- Exponential (log-free) entropy inequality for any finite empirical
law and subprobability weights. For T>0 taking log gives
H(f/T) ≤ Σ (f/T) log₂(1/w) when the observed weights are positive. -/
theorem empirical_kraft (cells : List (Nat × Rat)) (pos : ∀ c ∈ cells, 0 ≤ c.2)
    (kraft : (cells.map Prod.snd).sum ≤ 1) :
    (ratios (cells.map Prod.fst).sum cells).prod ≤ 1 := by
  let T := (cells.map Prod.fst).sum
  apply product_le_one
  · intro a ha
    obtain ⟨⟨f,w⟩,hm,hr⟩ := List.mem_flatMap.mp ha
    simp only [List.mem_replicate] at hr
    obtain ⟨hn,rfl⟩ := hr
    have hinv := Rat.inv_pos.mpr (Rat.natCast_pos.mpr (show 0 < f by omega))
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (pos _ hm)) (by grind)
  · have le := Rat.mul_le_mul_of_nonneg_left kraft (Rat.natCast_nonneg (a:=T))
    have len : (ratios T cells).length = T := by simp [ratios,T,List.length_flatMap]
    change (ratios T cells).sum ≤ ((ratios T cells).length : Rat)
    rw [len]
    exact Rat.le_trans (ratio_sum T cells pos) (by simpa using le)

/-- Numerator counts may be arbitrary. A low point has no affine plane
through it in the fiber. The other points must be chosen to have dimension
at least two for the geometric entropy interpretation. -/
def fiberCells (xs ys : List SixBitFiber.Point) (freq : SixBitFiber.Point → Nat) :
    List (Nat × Rat) :=
  xs.map (fun x => (freq x,1/11)) ++ ys.map (fun x => (freq x,1/128))

theorem six_bit_empirical (xs ys : List SixBitFiber.Point) (freq : SixBitFiber.Point → Nat)
    (hd : (xs ++ ys).Nodup) (low : ∀ x ∈ xs, SixBitFiber.NoPlaneAt (xs ++ ys) x) :
    let c := fiberCells xs ys freq
    (ratios (c.map Prod.fst).sum c).prod ≤ 1 := by
  apply empirical_kraft
  · intro c hc
    rcases List.mem_append.mp hc with hm | hm <;>
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hm <;> change (0 : Rat) ≤ _ <;> dsimp <;> grind
  · have bound := Rat.natCast_le_natCast.mpr (SixBitFiber.kraft_bound hd low)
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at bound
    simp only [fiberCells,List.map_append,List.map_map,Function.comp_def,List.map_const',
      List.sum_append,sum_copies]
    grind

end PnpResearch.EmpiricalEntropy
