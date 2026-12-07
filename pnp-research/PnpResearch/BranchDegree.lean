import PnpResearch.Circuits

/-! Canonical square-free polynomials over GF(2). A node is the unique
decomposition into the terms excluding the first variable and those
including it, with that variable removed. -/

namespace PnpResearch

inductive ANF : Nat → Type where
  | const (bit : Bool) : ANF 0
  | node {n : Nat} (lo diff : ANF n) : ANF (n+1)

namespace ANF

def eval {n : Nat} : ANF n → BoolFunction n
  | .const b, _ => b
  | .node a b, x => a.eval (x ∘ Fin.succ) ^^ (x 0 && b.eval (x ∘ Fin.succ))

def ofFunction : {n : Nat} → BoolFunction n → ANF n
  | 0, f => .const (f Fin.elim0)
  | _+1, f => .node (ofFunction (fun x => f (extend false x)))
      (ofFunction (fun x => f (extend false x) ^^ f (extend true x)))

theorem eval_ofFunction {n : Nat} (f : BoolFunction n) (x : Assignment n) :
    (ofFunction f).eval x = f x := by
  induction n with
  | zero => exact congrArg f (funext (fun i => i.elim0))
  | succ n ih =>
    simp only [ofFunction, eval, ih]
    have hx : extend (x 0) (x ∘ Fin.succ) = x := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    cases h : x 0 <;> simp [h] at hx ⊢ <;> rw [hx]

/-- Conversion of truth tables to ANF is inverse to evaluation, including
all cancellations of Boolean monomials. -/
theorem ofFunction_eval {n : Nat} (p : ANF n) : ofFunction p.eval = p := by
  induction p with
  | const b => rfl
  | node a b ia ib =>
    simp only [ofFunction]
    have lo : (fun x => (node a b).eval (extend false x)) = a.eval := by
      funext x
      simp [eval, extend, Function.comp_def]
    have diff : (fun x => (node a b).eval (extend false x) ^^ (node a b).eval (extend true x)) =
        b.eval := by
      funext x
      simp [eval, extend, Function.comp_def]
    rw [lo, diff, ia, ib]

def isZero {n : Nat} : ANF n → Bool
  | .const b => !b
  | .node a b => a.isZero && b.isZero

/-- The zero polynomial takes degree zero by convention. -/
def degree {n : Nat} : ANF n → Nat
  | .const _ => 0
  | .node a b => max a.degree (if b.isZero then 0 else b.degree + 1)

theorem degree_eq_zero_of_isZero {n : Nat} (p : ANF n) (h : p.isZero = true) :
    p.degree = 0 := by
  induction p with
  | const => rfl
  | node a b ia _ =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    simp [degree, hb, ia ha]

def coeff {n : Nat} : ANF n → Assignment n → Bool
  | .const b, _ => b
  | .node a b, u => if u 0 then b.coeff (u ∘ Fin.succ) else a.coeff (u ∘ Fin.succ)

def monomialRows : {n : Nat} → Assignment n → List (Fin n)
  | 0, _ => []
  | _+1, u =>
    let rest := (monomialRows (u ∘ Fin.succ)).map Fin.succ
    if u 0 then 0 :: rest else rest

private theorem rows_nodup {n : Nat} (u : Assignment n) : (monomialRows u).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    have hn : ((monomialRows (u ∘ Fin.succ)).map Fin.succ).Nodup := (ih (u ∘ Fin.succ)).map (f := Fin.succ) (by intro i j hij e; exact hij (Fin.succ_inj.mp e))
    cases h : u 0 <;> simp [monomialRows, h, hn, Fin.succ_ne_zero]

private theorem mem_rows {n : Nat} (u : Assignment n) (i : Fin n) :
    i ∈ monomialRows u ↔ u i = true := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · cases h : u 0 <;> simp [monomialRows, h, Fin.succ_ne_zero]
    · cases h : u 0 <;> simp [monomialRows, h, Fin.succ_ne_zero, ih, Function.comp_def]

theorem eval_zero {n : Nat} (p : ANF n) (h : p.isZero = true) (x : Assignment n) :
    p.eval x = false := by
  induction p with
  | const b => cases b <;> simp_all [eval, isZero]
  | node a b ia ib =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    simp [eval, ia ha, ib hb]

private theorem coeff_zero {n : Nat} (p : ANF n) (h : p.isZero = true) (u : Assignment n) :
    p.coeff u = false := by
  induction p with
  | const b => cases b <;> simp_all [coeff, isZero]
  | node a b ia ib =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    simp [coeff, ia ha, ib hb]

/-- Degrees bound the cardinalities of all monomials with coefficient one. -/
theorem coeff_length_le {n : Nat} (p : ANF n) (u : Assignment n) (h : p.coeff u = true) :
    (monomialRows u).length ≤ p.degree := by
  induction p with
  | const b => exact Nat.le_refl _
  | node a b ia ib =>
    cases hu : u 0 with
    | false =>
      have ha := ia (u ∘ Fin.succ) (by simpa [coeff, hu] using h)
      simpa [monomialRows, hu, degree] using Nat.le_trans ha (Nat.le_max_left a.degree
        (if b.isZero then 0 else b.degree+1))
    | true =>
      have hc : b.coeff (u ∘ Fin.succ) = true := by simpa [coeff, hu] using h
      have hn : b.isZero = false := by
        cases hz : b.isZero
        · rfl
        · rw [coeff_zero b hz] at hc; contradiction
      simpa [monomialRows, hu, degree, hn] using Nat.le_trans (Nat.succ_le_succ (ib _ hc))
        (Nat.le_max_right a.degree (b.degree+1))

theorem top_exists {n : Nat} (p : ANF n) (h : p.isZero = false) :
    ∃ u : Assignment n, p.coeff u = true ∧ (monomialRows u).length = p.degree := by
  induction p with
  | const b => exact ⟨Fin.elim0, by cases b <;> simp_all [coeff, isZero], rfl⟩
  | node a b ia ib =>
    have lo (ha : a.isZero = false) (hle : (if b.isZero then 0 else b.degree+1) ≤ a.degree) :
        ∃ u, (node a b).coeff u = true ∧ (monomialRows u).length = (node a b).degree := by
      obtain ⟨u, hc, hd⟩ := ia ha
      exact ⟨extend false u, hc, by simpa [monomialRows, extend, Function.comp_def, degree, Nat.max_eq_left hle] using hd⟩
    have hi (hb : b.isZero = false) (hle : a.degree ≤ b.degree+1) :
        ∃ u, (node a b).coeff u = true ∧ (monomialRows u).length = (node a b).degree := by
      obtain ⟨u, hc, hd⟩ := ib hb
      exact ⟨extend true u, hc, by simpa [monomialRows, extend, Function.comp_def, degree, hb, Nat.max_eq_right hle] using (congrArg Nat.succ hd)⟩
    cases hb : b.isZero with
    | true =>
      have ha : a.isZero = false := by simpa [isZero, hb] using h
      exact lo ha (by simp [hb])
    | false =>
      by_cases ha : a.isZero = false
      · by_cases hle : b.degree+1 ≤ a.degree
        · exact lo ha (by simpa [hb] using hle)
        · exact hi hb (by omega)
      · have hz : a.isZero = true := by cases h' : a.isZero <;> simp_all
        exact hi hb (by simp [degree_eq_zero_of_isZero a hz])

/-- XOR over the cube in the selected directions, keeping every other
coordinate fixed at the given outside assignment. -/
def cubeParity : {n : Nat} → BoolFunction n → Assignment n → Assignment n → Bool
  | 0, f, _, _ => f Fin.elim0
  | _+1, f, u, x =>
    if u 0 then
      cubeParity (fun z => f (extend false z)) (u ∘ Fin.succ) (x ∘ Fin.succ) ^^
      cubeParity (fun z => f (extend true z)) (u ∘ Fin.succ) (x ∘ Fin.succ)
    else cubeParity (fun z => f (extend (x 0) z)) (u ∘ Fin.succ) (x ∘ Fin.succ)

private theorem cube_xor {n : Nat} (f g : BoolFunction n) (u x : Assignment n) :
    cubeParity (fun z => f z ^^ g z) u x = (cubeParity f u x ^^ cubeParity g u x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases hu : u 0 <;> simp only [cubeParity, hu, Bool.false_eq_true, ↓reduceIte, ih]
    exact (by decide : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d))) _ _ _ _

private theorem cube_zero {n : Nat} (u x : Assignment n) :
    cubeParity (fun _ => false) u x = false := by
  induction n with
  | zero => rfl
  | succ n ih => cases hu : u 0 <;> simp [cubeParity, hu, ih]

private theorem cube_node {n : Nat} (a b : ANF n) (u x : Assignment (n+1)) :
    cubeParity (node a b).eval u x =
      if u 0 then cubeParity b.eval (u ∘ Fin.succ) (x ∘ Fin.succ)
      else cubeParity a.eval (u ∘ Fin.succ) (x ∘ Fin.succ) ^^
        (x 0 && cubeParity b.eval (u ∘ Fin.succ) (x ∘ Fin.succ)) := by
  cases hu : u 0 <;> cases hx : x 0 <;>
    simp [cubeParity, hu, hx, eval, extend, Function.comp_def, cube_xor]

/-- With zero outside the selected monomial, subset parity gives its ANF
coefficient at every degree. This is the Boolean Möbius transform. -/
theorem cubeParity_zero_eq_coeff {n : Nat} (p : ANF n) (u : Assignment n) :
    cubeParity p.eval u (fun _ => false) = p.coeff u := by
  induction p with
  | const => rfl
  | node a b ia ib =>
    rw [cube_node]
    cases hu : u 0 <;> simp [coeff, hu, Function.comp_def, ia, ib]

/-- Fixing the complementary coordinates preserves the full coefficient on
a maximum-degree monomial. In particular its restricted support is odd. -/
theorem cubeParity_eq_top_coeff {n : Nat} (p : ANF n) (u x : Assignment n)
    (h : p.degree ≤ (monomialRows u).length) : cubeParity p.eval u x = p.coeff u := by
  induction p with
  | const => rfl
  | node a b ia ib =>
    rw [cube_node]
    by_cases hb : b.isZero = true
    · have ez : b.eval = fun _ => false := funext (eval_zero b hb)
      simp only [degree, hb, ↓reduceIte, Nat.max_zero] at h
      cases hu : u 0 <;> simp [monomialRows, hu] at h <;>
        simp [coeff, hu, ez, cube_zero, coeff_zero b hb, ia, h]
    · have hn : b.isZero = false := by cases h' : b.isZero <;> simp_all
      simp only [degree, hn, Bool.false_eq_true, ↓reduceIte, Nat.max_le] at h
      cases hu : u 0 with
      | true =>
        simp [monomialRows, hu] at h
        simp [coeff, hu, ib _ _ (by omega : b.degree ≤ (monomialRows (u ∘ Fin.succ)).length)]
      | false =>
        simp [monomialRows, hu] at h
        have hc : b.coeff (u ∘ Fin.succ) = false := by
          cases hc' : b.coeff (u ∘ Fin.succ)
          · rfl
          · have := coeff_length_le b _ hc'; omega
        simp [coeff, hu, ia _ _ h.1, ib _ _ (by omega : b.degree ≤ (monomialRows (u ∘ Fin.succ)).length), hc]

private theorem cube_has_point {n : Nat} (f : BoolFunction n) (u x : Assignment n)
    (h : cubeParity f u x = true) :
    ∃ z, f z = true ∧ ∀ i, u i = false → z i = x i := by
  induction n with
  | zero => exact ⟨Fin.elim0, h, fun i => i.elim0⟩
  | succ n ih =>
    have takeSide (side : Bool) (hfixed : u 0 = false → side = x 0)
        (hit : cubeParity (fun z => f (extend side z)) (u ∘ Fin.succ) (x ∘ Fin.succ) = true) :
        ∃ z, f z = true ∧ ∀ i, u i = false → z i = x i := by
      obtain ⟨z, hz, hs⟩ := ih _ _ _ hit
      exact ⟨extend side z, hz, fun i => Fin.cases hfixed (fun j => hs j) i⟩
    cases hu : u 0 with
    | false => exact takeSide _ (fun _ => rfl) (by simpa [cubeParity, hu] using h)
    | true =>
      simp only [cubeParity, hu, ↓reduceIte] at h
      cases hl : cubeParity (fun z => f (extend false z)) (u ∘ Fin.succ) (x ∘ Fin.succ) with
      | false => exact takeSide true (by simp [hu]) (by simpa [hl] using h)
      | true => exact takeSide false (by simp [hu]) hl

/-- Every pattern on the complement of a top monomial has an extension
in the branch. Choosing zero outside gives a patch on at most degree rows. -/
theorem exists_top_extension {n : Nat} (p : ANF n) (hnz : ∃ x, p.eval x = true) :
    ∃ T : List (Fin n), T.Nodup ∧ T.length = p.degree ∧
      ∀ outside : Assignment n, ∃ z : Assignment n, p.eval z = true ∧
        ∀ i, i ∉ T → z i = outside i := by
  obtain ⟨x, hx⟩ := hnz
  have hn : p.isZero = false := by
    cases hp : p.isZero
    · rfl
    · rw [eval_zero p hp] at hx; contradiction
  obtain ⟨u, hc, hd⟩ := top_exists p hn
  refine ⟨monomialRows u, rows_nodup u, hd, fun outside => ?_⟩
  obtain ⟨z, hz, hf⟩ := cube_has_point p.eval u outside
    ((cubeParity_eq_top_coeff p u outside (Nat.le_of_eq hd.symm)).trans hc)
  exact ⟨z, hz, fun i hi => hf i (by cases hu : u i <;> simp_all [mem_rows])⟩

end ANF
end PnpResearch
