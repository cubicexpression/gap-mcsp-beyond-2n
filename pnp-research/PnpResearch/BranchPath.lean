import PnpResearch.BranchDegree

/-! Boolean polynomial products for adaptive paths. A query description only
has to agree with the observed function on the domain reaching that query. -/

namespace PnpResearch

namespace ANF

def add {n : Nat} : ANF n → ANF n → ANF n
  | .const u, .const v => .const (u ^^ v)
  | .node a b, .node c d => .node (add a c) (add b d)

/-- The coefficient of the first variable includes the term from multiplying
both differences, because a Boolean input satisfies x² = x. -/
def mul {n : Nat} : ANF n → ANF n → ANF n
  | .const u, .const v => .const (u && v)
  | .node a b, .node c d =>
    .node (mul a c) (((mul a d).add (mul b c)).add (mul b d))

def constantPoly : (n : Nat) → Bool → ANF n
  | 0, v => .const v
  | n+1, v => .node (constantPoly n v) (constantPoly n false)

theorem eval_add {n : Nat} (p q : ANF n) (x : Assignment n) :
    (p.add q).eval x = (p.eval x ^^ q.eval x) := by
  induction p with
  | const u => cases q; rfl
  | node a b ha hb =>
    cases q with
    | node c d =>
      simp only [add, eval, ha, hb]
      generalize a.eval (x ∘ Fin.succ) = av
      generalize b.eval (x ∘ Fin.succ) = bv
      generalize c.eval (x ∘ Fin.succ) = cv
      generalize d.eval (x ∘ Fin.succ) = dv
      cases x 0 <;> cases av <;> cases bv <;> cases cv <;> cases dv <;> rfl

theorem eval_mul {n : Nat} (p q : ANF n) (x : Assignment n) :
    (p.mul q).eval x = (p.eval x && q.eval x) := by
  induction p with
  | const u => cases q; rfl
  | node a b ha hb =>
    cases q with
    | node c d =>
      simp only [mul, eval, eval_add, ha, hb]
      generalize a.eval (x ∘ Fin.succ) = av
      generalize b.eval (x ∘ Fin.succ) = bv
      generalize c.eval (x ∘ Fin.succ) = cv
      generalize d.eval (x ∘ Fin.succ) = dv
      cases x 0 <;> cases av <;> cases bv <;> cases cv <;> cases dv <;> rfl

theorem eval_constantPoly {n : Nat} (v : Bool) (x : Assignment n) :
    (constantPoly n v).eval x = v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [constantPoly, eval, ih]

private theorem zero_constant {n : Nat} : (constantPoly n false).isZero = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [constantPoly, isZero, ih]

theorem degree_constantPoly (n : Nat) (v : Bool) : (constantPoly n v).degree = 0 := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [constantPoly, degree, zero_constant, ih]

private theorem zero_add {n : Nat} (p q : ANF n) (hp : p.isZero = true)
    (hq : q.isZero = true) : (p.add q).isZero = true := by
  induction p with
  | const u => cases q with
    | const v => cases u <;> cases v <;> simp_all [add, isZero]
  | node a b ha hb =>
    cases q with
    | node c d =>
      obtain ⟨za, zb⟩ := Bool.and_eq_true_iff.mp hp
      obtain ⟨zc, zd⟩ := Bool.and_eq_true_iff.mp hq
      exact Bool.and_eq_true_iff.mpr ⟨ha c za zc, hb d zb zd⟩

private theorem zero_mul {n : Nat} (p q : ANF n)
    (h : p.isZero = true ∨ q.isZero = true) : (p.mul q).isZero = true := by
  induction p with
  | const u => cases q with
    | const v => cases u <;> cases v <;> simp_all [mul, isZero]
  | node a b ha hb =>
    cases q with
    | node c d =>
      apply Bool.and_eq_true_iff.mpr
      rcases h with hp | hq
      · obtain ⟨za, zb⟩ := Bool.and_eq_true_iff.mp hp
        exact ⟨ha c (.inl za), zero_add _ _
          (zero_add _ _ (ha d (.inl za)) (hb c (.inl zb))) (hb d (.inl zb))⟩
      · obtain ⟨zc, zd⟩ := Bool.and_eq_true_iff.mp hq
        exact ⟨ha c (.inr zc), zero_add _ _
          (zero_add _ _ (ha d (.inr zd)) (hb c (.inr zc))) (hb d (.inr zd))⟩

-- Contribution to degree when multiplied by the first variable.
private def lifted {n : Nat} (p : ANF n) : Nat := if p.isZero then 0 else p.degree + 1

private theorem lifted_add {n : Nat} (p q : ANF n)
    (hd : (p.add q).degree ≤ max p.degree q.degree) :
    lifted (p.add q) ≤ max (lifted p) (lifted q) := by
  have zp := degree_eq_zero_of_isZero p
  have zq := degree_eq_zero_of_isZero q
  have za := zero_add p q
  cases hp : p.isZero <;> cases hq : q.isZero <;> cases hs : (p.add q).isZero <;>
    simp_all [lifted] <;> omega

theorem degree_add_le {n : Nat} (p q : ANF n) :
    (p.add q).degree ≤ max p.degree q.degree := by
  induction p with
  | const => cases q; exact Nat.le_refl _
  | node a b ha hb =>
    cases q with
    | node c d =>
      change max (a.add c).degree (lifted (b.add d)) ≤ max (max a.degree (lifted b)) (max c.degree (lifted d))
      have hbase := ha c
      have htop := lifted_add b d (hb d)
      omega

private theorem degree_le_lifted {n : Nat} (p : ANF n) : p.degree ≤ lifted p := by
  cases h : p.isZero <;> simp [lifted, degree_eq_zero_of_isZero, *]

private theorem lifted_mul_left {n : Nat} (p q : ANF n)
    (hd : (p.mul q).degree ≤ p.degree + q.degree) :
    lifted (p.mul q) ≤ lifted p + q.degree := by
  cases h : p.isZero with
  | false => cases hz : (p.mul q).isZero <;> simp [lifted, h, hz] <;> omega
  | true => simp [lifted, h, zero_mul p q (.inl h)]

private theorem lifted_mul_right {n : Nat} (p q : ANF n)
    (hd : (p.mul q).degree ≤ p.degree + q.degree) :
    lifted (p.mul q) ≤ p.degree + lifted q := by
  cases h : q.isZero with
  | false => cases hz : (p.mul q).isZero <;> simp [lifted, h, hz] <;> omega
  | true => simp [lifted, h, zero_mul p q (.inr h)]

theorem degree_mul_le {n : Nat} (p q : ANF n) :
    (p.mul q).degree ≤ p.degree + q.degree := by
  induction p with
  | const => cases q; exact Nat.le_refl _
  | node a b ha hb =>
    cases q with
    | node c d =>
      let u := a.mul d
      let v := b.mul c
      let w := b.mul d
      change max (a.mul c).degree (lifted ((u.add v).add w)) ≤
        max a.degree (lifted b) + max c.degree (lifted d)
      have hbase := ha c
      have htotal := lifted_add (u.add v) w (degree_add_le _ _)
      have htotal' := lifted_add u v (degree_add_le _ _)
      have hu : lifted u ≤ a.degree + lifted d := lifted_mul_right a d (ha d)
      have hv : lifted v ≤ lifted b + c.degree := lifted_mul_left b c (hb c)
      have hw : lifted w ≤ lifted b + d.degree := lifted_mul_left b d (hb d)
      have hd := degree_le_lifted d
      omega

end ANF

/-- Each query stores its actual answer function and a polynomial which need
only describe that function on the prefix domain of the selected path. -/
inductive DegreeQueryTree (n : Nat) where
  | leaf : Bool → DegreeQueryTree n
  | query : BoolFunction n → ANF n → (Bool → DegreeQueryTree n) → DegreeQueryTree n

namespace DegreeQueryTree

def trace {n : Nat} : DegreeQueryTree n → Assignment n → List Bool
  | .leaf _, _ => []
  | .query q _ child, x => q x :: (child (q x)).trace x

def eval {n : Nat} : DegreeQueryTree n → BoolFunction n
  | .leaf v, _ => v
  | .query q _ child, x => (child (q x)).eval x

def modelsPath {n : Nat} : DegreeQueryTree n → Assignment n → (Assignment n → Prop) → Prop
  | .leaf _, _, _ => True
  | .query q p child, z, domain => (∀ x, domain x → p.eval x = q x) ∧
    (child (q z)).modelsPath z (fun x => domain x ∧ q x = q z)

def answerFactor {n : Nat} (p : ANF n) (answer : Bool) : ANF n :=
  if answer then p else p.add (ANF.constantPoly n true)

theorem degree_answerFactor_le {n : Nat} (p : ANF n) (v : Bool) :
    (answerFactor p v).degree ≤ p.degree := by
  cases v with
  | false => simpa [answerFactor, ANF.degree_constantPoly] using ANF.degree_add_le p (ANF.constantPoly n true)
  | true => exact Nat.le_refl _

/-- In GF(2) the factor for a recorded answer y is 1 + p + y. -/
def pathIndicator {n : Nat} : DegreeQueryTree n → Assignment n → ANF n
  | .leaf _, _ => ANF.constantPoly n true
  | .query q p child, z => (answerFactor p (q z)).mul ((child (q z)).pathIndicator z)

def pathDegreeSum {n : Nat} : DegreeQueryTree n → Assignment n → Nat
  | .leaf _, _ => 0
  | .query q p child, z => p.degree + (child (q z)).pathDegreeSum z

/-- Multiplication and Boolean complementation bound the degree by the sum of
the individual degrees charged on the actual path, including repeated tests. -/
theorem pathIndicator_degree_le {n : Nat} (t : DegreeQueryTree n) (z : Assignment n) :
    (t.pathIndicator z).degree ≤ t.pathDegreeSum z := by
  induction t with
  | leaf => exact Nat.le_of_eq (ANF.degree_constantPoly _ _)
  | query q p child ih =>
    exact Nat.le_trans (ANF.degree_mul_le _ _) (Nat.add_le_add (degree_answerFactor_le p _) (ih (q z)))

theorem eval_factor {n : Nat} (p : ANF n) (x : Assignment n) (v : Bool) :
    (answerFactor p v).eval x = true ↔ p.eval x = v := by
  cases v <;> simp [answerFactor, ANF.eval_add, ANF.eval_constantPoly]

/-- Once an assignment first disagrees with the path, that factor vanishes.
Later descriptions may be arbitrary away from their own prefix domains. -/
theorem pathIndicator_spec {n : Nat} (t : DegreeQueryTree n) (z : Assignment n)
    (domain : Assignment n → Prop) (h : t.modelsPath z domain)
    (x : Assignment n) (hx : domain x) :
    (t.pathIndicator z).eval x = true ↔ t.trace x = t.trace z ∧ t.eval x = t.eval z := by
  induction t generalizing domain with
  | leaf => simp [pathIndicator, ANF.eval_constantPoly, trace, eval]
  | query q p child ih =>
    obtain ⟨here, later⟩ := h
    simp only [pathIndicator, ANF.eval_mul, Bool.and_eq_true_iff, eval_factor, here x hx,
      trace, List.cons.injEq, eval]
    by_cases matchAnswer : q x = q z
    · simp only [matchAnswer, true_and]
      exact ih (q z) _ later ⟨hx, matchAnswer⟩
    · simp [matchAnswer]

/-- On the full coordinate cube the canonical ANF of the joint trace and
output indicator is precisely this product, even with prefix-local descriptions. -/
theorem ofFunction_same_branch {n : Nat} (t : DegreeQueryTree n) (z : Assignment n)
    (h : t.modelsPath z (fun _ => True)) :
    ANF.ofFunction (fun x => decide (t.trace x = t.trace z ∧ t.eval x = t.eval z)) =
      t.pathIndicator z := by
  calc
    _ = ANF.ofFunction (t.pathIndicator z).eval := by
      apply congrArg ANF.ofFunction
      funext x
      apply Bool.eq_iff_iff.mpr
      simpa only [decide_eq_true_eq] using (pathIndicator_spec t z _ h x True.intro).symm
    _ = _ := ANF.ofFunction_eval _

end DegreeQueryTree
end PnpResearch
