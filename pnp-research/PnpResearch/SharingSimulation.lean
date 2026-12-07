import PnpResearch.WireCost

/-! A shared wire is tested once per possible truth value. All other gate
outputs are substituted at most once in each branch. Formula size counts
leaves, including each occurrence of a literal or constant. -/

namespace PnpResearch

inductive Formula (n : Nat) where
  | literal : Fin n → Bool → Formula n
  | constant : Bool → Formula n
  | conj : Formula n → Formula n → Formula n
  | disj : Formula n → Formula n → Formula n

namespace Formula

def eval {n : Nat} : Formula n → BoolFunction n
  | .literal i positive, x => if positive then x i else !(x i)
  | .constant b, _ => b
  | .conj a b, x => a.eval x && b.eval x
  | .disj a b, x => a.eval x || b.eval x

def leaves {n : Nat} : Formula n → Nat
  | .literal .. | .constant .. => 1
  | .conj a b | .disj a b => a.leaves + b.leaves

def forks {n : Nat} : Formula n → Nat
  | .literal .. | .constant .. => 0
  | .conj a b | .disj a b => a.forks + b.forks + 1

theorem leaves_eq {n : Nat} (f : Formula n) : f.leaves = f.forks + 1 := by
  induction f <;> simp [leaves, forks, *] <;> omega

def dual {n : Nat} : Formula n → Formula n
  | .literal i p => .literal i (!p)
  | .constant b => .constant (!b)
  | .conj a b => .disj a.dual b.dual
  | .disj a b => .conj a.dual b.dual

theorem eval_dual {n : Nat} (f : Formula n) (x : Assignment n) :
    f.dual.eval x = !(f.eval x) := by
  induction f with
  | literal i p => cases p <;> simp [dual, eval]
  | constant b => rfl
  | conj a b ha hb => simp [dual, eval, ha, hb]
  | disj a b ha hb => simp [dual, eval, ha, hb]

theorem forks_dual {n : Nat} (f : Formula n) : f.dual.forks = f.forks := by
  induction f <;> simp [dual, forks, *]

end Formula

def gateFormula {n m : Nat} (g : Gate n) (env : Fin n → Formula m) : Formula m :=
  match g with
  | .const b => .constant b
  | .neg i => (env i).dual
  | .conj i j => .conj (env i) (env j)
  | .disj i j => .disj (env i) (env j)

theorem eval_gateFormula {n m : Nat} (g : Gate n) (env : Fin n → Formula m)
    (x : Assignment m) : (gateFormula g env).eval x = g.eval (fun i => (env i).eval x) := by
  cases g <;> simp [gateFormula, Formula.eval, Formula.eval_dual, Gate.eval]

theorem forks_gateFormula {n m : Nat} (g : Gate n) (env : Fin n → Formula m) :
    (gateFormula g env).forks ≤ gateCostMass g (fun i => (env i).forks) + 1 := by
  cases g <;> simp [gateFormula, Formula.forks, Formula.forks_dual, gateCostMass]

private def simulate {n m : Nat} (c : Circuit n) (env : Fin n → Formula m) : Formula m :=
  match c with
  | .output i => env i
  | .gate g rest =>
    let guard := gateFormula g env
    if 1 < rest.uses 0 then
      .disj (.conj guard (simulate rest (Fin.cases (.constant true) env)))
        (.conj guard.dual (simulate rest (Fin.cases (.constant false) env)))
    else simulate rest (Fin.cases guard env)

theorem map_cases {n : Nat} {α β : Type} (f : α → β) (a : α) (xs : Fin n → α) :
    (fun i => f (Fin.cases a xs i)) = Fin.cases (f a) (fun i => f (xs i)) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem eval_simulate {n m : Nat} (c : Circuit n) (env : Fin n → Formula m)
    (x : Assignment m) : (simulate c env).eval x = c.eval (fun i => (env i).eval x) := by
  induction c with
  | output i => rfl
  | gate g rest ih =>
    have envEval (f : Formula m) :
        (fun i => (Fin.cases (motive := fun _ => Formula m) f env i).eval x) =
          extend (f.eval x) (fun i => (env i).eval x) :=
      map_cases (fun t : Formula m => t.eval x) f env
    rw [simulate, Circuit.eval]
    split
    · simp only [Formula.eval, Formula.eval_dual, ih, envEval, eval_gateFormula]
      cases g.eval (fun i => (env i).eval x) <;> simp
    · rw [ih, envEval, eval_gateFormula]

private theorem selector_cost {p a G g u v : Nat} (hp : 0 < p) (hg : g ≤ G + 1)
    (hu : u ≤ p * a) (hv : v ≤ p * a) :
    (g + u + 1) + (g + v + 1) + 1 ≤ p * 2 * (a + (G + 3)) := by
  have h := Nat.mul_le_mul_right (G + 3) (show 2 ≤ p * 2 by omega)
  have htwo : p * 2 * a = p * a + p * a := by rw [Nat.mul_comm p 2, Nat.mul_assoc, Nat.two_mul]
  rw [Nat.mul_add, htwo]
  omega

private theorem forks_simulate {n m : Nat} (c : Circuit n) (env : Fin n → Formula m) :
    (simulate c env).forks ≤ 2 ^ c.sharedGateCount *
      (3 * c.size + wireCostMass c (fun i => (env i).forks)) := by
  induction c with
  | output i =>
    simp [simulate, Circuit.sharedGateCount, Circuit.size, wireCostMass_output]
  | gate g rest ih =>
    let w := fun i => (env i).forks
    let z := gateFormula g env
    have hg : z.forks ≤ gateCostMass g w + 1 := forks_gateFormula g env
    by_cases h : 1 < rest.uses 0
    · let a := 3 * rest.size + wireCostMass rest (Fin.cases 0 w)
      have branch (b : Bool) : (simulate rest (Fin.cases (.constant b) env)).forks ≤
          2 ^ rest.sharedGateCount * a := by
        simpa only [map_cases, Formula.forks] using ih (Fin.cases (.constant b) env)
      have hm := wireCostMass_gate g rest w 0
      simp only [Nat.mul_zero, Nat.add_zero] at hm
      have hbudget : a + (gateCostMass g w + 3) =
          3 * (rest.size + 1) + wireCostMass (.gate g rest) w := by
        dsimp only [a]
        omega
      have hs := selector_cost (Nat.two_pow_pos rest.sharedGateCount) hg (branch true) (branch false)
      simpa only [simulate, h, ↓reduceIte, Formula.forks, Formula.forks_dual, z, hbudget,
        Circuit.sharedGateCount, Nat.pow_succ, Circuit.size, w] using hs
    · have hmass := wireCostMass_gate g rest w z.forks
      have hone : rest.uses 0 * z.forks ≤ z.forks := by
        simpa using Nat.mul_le_mul_right z.forks (show rest.uses 0 ≤ 1 by omega)
      have hbudget : 3 * rest.size + wireCostMass rest (Fin.cases z.forks w) ≤
          3 * (rest.size + 1) + wireCostMass (.gate g rest) w := by omega
      have hs := ih (Fin.cases z env)
      rw [map_cases] at hs
      have claim := Nat.le_trans hs (Nat.mul_le_mul_left (2 ^ rest.sharedGateCount) hbudget)
      simpa only [simulate, h, ↓reduceIte, Circuit.sharedGateCount, Nat.add_zero,
        Circuit.size, z, w] using claim

def Circuit.toFormula {n : Nat} (c : Circuit n) : Formula n :=
  simulate c (fun i => .literal i true)

theorem Circuit.eval_toFormula {n : Nat} (c : Circuit n) (x : Assignment n) :
    c.toFormula.eval x = c.eval x := by
  exact eval_simulate c _ x

theorem Circuit.leaves_toFormula {n : Nat} (c : Circuit n) :
    c.toFormula.leaves ≤ 2 ^ c.sharedGateCount * (3 * c.size) + 1 := by
  rw [Formula.leaves_eq]
  apply Nat.add_le_add_right
  simpa only [Circuit.toFormula, Formula.forks, wireCostMass_zero, Nat.add_zero] using
    forks_simulate c (fun i => .literal i true)

/-- Only input literals occur at leaves. -/
def Formula.LiteralOnly {n : Nat} : Formula n → Prop
  | .literal .. => True
  | .constant .. => False
  | .conj a b | .disj a b => a.LiteralOnly ∧ b.LiteralOnly

private def withoutConstants {n : Nat} (i : Fin n) : Formula n → Formula n
  | .literal j p => .literal j p
  | .constant true => .disj (.literal i true) (.literal i false)
  | .constant false => .conj (.literal i true) (.literal i false)
  | .conj a b => .conj (withoutConstants i a) (withoutConstants i b)
  | .disj a b => .disj (withoutConstants i a) (withoutConstants i b)

private theorem withoutConstants_spec {n : Nat} (i : Fin n) (f : Formula n) :
    (withoutConstants i f).LiteralOnly ∧
    (∀ x, (withoutConstants i f).eval x = f.eval x) ∧
    (withoutConstants i f).leaves ≤ 2 * f.leaves := by
  induction f with
  | literal j p => exact ⟨True.intro, fun _ => rfl, by simp [withoutConstants, Formula.leaves]⟩
  | constant b =>
    cases b <;> refine ⟨⟨True.intro, True.intro⟩, ?_, by simp [withoutConstants, Formula.leaves]⟩ <;>
      intro x <;> cases h : x i <;> simp [withoutConstants, Formula.eval, h]
  | conj a b ha hb | disj a b ha hb =>
    exact ⟨⟨ha.1, hb.1⟩, fun x => by simp [withoutConstants, Formula.eval, ha.2.1, hb.2.1],
      by simp only [withoutConstants, Formula.leaves, Nat.mul_add]; exact Nat.add_le_add ha.2.2 hb.2.2⟩

/-- Replace every constant by a pair of opposite literals at a chosen input. -/
theorem Formula.exists_literal_only {n : Nat} (f : Formula n) (i : Fin n) :
    ∃ g : Formula n, g.LiteralOnly ∧ (∀ x, g.eval x = f.eval x) ∧ g.leaves ≤ 2 * f.leaves :=
  ⟨withoutConstants i f, withoutConstants_spec i f⟩

/-- On a positive input width the simulation can use only input literals as leaves. -/
theorem Circuit.exists_literal_formula {n : Nat} (c : Circuit n) (hn : 0 < n) :
    ∃ f : Formula n, f.LiteralOnly ∧ (∀ x, f.eval x = c.eval x) ∧
      f.leaves ≤ 2 * (2 ^ c.sharedGateCount * (3 * c.size) + 1) := by
  let i : Fin n := ⟨0, hn⟩
  obtain ⟨hlit, heval, hleaves⟩ := withoutConstants_spec i c.toFormula
  exact ⟨withoutConstants i c.toFormula, hlit, fun x => (heval x).trans (c.eval_toFormula x),
    Nat.le_trans hleaves (Nat.mul_le_mul_left 2 c.leaves_toFormula)⟩

def Formula.decidesGap {n : Nat} (f : Formula (2 ^ n)) (a b : Nat) : Prop :=
  DecidesGap a b (fun g => f.eval (encodeTruthTable g))

/-- A literal-formula lower bound transfers at any finite shared-wire budget
whose simulated leaf count fits the formula bound. -/
theorem gap_formula_budget_transfer {n a b r s budget : Nat}
    (hard : ∀ f : Formula (2 ^ n), f.LiteralOnly → f.leaves ≤ budget → ¬ f.decidesGap a b)
    (hbudget : 2 * (2 ^ r * (3 * s) + 1) ≤ budget)
    (D : Circuit (2 ^ n)) (hr : D.sharedGateCount ≤ r) (hs : D.size ≤ s) :
    ¬ D.decidesGap a b := by
  intro hD
  obtain ⟨f, hlit, heval, hsize⟩ := D.exists_literal_formula (Nat.two_pow_pos n)
  have hprod := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
    (Nat.mul_le_mul_left 3 hs)
  have hle := Nat.mul_le_mul_left 2 (Nat.add_le_add_right hprod 1)
  exact hard f hlit (Nat.le_trans hsize (Nat.le_trans hle hbudget))
    (by simpa only [Formula.decidesGap, heval, Circuit.decidesGap] using hD)

/-- A slack of t bits absorbs the multiplicative constant in the outer
size bound. All exponents and the underlying size comparison are integral. -/
private theorem logarithmic_leaf_budget {n c r s t loss : Nat}
    (hsq : s ^ 2 ≤ c ^ 2 * (2 ^ n) ^ 3)
    (hpad : 6 * c + 2 ≤ 2 ^ t) (hr : 2 * (r + t + loss) + 1 ≤ n) :
    2 * (2 ^ r * (3 * s) + 1) ≤ 2 ^ (2 * n - loss) := by
  let k := (3 * n + 1) / 2
  have hp : (2 ^ n) ^ 3 ≤ (2 ^ k) ^ 2 := by
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    dsimp [k]
    omega
  have hs : s ≤ c * 2 ^ k := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [Nat.mul_pow]
    exact Nat.le_trans hsq (Nat.mul_le_mul_left _ hp)
  have hprod : 2 ^ r * (3 * s) ≤ (3 * c) * 2 ^ (r + k) := by
    calc
      _ ≤ 2 ^ r * (3 * (c * 2 ^ k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hs)
      _ = _ := by rw [Nat.pow_add]; ac_rfl
  calc
    _ ≤ (6 * c + 2) * 2 ^ (r + k) := by
      rw [Nat.add_mul, show 6 * c = 2 * (3 * c) by omega, Nat.mul_assoc]
      have h := Nat.one_le_two_pow (n := r + k)
      omega
    _ ≤ 2 ^ t * 2 ^ (r + k) := Nat.mul_le_mul_right _ hpad
    _ = 2 ^ (t + (r + k)) := (Nat.pow_add _ _ _).symm
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      dsimp [k]
      omega

/-- Each bit of savings in the shared-wire budget below n/2 can be spent
on the source exponent loss or on absorbing the size constant. -/
theorem gap_logarithmic_transfer {n a b c t loss : Nat}
    (hard : ∀ f : Formula (2 ^ n), f.LiteralOnly →
      f.leaves ≤ 2 ^ (2 * n - loss) → ¬ f.decidesGap a b)
    (hpad : 6 * c + 2 ≤ 2 ^ t) (D : Circuit (2 ^ n))
    (hr : 2 * (D.sharedGateCount + t + loss) + 1 ≤ n)
    (hsq : D.size ^ 2 ≤ c ^ 2 * (2 ^ n) ^ 3) : ¬ D.decidesGap a b :=
  gap_formula_budget_transfer hard (logarithmic_leaf_budget hsq hpad hr)
    D (Nat.le_refl _) (Nat.le_refl _)

/-- Example on every sufficiently large length for each c: a literal-formula
bound at floor(log₂(N^(15/8))) in the exponent excludes size c·N^(3/2)
circuits with at most floor((log₂ N)/4) shared internal gates. -/
theorem gap_quarter_log_transfer {n a b c : Nat}
    (hlarge : 8 * (6 * c + 4) ≤ n)
    (hard : ∀ f : Formula (2 ^ n), f.LiteralOnly →
      f.leaves ≤ 2 ^ (2 * n - (n + 7) / 8) → ¬ f.decidesGap a b)
    (D : Circuit (2 ^ n)) (hr : D.sharedGateCount ≤ n / 4)
    (hsq : D.size ^ 2 ≤ c ^ 2 * (2 ^ n) ^ 3) : ¬ D.decidesGap a b := by
  exact gap_logarithmic_transfer (t := 6 * c + 2) hard
    (Nat.le_of_lt Nat.lt_two_pow_self) D (by omega) hsq

end PnpResearch
