import PnpResearch.FacePolynomial

/-! Binary Reed–Muller membership in the canonical square-free algebraic normal form. -/
namespace PnpResearch.ReedMuller

/-- The algebraic normal form of an n-variable Boolean function has degree at most r. -/
def DegreeLE (r : Nat) (f : BoolFunction n) : Prop :=
  (ANF.ofFunction f).degree ≤ r

private theorem degree_of_representation {p : ANF n} (hp : p.degree ≤ r)
    (repr : ∀ x, p.eval x = f x) : DegreeLE r f := by
  unfold DegreeLE
  rw [← funext repr, ANF.ofFunction_eval]
  exact hp

theorem const_degree (b : Bool) : DegreeLE (n := n) 0 (fun _ => b) :=
  degree_of_representation (Nat.le_of_eq (ANF.degree_constantPoly n b)) (ANF.eval_constantPoly b)

theorem var_degree (i : Fin n) : DegreeLE 1 (fun x => x i) :=
  degree_of_representation (ANF.variableAt_spec i).1 (ANF.variableAt_spec i).2

theorem DegreeLE.mono {f : BoolFunction n} (hf : DegreeLE r f) (hrs : r ≤ s) : DegreeLE s f :=
  Nat.le_trans hf hrs

theorem DegreeLE.xor {f g : BoolFunction n} (hf : DegreeLE r f) (hg : DegreeLE s g) :
    DegreeLE (max r s) (fun x => f x ^^ g x) := by
  apply degree_of_representation (Nat.le_trans (ANF.degree_add_le (ANF.ofFunction f) (ANF.ofFunction g))
    (Nat.max_le.mpr ⟨Nat.le_trans hf (Nat.le_max_left ..), Nat.le_trans hg (Nat.le_max_right ..)⟩))
  simp [ANF.eval_add, ANF.eval_ofFunction]

theorem DegreeLE.and {f g : BoolFunction n} (hf : DegreeLE r f) (hg : DegreeLE s g) :
    DegreeLE (r + s) (fun x => f x && g x) := by
  apply degree_of_representation (Nat.le_trans (ANF.degree_mul_le (ANF.ofFunction f) (ANF.ofFunction g))
    (Nat.add_le_add hf hg))
  simp [ANF.eval_mul, ANF.eval_ofFunction]

theorem DegreeLE.not {f : BoolFunction n} (hf : DegreeLE r f) :
    DegreeLE r (fun x => !f x) := by
  simpa using hf.xor (const_degree true)

end PnpResearch.ReedMuller
