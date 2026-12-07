import PnpResearch.AlgebraicGuard

namespace PnpResearch.IsolationSuffixCertificate

/-- The parity weight of a local record vanishes on every zero-pinned face of
codimension less than its order. Each such face tests a product of that many
complemented coordinate literals. -/
def vanishingFaces {h : Nat} (weight : BoolFunction h) (order : Nat) : Prop :=
  ∀ u : Assignment h, h - (ANF.monomialRows u).length < order →
    ANF.cubeParity weight u (fun _ => false) = false

/-- XOR of a Boolean function over its entire input cube. -/
def cubeSum : {h : Nat} → BoolFunction h → Bool
  | 0, f => f Fin.elim0
  | _+1, f => cubeSum (fun z => f (extend false z)) ^^ cubeSum (fun z => f (extend true z))

private theorem cubeSum_zero (h : Nat) : cubeSum (fun _ : Assignment h => false) = false := by
  induction h <;> simp [cubeSum, *]

private def zeroPins : {h : Nat} → Assignment h → ANF h
  | 0, _ => .const true
  | h+1, u =>
    let rest := zeroPins (u ∘ Fin.succ)
    .node rest (if u 0 then ANF.constantPoly h false else rest)

private theorem false_zero (h : Nat) : (ANF.constantPoly h false).isZero = true := by
  induction h <;> simp [ANF.constantPoly, ANF.isZero, *]

private theorem pins_degree {h : Nat} (u : Assignment h) :
    (zeroPins u).degree + (ANF.monomialRows u).length ≤ h := by
  induction h with
  | zero => simp [zeroPins, ANF.degree, ANF.monomialRows]
  | succ h ih =>
    have t := ih (u ∘ Fin.succ)
    cases b : u 0 <;> simp [zeroPins, ANF.degree, ANF.monomialRows, b, false_zero]
    · split <;> omega
    · omega

private theorem pins_moment {h : Nat} (f : BoolFunction h) (u : Assignment h) :
    cubeSum (fun z => f z && (zeroPins u).eval z) = ANF.cubeParity f u (fun _ => false) := by
  induction h with
  | zero => simp [cubeSum, zeroPins, ANF.eval, ANF.cubeParity]
  | succ h ih =>
    cases b : u 0 <;>
      simp [cubeSum, zeroPins, ANF.cubeParity, b, ANF.eval, extend, Function.comp_def,
        ANF.eval_constantPoly, cubeSum_zero, ih]

/-- Moments against all polynomials of degree below the isolation order also
annihilate the zero-pinned faces used in the Möbius calculation. -/
theorem faces_of_moments {h d : Nat} (weight : BoolFunction h)
    (moments : ∀ p : ANF h, p.degree < d → cubeSum (fun z => weight z && p.eval z) = false) :
    vanishingFaces weight d := by
  intro u few
  rw [← pins_moment]
  exact moments _ (by have := pins_degree u; omega)

private theorem degree_le_width {h : Nat} (p : ANF h) : p.degree ≤ h := by
  induction p with
  | const => simp [ANF.degree]
  | node a b ia ib =>
    simp only [ANF.degree]
    split <;> omega

/-- The Boolean Möbius coefficient of highest degree is a face parity, so
the local order lowers the degree of the weight function itself. -/
theorem order_degree {h d : Nat} (weight : BoolFunction h) (fits : d ≤ h)
    (vanishes : vanishingFaces weight d) : (ANF.ofFunction weight).degree + d ≤ h := by
  let p := ANF.ofFunction weight
  have rep : p.eval = weight := funext (ANF.eval_ofFunction weight)
  cases hz : p.isZero with
  | true => simpa only [show (ANF.ofFunction weight).degree = 0 from
              p.degree_eq_zero_of_isZero hz, Nat.zero_add] using fits
  | false =>
    obtain ⟨u, nonzero, size⟩ := p.top_exists hz
    apply Classical.byContradiction
    intro bad
    have high : h - (ANF.monomialRows u).length < d := by
      have width := degree_le_width p
      change ¬ p.degree + d ≤ h at bad
      omega
    have zero := vanishes u high
    rw [← rep, p.cubeParity_zero_eq_coeff, nonzero] at zero
    contradiction

/-- A piece reads affine forms in the original rows. Different pieces may use
overlapping, repeated, or linearly dependent forms. -/
structure Piece (n : Nat) where
  width : Nat
  order : Nat
  forms : Fin width → ANF n
  low : ∀ i, (forms i).degree ≤ 1
  weight : BoolFunction width
  fits : order ≤ width
  vanishes : vanishingFaces weight order

def Piece.hit {n : Nat} (q : Piece n) (x : Assignment n) : Bool :=
  q.weight (fun i => (q.forms i).eval x)

private theorem product_degree {n : Nat} (pieces : List (Piece n)) :
    ∃ p : ANF n, p.degree + (pieces.map Piece.order).sum ≤ (pieces.map Piece.width).sum ∧
      ∀ z, p.eval z = true ↔ ∀ q ∈ pieces, q.hit z = true := by
  induction pieces with
  | nil => exact ⟨ANF.constantPoly n true, by simp [ANF.degree_constantPoly],
      fun z => by simp [ANF.eval_constantPoly]⟩
  | cons q rest ih =>
    obtain ⟨tail, htail, etail⟩ := ih
    obtain ⟨localPoly, low, ev⟩ := (ANF.ofFunction q.weight).substitute_affine q.forms q.low
    have localValue (z) : localPoly.eval z = q.hit z := by
      simp only [ev, ANF.eval_ofFunction, Piece.hit]
    refine ⟨localPoly.mul tail, ?_, fun z => ?_⟩
    · have := order_degree q.weight q.fits q.vanishes
      have := ANF.degree_mul_le localPoly tail
      simp only [List.map_cons, List.sum_cons]
      omega
    · simp only [ANF.eval_mul, Bool.and_eq_true_iff, localValue, etail, List.forall_mem_cons]

/-- Glue reached local weights, impose every actual affine consistency bit,
and lift the resulting distinct primary choices to accepted raw inputs. -/
theorem accepted_tables {n rows : Nat} (pieces : List (Piece n))
    (anchor : Assignment n)
    (localHit : ∀ q ∈ pieces, q.hit anchor = true) (checks : List (ANF n × Bool))
    (affine : ∀ t ∈ checks, t.1.degree ≤ 1)
    (checked : ∀ t ∈ checks, t.1.eval anchor = t.2)
    (lift : Assignment n → Assignment rows) (inj : Function.Injective lift)
    (decision : Assignment rows → Bool)
    (actual : ∀ z, (∀ q ∈ pieces, q.hit z = true) →
      (∀ t ∈ checks, t.1.eval z = t.2) → decision (lift z) = true) :
    ∃ tables : List (Assignment rows), tables.Nodup ∧
      2 ^ (n + (pieces.map Piece.order).sum - ((pieces.map Piece.width).sum + checks.length)) ≤
        tables.length ∧
      ∀ x ∈ tables, decision x = true := by
  obtain ⟨p, deg, ep⟩ := product_degree pieces
  obtain ⟨le, ec⟩ := ANF.jointAnswers_spec checks
  have cost : (checks.map (fun t => t.1.degree)).sum ≤ checks.length := by
    clear checked localHit actual le ec
    induction checks with
    | nil => simp
    | cons t rest ih =>
      have ht := affine t (by simp)
      have hr := ih (fun a ha => affine a (List.mem_cons_of_mem _ ha))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  let joint := p.mul (ANF.jointAnswers checks)
  have both z : joint.eval z = true ↔
      (∀ q ∈ pieces, q.hit z = true) ∧ (∀ t ∈ checks, t.1.eval z = t.2) := by
    rw [ANF.eval_mul, Bool.and_eq_true, ep, ec]
  obtain ⟨zs, nd, length, yes⟩ := joint.support_lower_bound ⟨anchor, (both anchor).mpr ⟨localHit, checked⟩⟩
  refine ⟨zs.map lift, List.Pairwise.map _ (fun _ _ ne he => ne (inj he)) nd, ?_, ?_⟩
  · rw [List.length_map, length]
    apply Nat.pow_le_pow_right (by decide)
    have hb : joint.degree ≤ p.degree + (ANF.jointAnswers checks).degree := ANF.degree_mul_le ..
    omega
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    obtain ⟨parts, consistent⟩ := (both z).mp (yes z hz)
    exact actual z parts consistent

/-- With all pieces evaluated on the same original raw assignment, affine
dependences are already satisfied. No independent chart or consistency
equations are required. -/
theorem overlapping_affine_tables {n : Nat} (pieces : List (Piece n)) (anchor : Assignment n)
    (hit : ∀ q ∈ pieces, q.hit anchor = true) (decision : Assignment n → Bool)
    (actual : ∀ z, (∀ q ∈ pieces, q.hit z = true) → decision z = true) :
    ∃ tables : List (Assignment n), tables.Nodup ∧
      2 ^ (n + (pieces.map Piece.order).sum - (pieces.map Piece.width).sum) ≤ tables.length ∧
      ∀ x ∈ tables, decision x = true := by
  obtain ⟨p, cost, ep⟩ := product_degree pieces
  obtain ⟨tables, nd, len, inside⟩ := p.support_lower_bound ⟨anchor, (ep anchor).mpr hit⟩
  refine ⟨tables, nd, ?_, fun x hx => actual x ((ep x).mp (inside x hx))⟩
  rw [len]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Combine a 7/5 suffix-size estimate with the raw-port census. The separate
errors record the suffix, mixed-reader, and excess-port estimates. -/
theorem physical_census {width gates suffix surplus affinePairs nonlinearPairs mixed
    excess nonlinear constantXor suffixError mixedError portError : Nat}
    (slots : 2*affinePairs + 2*nonlinearPairs + mixed + excess = gates + 1)
    (split : suffix + affinePairs = gates) (size : gates ≤ 2*width + surplus)
    (suffixBound : 14*width ≤ 10*suffix + suffixError)
    (mixedBound : mixed ≤ surplus + excess + 2*nonlinear + mixedError)
    (portBound : excess ≤ 2*surplus + constantXor + portError) :
    4*width + 20*excess ≤ 70*surplus + 30*constantXor + 10*(nonlinear + nonlinearPairs) +
      suffixError + 5*mixedError + 30*portError := by
  omega

end PnpResearch.IsolationSuffixCertificate
