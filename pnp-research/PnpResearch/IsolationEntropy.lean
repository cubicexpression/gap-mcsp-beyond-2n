import PnpResearch.IsolationSuffixCertificate
import PnpResearch.ParametricSampler
import PnpResearch.ParametricSuffixPartition
import PnpResearch.AffinePuncture
import PnpResearch.EmpiricalEntropy
import PnpResearch.SuffixEntropyCount

/-! Isolation degree, anchored moment-annihilating dual weights, Kraft sum
inequality `∑ 7^(h - d(S, z)) ≤ 8^h`, log-free empirical entropy aggregation,
and the physical overlapping-certificate suffix bound for any `2^p ≤ 7^q`. -/

namespace PnpResearch.IsolationEntropy

open scoped Classical
open IsolationSuffixCertificate AffineFrontExtraction ParametricSuffixPartition PrivateProjection

/-- Bounded minimum search over `Nat` (pure Lean 4, no Mathlib). -/
noncomputable def findMinAux (P : Nat → Prop) : Nat → Option Nat
  | 0 => if P 0 then some 0 else none
  | n + 1 =>
      match findMinAux P n with
      | some k => some k
      | none => if P (n + 1) then some (n + 1) else none

private theorem findMinAux_none {P : Nat → Prop} {n : Nat} (h : findMinAux P n = none) :
    ∀ r ≤ n, ¬ P r := by
  induction n with
  | zero =>
    intro r hr
    have hr0 : r = 0 := by omega
    subst hr0
    unfold findMinAux at h
    by_cases hp : P 0
    · simp [hp] at h
    · exact hp
  | succ n ih =>
    intro r hr
    unfold findMinAux at h
    cases hprev : findMinAux P n with
    | some _ => rw [hprev] at h; cases h
    | none =>
      rw [hprev] at h
      by_cases htop : r = n + 1
      · subst htop
        by_cases hp : P (n + 1)
        · simp [hp] at h
        · exact hp
      · exact ih hprev r (by omega)

theorem findMinAux_some {P : Nat → Prop} {n k : Nat} (h : findMinAux P n = some k) :
    k ≤ n ∧ P k ∧ ∀ m, P m → k ≤ m := by
  induction n with
  | zero =>
    unfold findMinAux at h
    by_cases hp : P 0
    · simp only [hp, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨Nat.le_refl 0, hp, fun _ _ => Nat.zero_le _⟩
    · simp [hp] at h
  | succ n ih =>
    unfold findMinAux at h
    cases hprev : findMinAux P n with
    | some j =>
      rw [hprev] at h; cases h
      obtain ⟨hle, hp, hmin⟩ := ih hprev
      exact ⟨Nat.le_succ_of_le hle, hp, hmin⟩
    | none =>
      rw [hprev] at h
      by_cases hp : P (n + 1)
      · simp only [hp, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨Nat.le_refl _, hp, fun m hm => ?_⟩
        apply Classical.byContradiction
        intro hlt
        exact findMinAux_none hprev m (by omega) hm
      · simp [hp] at h

theorem findMinAux_exists {P : Nat → Prop} {b : Nat} (hb : P b) :
    ∃ k, findMinAux P b = some k := by
  cases h : findMinAux P b with
  | some k => exact ⟨k, rfl⟩
  | none => exact False.elim (findMinAux_none h b (Nat.le_refl b) hb)

/-- Pure Lean 4 minimum witness for any inhabited predicate on `Nat`. -/
noncomputable def natMin {P : Nat → Prop} (hex : ∃ b, P b) : Nat :=
  Classical.choose (findMinAux_exists (Classical.choose_spec hex))

theorem natMin_spec {P : Nat → Prop} (hex : ∃ b, P b) : P (natMin hex) :=
  (findMinAux_some (Classical.choose_spec (findMinAux_exists (Classical.choose_spec hex)))).2.1

theorem natMin_le {P : Nat → Prop} (hex : ∃ b, P b) {m : Nat} (hm : P m) : natMin hex ≤ m :=
  (findMinAux_some (Classical.choose_spec (findMinAux_exists (Classical.choose_spec hex)))).2.2 m hm

theorem natMin_lt_not {P : Nat → Prop} (hex : ∃ b, P b) {m : Nat} (hlt : m < natMin hex) : ¬ P m :=
  fun hm => Nat.not_le_of_gt hlt (natMin_le hex hm)

/-- Standard monomial polynomial `∏_{i : u i = true} x_i` as an `ANF h`. -/
def monomialPoly : {h : Nat} → Assignment h → ANF h
  | 0, _ => .const true
  | h + 1, u =>
      if u 0 then .node (ANF.constantPoly h false) (monomialPoly (u ∘ Fin.succ))
      else .node (monomialPoly (u ∘ Fin.succ)) (ANF.constantPoly h false)

private theorem constantPoly_false_isZero (h : Nat) : (ANF.constantPoly h false).isZero = true := by
  induction h <;> simp [ANF.constantPoly, ANF.isZero, *]

private theorem monomialPoly_not_isZero {h : Nat} (u : Assignment h) :
    (monomialPoly u).isZero = false := by
  induction h with
  | zero => rfl
  | succ h ih =>
    cases hu : u 0 <;> simp [monomialPoly, hu, ANF.isZero, ih, constantPoly_false_isZero]

theorem monomialPoly_degree {h : Nat} (u : Assignment h) :
    (monomialPoly u).degree = (ANF.monomialRows u).length := by
  induction h with
  | zero => rfl
  | succ h ih =>
    cases hu : u 0 <;>
      simp [monomialPoly, ANF.degree, ANF.monomialRows, hu, constantPoly_false_isZero,
        monomialPoly_not_isZero, ANF.degree_constantPoly, ih]

theorem monomialPoly_coeff {h : Nat} (u v : Assignment h) :
    (monomialPoly u).coeff v = decide (u = v) := by
  have coeff_false (k : Nat) (w : Assignment k) : (ANF.constantPoly k false).coeff w = false := by
    induction k with
    | zero => rfl
    | succ k ih => cases w 0 <;> simp [ANF.constantPoly, ANF.coeff, ih]
  induction h with
  | zero =>
    have eq : u = v := funext fun i => i.elim0
    simp [monomialPoly, ANF.coeff, eq]
  | succ h ih =>
    cases hu : u 0 <;> cases hv : v 0
    · simp only [monomialPoly, hu, Bool.false_eq_true, ↓reduceIte, ANF.coeff, hv, ih]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact ⟨fun eq => funext (Fin.cases (hu.trans hv.symm) (congrFun eq)),
        fun eq => funext (fun i => congrFun eq i.succ)⟩
    · simp only [monomialPoly, hu, Bool.false_eq_true, ↓reduceIte, ANF.coeff, hv, coeff_false]
      have hne : u ≠ v := fun eq => by have := congrFun eq 0; simp_all
      simp [hne]
    · simp only [monomialPoly, hu, ↓reduceIte, ANF.coeff, hv, Bool.false_eq_true, coeff_false]
      have hne : u ≠ v := fun eq => by have := congrFun eq 0; simp_all
      simp [hne]
    · simp only [monomialPoly, hu, ↓reduceIte, ANF.coeff, hv, ih]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact ⟨fun eq => funext (Fin.cases (hu.trans hv.symm) (congrFun eq)),
        fun eq => funext (fun i => congrFun eq i.succ)⟩

theorem coeff_add {h : Nat} (p q : ANF h) (v : Assignment h) :
    (p.add q).coeff v = (p.coeff v ^^ q.coeff v) := by
  induction p with
  | const a =>
    cases q with | const b => rfl
  | node a b ia ib =>
    cases q with
    | node c d =>
      cases hv : v 0 <;> simp [ANF.add, ANF.coeff, hv, ia, ib]

theorem eq_of_coeff_eq {h : Nat} {p q : ANF h} (heq : ∀ v, p.coeff v = q.coeff v) : p = q := by
  induction p with
  | const a =>
    cases q with
    | const b => exact congrArg ANF.const (heq Fin.elim0)
  | node a b ia ib =>
    cases q with
    | node c d =>
      have ha : a = c := ia (fun v => by simpa [ANF.coeff, extend, Function.comp_def] using heq (extend false v))
      have hb : b = d := ib (fun v => by simpa [ANF.coeff, extend, Function.comp_def] using heq (extend true v))
      rw [ha, hb]

/-- XOR sum of a list of `ANF h` polynomials. -/
def xorAnfs {h : Nat} : List (ANF h) → ANF h
  | [] => ANF.constantPoly h false
  | p :: ps => p.add (xorAnfs ps)

theorem xorAnfs_eval {h : Nat} (ps : List (ANF h)) (x : Assignment h) :
    (xorAnfs ps).eval x = ps.foldr (fun p acc => p.eval x ^^ acc) false := by
  induction ps with
  | nil => simp [xorAnfs, ANF.eval_constantPoly]
  | cons p ps ih => simp [xorAnfs, ANF.eval_add, ih]

theorem xorAnfs_degree {h d : Nat} (ps : List (ANF h)) (hdeg : ∀ p ∈ ps, p.degree ≤ d) :
    (xorAnfs ps).degree ≤ d := by
  induction ps with
  | nil => simp [xorAnfs, ANF.degree_constantPoly]
  | cons p ps ih =>
    have h1 := hdeg p (.head _)
    have h2 := ih (fun q hq => hdeg q (.tail _ hq))
    exact Nat.le_trans (ANF.degree_add_le ..) (Nat.max_le.mpr ⟨h1, h2⟩)

theorem xorAnfs_coeff {h : Nat} (ps : List (ANF h)) (v : Assignment h) :
    (xorAnfs ps).coeff v = ps.foldr (fun p acc => p.coeff v ^^ acc) false := by
  have coeff_false (k : Nat) (w : Assignment k) : (ANF.constantPoly k false).coeff w = false := by
    induction k with
    | zero => rfl
    | succ k ih => cases w 0 <;> simp [ANF.constantPoly, ANF.coeff, ih]
  induction ps with
  | nil => simp [xorAnfs, coeff_false]
  | cons p ps ih => simp [xorAnfs, coeff_add, ih]

def allAssignments (h : Nat) : List (Assignment h) :=
  (List.finRange (2 ^ h)).map (indexAssignment h)

theorem allAssignments_nodup (h : Nat) : (allAssignments h).Nodup := by
  apply List.Pairwise.map _ _ (List.nodup_finRange _)
  intro a b hne heq
  apply hne
  have := congrArg assignmentIndex heq
  simpa [assignmentIndex_indexAssignment] using this

theorem mem_allAssignments {h : Nat} (u : Assignment h) : u ∈ allAssignments h :=
  List.mem_map.mpr ⟨assignmentIndex u, List.mem_finRange _, indexAssignment_assignmentIndex h u⟩

def activeMonomials {h : Nat} (p : ANF h) : List (Assignment h) :=
  (allAssignments h).filter (fun u => p.coeff u)

theorem anf_eq_xor_active {h : Nat} (p : ANF h) :
    p = xorAnfs ((activeMonomials p).map monomialPoly) := by
  apply eq_of_coeff_eq
  intro v
  rw [xorAnfs_coeff]
  have hfold : ∀ (us : List (Assignment h)), us.Nodup →
      (us.map monomialPoly).foldr (fun q acc => q.coeff v ^^ acc) false = decide (v ∈ us) := by
    intro us hnd
    induction us with
    | nil => rfl
    | cons u us ih =>
      obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.foldr_cons, monomialPoly_coeff, ih htail, List.mem_cons]
      by_cases huv : u = v
      · subst huv; simp [hnot]
      · have hvu : v ≠ u := Ne.symm huv
        simp [huv, hvu]
  have hact_nd : (activeMonomials p).Nodup := (allAssignments_nodup h).filter _
  rw [hfold (activeMonomials p) hact_nd]
  have hmem : v ∈ activeMonomials p ↔ p.coeff v = true := by
    simp [activeMonomials, mem_allAssignments]
  cases h : p.coeff v <;> simp [hmem, h]

/-- Existence of a degree-`≤ d` polynomial isolating `z` within `S`. -/
def existsIsoPoly {h : Nat} (S : List (Assignment h)) (z : Assignment h) (d : Nat) : Prop :=
  ∃ p : ANF h, p.degree ≤ d ∧ p.eval z = true ∧ ∀ y ∈ S, y ≠ z → p.eval y = false

private theorem anf_degree_le_width {h : Nat} (p : ANF h) : p.degree ≤ h := by
  induction p with
  | const => simp [ANF.degree]
  | node a b ia ib => simp only [ANF.degree]; split <;> omega

theorem exists_iso_poly_width {h : Nat} (S : List (Assignment h)) (z : Assignment h) :
    ∃ d, existsIsoPoly S z d := by
  refine ⟨h, ANF.ofFunction (fun y => decide (y = z)), anf_degree_le_width _, ?_, ?_⟩
  · simp [ANF.eval_ofFunction]
  · intro y _ hne; simp [ANF.eval_ofFunction, hne]

/-- Least degree of an `ANF h` isolating `z` from all other points of `S`. -/
noncomputable def isolationDegree {h : Nat} (S : List (Assignment h)) (z : Assignment h) : Nat :=
  natMin (exists_iso_poly_width S z)

theorem isolationDegree_spec {h : Nat} (S : List (Assignment h)) (z : Assignment h) :
    existsIsoPoly S z (isolationDegree S z) :=
  natMin_spec (exists_iso_poly_width S z)

theorem isolationDegree_le {h : Nat} (S : List (Assignment h)) (z : Assignment h) :
    isolationDegree S z ≤ h :=
  natMin_le (exists_iso_poly_width S z) ⟨ANF.ofFunction (fun y => decide (y = z)),
    anf_degree_le_width _, by simp [ANF.eval_ofFunction], fun y _ hne => by simp [ANF.eval_ofFunction, hne]⟩

theorem isolationDegree_min {h : Nat} (S : List (Assignment h)) (z : Assignment h) {d : Nat}
    (hd : d < isolationDegree S z) : ¬ existsIsoPoly S z d :=
  natMin_lt_not (exists_iso_poly_width S z) hd

private theorem cubeSum_xor {h : Nat} (f g : BoolFunction h) :
    cubeSum (fun z => f z ^^ g z) = (cubeSum f ^^ cubeSum g) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [cubeSum, ih]
    exact (by decide : ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d))) _ _ _ _

private theorem cubeSum_false {h : Nat} : cubeSum (fun _ : Assignment h => false) = false := by
  induction h <;> simp [cubeSum, *]

private theorem cubeSum_point {h : Nat} (a : Assignment h) (f : BoolFunction h) :
    cubeSum (fun z => decide (z = a) && f z) = f a := by
  induction h with
  | zero =>
    have eq : Fin.elim0 = a := funext fun i => i.elim0
    simp [cubeSum, eq]
  | succ h ih =>
    have hcomp (b : Bool) (z : Assignment h) :
        decide (extend b z = a) = (decide (b = a 0) && decide (z = a ∘ Fin.succ)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro heq; exact ⟨by simpa [extend] using congrFun heq 0, funext (fun i => congrFun heq i.succ)⟩
      · rintro ⟨h0, hrest⟩; exact funext (Fin.cases h0 (congrFun hrest))
    simp only [cubeSum, hcomp]
    have ha : extend (a 0) (a ∘ Fin.succ) = a := funext (Fin.cases rfl (fun _ => rfl))
    cases h0 : a 0 with
    | false =>
      have h1 : (fun z : Assignment h => (decide (false = false) && decide (z = a ∘ Fin.succ)) && f (extend false z)) =
          (fun z : Assignment h => decide (z = a ∘ Fin.succ) && f (extend false z)) := by
        funext z; simp
      have h2 : (fun z : Assignment h => (decide (true = false) && decide (z = a ∘ Fin.succ)) && f (extend true z)) =
          (fun _ : Assignment h => false) := by
        funext z; simp
      rw [h1, h2, ih, cubeSum_false, Bool.xor_false, ← h0, ha]
    | true =>
      have h1 : (fun z : Assignment h => (decide (false = true) && decide (z = a ∘ Fin.succ)) && f (extend false z)) =
          (fun _ : Assignment h => false) := by
        funext z; simp
      have h2 : (fun z : Assignment h => (decide (true = true) && decide (z = a ∘ Fin.succ)) && f (extend true z)) =
          (fun z : Assignment h => decide (z = a ∘ Fin.succ) && f (extend true z)) := by
        funext z; simp
      rw [h1, h2, ih, cubeSum_false, Bool.false_xor, ← h0, ha]

private theorem columnSum_eq_foldr {m k : Nat} (col : Fin m → Assignment k)
    (rows : List (Fin m)) (bits : Assignment m) (j : Fin k) :
    columnSum col rows bits j = rows.foldr (fun i acc => (bits i && col i j) ^^ acc) false := by
  induction rows with
  | nil => rfl
  | cons i is ih => simp [columnSum, ih]

private theorem rowParity_eq_foldr {k : Nat} (checks : List (Fin k)) (x : Assignment k) :
    rowParity checks x = checks.foldr (fun j acc => x j ^^ acc) false := by
  rw [rowParity, columnSum_eq_foldr]
  induction checks with
  | nil => rfl
  | cons j js _ => simp

/-- Anchored moment-annihilating dual weight supported on `S`, attaining `w z = true`
and `vanishingFaces w (isolationDegree S z)`. -/
theorem exists_dual_weight {h : Nat} (S : List (Assignment h)) (_nd : S.Nodup)
    (z : Assignment h) (hz : z ∈ S) :
    ∃ w : BoolFunction h, w z = true ∧ (∀ y, w y = true → y ∈ S) ∧
      vanishingFaces w (isolationDegree S z) := by
  let d := isolationDegree S z
  by_cases hd0 : d = 0
  · refine ⟨fun y => decide (y = z), by simp, fun y hy => (of_decide_eq_true hy) ▸ hz, ?_⟩
    intro u hlt
    omega
  · let monoms := (allAssignments h).filter (fun u => decide ((ANF.monomialRows u).length < d))
    let col : Fin monoms.length → Assignment S.length :=
      fun i j => (monomialPoly monoms[i]).eval S[j]
    let target : Assignment S.length := fun j => decide (S[j] = z)
    rcases columnSum_or_separating_parity col (List.finRange monoms.length)
        (List.nodup_finRange _) target with ⟨bits, hsol⟩ | ⟨checks, hann, hsep⟩
    · -- Contradicts minimality of `d`
      exfalso
      let ps := ((List.finRange monoms.length).filter (fun i => bits i)).map (fun i => monomialPoly monoms[i])
      let p := xorAnfs ps
      have hp_deg : p.degree ≤ d - 1 := by
        apply xorAnfs_degree
        intro q hq
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
        rw [monomialPoly_degree]
        have hlt : (ANF.monomialRows monoms[i]).length < d :=
          of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt)).2
        omega
      have hp_eval (j : Fin S.length) : p.eval S[j] = target j := by
        rw [← congrFun hsol j, columnSum_eq_foldr, xorAnfs_eval]
        dsimp [ps, col]
        have hfold : ∀ (is : List (Fin monoms.length)),
            ((is.filter (fun i => bits i)).map (fun i => monomialPoly monoms[i])).foldr
              (fun q acc => q.eval S[j] ^^ acc) false =
            is.foldr (fun i acc => (bits i && (monomialPoly monoms[i]).eval S[j]) ^^ acc) false := by
          intro is
          induction is with
          | nil => rfl
          | cons i is ih =>
            rw [List.filter_cons]
            cases hb : bits i <;>
              simp only [hb, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.foldr_cons,
                Bool.false_and, Bool.true_and, Bool.false_xor, ih]
        exact hfold (List.finRange monoms.length)
      obtain ⟨jz, hjz, rfl⟩ := List.getElem_of_mem hz
      have hz_hit : p.eval S[jz] = true := by simpa [target] using hp_eval ⟨jz, hjz⟩
      have hother : ∀ y ∈ S, y ≠ S[jz] → p.eval y = false := by
        intro y hy hne
        obtain ⟨jy, hjy, rfl⟩ := List.getElem_of_mem hy
        simpa [target, hne] using hp_eval ⟨jy, hjy⟩
      exact isolationDegree_min S S[jz] (show d - 1 < d by omega) ⟨p, hp_deg, hz_hit, hother⟩
    · -- Construct dual weight `w` from separating parity `checks`
      let w : BoolFunction h := fun y =>
        checks.foldr (fun j acc => decide (y = S[j]) ^^ acc) false
      have hmoment (f : BoolFunction h) :
          cubeSum (fun y => w y && f y) = rowParity checks (fun j => f S[j]) := by
        rw [rowParity_eq_foldr]
        dsimp [w]
        have haux : ∀ (cs : List (Fin S.length)),
            cubeSum (fun y => cs.foldr (fun j acc => decide (y = S[j]) ^^ acc) false && f y) =
            cs.foldr (fun j acc => f S[j] ^^ acc) false := by
          intro cs
          induction cs with
          | nil => simp [cubeSum_false]
          | cons j js ih =>
            have hdist (y : Assignment h) :
                ((decide (y = S[j]) ^^ js.foldr (fun k acc => decide (y = S[k]) ^^ acc) false) && f y) =
                ((decide (y = S[j]) && f y) ^^
                 (js.foldr (fun k acc => decide (y = S[k]) ^^ acc) false && f y)) := by
              cases decide (y = S[j]) <;> cases js.foldr (fun k acc => decide (y = S[k]) ^^ acc) false <;>
                cases f y <;> rfl
            simp only [List.foldr_cons, hdist, cubeSum_xor, cubeSum_point, ih]
        exact haux checks
      have hw_z : w z = true := by
        have h1 := hmoment (fun y => decide (y = z))
        have h2 : cubeSum (fun y => w y && decide (y = z)) = w z := by
          have eqf : (fun y => w y && decide (y = z)) = (fun y => decide (y = z) && w y) :=
            funext fun y => Bool.and_comm ..
          rw [eqf, cubeSum_point]
        rw [h2] at h1
        exact h1.trans hsep
      have hw_supp : ∀ y, w y = true → y ∈ S := by
        intro y hy
        have haux : ∀ (cs : List (Fin S.length)),
            cs.foldr (fun j acc => decide (y = S[j]) ^^ acc) false = true → y ∈ S := by
          intro cs hcs
          induction cs with
          | nil => simp at hcs
          | cons j js ih =>
            by_cases heq : y = S[j]
            · exact heq ▸ List.getElem_mem j.isLt
            · have hd : decide (y = S[j]) = false := decide_eq_false heq
              simp only [List.foldr_cons, hd, Bool.false_xor] at hcs
              exact ih hcs
        exact haux checks hy
      refine ⟨w, hw_z, hw_supp, faces_of_moments w ?_⟩
      intro p hp_deg
      rw [anf_eq_xor_active p]
      have hsub : ∀ u ∈ activeMonomials p, (ANF.monomialRows u).length < d := by
        intro u hu
        have hc : p.coeff u = true := (List.mem_filter.mp hu).2
        exact Nat.lt_of_le_of_lt (ANF.coeff_length_le p u hc) hp_deg
      have hzero_monom : ∀ u ∈ activeMonomials p,
          cubeSum (fun y => w y && (monomialPoly u).eval y) = false := by
        intro u hu
        have hu_mem : u ∈ monoms :=
          List.mem_filter.mpr ⟨mem_allAssignments u, decide_eq_true (hsub u hu)⟩
        obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hu_mem
        rw [hmoment]
        have := hann ⟨i, hi⟩ (List.mem_finRange _)
        simpa [col, heq] using this
      generalize activeMonomials p = us at hzero_monom
      induction us with
      | nil =>
        simp [xorAnfs, ANF.eval_constantPoly, cubeSum_false]
      | cons u us ih =>
        have h1 := hzero_monom u (.head _)
        have h2 := ih (fun v hv => hzero_monom v (.tail _ hv))
        have hdist (y : Assignment h) :
            (w y && ((monomialPoly u).eval y ^^ (xorAnfs (us.map monomialPoly)).eval y)) =
            ((w y && (monomialPoly u).eval y) ^^ (w y && (xorAnfs (us.map monomialPoly)).eval y)) := by
          cases w y <;> cases (monomialPoly u).eval y <;>
            cases (xorAnfs (us.map monomialPoly)).eval y <;> rfl
        simp only [List.map_cons, xorAnfs, ANF.eval_add, hdist, cubeSum_xor, h1, h2, Bool.xor_false]

/-- Point-indicator independence: at most as many points of `S` have
isolation degree `≤ j` as there are monomials of degree `≤ j`. -/
theorem count_low_isolation {h : Nat} (S : List (Assignment h)) (nd : S.Nodup) (j : Nat) :
    (S.filter (fun z => decide (isolationDegree S z ≤ j))).length ≤
      ((allAssignments h).filter (fun u => decide ((ANF.monomialRows u).length ≤ j))).length := by
  let Sj := S.filter (fun z => decide (isolationDegree S z ≤ j))
  let Mj := (allAssignments h).filter (fun u => decide ((ANF.monomialRows u).length ≤ j))
  have hSj_nd : Sj.Nodup := nd.filter _
  -- Pick an isolating polynomial of degree ≤ j for each z ∈ Sj
  have hex (t : Fin Sj.length) :
      ∃ p : ANF h, p.degree ≤ j ∧ p.eval Sj[t] = true ∧ ∀ y ∈ S, y ≠ Sj[t] → p.eval y = false := by
    have hmem := List.mem_filter.mp (List.getElem_mem t.isLt)
    have hle : isolationDegree S Sj[t] ≤ j := of_decide_eq_true hmem.2
    obtain ⟨p, hdeg, hhit, hzero⟩ := isolationDegree_spec S Sj[t]
    exact ⟨p, Nat.le_trans hdeg hle, hhit, hzero⟩
  let poly (t : Fin Sj.length) : ANF h := Classical.choose (hex t)
  have hpoly (t : Fin Sj.length) := Classical.choose_spec (hex t)
  -- Linear combination map `Assignment Sj.length → Assignment Mj.length`
  let comb (v : Assignment Sj.length) : ANF h :=
    xorAnfs (((List.finRange Sj.length).filter (fun t => v t)).map poly)
  let phi (v : Assignment Sj.length) : Assignment Mj.length :=
    fun r => (comb v).coeff Mj[r]
  have hcomb_eval (v : Assignment Sj.length) (t : Fin Sj.length) :
      (comb v).eval Sj[t] = v t := by
    rw [xorAnfs_eval]
    have hfold : ∀ (ts : List (Fin Sj.length)), ts.Nodup →
        ((ts.filter (fun s => v s)).map poly).foldr (fun p acc => p.eval Sj[t] ^^ acc) false =
        (decide (t ∈ ts) && v t) := by
      intro ts hts_nd
      induction ts with
      | nil => rfl
      | cons s ts ih =>
        obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hts_nd
        by_cases hst : s = t
        · subst hst
          rw [List.filter_cons]
          cases hv : v s
          · simp only [hv, Bool.false_eq_true, ↓reduceIte, ih htail, decide_eq_false hnot, Bool.and_false]
          · simp only [hv, ↓reduceIte, List.map_cons, List.foldr_cons, ih htail,
              decide_eq_false hnot, Bool.xor_false, List.mem_cons, true_or, decide_true, Bool.and_true]
            exact (hpoly s).2.1
        · have hts_ne : t ≠ s := Ne.symm hst
          have hnodup_inj : ∀ {α : Type} (xs : List α), xs.Nodup →
              ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length), xs[i] = xs[j] → i = j := by
            intro α xs hnd
            induction xs with
            | nil => intro i _ hi; simp at hi
            | cons a xs ih2 =>
              obtain ⟨hnot_a, htail_nd⟩ := List.nodup_cons.mp hnd
              intro i j hi hj heq
              cases i with
              | zero =>
                cases j with
                | zero => rfl
                | succ j =>
                  have hmem : a ∈ xs := by
                    have hxj : xs[j]'(by simpa using hj) = a := heq.symm
                    exact hxj ▸ List.getElem_mem (by simpa using hj)
                  exact False.elim (hnot_a hmem)
              | succ i =>
                cases j with
                | zero =>
                  have hmem : a ∈ xs := by
                    have hxi : xs[i]'(by simpa using hi) = a := heq
                    exact hxi ▸ List.getElem_mem (by simpa using hi)
                  exact False.elim (hnot_a hmem)
                | succ j => exact congrArg Nat.succ (ih2 htail_nd i j (by simpa using hi) (by simpa using hj) heq)
          have hne_pt : Sj[t] ≠ Sj[s] := fun eq => hts_ne (Fin.ext (hnodup_inj Sj hSj_nd t.val s.val t.isLt s.isLt eq))
          have ht_in_S : Sj[t] ∈ S := (List.mem_filter.mp (List.getElem_mem t.isLt)).1
          have hzero : (poly s).eval Sj[t] = false := (hpoly s).2.2 Sj[t] ht_in_S hne_pt
          rw [List.filter_cons]
          cases hv : v s <;>
            simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.foldr_cons,
              hzero, Bool.false_xor, ih htail, List.mem_cons, hts_ne, false_or]
    simpa [List.mem_finRange] using hfold (List.finRange Sj.length) (List.nodup_finRange _)
  have hcomb_deg (v : Assignment Sj.length) : (comb v).degree ≤ j := by
    apply xorAnfs_degree
    intro p hp
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
    exact (hpoly t).1
  have hinj : Function.Injective phi := by
    intro v w heq
    have hcoeff : ∀ u : Assignment h, (comb v).coeff u = (comb w).coeff u := by
      intro u
      by_cases hle : (ANF.monomialRows u).length ≤ j
      · have hu_mem : u ∈ Mj :=
          List.mem_filter.mpr ⟨mem_allAssignments u, decide_eq_true hle⟩
        obtain ⟨r, hr, hru⟩ := List.getElem_of_mem hu_mem
        simpa [phi, hru] using congrFun heq ⟨r, hr⟩
      · have hv0 : (comb v).coeff u = false := by
          cases hc : (comb v).coeff u
          · rfl
          · exfalso; have := ANF.coeff_length_le (comb v) u hc; have := hcomb_deg v; omega
        have hw0 : (comb w).coeff u = false := by
          cases hc : (comb w).coeff u
          · rfl
          · exfalso; have := ANF.coeff_length_le (comb w) u hc; have := hcomb_deg w; omega
        exact hv0.trans hw0.symm
    have hpeq : comb v = comb w := eq_of_coeff_eq hcoeff
    funext t
    rw [← hcomb_eval v t, ← hcomb_eval w t, hpeq]
  -- Convert injection into cardinality bound `2^Sj.length ≤ 2^Mj.length`
  let code : Fin (2 ^ Sj.length) → Fin (2 ^ Mj.length) :=
    fun idx => assignmentIndex (phi (indexAssignment Sj.length idx))
  have hcode_inj : Function.Injective code := by
    intro a b hab
    have hphi : phi (indexAssignment Sj.length a) = phi (indexAssignment Sj.length b) := by
      have := congrArg (indexAssignment Mj.length) hab
      simpa [code, indexAssignment_assignmentIndex] using this
    have hass := hinj hphi
    have := congrArg assignmentIndex hass
    simpa [assignmentIndex_indexAssignment] using this
  have hnd_map : ((List.finRange (2 ^ Sj.length)).map code).Nodup :=
    List.Pairwise.map code (fun _ _ hne heq => hne (hcode_inj heq)) (List.nodup_finRange _)
  have hcard := hnd_map.length_le_of_subset (l₂ := List.finRange (2 ^ Mj.length))
    (fun _ _ => List.mem_finRange _)
  simp only [List.length_map, List.length_finRange] at hcard
  exact (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp hcard

private theorem seven_pow_telescope (h d : Nat) (hd : d ≤ h) :
    7 ^ (h - d) = 1 + ((List.range h).map (fun j => if d ≤ j then 6 * 7 ^ (h - 1 - j) else 0)).sum := by
  induction h with
  | zero =>
    have : d = 0 := by omega
    subst this; rfl
  | succ h ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hshift : ((List.range h).map (fun j => if d ≤ j then 6 * 7 ^ (h + 1 - 1 - j) else 0)).sum =
        7 * ((List.range h).map (fun j => if d ≤ j then 6 * 7 ^ (h - 1 - j) else 0)).sum := by
      have hterm : ∀ j ∈ List.range h,
          (if d ≤ j then 6 * 7 ^ (h + 1 - 1 - j) else 0) =
          7 * (if d ≤ j then 6 * 7 ^ (h - 1 - j) else 0) := by
        intro j hj
        have hjlt : j < h := List.mem_range.mp hj
        split
        · have heq : h + 1 - 1 - j = (h - 1 - j) + 1 := by omega
          rw [heq, Nat.pow_succ]; ac_rfl
        · simp
      have hmul : ∀ (ls : List Nat) (f : Nat → Nat),
          (ls.map (fun j => 7 * f j)).sum = 7 * (ls.map f).sum := by
        intro ls f
        induction ls with
        | nil => simp
        | cons x xs ih2 => simp [ih2, Nat.mul_add]
      rw [List.map_congr_left hterm, hmul]
    rw [hshift]
    by_cases htop : d = h + 1
    · subst htop
      have hzero : ((List.range h).map (fun j => if h + 1 ≤ j then 6 * 7 ^ (h - 1 - j) else 0)).sum = 0 := by
        have : ∀ j ∈ List.range h, (if h + 1 ≤ j then 6 * 7 ^ (h - 1 - j) else 0) = 0 := by
          intro j hj; have := List.mem_range.mp hj; split <;> omega
        rw [List.map_congr_left this]
        simp [List.map_const', List.sum_replicate_nat]
      rw [hzero]
      simp [show ¬ h + 1 ≤ h by omega]
    · have hd' : d ≤ h := by omega
      have hstep := ih hd'
      have hexp : h + 1 - d = (h - d) + 1 := by omega
      rw [hexp, Nat.pow_succ, hstep]
      simp only [hd', ↓reduceIte, show h + 1 - 1 - h = 0 by omega, Nat.pow_zero, Nat.mul_one]
      omega

private theorem sum_by_parts (h : Nat) (ds : List Nat) (hle : ∀ d ∈ ds, d ≤ h) :
    (ds.map (fun d => 7 ^ (h - d))).sum =
      ds.length + ((List.range h).map (fun j => ds.countP (fun d => decide (d ≤ j)) * (6 * 7 ^ (h - 1 - j)))).sum := by
  induction ds with
  | nil =>
    simp [List.map_const', List.sum_replicate_nat]
  | cons d ds ih =>
    have hd := hle d (.head _)
    have htail := ih (fun x hx => hle x (.tail _ hx))
    have htel := seven_pow_telescope h d hd
    have hadd : ∀ (ls : List Nat) (f g : Nat → Nat),
        (ls.map (fun j => f j + g j)).sum = (ls.map f).sum + (ls.map g).sum := by
      intro ls f g
      induction ls with
      | nil => simp
      | cons x xs ih2 => simp [ih2]; omega
    have hpt : (List.range h).map (fun j => (d :: ds).countP (fun x => decide (x ≤ j)) * (6 * 7 ^ (h - 1 - j))) =
        (List.range h).map (fun j =>
          (if d ≤ j then 6 * 7 ^ (h - 1 - j) else 0) +
          ds.countP (fun x => decide (x ≤ j)) * (6 * 7 ^ (h - 1 - j))) := by
      apply List.map_congr_left
      intro j _
      by_cases hdj : d ≤ j
      · simp [hdj, Nat.add_mul, Nat.add_comm]
      · simp [hdj]
    rw [hpt, hadd]
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem perm_sum_eq {xs ys : List Nat} (hp : xs.Perm ys) : xs.sum = ys.sum := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ha hb => exact ha.trans hb

private theorem monomialRows_length_le {k : Nat} (w : Assignment k) :
    (ANF.monomialRows w).length ≤ k := by
  induction k with
  | zero => simp [ANF.monomialRows]
  | succ k ihk =>
    have := ihk (w ∘ Fin.succ)
    cases hw : w 0 <;> simp [ANF.monomialRows, hw] <;> omega

private theorem cube_seven_sum (h : Nat) :
    ((allAssignments h).map (fun u => 7 ^ (h - (ANF.monomialRows u).length))).sum = 8 ^ h := by
  have hsum_perm : ∀ (n : Nat),
      ((allAssignments n).map (fun u => 7 ^ (n - (ANF.monomialRows u).length))).sum = 8 ^ n := by
    intro n
    induction n with
    | zero =>
      have : allAssignments 0 = [Fin.elim0] := by
        simp only [allAssignments, List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil]
        congr 1
      rw [this]
      simp [ANF.monomialRows]
    | succ n ih =>
      -- Partition `allAssignments (n+1)` into `u 0 = false` and `u 0 = true` via bijection with `allAssignments n`
      let lo := (allAssignments n).map (extend false)
      let hi := (allAssignments n).map (extend true)
      have hnd_lh : (lo ++ hi).Nodup := by
        apply List.nodup_append.mpr
        refine ⟨List.Pairwise.map _ (fun a b hne heq => hne (funext fun i => congrFun heq i.succ))
            (allAssignments_nodup n),
          List.Pairwise.map _ (fun a b hne heq => hne (funext fun i => congrFun heq i.succ))
            (allAssignments_nodup n), ?_⟩
        intro a ha b hb heq
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
        have := congrFun heq 0
        simp [extend] at this
      have hperm : (allAssignments (n + 1)).Perm (lo ++ hi) := by
        apply (List.perm_ext_iff_of_nodup (allAssignments_nodup (n + 1)) hnd_lh).mpr
        intro u
        constructor
        · intro _
          have hu : extend (u 0) (u ∘ Fin.succ) = u := funext (Fin.cases rfl (fun _ => rfl))
          cases h0 : u 0
          · exact List.mem_append_left _ (List.mem_map.mpr ⟨u ∘ Fin.succ, mem_allAssignments _, by rw [← h0, hu]⟩)
          · exact List.mem_append_right _ (List.mem_map.mpr ⟨u ∘ Fin.succ, mem_allAssignments _, by rw [← h0, hu]⟩)
        · intro _
          exact mem_allAssignments u
      have hsum_eq := perm_sum_eq (hperm.map (fun u => 7 ^ (n + 1 - (ANF.monomialRows u).length)))
      rw [hsum_eq, List.map_append, List.sum_append]
      have hlo : (lo.map (fun u => 7 ^ (n + 1 - (ANF.monomialRows u).length))).sum = 7 * 8 ^ n := by
        rw [← ih]
        dsimp [lo]
        rw [List.map_map]
        simp only [Function.comp_def]
        have hmul : ∀ (ls : List (Assignment n)),
            (ls.map (fun u => 7 ^ (n + 1 - (ANF.monomialRows (extend false u)).length))).sum =
            7 * (ls.map (fun u => 7 ^ (n - (ANF.monomialRows u).length))).sum := by
          intro ls
          induction ls with
          | nil => simp
          | cons u ls ih2 =>
            have hle : (ANF.monomialRows u).length ≤ n := monomialRows_length_le u
            have hrow : (ANF.monomialRows (extend false u)).length = (ANF.monomialRows u).length := by
              simp [ANF.monomialRows, extend, Function.comp_def]
            have hexp : n + 1 - (ANF.monomialRows u).length = (n - (ANF.monomialRows u).length) + 1 := by omega
            simp only [List.map_cons, List.sum_cons, hrow, hexp, Nat.pow_succ, ih2, Nat.mul_add, Nat.mul_comm _ 7]
        exact hmul (allAssignments n)
      have hhi : (hi.map (fun u => 7 ^ (n + 1 - (ANF.monomialRows u).length))).sum = 8 ^ n := by
        rw [← ih]
        dsimp [hi]
        rw [List.map_map]
        simp only [Function.comp_def]
        congr 1
        apply List.map_congr_left
        intro u _
        have hrow : (ANF.monomialRows (extend true u)).length = (ANF.monomialRows u).length + 1 := by
          simp [ANF.monomialRows, extend, Function.comp_def]
        rw [hrow]
        have : n + 1 - ((ANF.monomialRows u).length + 1) = n - (ANF.monomialRows u).length := by omega
        rw [this]
      rw [hlo, hhi, Nat.pow_succ]
      omega
  exact hsum_perm h

/-- Exact isolation-degree Kraft inequality: for every subset `S ⊆ {0,1}^h`,
`∑_{z ∈ S} 7^(h - d(S, z)) ≤ 8^h`. -/
theorem isolation_kraft_sum {h : Nat} (S : List (Assignment h)) (nd : S.Nodup) :
    (S.map (fun z => 7 ^ (h - isolationDegree S z))).sum ≤ 8 ^ h := by
  let ds := S.map (isolationDegree S)
  let us := (allAssignments h).map (fun u => (ANF.monomialRows u).length)
  have hds_le : ∀ d ∈ ds, d ≤ h := by
    intro d hd
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hd
    exact isolationDegree_le S z
  have hus_le : ∀ d ∈ us, d ≤ h := by
    intro d hd
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hd
    exact monomialRows_length_le u
  have h1 := sum_by_parts h ds hds_le
  have h2 := sum_by_parts h us hus_le
  have hds_map : (S.map (fun z => 7 ^ (h - isolationDegree S z))).sum =
      (ds.map (fun d => 7 ^ (h - d))).sum := by simp [ds, List.map_map, Function.comp_def]
  have hus_map : (us.map (fun d => 7 ^ (h - d))).sum = 8 ^ h := by
    simpa [us, List.map_map, Function.comp_def] using cube_seven_sum h
  rw [hds_map, h1, ← hus_map, h2]
  have hlen_le : ds.length ≤ us.length := by
    simp only [ds, us, List.length_map]
    exact nd.length_le_of_subset (fun z _ => mem_allAssignments z)
  have hsum_mono : ∀ (ls : List Nat) (f g : Nat → Nat), (∀ j ∈ ls, f j ≤ g j) →
      (ls.map f).sum ≤ (ls.map g).sum := by
    intro ls f g hfg
    induction ls with
    | nil => exact Nat.le_refl _
    | cons x xs ih => exact Nat.add_le_add (hfg x (.head _)) (ih (fun y hy => hfg y (.tail _ hy)))
  apply Nat.add_le_add hlen_le
  apply hsum_mono
  intro j _
  apply Nat.mul_le_mul_right
  have hc1 : ds.countP (fun d => decide (d ≤ j)) =
      (S.filter (fun z => decide (isolationDegree S z ≤ j))).length := by
    rw [List.countP_eq_length_filter]
    simp [ds, List.filter_map, Function.comp_def]
  have hc2 : us.countP (fun d => decide (d ≤ j)) =
      ((allAssignments h).filter (fun u => decide ((ANF.monomialRows u).length ≤ j))).length := by
    rw [List.countP_eq_length_filter]
    simp [us, List.filter_map, Function.comp_def]
  rw [hc1, hc2]
  exact count_low_isolation S nd j

/-- Data describing one piece's local record/basis observation across an anchor list. -/
structure PieceObs (α : Type) where
  width : Nat
  bits : Nat
  D : Nat
  recVal : α → List Bool
  basisVal : α → Assignment width
  recLen : ∀ a, (recVal a).length = bits

/-- Remove duplicates while preserving membership. -/
def dedup [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

theorem mem_dedup [DecidableEq α] (xs : List α) (a : α) : a ∈ dedup xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [dedup]
  | cons x xs ih =>
    by_cases hm : x ∈ xs
    · simp only [dedup, hm, ↓reduceIte, ih, List.mem_cons]
      exact ⟨fun h => Or.inr h, fun h => h.elim (fun e => e ▸ hm) id⟩
    · simp [dedup, hm, ih]

theorem nodup_dedup [DecidableEq α] (xs : List α) : (dedup xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    by_cases hm : x ∈ xs
    · simp [dedup, hm, ih]
    · simp only [dedup, hm, ↓reduceIte, List.nodup_cons]
      exact ⟨by simpa [mem_dedup] using hm, ih⟩

/-- Distinct realized basis values within a given record fiber over `anchors`. -/
noncomputable def pieceFiber {α : Type} (P : PieceObs α) (anchors : List α) (r : List Bool) :
    List (Assignment P.width) :=
  dedup ((anchors.filter (fun a => P.recVal a == r)).map P.basisVal)

theorem pieceFiber_nodup {α : Type} (P : PieceObs α) (anchors : List α) (r : List Bool) :
    (pieceFiber P anchors r).Nodup :=
  nodup_dedup _

theorem mem_pieceFiber_iff {α : Type} (P : PieceObs α) (anchors : List α) (r : List Bool)
    (v : Assignment P.width) :
    v ∈ pieceFiber P anchors r ↔ ∃ a ∈ anchors, P.recVal a = r ∧ P.basisVal a = v := by
  simp only [pieceFiber, mem_dedup, List.mem_map, List.mem_filter, beq_iff_eq]
  exact ⟨fun ⟨a, ⟨ha, hr⟩, hv⟩ => ⟨a, ha, hr, hv⟩, fun ⟨a, ha, hr, hv⟩ => ⟨a, ⟨ha, hr⟩, hv⟩⟩

/-- Every list of `b` Booleans occurs in `allBitStrings b` of length `2^b`. -/
private def allBitStrings : Nat → List (List Bool)
  | 0 => [[]]
  | b + 1 => (allBitStrings b).map (false :: ·) ++ (allBitStrings b).map (true :: ·)

private theorem allBitStrings_length (b : Nat) : (allBitStrings b).length = 2 ^ b := by
  induction b with
  | zero => rfl
  | succ b ih => simp [allBitStrings, ih, Nat.pow_succ]; omega

private theorem allBitStrings_nodup (b : Nat) : (allBitStrings b).Nodup := by
  induction b with
  | zero => simp [allBitStrings]
  | succ b ih =>
    apply List.nodup_append.mpr
    refine ⟨List.Pairwise.map _ (fun _ _ h e => h (List.cons.inj e).2) ih,
      List.Pairwise.map _ (fun _ _ h e => h (List.cons.inj e).2) ih, ?_⟩
    intro x hx y hy heq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    cases heq

private theorem mem_allBitStrings {b : Nat} (r : List Bool) (hr : r.length = b) :
    r ∈ allBitStrings b := by
  induction b generalizing r with
  | zero => cases r with | nil => simp [allBitStrings] | cons _ _ => simp at hr
  | succ b ih =>
    cases r with
    | nil => simp at hr
    | cons x xs =>
      have hxs : xs ∈ allBitStrings b := ih xs (by simpa using hr)
      cases x
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨xs, hxs, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨xs, hxs, rfl⟩)

/-- Single-piece log-free AM-GM inequality via `EmpiricalEntropy.product_le_one`. -/
theorem single_piece_kraft {α : Type} (P : PieceObs α) (anchors : List α) (hpos : 0 < anchors.length)
    (freq : ∀ r v, anchors.countP (fun a => P.recVal a == r && decide (P.basisVal a = v)) ≤ P.D) :
    let T := anchors.length
    let expSum := (anchors.map (fun a =>
      P.width - isolationDegree (pieceFiber P anchors (P.recVal a)) (P.basisVal a))).sum
    T ^ T * 7 ^ expSum ≤ (P.D * 2 ^ P.bits * 8 ^ P.width) ^ T := by
  let T := anchors.length
  let wt (a : α) : Nat := 7 ^ (P.width - isolationDegree (pieceFiber P anchors (P.recVal a)) (P.basisVal a))
  -- Step 1: Bound `∑_{a ∈ anchors} wt a ≤ P.D * 2^P.bits * 8^P.width`
  have hsum_wt : (anchors.map wt).sum ≤ P.D * 2 ^ P.bits * 8 ^ P.width := by
    have hsplit : (anchors.map wt).sum =
        ((allBitStrings P.bits).map (fun r =>
          ((anchors.filter (fun a => P.recVal a == r)).map wt).sum)).sum := by
      have hnd_bits : (allBitStrings P.bits).Nodup := allBitStrings_nodup P.bits
      have haux : ∀ (as : List α), (∀ a ∈ as, P.recVal a ∈ allBitStrings P.bits) →
          (as.map wt).sum = ((allBitStrings P.bits).map (fun r =>
            ((as.filter (fun a => P.recVal a == r)).map wt).sum)).sum := by
        intro as has
        induction as with
        | nil => simp [List.map_const', List.sum_replicate_nat]
        | cons a as ih =>
          have ha_mem := has a (.head _)
          have htail := ih (fun x hx => has x (.tail _ hx))
          have hadd_one : ∀ (rs : List (List Bool)), rs.Nodup → P.recVal a ∈ rs →
              (rs.map (fun r => (((a :: as).filter (fun x => P.recVal x == r)).map wt).sum)).sum =
              wt a + (rs.map (fun r => ((as.filter (fun x => P.recVal x == r)).map wt).sum)).sum := by
            intro rs hrs hmem
            induction rs with
            | nil => contradiction
            | cons r rs ih2 =>
              obtain ⟨hnot, hrs_nd⟩ := List.nodup_cons.mp hrs
              rcases List.mem_cons.mp hmem with rfl | hrest
              · have hrest_eq : (rs.map (fun s => (((a :: as).filter (fun x => P.recVal x == s)).map wt).sum)) =
                    (rs.map (fun s => ((as.filter (fun x => P.recVal x == s)).map wt).sum)) := by
                  apply List.map_congr_left
                  intro s hs
                  have hne : P.recVal a ≠ s := fun e => hnot (e ▸ hs)
                  simp [hne]
                rw [List.map_cons, List.sum_cons, List.filter_cons]
                simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, hrest_eq]
                omega
              · have hne : P.recVal a ≠ r := fun e => hnot (e ▸ hrest)
                have hbeq : (P.recVal a == r) = false := by simp [hne]
                rw [List.map_cons, List.sum_cons, List.filter_cons]
                simp only [hbeq, Bool.false_eq_true, ↓reduceIte, ih2 hrs_nd hrest, List.map_cons, List.sum_cons]
                omega
          rw [hadd_one _ hnd_bits ha_mem, ← htail]
          rfl
      exact haux anchors (fun a _ => mem_allBitStrings (P.recVal a) (P.recLen a))
    rw [hsplit]
    have hper_r : ∀ r ∈ allBitStrings P.bits,
        ((anchors.filter (fun a => P.recVal a == r)).map wt).sum ≤ P.D * 8 ^ P.width := by
      intro r _
      let S := pieceFiber P anchors r
      let as_r := anchors.filter (fun a => P.recVal a == r)
      have hgroup : (as_r.map wt).sum =
          (S.map (fun v => as_r.countP (fun a => decide (P.basisVal a = v)) *
            7 ^ (P.width - isolationDegree S v))).sum := by
        have haux : ∀ (xs : List α), (∀ a ∈ xs, P.recVal a = r ∧ P.basisVal a ∈ S) →
            (xs.map wt).sum = (S.map (fun v => xs.countP (fun a => decide (P.basisVal a = v)) *
              7 ^ (P.width - isolationDegree S v))).sum := by
          intro xs hxs
          induction xs with
          | nil => simp [List.map_const', List.sum_replicate_nat]
          | cons a xs ih =>
            obtain ⟨har, hav⟩ := hxs a (.head _)
            have htail := ih (fun x hx => hxs x (.tail _ hx))
            have hwt_a : wt a = 7 ^ (P.width - isolationDegree S (P.basisVal a)) := by
              simp [wt, S, har]
            have hstep : ∀ (vs : List (Assignment P.width)), vs.Nodup → P.basisVal a ∈ vs →
                (vs.map (fun v => (a :: xs).countP (fun x => decide (P.basisVal x = v)) *
                  7 ^ (P.width - isolationDegree S v))).sum =
                7 ^ (P.width - isolationDegree S (P.basisVal a)) +
                (vs.map (fun v => xs.countP (fun x => decide (P.basisVal x = v)) *
                  7 ^ (P.width - isolationDegree S v))).sum := by
              intro vs hvs hmem
              induction vs with
              | nil => contradiction
              | cons v vs ih2 =>
                obtain ⟨hnot, hvs_nd⟩ := List.nodup_cons.mp hvs
                rcases List.mem_cons.mp hmem with rfl | hrest
                · have hrest_eq : vs.map (fun u => (a :: xs).countP (fun x => decide (P.basisVal x = u)) *
                      7 ^ (P.width - isolationDegree S u)) =
                    vs.map (fun u => xs.countP (fun x => decide (P.basisVal x = u)) *
                      7 ^ (P.width - isolationDegree S u)) := by
                    apply List.map_congr_left
                    intro u hu
                    have hne : P.basisVal a ≠ u := fun e => hnot (e ▸ hu)
                    simp [hne]
                  rw [List.map_cons, List.sum_cons, List.countP_cons]
                  simp only [decide_true, ↓reduceIte, Nat.add_mul, Nat.one_mul, List.map_cons, List.sum_cons, hrest_eq]
                  omega
                · have hne : P.basisVal a ≠ v := fun e => hnot (e ▸ hrest)
                  have hdec : decide (P.basisVal a = v) = false := decide_eq_false hne
                  rw [List.map_cons, List.sum_cons, List.countP_cons]
                  simp only [hdec, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih2 hvs_nd hrest, List.map_cons, List.sum_cons]
                  omega
            rw [hstep S (pieceFiber_nodup P anchors r) hav, ← htail, ← hwt_a]
            rfl
        apply haux as_r
        intro a ha
        have hmf := List.mem_filter.mp ha
        have har : P.recVal a = r := beq_iff_eq.mp hmf.2
        exact ⟨har, (mem_pieceFiber_iff P anchors r (P.basisVal a)).mpr ⟨a, hmf.1, har, rfl⟩⟩
      rw [hgroup]
      have hcap : ∀ v ∈ S, as_r.countP (fun a => decide (P.basisVal a = v)) *
          7 ^ (P.width - isolationDegree S v) ≤ P.D * 7 ^ (P.width - isolationDegree S v) := by
        intro v _
        apply Nat.mul_le_mul_right
        have heq : as_r.countP (fun a => decide (P.basisVal a = v)) =
            anchors.countP (fun a => P.recVal a == r && decide (P.basisVal a = v)) := by
          dsimp [as_r]
          rw [List.countP_filter]
          congr 1; funext a; exact Bool.and_comm ..
        rw [heq]
        exact freq r v
      have hle1 : (S.map (fun v => as_r.countP (fun a => decide (P.basisVal a = v)) *
            7 ^ (P.width - isolationDegree S v))).sum ≤
          (S.map (fun v => P.D * 7 ^ (P.width - isolationDegree S v))).sum := by
        have hmono : ∀ (ls : List (Assignment P.width)) (f g : Assignment P.width → Nat),
            (∀ x ∈ ls, f x ≤ g x) → (ls.map f).sum ≤ (ls.map g).sum := by
          intro ls f g hfg
          induction ls with
          | nil => exact Nat.le_refl _
          | cons x xs ih => exact Nat.add_le_add (hfg x (.head _)) (ih (fun y hy => hfg y (.tail _ hy)))
        exact hmono S _ _ hcap
      have hmul_sum : ∀ (ls : List (Assignment P.width)),
          (ls.map (fun v => P.D * 7 ^ (P.width - isolationDegree S v))).sum =
          P.D * (ls.map (fun v => 7 ^ (P.width - isolationDegree S v))).sum := by
        intro ls
        induction ls with
        | nil => simp
        | cons x xs ih => simp [ih, Nat.mul_add]
      rw [hmul_sum S] at hle1
      exact Nat.le_trans hle1 (Nat.mul_le_mul_left P.D (isolation_kraft_sum S (pieceFiber_nodup P anchors r)))
    have hsum_le : ∀ (ls : List (List Bool)) (f : List Bool → Nat) (C : Nat),
        (∀ r ∈ ls, f r ≤ C) → (ls.map f).sum ≤ ls.length * C := by
      intro ls f C hC
      induction ls with
      | nil => simp
      | cons r rs ih =>
        have h1 := hC r (.head _)
        have h2 := ih (fun x hx => hC x (.tail _ hx))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
    have htot := hsum_le (allBitStrings P.bits) _ (P.D * 8 ^ P.width) hper_r
    rw [allBitStrings_length] at htot
    exact Nat.le_trans htot (Nat.le_of_eq (by ac_rfl))
  -- Step 2: Apply `EmpiricalEntropy.product_le_one` over `Rat`
  let K := P.D * 2 ^ P.bits * 8 ^ P.width
  have hKpos : 0 < K := by
    have hwt_pos : 0 < (anchors.map wt).sum := by
      cases anchors with
      | nil => simp at hpos
      | cons a as =>
        simp only [List.map_cons, List.sum_cons]
        have : 0 < wt a := Nat.pow_pos (by decide)
        omega
    omega
  let c : Rat := (T : Rat) / (K : Rat)
  have hcpos : 0 ≤ c := by
    apply Rat.le_of_lt
    rw [show c = (T : Rat) * (K : Rat)⁻¹ from Rat.div_def ..]
    exact Rat.mul_pos (Rat.natCast_pos.mpr hpos) (Rat.inv_pos.mpr (Rat.natCast_pos.mpr hKpos))
  have hscaled_sum : ∀ (ls : List α), (ls.map (fun a => c * (wt a : Rat))).sum = c * ((ls.map wt).sum : Rat) := by
    intro ls
    induction ls with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons, Rat.natCast_add, ih, Rat.mul_add]
  have hmean : (anchors.map (fun a => c * (wt a : Rat))).sum ≤ (T : Rat) := by
    rw [hscaled_sum anchors]
    have hcap : ((anchors.map wt).sum : Rat) ≤ (K : Rat) := Rat.natCast_le_natCast.mpr hsum_wt
    have hmul := Rat.mul_le_mul_of_nonneg_left hcap hcpos
    have hcancel : c * (K : Rat) = (T : Rat) :=
      Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hKpos))
    exact hcancel ▸ hmul
  have hprod := EmpiricalEntropy.product_le_one (anchors.map (fun a => c * (wt a : Rat)))
    (fun v hv => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
      exact Rat.mul_nonneg hcpos Rat.natCast_nonneg)
    (by simpa [T] using hmean)
  have hprod_eq : ∀ (ls : List α), (ls.map (fun a => c * (wt a : Rat))).prod =
      c ^ ls.length * ((ls.map wt).prod : Rat) := by
    intro ls
    induction ls with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, Rat.pow_succ, Rat.natCast_mul, ih]
      grind
  have hwt_prod : ∀ (ls : List α), (ls.map wt).prod =
      7 ^ (ls.map (fun a => P.width - isolationDegree (pieceFiber P anchors (P.recVal a)) (P.basisVal a))).sum := by
    intro ls
    induction ls with
    | nil => simp [wt]
    | cons a as ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.pow_add, wt, ih]
  rw [hprod_eq anchors, hwt_prod anchors] at hprod
  have hKpow_pos : (0 : Rat) ≤ (K : Rat) ^ T := Rat.le_of_lt (Rat.pow_pos (Rat.natCast_pos.mpr hKpos))
  have hclear := Rat.mul_le_mul_of_nonneg_right hprod hKpow_pos
  have hck : ∀ m : Nat, c ^ m * (K : Rat) ^ m = (T : Rat) ^ m := by
    intro m
    have h1 : c * (K : Rat) = (T : Rat) := Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hKpos))
    induction m with
    | zero => simp
    | succ m ih => simp only [Rat.pow_succ]; grind
  have hleft_eq : (c ^ T * ((7 ^ (anchors.map (fun a => P.width -
      isolationDegree (pieceFiber P anchors (P.recVal a)) (P.basisVal a))).sum : Nat) : Rat)) * (K : Rat) ^ T =
      ((T ^ T * 7 ^ (anchors.map (fun a => P.width -
        isolationDegree (pieceFiber P anchors (P.recVal a)) (P.basisVal a))).sum : Nat) : Rat) := by
    have := hck T
    simp only [Rat.natCast_mul, Rat.natCast_pow]
    grind
  rw [hleft_eq, Rat.one_mul] at hclear
  exact Rat.natCast_le_natCast.mp (by simpa only [Rat.natCast_pow] using hclear)

private theorem exists_min_in_list {α : Type} (xs : List α) (hpos : 0 < xs.length) (f : α → Nat) :
    ∃ x ∈ xs, xs.length * f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp at hpos
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨a, .head _, by simp⟩
    | cons b xs =>
      obtain ⟨y, hy, hmin⟩ := ih (by simp)
      by_cases hab : f a ≤ f y
      · refine ⟨a, .head _, ?_⟩
        have hmul : (b :: xs).length * f a ≤ (b :: xs).length * f y := Nat.mul_le_mul_left _ hab
        simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul] at hmin hmul ⊢
        omega
      · refine ⟨y, .tail _ hy, ?_⟩
        simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul] at hmin ⊢
        omega

private theorem le_of_pow_le_pow {a b T : Nat} (hT : 0 < T) (h : a ^ T ≤ b ^ T) : a ≤ b := by
  apply Classical.byContradiction
  intro hgt
  have hlt : b < a := by omega
  have hpow : b ^ T < a ^ T := Nat.pow_lt_pow_left hlt (by omega)
  omega

/-- Aggregate `single_piece_kraft` across all pieces and extract an anchor `a* ∈ anchors`
satisfying the log-free `7^(∑ (b_i - d_i)) ≤ 2^(2 ∑ b_i + ∑ L_i + err)` bound. -/
theorem isolation_entropy_aggregate {α : Type} (ps : List (PieceObs α)) (anchors : List α)
    (hpos : 0 < anchors.length) (err : Nat)
    (freq : ∀ P ∈ ps, ∀ r v,
      anchors.countP (fun a => P.recVal a == r && decide (P.basisVal a = v)) ≤ P.D)
    (bias : (ps.map PieceObs.D).prod * 2 ^ (ps.map PieceObs.width).sum ≤
      anchors.length ^ ps.length * 2 ^ err) :
    ∃ a ∈ anchors,
      7 ^ (ps.map (fun P =>
        P.width - isolationDegree (pieceFiber P anchors (P.recVal a)) (P.basisVal a))).sum ≤
      2 ^ (2 * (ps.map PieceObs.width).sum + (ps.map PieceObs.bits).sum + err) := by
  let T := anchors.length
  let score (a : α) : Nat :=
    (ps.map (fun P => P.width - isolationDegree (pieceFiber P anchors (P.recVal a)) (P.basisVal a))).sum
  -- Multiply `single_piece_kraft` across `ps`
  have hall : (T ^ ps.length) ^ T * 7 ^ (anchors.map score).sum ≤
      ((ps.map PieceObs.D).prod * 2 ^ (ps.map PieceObs.bits).sum *
        8 ^ (ps.map PieceObs.width).sum) ^ T := by
    have haux : ∀ (qs : List (PieceObs α)),
        (∀ P ∈ qs, ∀ r v, anchors.countP (fun a => P.recVal a == r && decide (P.basisVal a = v)) ≤ P.D) →
        (T ^ qs.length) ^ T * 7 ^ (anchors.map (fun a =>
          (qs.map (fun P => P.width - isolationDegree (pieceFiber P anchors (P.recVal a)) (P.basisVal a))).sum)).sum ≤
        ((qs.map PieceObs.D).prod * 2 ^ (qs.map PieceObs.bits).sum *
          8 ^ (qs.map PieceObs.width).sum) ^ T := by
      intro qs hfq
      induction qs with
      | nil => simp [List.map_const', List.sum_replicate_nat]
      | cons P qs ih =>
        have hP := single_piece_kraft P anchors hpos (hfq P (.head _))
        have htail := ih (fun Q hQ => hfq Q (.tail _ hQ))
        have hsum_add : (anchors.map (fun a =>
            ((P :: qs).map (fun Q => Q.width -
              isolationDegree (pieceFiber Q anchors (Q.recVal a)) (Q.basisVal a))).sum)).sum =
            (anchors.map (fun a => P.width -
              isolationDegree (pieceFiber P anchors (P.recVal a)) (P.basisVal a))).sum +
            (anchors.map (fun a =>
              (qs.map (fun Q => Q.width -
                isolationDegree (pieceFiber Q anchors (Q.recVal a)) (Q.basisVal a))).sum)).sum := by
          have hadd : ∀ (ls : List α) (f g : α → Nat),
              (ls.map (fun x => f x + g x)).sum = (ls.map f).sum + (ls.map g).sum := by
            intro ls f g
            induction ls with
            | nil => simp
            | cons x xs ih2 => simp [ih2]; omega
          simpa only [List.map_cons, List.sum_cons] using hadd anchors _ _
        rw [hsum_add, Nat.pow_add]
        have hmul := Nat.mul_le_mul hP htail
        simp only [List.length_cons, List.map_cons, List.prod_cons, List.sum_cons,
          Nat.pow_succ T qs.length, Nat.pow_add 2, Nat.pow_add 8]
        calc
          _ = (T ^ T * 7 ^ (anchors.map (fun a => P.width -
                isolationDegree (pieceFiber P anchors (P.recVal a)) (P.basisVal a))).sum) *
              ((T ^ qs.length) ^ T * 7 ^ (anchors.map (fun a =>
                (qs.map (fun Q => Q.width -
                  isolationDegree (pieceFiber Q anchors (Q.recVal a)) (Q.basisVal a))).sum)).sum) := by
            rw [Nat.mul_pow]; ac_rfl
          _ ≤ _ := hmul
          _ = _ := by
            rw [← Nat.mul_pow]
            congr 1
            ac_rfl
    exact haux ps freq
  -- Rewrite `8^W = 2^W * 2^(2*W)` and apply `bias`
  have h8 : ∀ w : Nat, 8 ^ w = 2 ^ w * 2 ^ (2 * w) := by
    intro w
    rw [show (8 : Nat) = 2 * 2 ^ 2 by decide, Nat.mul_pow, ← Nat.pow_mul]
  let W := (ps.map PieceObs.width).sum
  let B := (ps.map PieceObs.bits).sum
  have hrhs : (ps.map PieceObs.D).prod * 2 ^ B * 8 ^ W ≤
      T ^ ps.length * 2 ^ (2 * W + B + err) := by
    rw [h8 W]
    calc
      (ps.map PieceObs.D).prod * 2 ^ B * (2 ^ W * 2 ^ (2 * W)) =
          ((ps.map PieceObs.D).prod * 2 ^ W) * (2 ^ (2 * W) * 2 ^ B) := by ac_rfl
      _ ≤ (T ^ ps.length * 2 ^ err) * (2 ^ (2 * W) * 2 ^ B) := Nat.mul_le_mul_right _ bias
      _ = T ^ ps.length * 2 ^ (2 * W + B + err) := by rw [Nat.pow_add, Nat.pow_add]; ac_rfl
  have hcomb : (T ^ ps.length) ^ T * 7 ^ (anchors.map score).sum ≤
      (T ^ ps.length) ^ T * (2 ^ (2 * W + B + err)) ^ T := by
    have hpow := Nat.pow_le_pow_left hrhs T
    rw [Nat.mul_pow (T ^ ps.length)] at hpow
    exact Nat.le_trans hall hpow
  have h7 : 7 ^ (anchors.map score).sum ≤ (2 ^ (2 * W + B + err)) ^ T :=
    Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos (Nat.pow_pos hpos))
  obtain ⟨a, ha, hmin⟩ := exists_min_in_list anchors hpos score
  have h7a : (7 ^ score a) ^ T ≤ (2 ^ (2 * W + B + err)) ^ T := by
    rw [← Nat.pow_mul, Nat.mul_comm]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hmin) h7
  exact ⟨a, ha, le_of_pow_le_pow hpos h7a⟩

/-- Build the `ANF N` of a `Form N` (`degree ≤ 1`). -/
def formANF {N : Nat} : Form N → ANF N
  | .row j => ANF.variableAt j
  | .pair _ l r sign =>
      let base := (ANF.variableAt l).add (ANF.variableAt r)
      if sign then base.add (ANF.constantPoly N true) else base

theorem formANF_spec {N : Nat} (f : Form N) :
    (formANF f).degree ≤ 1 ∧ ∀ x, (formANF f).eval x = f.eval x := by
  cases f with
  | row j => exact ANF.variableAt_spec j
  | pair _ l r sign =>
    have hl := ANF.variableAt_spec l
    have hr := ANF.variableAt_spec r
    have hbase_deg : ((ANF.variableAt l).add (ANF.variableAt r)).degree ≤ 1 :=
      Nat.le_trans (ANF.degree_add_le ..) (Nat.max_le.mpr ⟨hl.1, hr.1⟩)
    cases sign
    · refine ⟨hbase_deg, fun x => ?_⟩
      simp [formANF, Form.eval, ANF.eval_add, hl.2, hr.2]
    · refine ⟨Nat.le_trans (ANF.degree_add_le ..)
        (Nat.max_le.mpr ⟨hbase_deg, by simp [ANF.degree_constantPoly]⟩), fun x => ?_⟩
      simp [formANF, Form.eval, ANF.eval_add, ANF.eval_constantPoly, hl.2, hr.2]

private theorem countP_mono {α : Type} (ls : List α) (p1 p2 : α → Bool)
    (hp : ∀ x, p1 x = true → p2 x = true) : ls.countP p1 ≤ ls.countP p2 := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    have hpx := hp x
    cases h1 : p1 x <;> cases h2 : p2 x <;> simp_all <;> omega

private theorem freq_to_div {cnt b j m den T : Nat} (hj : 0 < j) (hden_pos : 0 < den)
    (hden : 2 * j * 2 ^ (4 * m - 4) ≤ den)
    (hpf : cnt * 2 ^ b * den ≤ T * (den + 2 ^ (2 * (2 * m - 2)))) :
    cnt ≤ T * (2 * j + 1) / (2 ^ b * (2 * j)) := by
  have h1 : (den + 2 ^ (2 * (2 * m - 2))) * (2 * j) ≤ den * (2 * j + 1) := by
    have eq1 : 2 * (2 * m - 2) = 4 * m - 4 := by omega
    rw [eq1, Nat.add_mul, Nat.mul_add, Nat.mul_one]
    have eq2 : 2 ^ (4 * m - 4) * (2 * j) = 2 * j * 2 ^ (4 * m - 4) := by ac_rfl
    rw [eq2, Nat.mul_comm den (2 * j)]
    omega
  have h2 : cnt * 2 ^ b * den * (2 * j) ≤ T * ((den + 2 ^ (2 * (2 * m - 2))) * (2 * j)) := by
    have hmul := Nat.mul_le_mul_right (2 * j) hpf
    rwa [Nat.mul_assoc T] at hmul
  have h3 := Nat.le_trans h2 (Nat.mul_le_mul_left T h1)
  have hleft : cnt * (2 ^ b * (2 * j)) * den = cnt * 2 ^ b * den * (2 * j) := by ac_rfl
  have hright : T * (2 * j + 1) * den = T * (den * (2 * j + 1)) := by ac_rfl
  have h2j : cnt * (2 ^ b * (2 * j)) ≤ T * (2 * j + 1) :=
    Nat.le_of_mul_le_mul_right (by rw [hleft, hright]; exact h3) hden_pos
  exact (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.two_pow_pos b) (Nat.mul_pos (by decide) hj))).mpr h2j

private def pieceObsOf {α : Type} {N k : Nat} (fs : Fin k → Form N) (lb : List (Fin k))
    (fromRaw : α → Assignment N) (bits D : Nat) (recVal : α → List Bool)
    (recLen : ∀ a, (recVal a).length = bits) : PieceObs α :=
  { width := lb.length
    bits := bits
    D := D
    recVal := recVal
    basisVal := fun x => AffinePrimaryLabels.view fs lb (fromRaw x)
    recLen := recLen }

private theorem build_piece_cert {α : Type} {N k : Nat} (fs : Fin k → Form N)
    (lb : List (Fin k)) (fromRaw : α → Assignment N) (bits D : Nat)
    (recVal : α → List Bool) (recLen : ∀ a, (recVal a).length = bits)
    (anchors : List α) (anchorRaw : α) (hanchor : anchorRaw ∈ anchors) :
    let P := pieceObsOf fs lb fromRaw bits D recVal recLen
    ∃ q : IsolationSuffixCertificate.Piece N,
      q.width = lb.length ∧
      q.order = isolationDegree (pieceFiber P anchors (P.recVal anchorRaw)) (P.basisVal anchorRaw) ∧
      q.hit (fromRaw anchorRaw) = true ∧
      ∀ z : Assignment N, q.hit z = true →
        AffinePrimaryLabels.view fs lb z ∈ pieceFiber P anchors (P.recVal anchorRaw) := by
  intro P
  let S : List (Assignment lb.length) := pieceFiber P anchors (P.recVal anchorRaw)
  have hmem : AffinePrimaryLabels.view fs lb (fromRaw anchorRaw) ∈ S :=
    (mem_pieceFiber_iff P anchors (P.recVal anchorRaw) _).mpr ⟨anchorRaw, hanchor, rfl, rfl⟩
  obtain ⟨w, hw_hit, hw_supp, hw_van⟩ :=
    exists_dual_weight S (pieceFiber_nodup P anchors _) (AffinePrimaryLabels.view fs lb (fromRaw anchorRaw)) hmem
  let forms : Fin lb.length → ANF N := fun t => formANF (fs lb[t])
  have hforms_low (t : Fin lb.length) : (forms t).degree ≤ 1 := (formANF_spec _).1
  have hforms_eval (z : Assignment N) :
      (fun t => (forms t).eval z) = AffinePrimaryLabels.view fs lb z := by
    funext t; exact (formANF_spec _).2 z
  refine ⟨⟨lb.length, isolationDegree S (AffinePrimaryLabels.view fs lb (fromRaw anchorRaw)),
    forms, hforms_low, w, isolationDegree_le S _, hw_van⟩, rfl, rfl, ?_, ?_⟩
  · simp only [IsolationSuffixCertificate.Piece.hit, hforms_eval]
    exact hw_hit
  · intro z hhit
    simp only [IsolationSuffixCertificate.Piece.hit, hforms_eval] at hhit
    exact hw_supp _ hhit

private theorem empirical_bias_gen (ps : List (PieceObs α)) (T j : Nat) (pos : 0 < j)
    (localBound : ∀ P ∈ ps, P.D * 2 ^ P.width * (2 * j) ≤ T * (2 * j + 1)) :
    (ps.map PieceObs.D).prod * 2 ^ (ps.map PieceObs.width).sum ≤
      T ^ ps.length * 2 ^ (ps.length / j + 1) := by
  let hs : List SuffixEntropyCount.Histogram :=
    ps.map (fun P => ⟨P.width, P.bits, P.D, []⟩)
  have h := SuffixEntropyCount.empirical_bias hs T j pos (by
    intro h hh
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hh
    exact localBound P hP)
  simpa [hs, List.map_map, Function.comp_def] using h

private theorem log_combine {p q gap rhs : Nat} (hlog : 2 ^ p ≤ 7 ^ q) (h7 : 7 ^ gap ≤ 2 ^ rhs) :
    p * gap ≤ q * rhs := by
  have h2pow : 2 ^ (p * gap) ≤ 2 ^ (q * rhs) := calc
    2 ^ (p * gap) = (2 ^ p) ^ gap := Nat.pow_mul 2 p gap
    _ ≤ (7 ^ q) ^ gap := Nat.pow_le_pow_left hlog gap
    _ = (7 ^ gap) ^ q := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    _ ≤ (2 ^ rhs) ^ q := Nat.pow_le_pow_left h7 q
    _ = 2 ^ (q * rhs) := by rw [← Nat.pow_mul, Nat.mul_comm]
  exact (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp h2pow

private def suffixObsList {n N k : Nat} (embed : Fin N → Fin (2 ^ n))
    (od0 : OwnedDAG Unit k) (ps : List (Group Nat)) (fs : Fin k → Form N)
    (localBasis : Fin ps.length → List (Fin k)) (T j : Nat) :
    List (PieceObs (Assignment (2 ^ n))) :=
  (List.finRange ps.length).map fun idx =>
    pieceObsOf fs (localBasis idx) (fun x i => x (embed i))
      (SuffixPrimaryPartition.record (fun _ => true)
        (SuffixPrimaryPartition.selector od0 Fin.val :: SuffixPrimaryPartition.needed ps) ps[idx]).length
      (T * (2 * j + 1) / (2 ^ (localBasis idx).length * (2 * j)))
      (fun x => pieceRecord od0 ps idx (fun i => (fs i).eval (fun r => x (embed r))))
      (fun x => pieceRecord_length od0 ps idx (fun i => (fs i).eval (fun r => x (embed r))))

private theorem suffix_obs_aggregate_of_pop
    {n K den N k m j : Nat}
    (basePop : List (Assignment (2 ^ n))) (hpop_pos : 0 < basePop.length)
    (hlaw : KwiseUnbiased K basePop)
    (hj : 0 < j) (hden : 2 * j * 2 ^ (4 * m - 4) ≤ den)
    (hK : 4 * m - 4 ≤ K)
    (empBases : List (Assignment (2 ^ n))) (hpos : 0 < empBases.length)
    (close : ∀ pins : List (Fin (2 ^ n) × Bool), pins.length ≤ K →
      EmpiricalThinning.Close 1 den basePop empBases (matchesPins pins))
    (embed : Fin N → Fin (2 ^ n)) (inject : Function.Injective embed)
    (od0 : OwnedDAG Unit k) (ps : List (Group Nat))
    (fs : Fin k → Form N) (localBasis : Fin ps.length → List (Fin k))
    (hlb_nd : ∀ idx, (localBasis idx).Nodup)
    (hlb_len_cap : ∀ idx, (localBasis idx).length ≤ 2 * m - 2)
    (hlb_onto : ∀ idx (target : Assignment (localBasis idx).length),
      ∃ z : Assignment N, ∀ t : Fin (localBasis idx).length, (fs (localBasis idx)[t]).eval z = target t) :
    let obsList := suffixObsList embed od0 ps fs localBasis empBases.length j
    ∃ anchorRaw ∈ empBases,
      7 ^ (obsList.map (fun P =>
        P.width - isolationDegree (pieceFiber P empBases (P.recVal anchorRaw)) (P.basisVal anchorRaw))).sum ≤
      2 ^ (2 * (obsList.map PieceObs.width).sum + (obsList.map PieceObs.bits).sum + (obsList.length / j + 1)) := by
  intro obsList
  let T := empBases.length
  let fromRaw (x : Assignment (2 ^ n)) : Assignment N := fun i => x (embed i)
  have hden_pos : 0 < den := by
    have : 0 < 2 * j * 2 ^ (4 * m - 4) := Nat.mul_pos (Nat.mul_pos (by decide) hj) (Nat.two_pow_pos _)
    omega
  have hfreq : ∀ P ∈ obsList, ∀ r v,
      empBases.countP (fun x => P.recVal x == r && decide (P.basisVal x = v)) ≤ P.D := by
    intro P hP r v
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hP
    have hcount_le : empBases.countP (fun x =>
        (pieceObsOf fs (localBasis idx) fromRaw
          (SuffixPrimaryPartition.record (fun _ => true)
            (SuffixPrimaryPartition.selector od0 Fin.val :: SuffixPrimaryPartition.needed ps) ps[idx]).length
          (empBases.length * (2 * j + 1) / (2 ^ (localBasis idx).length * (2 * j)))
          (fun x => pieceRecord od0 ps idx (fun i => (fs i).eval (fun r => x (embed r))))
          (fun x => pieceRecord_length od0 ps idx (fun i => (fs i).eval (fun r => x (embed r))))).recVal x == r &&
        decide (AffinePrimaryLabels.view fs (localBasis idx) (fromRaw x) = v)) ≤
        empBases.countP (fun x => decide (AffinePrimaryLabels.view fs (localBasis idx) (fromRaw x) = v)) :=
      countP_mono empBases _ _ (fun x hx => (Bool.and_eq_true_iff.mp hx).2)
    have hpf := ParametricSampler.physical_frequency_of_pop (maxWidth := 2 * m - 2)
      basePop hpop_pos hlaw hden_pos (by omega) empBases close embed inject fs (localBasis idx)
      (hlb_nd idx) (hlb_len_cap idx) (hlb_onto idx) v
    exact Nat.le_trans hcount_le (freq_to_div hj hden_pos hden hpf)
  have hbias_loc : ∀ P ∈ obsList, P.D * 2 ^ P.width * (2 * j) ≤ T * (2 * j + 1) := by
    intro P hP
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hP
    dsimp [pieceObsOf]
    have hdiv := Nat.div_mul_le_self (T * (2 * j + 1)) (2 ^ (localBasis idx).length * (2 * j))
    simpa only [Nat.mul_assoc] using hdiv
  have hbias := empirical_bias_gen obsList T j hj hbias_loc
  exact isolation_entropy_aggregate obsList empBases hpos (obsList.length / j + 1) hfreq hbias

private theorem suffix_cert_from_anchor
    {n N H m j : Nat}
    (empBases : List (Assignment (2 ^ n)))
    (embed : Fin N → Fin (2 ^ n))
    (d : CutSchedule N) (tr : SameRawNormalization.Trimmed d)
    (hsd_one : GroupForest.selectors (suffix d) = 1)
    (accept : List Bool → Prop)
    (yes : ∀ x ∈ empBases, accept (d.observe (fun i => x (embed i))).2)
    (cat : List (Assignment N)) (covers : ∀ x, accept (d.observe x).2 → x ∈ cat)
    (cap : cat.length.log2 ≤ H)
    (anchorRaw : Assignment (2 ^ n)) (hanchor_mem : anchorRaw ∈ empBases) :
    let sd := suffix d
    let k := (interface d).length
    let fs : Fin k → Form N := AffinePrimaryLabels.labels d
    let od0 : OwnedDAG Unit k := toOwnedDAG sd hsd_one
    let ps := piecesAt m (fun _ => true) (SuffixPrimaryPartition.tree od0)
    let localBasis (idx : Fin ps.length) : List (Fin k) :=
      AffinePrimaryLabels.select fs (ownedInputs k ps[idx])
    let obsList := suffixObsList embed od0 ps fs localBasis empBases.length j
    N ≤ H + (obsList.map (fun P =>
      P.width - isolationDegree (pieceFiber P empBases (P.recVal anchorRaw)) (P.basisVal anchorRaw))).sum := by
  intro sd k fs od0 ps localBasis obsList
  let fromRaw (x : Assignment (2 ^ n)) : Assignment N := fun i => x (embed i)
  let front (z : Assignment N) : Assignment k := fun i => (fs i).eval z
  let mkObs (idx : Fin ps.length) : PieceObs (Assignment (2 ^ n)) :=
    pieceObsOf fs (localBasis idx) fromRaw
      (SuffixPrimaryPartition.record (fun _ => true)
        (SuffixPrimaryPartition.selector od0 Fin.val :: SuffixPrimaryPartition.needed ps) ps[idx]).length
      (empBases.length * (2 * j + 1) / (2 ^ (localBasis idx).length * (2 * j)))
      (fun x => pieceRecord od0 ps idx (front (fromRaw x)))
      (fun x => pieceRecord_length od0 ps idx (front (fromRaw x)))
  have hlive : SuffixPrimaryPartition.liveGates od0 :=
    toOwnedDAG_liveGates sd hsd_one (suffix_trimmed d tr)
  have huses : ∀ i : Fin k, 0 < SuffixPrimaryPartition.uses od0 i := by
    intro i
    rw [toOwnedDAG_uses sd hsd_one i]
    exact live_interface d tr i
  have hps_pos : 0 < ps.length := by simp [ps, piecesAt]
  let tag := ownerOf ps hps_pos
  let od := retag od0 tag
  let owner : Fin k → Fin ps.length := fun i => tag i.val
  let anchor := fromRaw anchorRaw
  have hpiece_exists (idx : Fin ps.length) :
      ∃ q : IsolationSuffixCertificate.Piece N,
        q.width = (localBasis idx).length ∧
        q.order = isolationDegree (pieceFiber (mkObs idx) empBases ((mkObs idx).recVal anchorRaw))
          ((mkObs idx).basisVal anchorRaw) ∧
        q.hit anchor = true ∧
        ∀ z : Assignment N, q.hit z = true →
          SixPrimaryAffineSuffix.inLocalFiber od owner idx (front anchor) (front z) := by
    obtain ⟨q, hqw, hqo, hqhit, hqsupp⟩ :=
      build_piece_cert fs (localBasis idx) fromRaw
        (SuffixPrimaryPartition.record (fun _ => true)
          (SuffixPrimaryPartition.selector od0 Fin.val :: SuffixPrimaryPartition.needed ps) ps[idx]).length
        (empBases.length * (2 * j + 1) / (2 ^ (localBasis idx).length * (2 * j)))
        (fun x => pieceRecord od0 ps idx (front (fromRaw x)))
        (fun x => pieceRecord_length od0 ps idx (front (fromRaw x)))
        empBases anchorRaw hanchor_mem
    refine ⟨q, hqw, hqo, hqhit, fun z hhit => ?_⟩
    have hvin := hqsupp z hhit
    obtain ⟨yRaw, _, hy_rec, hy_val⟩ := (mem_pieceFiber_iff (mkObs idx) empBases _ _).mp hvin
    refine ⟨front (fromRaw yRaw), record_eq_implies_incident m od0 hlive huses idx _ _ hy_rec, ?_⟩
    intro i hi_own
    have hi_in : i ∈ ownedInputs k ps[idx] :=
      (mem_ownedInputs_iff m od0 hlive huses idx i).mpr hi_own
    have hdet := (AffinePrimaryLabels.select_spec fs (ownedInputs k ps[idx])).2.2
      (fromRaw yRaw) z (fun t ht => by
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem ht
        exact congrFun hy_val ⟨r, hr⟩)
    exact hdet i hi_in
  let certPieces : List (IsolationSuffixCertificate.Piece N) :=
    (List.finRange ps.length).map (fun idx => Classical.choose (hpiece_exists idx))
  have hcert_hit : ∀ cp ∈ certPieces, cp.hit anchor = true := by
    intro cp hcp
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hcp
    exact (Classical.choose_spec (hpiece_exists idx)).2.2.1
  have hcert_actual : ∀ z : Assignment N, (∀ cp ∈ certPieces, cp.hit z = true) →
      decide (accept (d.observe z).2) = true := by
    intro z hall_hit
    have hfib : ∀ idx : Fin ps.length,
        SixPrimaryAffineSuffix.inLocalFiber od owner idx (front anchor) (front z) := by
      intro idx
      exact (Classical.choose_spec (hpiece_exists idx)).2.2.2 z
        (hall_hit _ (List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩))
    have heval := SixPrimaryAffineSuffix.eval_of_local_fibers od owner (front anchor) (front z) hfib
    rw [retag_eval, retag_eval] at heval
    have hsd_eq : (sd.observe (front z)).2 = (sd.observe (front anchor)).2 := by
      rw [← toOwnedDAG_eval sd hsd_one, ← toOwnedDAG_eval sd hsd_one, heval]
    have hd_eq : (d.observe z).2 = (d.observe anchor).2 := by
      rw [← (extraction d).2.2 z, ← (extraction d).2.2 anchor]
      exact hsd_eq
    rw [decide_eq_true_eq, hd_eq]
    exact yes anchorRaw hanchor_mem
  obtain ⟨tables, htab_nd, htab_len, htab_acc⟩ :=
    overlapping_affine_tables certPieces anchor hcert_hit
      (fun z => decide (accept (d.observe z).2)) hcert_actual
  have htab_sub : tables ⊆ cat := fun z hz => covers z (of_decide_eq_true (htab_acc z hz))
  have htab_le_cat : tables.length ≤ cat.length := htab_nd.length_le_of_subset htab_sub
  have hpow_le_cat : 2 ^ (N + (certPieces.map IsolationSuffixCertificate.Piece.order).sum -
      (certPieces.map IsolationSuffixCertificate.Piece.width).sum) ≤
      cat.length := Nat.le_trans htab_len htab_le_cat
  have hcat_pos : 0 < cat.length :=
    Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hpow_le_cat
  have hexp_le_H : N + (certPieces.map IsolationSuffixCertificate.Piece.order).sum -
      (certPieces.map IsolationSuffixCertificate.Piece.width).sum ≤ H :=
    Nat.le_trans ((Nat.le_log2 (by omega)).mpr hpow_le_cat) cap
  have hwidth_eq : (certPieces.map IsolationSuffixCertificate.Piece.width).sum =
      (obsList.map PieceObs.width).sum := by
    simp only [certPieces, obsList, suffixObsList, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro idx _
    exact (Classical.choose_spec (hpiece_exists idx)).1
  have hdiff_eq : (obsList.map (fun P =>
        P.width - isolationDegree (pieceFiber P empBases (P.recVal anchorRaw)) (P.basisVal anchorRaw))).sum +
      (certPieces.map IsolationSuffixCertificate.Piece.order).sum =
      (certPieces.map IsolationSuffixCertificate.Piece.width).sum := by
    rw [hwidth_eq]
    simp only [certPieces, obsList, suffixObsList, List.map_map, Function.comp_def]
    have haux : ∀ (idxs : List (Fin ps.length)),
        (idxs.map (fun idx => (mkObs idx).width -
          isolationDegree (pieceFiber (mkObs idx) empBases ((mkObs idx).recVal anchorRaw))
            ((mkObs idx).basisVal anchorRaw))).sum +
        (idxs.map (fun idx => (Classical.choose (hpiece_exists idx)).order)).sum =
        (idxs.map (fun idx => (mkObs idx).width)).sum := by
      intro idxs
      induction idxs with
      | nil => simp
      | cons idx idxs ih =>
        have ho := (Classical.choose_spec (hpiece_exists idx)).2.1
        have hle := isolationDegree_le (pieceFiber (mkObs idx) empBases ((mkObs idx).recVal anchorRaw))
          ((mkObs idx).basisVal anchorRaw)
        simp only [List.map_cons, List.sum_cons, ho] at ih ⊢
        omega
    exact haux (List.finRange ps.length)
  omega

private theorem map_eq_finRange {α β : Type} (xs : List α) (f : α → β) :
    xs.map f = (List.finRange xs.length).map (fun idx => f xs[idx]) := by
  apply List.ext_getElem <;> simp

private theorem list_sum_mono {α : Type} (ls : List α) (f g : α → Nat)
    (hfg : ∀ i ∈ ls, f i ≤ g i) : (ls.map f).sum ≤ (ls.map g).sum := by
  induction ls with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (hfg x (.head _)) (ih (fun y hy => hfg y (.tail _ hy)))

/-- Generic physical overlapping-certificate suffix lower bound over any
nonempty `K`-wise unbiased base population `basePop`. -/
theorem physical_suffix_isolation_bound_of_pop
    {n K den N H m j p q : Nat}
    (basePop : List (Assignment (2 ^ n))) (hpop_pos : 0 < basePop.length)
    (hlaw : KwiseUnbiased K basePop)
    (hm : 2 ≤ m) (hj : 0 < j) (_hq : 0 < q) (hlog : 2 ^ p ≤ 7 ^ q)
    (hden : 2 * j * 2 ^ (4 * m - 4) ≤ den)
    (hK : 4 * m - 4 ≤ K)
    (empBases : List (Assignment (2 ^ n))) (hpos : 0 < empBases.length)
    (close : ∀ pins : List (Fin (2 ^ n) × Bool), pins.length ≤ K →
      EmpiricalThinning.Close 1 den basePop empBases (matchesPins pins))
    (embed : Fin N → Fin (2 ^ n)) (inject : Function.Injective embed)
    (d : CutSchedule N) (one : GroupForest.selectors d = 1) (tr : SameRawNormalization.Trimmed d)
    (accept : List Bool → Prop)
    (yes : ∀ x ∈ empBases, accept (d.observe (fun i => x (embed i))).2)
    (cat : List (Assignment N)) (covers : ∀ x, accept (d.observe x).2 → x ∈ cat)
    (cap : cat.length.log2 ≤ H) :
    let u := PinMatchingAudit.gates (suffix d)
    let k := (interface d).length
    p * N ≤ 2 * q * u + p * H + q * (2 * (k / m) + 3 + ((k / m + 1) / j + 1)) := by
  let sd := suffix d
  let k := (interface d).length
  let fs : Fin k → Form N := AffinePrimaryLabels.labels d
  have hsd_one : GroupForest.selectors sd = 1 := by
    have hlen : ∀ {w : Nat} (c : CutSchedule w) (x : Assignment w), (c.observe x).2.length = GroupForest.selectors c := by
      intro w c x
      induction c with
      | outputs => simp [CutSchedule.observe, GroupForest.selectors]
      | gate _ _ _ cut _ ih => cases cut <;> exact ih _
    let x0 : Assignment N := fun _ => false
    have heq := (extraction d).2.2 x0
    rw [← hlen sd (fun i => (interface d)[i].eval x0), heq, hlen d x0, one]
  let od0 : OwnedDAG Unit k := toOwnedDAG sd hsd_one
  have hlive : SuffixPrimaryPartition.liveGates od0 :=
    toOwnedDAG_liveGates sd hsd_one (suffix_trimmed d tr)
  have huses : ∀ i : Fin k, 0 < SuffixPrimaryPartition.uses od0 i := by
    intro i
    rw [toOwnedDAG_uses sd hsd_one i]
    exact live_interface d tr i
  let ps := piecesAt m (fun _ => true) (SuffixPrimaryPartition.tree od0)
  obtain ⟨hps_len, hmass_cap, hmass_sum, hk_le, hW_le, hrec_sum⟩ :=
    physical_bound_all m hm od0 hlive huses
  let localBasis (idx : Fin ps.length) : List (Fin k) :=
    AffinePrimaryLabels.select fs (ownedInputs k ps[idx])
  have hlb_sub (idx : Fin ps.length) : (localBasis idx).Sublist (ownedInputs k ps[idx]) :=
    (AffinePrimaryLabels.select_spec fs (ownedInputs k ps[idx])).1
  have hlb_nd (idx : Fin ps.length) : (localBasis idx).Nodup :=
    (hlb_sub idx).nodup (ownedInputs_nodup k ps[idx])
  have hlb_len_le_mass (idx : Fin ps.length) :
      (localBasis idx).length ≤ SuffixPrimaryPartition.mass (fun _ => true) ps[idx] := by
    rw [← ownedInputs_length_le_mass m od0 hlive huses idx]
    exact (hlb_sub idx).length_le
  have hlb_len_cap (idx : Fin ps.length) : (localBasis idx).length ≤ 2 * m - 2 :=
    Nat.le_trans (hlb_len_le_mass idx) (hmass_cap ps[idx] (List.getElem_mem idx.isLt))
  have hlb_onto (idx : Fin ps.length) (target : Assignment (localBasis idx).length) :
      ∃ z : Assignment N, ∀ t : Fin (localBasis idx).length, (fs (localBasis idx)[t]).eval z = target t := by
    let fullTarget := writePattern (localBasis idx) target (fun _ => false)
    obtain ⟨z, hz⟩ := (AffinePrimaryLabels.select_spec fs (ownedInputs k ps[idx])).2.1 fullTarget
    exact ⟨z, fun t => (hz _ (List.getElem_mem t.isLt)).trans
      (writePattern_get (localBasis idx) (hlb_nd idx) target _ t)⟩
  let obsList := suffixObsList embed od0 ps fs localBasis empBases.length j
  obtain ⟨anchorRaw, hanchor_mem, h7bound⟩ :=
    suffix_obs_aggregate_of_pop basePop hpop_pos hlaw hj hden hK empBases hpos close embed inject od0 ps fs localBasis
      hlb_nd hlb_len_cap hlb_onto
  have hN_le :=
    suffix_cert_from_anchor (m := m) (j := j) empBases embed d tr hsd_one accept yes cat covers cap
      anchorRaw hanchor_mem
  have hp_gap := log_combine hlog h7bound
  have hW_obs_le : (obsList.map PieceObs.width).sum ≤ k := by
    rw [← hmass_sum, map_eq_finRange ps]
    simp only [obsList, suffixObsList, pieceObsOf, List.map_map, Function.comp_def]
    exact list_sum_mono _ _ _ (fun idx _ => hlb_len_le_mass idx)
  have hB_obs_eq : (obsList.map PieceObs.bits).sum =
      (ps.map (fun p => (SuffixPrimaryPartition.record (fun _ => true)
        (SuffixPrimaryPartition.selector od0 Fin.val :: SuffixPrimaryPartition.needed ps) p).length)).sum := by
    rw [map_eq_finRange ps]
    simp only [obsList, suffixObsList, pieceObsOf, List.map_map, Function.comp_def]
  have hlen_obs : obsList.length = ps.length := by simp [obsList, suffixObsList]
  have hdiv_le : obsList.length / j ≤ (k / m + 1) / j := by
    rw [hlen_obs]
    exact Nat.div_le_div_right hps_len
  have h2u_bound : 2 * (obsList.map PieceObs.width).sum + (obsList.map PieceObs.bits).sum +
      (obsList.length / j + 1) ≤
      2 * PinMatchingAudit.gates sd + (2 * (k / m) + 3 + ((k / m + 1) / j + 1)) := by
    have hsize_eq : SuffixPrimaryPartition.size od0 = PinMatchingAudit.gates sd :=
      toOwnedDAG_size sd hsd_one
    have hrec_sum' : (ps.map (fun p => (SuffixPrimaryPartition.record (fun _ => true)
        (SuffixPrimaryPartition.selector od0 Fin.val :: SuffixPrimaryPartition.needed ps) p).length)).sum ≤
        2 * (SuffixPrimaryPartition.needed ps).length + 1 := hrec_sum
    have hW_le' : (SuffixPrimaryPartition.needed ps).length ≤
        PinMatchingAudit.gates sd + 1 - k + k / m := hsize_eq ▸ hW_le
    have hk_le' : k ≤ PinMatchingAudit.gates sd + 1 := hsize_eq ▸ hk_le
    rw [hB_obs_eq]
    omega
  have hp_N : p * N ≤ p * H + p * (obsList.map (fun P =>
      P.width - isolationDegree (pieceFiber P empBases (P.recVal anchorRaw)) (P.basisVal anchorRaw))).sum := by
    have hN_le' : N ≤ H + (obsList.map (fun P =>
        P.width - isolationDegree (pieceFiber P empBases (P.recVal anchorRaw)) (P.basisVal anchorRaw))).sum := hN_le
    have := Nat.mul_le_mul_left p hN_le'
    rwa [Nat.mul_add] at this
  have hp_gap' : p * (obsList.map (fun P =>
      P.width - isolationDegree (pieceFiber P empBases (P.recVal anchorRaw)) (P.basisVal anchorRaw))).sum ≤
      q * (2 * (obsList.map PieceObs.width).sum + (obsList.map PieceObs.bits).sum + (obsList.length / j + 1)) := hp_gap
  have hq_step : q * (2 * (obsList.map PieceObs.width).sum + (obsList.map PieceObs.bits).sum + (obsList.length / j + 1)) ≤
      2 * q * PinMatchingAudit.gates sd + q * (2 * (k / m) + 3 + ((k / m + 1) / j + 1)) := by
    have h1 := Nat.mul_le_mul_left q h2u_bound
    rw [Nat.mul_add q (2 * PinMatchingAudit.gates sd)] at h1
    have hq_assoc : q * (2 * PinMatchingAudit.gates sd) = 2 * q * PinMatchingAudit.gates sd := by ac_rfl
    rwa [hq_assoc] at h1
  change p * N ≤ 2 * q * PinMatchingAudit.gates sd + p * H + q * (2 * (k / m) + 3 + ((k / m + 1) / j + 1))
  omega

/-- End-to-end physical overlapping-certificate suffix lower bound:
for any trimmed single-selector `d : CutSchedule N`, any `m ≥ 2`, `j > 0`,
and any rational `p / q ≤ log₂ 7` (i.e. `2^p ≤ 7^q`),
`p * N ≤ 2 * q * u + p * H + q * (2 * (k / m) + 3 + ((k / m + 1) / j + 1))`. -/
theorem physical_suffix_isolation_bound
    {n bOrder K den N H m j p q : Nat}
    (hm : 2 ≤ m) (hj : 0 < j) (hq : 0 < q) (hlog : 2 ^ p ≤ 7 ^ q)
    (hden : 2 * j * 2 ^ (4 * m - 4) ≤ den)
    (hK : 4 * m - 4 ≤ K) (hOrder : 4 * m - 4 ≤ 2 ^ bOrder)
    (empBases : List (Assignment (2 ^ n))) (hpos : 0 < empBases.length)
    (close : ∀ pins : List (Fin (2 ^ n) × Bool), pins.length ≤ K →
      EmpiricalThinning.Close 1 den (ParametricSampler.baseBits n bOrder) empBases (matchesPins pins))
    (embed : Fin N → Fin (2 ^ n)) (inject : Function.Injective embed)
    (d : CutSchedule N) (one : GroupForest.selectors d = 1) (tr : SameRawNormalization.Trimmed d)
    (accept : List Bool → Prop)
    (yes : ∀ x ∈ empBases, accept (d.observe (fun i => x (embed i))).2)
    (cat : List (Assignment N)) (covers : ∀ x, accept (d.observe x).2 → x ∈ cat)
    (cap : cat.length.log2 ≤ H) :
    let u := PinMatchingAudit.gates (suffix d)
    let k := (interface d).length
    p * N ≤ 2 * q * u + p * H + q * (2 * (k / m) + 3 + ((k / m + 1) / j + 1)) :=
  physical_suffix_isolation_bound_of_pop (K := 4 * m - 4)
    (ParametricSampler.baseBits n bOrder) (ParametricSampler.nonempty n bOrder 0).1
    (fun ps nd len => ParametricSampler.base_law n bOrder ps nd (Nat.le_trans len hOrder))
    hm hj hq hlog hden (Nat.le_refl _) empBases hpos
    (fun ps len => close ps (Nat.le_trans len hK)) embed inject d one tr accept yes cat covers cap

end PnpResearch.IsolationEntropy
