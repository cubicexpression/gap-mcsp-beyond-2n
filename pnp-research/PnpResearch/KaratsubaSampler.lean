import PnpResearch.TrinomialField
import PnpResearch.ConjunctionSampler

/-!
# Karatsuba `GF(2^{2 * 3^r})` exact `K`-wise uniform sampler in `O(K * n^{log₂ 3})` gates

Embeds `{0, 1}^n` into the explicit cyclotomic trinomial field `GF(2^m)` with
`m = 2 * 3^r ∈ [n, 3n)` via `P_r(X) = X^m + X^{m/2} + 1` (`TrinomialField.lean`).
We prove:
1. `sampler n K` is exact `K`-wise uniform (`KwiseUnbiased K (sampler n K)`),
   using explicit Lagrange interpolation and subset-XOR invariance of `xorFamily`.
2. Every truth table in `sampler n K` has a concrete De Morgan DAG `Circuit n`
   of size at most `karatsubaBudget n K = 53 * K * 3^(padLog n) + 2`, built via
   recursive Karatsuba multiplication and top-down trinomial reduction.
3. Exact pure-`Nat` domination lemmas (zero floats):
   - `(3^(padLog n))^5 ≤ (6 * n)^8` (from `3^5 = 243 ≤ 256 = 2^8`),
   - for every fixed `K, A, B`, eventually `karatsubaBudget n K + A * n + B ≤ s`
     whenever `n^5 ≤ s^3` (i.e. `s ≥ ⌈n^{5/3}⌉`) or `n^7 ≤ s^4` (i.e. `s ≥ ⌈n^{7/4}⌉`),
   - for all `n ≥ 1, K ≥ 1`, `karatsubaBudget n K ≤ 1910 * K * (n + 1)^2`
     (discharging `SharingLadderAudit.QuadraticAddressSampler`).
-/

namespace PnpResearch.KaratsubaSampler

open TrinomialField

/-! ### Section 1: Rank & power-of-two padding parameters -/

private def rankForAux : Nat → Nat → Nat → Nat
  | 0, _, r => r
  | fuel + 1, n, r => if n ≤ 2 * 3 ^ r then r else rankForAux fuel n (r + 1)

/-- Smallest `r` such that `2 * 3^r ≥ n`. -/
def rankFor (n : Nat) : Nat := rankForAux n n 0

theorem rankFor_ge (n : Nat) : n ≤ 2 * 3 ^ rankFor n := by
  have haux : ∀ fuel r, n ≤ 2 * 3 ^ (r + fuel) → n ≤ 2 * 3 ^ rankForAux fuel n r := by
    intro fuel
    induction fuel with
    | zero => intro r h; simpa [rankForAux] using h
    | succ fuel ih =>
      intro r h
      unfold rankForAux
      by_cases hle : n ≤ 2 * 3 ^ r
      · rw [ite_eq_left hle]; exact hle
      · rw [ite_eq_right hle]
        apply ih (r + 1)
        have : r + 1 + fuel = r + (fuel + 1) := by omega
        rw [this]; exact h
  apply haux n 0
  rw [Nat.zero_add]
  have hpow : ∀ k, k ≤ 2 * 3 ^ k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ]
      have hpos : 0 < 3 ^ k := Nat.pow_pos (by decide)
      omega
  exact hpow n

theorem rankFor_lt {n : Nat} (hn : 0 < n) : 2 * 3 ^ rankFor n < 3 * n := by
  have haux : ∀ fuel r, (r = 0 ∨ 2 * 3 ^ (r - 1) < n) → 2 * 3 ^ rankForAux fuel n r < 3 * n := by
    intro fuel
    induction fuel with
    | zero =>
      intro r hr
      simp only [rankForAux]
      rcases hr with rfl | hlt
      · simp; omega
      · cases r with
        | zero => simp at hlt; omega
        | succ r' =>
          simp only [Nat.add_sub_cancel] at hlt
          rw [Nat.pow_succ]; omega
    | succ fuel ih =>
      intro r hr
      unfold rankForAux
      by_cases hle : n ≤ 2 * 3 ^ r
      · rw [ite_eq_left hle]
        rcases hr with rfl | hlt
        · simp; omega
        · cases r with
          | zero => simp at hlt; omega
          | succ r' =>
            simp only [Nat.add_sub_cancel] at hlt
            rw [Nat.pow_succ]; omega
      · rw [ite_eq_right hle]
        exact ih (r + 1) (.inr (by simpa using Nat.lt_of_not_ge hle))
  exact haux n 0 (.inl rfl)

def fieldDeg (n : Nat) : Nat := trinomialDeg (rankFor n)

theorem n_le_fieldDeg (n : Nat) : n ≤ fieldDeg n := rankFor_ge n

theorem fieldDeg_lt_three_mul {n : Nat} (hn : 0 < n) : fieldDeg n < 3 * n := rankFor_lt hn

private def padLogAux : Nat → Nat → Nat → Nat
  | 0, _, k => k
  | fuel + 1, m, k => if m ≤ 2 ^ k then k else padLogAux fuel m (k + 1)

/-- Smallest `k` such that `2^k ≥ fieldDeg n`. -/
def padLog (n : Nat) : Nat := padLogAux (fieldDeg n) (fieldDeg n) 0

theorem fieldDeg_le_two_pow_padLog (n : Nat) : fieldDeg n ≤ 2 ^ padLog n := by
  have haux : ∀ fuel m k, m ≤ 2 ^ (k + fuel) → m ≤ 2 ^ padLogAux fuel m k := by
    intro fuel
    induction fuel with
    | zero => intro m k h; simpa [padLogAux] using h
    | succ fuel ih =>
      intro m k h
      unfold padLogAux
      by_cases hle : m ≤ 2 ^ k
      · rw [ite_eq_left hle]; exact hle
      · rw [ite_eq_right hle]
        apply ih m (k + 1)
        have : k + 1 + fuel = k + (fuel + 1) := by omega
        rw [this]; exact h
  apply haux (fieldDeg n) (fieldDeg n) 0
  rw [Nat.zero_add]
  exact Nat.le_of_lt Nat.lt_two_pow_self

theorem two_pow_padLog_lt {n : Nat} (hn : 0 < n) : 2 ^ padLog n < 6 * n := by
  have haux : ∀ fuel m k, 0 < m → (k = 0 ∨ 2 ^ (k - 1) < m) → 2 ^ padLogAux fuel m k < 2 * m := by
    intro fuel
    induction fuel with
    | zero =>
      intro m k hm hk
      simp only [padLogAux]
      rcases hk with rfl | hlt
      · simp; omega
      · cases k with
        | zero => simp at hlt; omega
        | succ k' =>
          simp only [Nat.add_sub_cancel] at hlt
          rw [Nat.pow_succ]; omega
    | succ fuel ih =>
      intro m k hm hk
      unfold padLogAux
      by_cases hle : m ≤ 2 ^ k
      · rw [ite_eq_left hle]
        rcases hk with rfl | hlt
        · simp; omega
        · cases k with
          | zero => simp at hlt; omega
          | succ k' =>
            simp only [Nat.add_sub_cancel] at hlt
            rw [Nat.pow_succ]; omega
      · rw [ite_eq_right hle]
        exact ih m (k + 1) hm (.inr (by simpa using Nat.lt_of_not_ge hle))
  have hm_pos : 0 < fieldDeg n := by have := n_le_fieldDeg n; omega
  have h1 : 2 ^ padLog n < 2 * fieldDeg n := haux (fieldDeg n) (fieldDeg n) 0 hm_pos (.inl rfl)
  have h2 := fieldDeg_lt_three_mul hn
  omega

/-! ### Section 2: Basis columns, `sampler n K`, and exact `K`-wise uniformity -/

def basisCol (r n j l : Nat) : Assignment (2 ^ n) :=
  fun i => (mulMod (trinomial r) (2 ^ l) (powMod (trinomial r) i.val j)).testBit 0

def polyCols (n K : Nat) : List (Assignment (2 ^ n)) :=
  let r := rankFor n
  let m := fieldDeg n
  (List.range K).flatMap fun j => (List.range m).map fun l => basisCol r n j l

def sampler (n K : Nat) : List (Assignment (2 ^ n)) :=
  ConjunctionSampler.xorFamily (polyCols n K)

theorem sampler_length_pos (n K : Nat) : 0 < (sampler n K).length := by
  have pos {w : Nat} (cs : List (Assignment w)) : 0 < (ConjunctionSampler.xorFamily cs).length := by
    induction cs with
    | nil => exact Nat.zero_lt_succ _
    | cons c cs ih =>
      simp only [ConjunctionSampler.xorFamily, List.length_append, List.length_map]
      omega
  exact pos _

private def shift {w : Nat} (c x : Assignment w) : Assignment w := fun i => x i ^^ c i

private def xorCols {w : Nat} : List (Assignment w) → Assignment w
  | [] => fun _ => false
  | c :: cs => fun i => c i ^^ xorCols cs i

private theorem xorFamily_perm_single {w : Nat} (cs : List (Assignment w)) (c : Assignment w)
    (h : c ∈ cs) : ((ConjunctionSampler.xorFamily cs).map (shift c)).Perm
      (ConjunctionSampler.xorFamily cs) := by
  induction cs with
  | nil => simp at h
  | cons a cs ih =>
    change ((ConjunctionSampler.xorFamily cs ++
      (ConjunctionSampler.xorFamily cs).map (shift a)).map (shift c)).Perm
      (ConjunctionSampler.xorFamily cs ++ (ConjunctionSampler.xorFamily cs).map (shift a))
    rw [List.map_append, List.map_map]
    rcases List.mem_cons.mp h with rfl | hm
    · have twice : shift c ∘ shift c = id := by
        funext x i; simp [shift]
      rw [twice, List.map_id]
      exact List.perm_append_comm
    · have swap : shift c ∘ shift a = shift a ∘ shift c := by
        funext x i; simp only [shift, Function.comp_def]
        cases x i <;> cases a i <;> cases c i <;> rfl
      rw [swap, ← List.map_map]
      exact (ih hm).append ((ih hm).map (shift a))

private theorem xorFamily_perm_subset {w : Nat} (cs us : List (Assignment w))
    (hsub : ∀ u ∈ us, u ∈ cs) :
    ((ConjunctionSampler.xorFamily cs).map (shift (xorCols us))).Perm
      (ConjunctionSampler.xorFamily cs) := by
  induction us with
  | nil =>
    have hid : shift (xorCols ([] : List (Assignment w))) = id := by
      funext x i; simp [shift, xorCols]
    rw [hid, List.map_id]
  | cons u us ih =>
    have hcomp : shift (xorCols (u :: us)) = shift u ∘ shift (xorCols us) := by
      funext x i
      simp only [shift, xorCols, Function.comp_def]
      cases x i <;> cases u i <;> cases xorCols us i <;> rfl
    rw [hcomp, ← List.map_map]
    have h1 := (ih (fun v hv => hsub v (.tail _ hv))).map (shift u)
    have h2 := xorFamily_perm_single cs u (hsub u (.head _))
    exact h1.trans h2

private theorem pins_perm {w : Nat} {ps qs : List (Fin w × Bool)} (hp : ps.Perm qs) :
    matchesPins ps = matchesPins qs := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [matchesPins, List.all_eq_true]
  exact ⟨fun h p mem => h p (hp.mem_iff.mpr mem), fun h p mem => h p (hp.mem_iff.mp mem)⟩

private theorem half_count_subset {w : Nat} (cs us : List (Assignment w))
    (hsub : ∀ u ∈ us, u ∈ cs)
    (p : Fin w × Bool) (ps : List (Fin w × Bool))
    (head : xorCols us p.1 = true) (silent : ∀ q ∈ ps, xorCols us q.1 = false) :
    (ConjunctionSampler.xorFamily cs).countP (matchesPins (p :: ps)) * 2 =
      (ConjunctionSampler.xorFamily cs).countP (matchesPins ps) := by
  let c := xorCols us
  let alt := (p.1, !p.2)
  have invariant (x : Assignment w) : matchesPins ps (shift c x) = matchesPins ps x := by
    apply Bool.eq_iff_iff.mpr
    simp only [matchesPins, List.all_eq_true]
    exact ⟨fun h q hm => by simpa [shift, c, silent q hm] using h q hm,
      fun h q hm => by simpa [shift, c, silent q hm] using h q hm⟩
  have complement : matchesPins (p :: ps) ∘ shift c = matchesPins (alt :: ps) := by
    funext x
    change (((x p.1 ^^ c p.1) == p.2) && matchesPins ps (shift c x)) =
      ((x p.1 == !p.2) && matchesPins ps x)
    rw [invariant, show c p.1 = true from head]
    cases x p.1 <;> cases p.2 <;> simp
  have same := (xorFamily_perm_subset cs us hsub).countP_eq (matchesPins (p :: ps))
  rw [List.countP_map, complement] at same
  have split := List.countP_eq_countP_filter_add (ConjunctionSampler.xorFamily cs)
    (matchesPins ps) (fun x => x p.1 == p.2)
  rw [List.countP_filter, List.countP_filter] at split
  have plus : (fun x : Assignment w => matchesPins ps x && (x p.1 == p.2)) = matchesPins (p :: ps) := by
    funext x; exact Bool.and_comm ..
  have minus : (fun x : Assignment w => matchesPins ps x && !(x p.1 == p.2)) = matchesPins (alt :: ps) := by
    funext x
    change _ = ((x p.1 == !p.2) && matchesPins ps x)
    cases x p.1 <;> cases p.2 <;> simp
  rw [plus, minus, same] at split
  omega

private def activeTermCols (r n j a : Nat) : Nat → List (Assignment (2 ^ n))
  | 0 => []
  | l + 1 =>
      if a.testBit l then basisCol r n j l :: activeTermCols r n j a l
      else activeTermCols r n j a l

private theorem activeTermCols_subset (r n j a m : Nat) (hj : j < K) (hr : r = rankFor n) (hm : m = fieldDeg n) :
    ∀ u ∈ activeTermCols r n j a m, u ∈ polyCols n K := by
  have haux : ∀ k, k ≤ m → ∀ u ∈ activeTermCols r n j a k, u ∈ polyCols n K := by
    intro k hk
    induction k with
    | zero => intro u hu; simp [activeTermCols] at hu
    | succ k ih =>
      intro u hu
      simp only [activeTermCols] at hu
      by_cases hb : a.testBit k
      · rw [ite_eq_left hb] at hu
        rcases List.mem_cons.mp hu with rfl | htail
        · subst hr; subst hm
          exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
            List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩⟩
        · exact ih (by omega) u htail
      · rw [ite_eq_right hb] at hu
        exact ih (by omega) u hu
  exact haux m (Nat.le_refl m)

private theorem xorCols_activeTermCols (r n j a m : Nat) (i : Fin (2 ^ n)) :
    xorCols (activeTermCols r n j a m) i = (xorBasisMulAux r a (powMod (trinomial r) i.val j) m).testBit 0 := by
  induction m with
  | zero => simp [activeTermCols, xorCols, xorBasisMulAux]
  | succ l ih =>
    simp only [activeTermCols, xorBasisMulAux, Nat.testBit_xor]
    cases a.testBit l
    · simp [ih]
    · simp only [↓reduceIte, xorCols, ih, basisCol]
      exact Bool.xor_comm ..

private def activePolyCols (r n m : Nat) : Nat → List Nat → List (Assignment (2 ^ n))
  | _, [] => []
  | j, a :: rest => activeTermCols r n j a m ++ activePolyCols r n m (j + 1) rest

private theorem xorCols_append {w : Nat} (xs ys : List (Assignment w)) (i : Fin w) :
    xorCols (xs ++ ys) i = (xorCols xs i ^^ xorCols ys i) := by
  induction xs with
  | nil => simp [xorCols]
  | cons x xs ih =>
    simp only [List.cons_append, xorCols, ih]
    cases x i <;> cases xorCols xs i <;> cases xorCols ys i <;> rfl

private theorem xorCols_activePolyCols (r n m : Nat) (j : Nat) (cs : List Nat)
    (hlt : ∀ c ∈ cs, c < 2 ^ m) (i : Fin (2 ^ n)) :
    xorCols (activePolyCols r n m j cs) i = (evalPolySumAux r i.val j cs).testBit 0 := by
  induction cs generalizing j with
  | nil => simp [activePolyCols, xorCols, evalPolySumAux]
  | cons a rest ih =>
    simp only [activePolyCols, evalPolySumAux, xorCols_append, Nat.testBit_xor,
      xorCols_activeTermCols]
    rw [ih (j + 1) (fun c hc => hlt c (.tail _ hc)),
      ← mulMod_eq_xorBasisMul r a (powMod (trinomial r) i.val j) m (hlt a (.head _))]

private theorem activePolyCols_subset (n K : Nat) (j : Nat) (cs : List Nat) (hbound : j + cs.length ≤ K) :
    ∀ u ∈ activePolyCols (rankFor n) n (fieldDeg n) j cs, u ∈ polyCols n K := by
  induction cs generalizing j with
  | nil => intro u hu; simp [activePolyCols] at hu
  | cons a rest ih =>
    intro u hu
    simp only [activePolyCols, List.mem_append] at hu
    rcases hu with h1 | h2
    · exact activeTermCols_subset (rankFor n) n j a (fieldDeg n) (by simp at hbound; omega) rfl rfl u h1
    · exact ih (j + 1) (by simp at hbound; omega) u h2

/-- Main uniformity theorem: `sampler n K` is exact `K`-wise uniform on `{0, 1}^{2^n}`. -/
theorem sampler_kwise (n K : Nat) : KwiseUnbiased K (sampler n K) := by
  suffices aux : ∀ fuel (ps : List (Fin (2 ^ n) × Bool)), ps.length ≤ fuel →
      (ps.map Prod.fst).Nodup → ps.length ≤ K →
      (sampler n K).countP (matchesPins ps) * 2 ^ ps.length = (sampler n K).length by
    exact fun ps nd hl => aux ps.length ps (Nat.le_refl _) nd hl
  intro fuel
  induction fuel with
  | zero =>
    intro ps len _ _
    have eq := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    simp [eq, matchesPins]
  | succ fuel ih =>
    intro ps len nd bound
    cases ps with
    | nil => simp [matchesPins]
    | cons p rest =>
      obtain ⟨hfresh, hrestNd⟩ := List.nodup_cons.mp nd
      have hearlier := ih rest (by simp at len; omega) hrestNd (by simp at bound; omega)
      let r := rankFor n
      let m := fieldDeg n
      have hnm : n ≤ m := n_le_fieldDeg n
      have hp_lt : p.1.val < 2 ^ m :=
        Nat.lt_of_lt_of_le p.1.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) hnm)
      let zs : List Nat := rest.map (fun q => q.1.val)
      have hzs : ∀ u ∈ zs, u < 2 ^ (2 * 3 ^ r) ∧ u ≠ p.1.val := by
        intro u hu
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
        refine ⟨Nat.lt_of_lt_of_le q.1.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) hnm), ?_⟩
        intro heq
        have hqeq : q.1 = p.1 := Fin.ext heq
        exact hfresh (hqeq ▸ List.mem_map_of_mem hq)
      obtain ⟨cs, hcs_len, hcs_lt, hhit, hzero⟩ := exists_lagrange_isolating r p.1.val hp_lt zs hzs
      let us := activePolyCols r n m 0 cs
      have hsub : ∀ u ∈ us, u ∈ polyCols n K :=
        activePolyCols_subset n K 0 cs (by simp [zs] at hcs_len; simp at bound; omega)
      have heval (i : Fin (2 ^ n)) : xorCols us i = (evalPolyGF r cs i.val).testBit 0 := by
        rw [evalPolyGF_eq_sum]
        exact xorCols_activePolyCols r n m 0 cs hcs_lt i
      have hhead : xorCols us p.1 = true := by
        rw [heval p.1, hhit]; rfl
      have hsilent : ∀ q ∈ rest, xorCols us q.1 = false := by
        intro q hq
        rw [heval q.1, hzero q.1.val (List.mem_map_of_mem hq)]; rfl
      have hhalf := half_count_subset (polyCols n K) us hsub p rest hhead hsilent
      change (sampler n K).countP (matchesPins (p :: rest)) * 2 =
        (sampler n K).countP (matchesPins rest) at hhalf
      rw [List.length_cons, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm, hhalf, hearlier]

/-! ### Section 3: Forward-indexed DAG compiler into `PnpResearch.Circuit n` -/

inductive Op where
  | const : Bool → Op
  | neg : Nat → Op
  | conj : Nat → Nat → Op
  | disj : Nat → Nat → Op

private def Op.wf (bound : Nat) : Op → Prop
  | .const _ => True
  | .neg i => i < bound
  | .conj i j => i < bound ∧ j < bound
  | .disj i j => i < bound ∧ j < bound

private def Op.eval (env : Nat → Bool) : Op → Bool
  | .const b => b
  | .neg i => !(env i)
  | .conj i j => env i && env j
  | .disj i j => env i || env j

/-- Forward-indexed DAG on `n` Boolean inputs: `ops[t]` writes wire `n + t`
and reads only wires `< n + t`. Appending ops never invalidates prior wire IDs. -/
private def evalOps (n : Nat) (x : Assignment n) : List Op → Nat → Bool
  | [], w => if h : w < n then x ⟨w, h⟩ else false
  | op :: revOps, w =>
      let prev := evalOps n x revOps
      if w = n + revOps.length then op.eval prev else prev w

private def opsWf (n : Nat) : List Op → Prop
  | [] => True
  | op :: revOps => op.wf (n + revOps.length) ∧ opsWf n revOps

private theorem evalOps_cons_lt {n : Nat} (x : Assignment n) (op : Op) (revOps : List Op)
    {w : Nat} (hw : w < n + revOps.length) :
    evalOps n x (op :: revOps) w = evalOps n x revOps w := by
  simp only [evalOps]
  have hne : w ≠ n + revOps.length := by omega
  rw [ite_eq_right hne]

private theorem evalOps_cons_self {n : Nat} (x : Assignment n) (op : Op) (revOps : List Op) :
    evalOps n x (op :: revOps) (n + revOps.length) = op.eval (evalOps n x revOps) := by
  simp [evalOps]

private theorem evalOps_input {n : Nat} (x : Assignment n) (revOps : List Op) (i : Fin n) :
    evalOps n x revOps i.val = x i := by
  induction revOps with
  | nil => simp [evalOps, i.isLt]
  | cons op revOps ih =>
    rw [evalOps_cons_lt x op revOps (by omega), ih]

/-- Bijection from forward wire `w < n + t` to `Circuit (n + t)` index:
inputs `w < n` live at `t + w`; gate `n + k` (`0 ≤ k < t`) lives at `t - 1 - k`. -/
private def toCircIdx (n t w : Nat) (hw : w < n + t) : Fin (n + t) :=
  if h : w < n then ⟨t + w, by omega⟩
  else ⟨n + t - 1 - w, by omega⟩

private def opToGate (n t : Nat) (op : Op) (hwf : op.wf (n + t)) : Gate (n + t) :=
  match op, hwf with
  | .const b, _ => .const b
  | .neg i, hi => .neg (toCircIdx n t i hi)
  | .conj i j, ⟨hi, hj⟩ => .conj (toCircIdx n t i hi) (toCircIdx n t j hj)
  | .disj i j, ⟨hi, hj⟩ => .disj (toCircIdx n t i hi) (toCircIdx n t j hj)

/-- Compile a reverse-chronological DAG `revOps` and continuation `Circuit (n + revOps.length)`
into `Circuit n` with exact size `revOps.length + cont.size`. -/
private def compileAux (n : Nat) : (revOps : List Op) → opsWf n revOps →
    Circuit (n + revOps.length) → Circuit n
  | [], _, cont => cont
  | op :: revOps, ⟨hop, hrest⟩, cont =>
      compileAux n revOps hrest (.gate (opToGate n revOps.length op hop) cont)

private theorem compileAux_size (n : Nat) (revOps : List Op) (hwf : opsWf n revOps)
    (cont : Circuit (n + revOps.length)) :
    (compileAux n revOps hwf cont).size = revOps.length + cont.size := by
  induction revOps with
  | nil => simp [compileAux]
  | cons op revOps ih =>
    obtain ⟨hop, hrest⟩ := hwf
    simp only [compileAux, ih hrest, Circuit.size, List.length_cons]
    omega

private theorem compileAux_eval (n : Nat) (revOps : List Op) (hwf : opsWf n revOps)
    (cont : Circuit (n + revOps.length)) (x : Assignment n) :
    (compileAux n revOps hwf cont).eval x =
      cont.eval (fun idx =>
        if idx.val < revOps.length then
          evalOps n x revOps (n + revOps.length - 1 - idx.val)
        else
          evalOps n x revOps (idx.val - revOps.length)) := by
  induction revOps with
  | nil =>
    simp only [compileAux, List.length_nil]
    congr 1
    funext idx
    have hnot : ¬ (idx.val < 0) := by omega
    rw [ite_eq_right hnot, Nat.sub_zero]
    exact (evalOps_input x [] idx).symm
  | cons op revOps ih =>
    obtain ⟨hop, hrest⟩ := hwf
    simp only [compileAux]
    rw [ih hrest (.gate (opToGate n revOps.length op hop) cont)]
    simp only [Circuit.eval]
    let envPrev : Assignment (n + revOps.length) := fun idx =>
      if idx.val < revOps.length then
        evalOps n x revOps (n + revOps.length - 1 - idx.val)
      else
        evalOps n x revOps (idx.val - revOps.length)
    have hlookup : ∀ w (hw : w < n + revOps.length),
        envPrev (toCircIdx n revOps.length w hw) = evalOps n x revOps w := by
      intro w hw
      dsimp only [envPrev, toCircIdx]
      by_cases hwn : w < n
      · rw [dite_eq_left hwn]
        have hge : ¬ (revOps.length + w < revOps.length) := by omega
        rw [ite_eq_right hge]
        exact congrArg (evalOps n x revOps) (by simp)
      · rw [dite_eq_right hwn]
        have hlt : n + revOps.length - 1 - w < revOps.length := by omega
        rw [ite_eq_left hlt]
        exact congrArg (evalOps n x revOps) (by simp; omega)
    have hgate : (opToGate n revOps.length op hop).eval envPrev = op.eval (evalOps n x revOps) := by
      cases op with
      | const b => rfl
      | neg i =>
        simp only [opToGate, Gate.eval, Op.eval, hlookup i hop]
      | conj i j =>
        simp only [opToGate, Gate.eval, Op.eval, hlookup i hop.1, hlookup j hop.2]
      | disj i j =>
        simp only [opToGate, Gate.eval, Op.eval, hlookup i hop.1, hlookup j hop.2]
    congr 1
    funext idx
    refine Fin.cases ?_ (fun j => ?_) idx
    · simp only [extend, Fin.cases_zero, List.length_cons]
      have h0lt : (0 : Fin (n + revOps.length + 1)).val < revOps.length + 1 := Nat.zero_lt_succ _
      rw [ite_eq_left h0lt]
      have hidx : n + (revOps.length + 1) - 1 - (0 : Fin (n + revOps.length + 1)).val = n + revOps.length := by
        simp
      rw [hidx, evalOps_cons_self, hgate]
    · simp only [extend, Fin.cases_succ, List.length_cons]
      change envPrev j = _
      dsimp only [envPrev]
      by_cases hj : j.val < revOps.length
      · have hj1 : j.succ.val < revOps.length + 1 := by simp; omega
        rw [ite_eq_left hj, ite_eq_left hj1]
        have hidx : n + (revOps.length + 1) - 1 - j.succ.val = n + revOps.length - 1 - j.val := by
          simp; omega
        rw [hidx, evalOps_cons_lt x op revOps (by omega)]
      · have hj1 : ¬ (j.succ.val < revOps.length + 1) := by simp; omega
        rw [ite_eq_right hj, ite_eq_right hj1]
        have hidx : j.succ.val - (revOps.length + 1) = j.val - revOps.length := by simp
        rw [hidx, evalOps_cons_lt x op revOps (by omega)]

private theorem hasCircuitSize_of_dag {n : Nat} (revOps : List Op) (hwf : opsWf n revOps)
    (out : Nat) (hout : out < n + revOps.length) (f : BoolFunction n)
    (heval : ∀ x, evalOps n x revOps out = f x) :
    HasCircuitSize f revOps.length := by
  let c := compileAux n revOps hwf (.output (toCircIdx n revOps.length out hout))
  refine ⟨c, ?_, ?_⟩
  · simp [c, compileAux_size, Circuit.size]
  · intro x
    simp only [c, compileAux_eval, Circuit.eval, toCircIdx]
    rw [← heval x]
    by_cases h : out < n
    · rw [dite_eq_left h]
      have hnot : ¬ (revOps.length + out < revOps.length) := by omega
      rw [ite_eq_right hnot]
      exact congrArg (evalOps n x revOps) (by simp)
    · rw [dite_eq_right h]
      have hlt : n + revOps.length - 1 - out < revOps.length := by omega
      rw [ite_eq_left hlt]
      exact congrArg (evalOps n x revOps) (by simp; omega)

/-! ### Section 4: Karatsuba multiplication & trinomial reduction DAGs -/

/-- State of the DAG builder: `ops` in reverse-chronological order, plus a proof
that `ops` is well-formed. -/
private structure DagState (n : Nat) where
  ops : List Op
  wf : opsWf n ops

private def DagState.nextWire {n : Nat} (s : DagState n) : Nat := n + s.ops.length

private def DagState.val {n : Nat} (s : DagState n) (x : Assignment n) (w : Nat) : Bool :=
  evalOps n x s.ops w

private def DagState.Extends {n : Nat} (s₁ s₂ : DagState n) : Prop :=
  s₁.ops.length ≤ s₂.ops.length ∧ ∀ x w, w < s₁.nextWire → s₂.val x w = s₁.val x w

private theorem DagState.Extends.refl {n : Nat} (s : DagState n) : s.Extends s :=
  ⟨Nat.le_refl _, fun _ _ _ => rfl⟩

private theorem DagState.Extends.trans {n : Nat} {s₁ s₂ s₃ : DagState n}
    (h12 : s₁.Extends s₂) (h23 : s₂.Extends s₃) : s₁.Extends s₃ :=
  ⟨Nat.le_trans h12.1 h23.1, fun x w hw =>
    (h23.2 x w (by have := h12.1; dsimp [DagState.nextWire] at hw ⊢; omega)).trans (h12.2 x w hw)⟩

private def DagState.push {n : Nat} (s : DagState n) (op : Op) (hop : op.wf s.nextWire) :
    DagState n × Nat :=
  (⟨op :: s.ops, ⟨hop, s.wf⟩⟩, s.nextWire)

private theorem DagState.push_spec {n : Nat} (s : DagState n) (op : Op) (hop : op.wf s.nextWire) :
    let (s', w) := s.push op hop
    s'.ops.length = s.ops.length + 1 ∧
    w < s'.nextWire ∧
    s.Extends s' ∧
    ∀ x, s'.val x w = op.eval (s.val x) := by
  refine ⟨rfl, ?_, ⟨Nat.le_succ _, fun x u hu => evalOps_cons_lt x op s.ops hu⟩,
    fun x => evalOps_cons_self x op s.ops⟩
  simp [DagState.nextWire]

/-- Polynomial value represented by a list of wires (little-endian: `vs[i]` is coeff of `X^i`). -/
private def vecPoly {n : Nat} (s : DagState n) (x : Assignment n) : List Nat → Nat
  | [] => 0
  | w :: ws => (if s.val x w then 1 else 0) + 2 * vecPoly s x ws

private theorem vecPoly_testBit {n : Nat} (s : DagState n) (x : Assignment n) (vs : List Nat) (i : Nat) :
    (vecPoly s x vs).testBit i = if h : i < vs.length then s.val x vs[i] else false := by
  induction vs generalizing i with
  | nil => simp [vecPoly]
  | cons w ws ih =>
    simp only [vecPoly]
    cases i with
    | zero =>
      simp only [Nat.testBit_zero, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
      cases s.val x w <;> simp
    | succ i =>
      have hdiv : ((if s.val x w then 1 else 0) + 2 * vecPoly s x ws) / 2 = vecPoly s x ws := by
        cases s.val x w
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; omega
        · simp only [↓reduceIte]; omega
      rw [Nat.testBit_succ, hdiv, ih i]
      simp only [List.length_cons]
      by_cases hi : i < ws.length
      · have hi1 : i + 1 < ws.length + 1 := by omega
        simp [hi, hi1]
      · have hi1 : ¬ (i + 1 < ws.length + 1) := by omega
        simp [hi, hi1]

private theorem vecPoly_lt {n : Nat} (s : DagState n) (x : Assignment n) (vs : List Nat) :
    vecPoly s x vs < 2 ^ vs.length := by
  apply lt_two_pow_of_testBit
  intro i hi
  rw [vecPoly_testBit]
  have hnot : ¬ (i < vs.length) := by omega
  rw [dite_eq_right hnot]

private theorem vecPoly_extends {n : Nat} {s₁ s₂ : DagState n} (hext : s₁.Extends s₂)
    (vs : List Nat) (hvs : ∀ w ∈ vs, w < s₁.nextWire) (x : Assignment n) :
    vecPoly s₂ x vs = vecPoly s₁ x vs := by
  induction vs with
  | nil => rfl
  | cons w ws ih =>
    simp only [vecPoly, hext.2 x w (hvs w (.head _)), ih (fun u hu => hvs u (.tail _ hu))]

private theorem vecPoly_append {n : Nat} (s : DagState n) (x : Assignment n) (as bs : List Nat) :
    vecPoly s x (as ++ bs) = vecPoly s x as ^^^ (vecPoly s x bs <<< as.length) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [vecPoly_testBit, Nat.testBit_xor, vecPoly_testBit, testBit_shiftLeft_nat, vecPoly_testBit]
  by_cases hi : i < as.length
  · have htot : i < (as ++ bs).length := by simp; omega
    have hnot : ¬ (as.length ≤ i) := by omega
    rw [dite_eq_left htot, dite_eq_left hi, decide_eq_false hnot, List.getElem_append_left hi]
    simp
  · have hge : as.length ≤ i := by omega
    rw [dite_eq_right hi, decide_eq_true hge]
    by_cases htot : i < (as ++ bs).length
    · have hb : i - as.length < bs.length := by simp at htot; omega
      rw [dite_eq_left htot, dite_eq_left hb, List.getElem_append_right hge]
      simp
    · have hb : ¬ (i - as.length < bs.length) := by simp at htot; omega
      rw [dite_eq_right htot, dite_eq_right hb]
      simp

/-- Exact Karatsuba gate count recurrence: `T(0) = 1`, `T(k+1) = 3 * T(k) + 32 * 2^k`. -/
private def karatsubaCost : Nat → Nat
  | 0 => 1
  | k + 1 => 3 * karatsubaCost k + 32 * 2 ^ k

private theorem karatsubaCost_exact (k : Nat) : karatsubaCost k + 32 * 2 ^ k = 33 * 3 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [karatsubaCost, Nat.pow_succ]
    omega

private theorem karatsubaCost_le (k : Nat) : karatsubaCost k ≤ 33 * 3 ^ k := by
  have := karatsubaCost_exact k; omega

private theorem exists_addConst {n : Nat} (s : DagState n) (b : Bool) :
    ∃ (s' : DagState n) (w : Nat),
      s'.ops.length = s.ops.length + 1 ∧
      w < s'.nextWire ∧
      s.Extends s' ∧
      ∀ x, s'.val x w = b := by
  have h := s.push_spec (.const b) trivial
  exact ⟨(s.push (.const b) trivial).1, (s.push (.const b) trivial).2, h⟩

private theorem exists_addAnd {n : Nat} (s : DagState n) (u v : Nat)
    (hu : u < s.nextWire) (hv : v < s.nextWire) :
    ∃ (s' : DagState n) (w : Nat),
      s'.ops.length = s.ops.length + 1 ∧
      w < s'.nextWire ∧
      s.Extends s' ∧
      ∀ x, s'.val x w = (s.val x u && s.val x v) := by
  have h := s.push_spec (.conj u v) ⟨hu, hv⟩
  exact ⟨(s.push (.conj u v) ⟨hu, hv⟩).1, (s.push (.conj u v) ⟨hu, hv⟩).2, h⟩

private theorem exists_addOr {n : Nat} (s : DagState n) (u v : Nat)
    (hu : u < s.nextWire) (hv : v < s.nextWire) :
    ∃ (s' : DagState n) (w : Nat),
      s'.ops.length = s.ops.length + 1 ∧
      w < s'.nextWire ∧
      s.Extends s' ∧
      ∀ x, s'.val x w = (s.val x u || s.val x v) := by
  have h := s.push_spec (.disj u v) ⟨hu, hv⟩
  exact ⟨(s.push (.disj u v) ⟨hu, hv⟩).1, (s.push (.disj u v) ⟨hu, hv⟩).2, h⟩

private theorem exists_addNot {n : Nat} (s : DagState n) (u : Nat)
    (hu : u < s.nextWire) :
    ∃ (s' : DagState n) (w : Nat),
      s'.ops.length = s.ops.length + 1 ∧
      w < s'.nextWire ∧
      s.Extends s' ∧
      ∀ x, s'.val x w = !(s.val x u) := by
  have h := s.push_spec (.neg u) hu
  exact ⟨(s.push (.neg u) hu).1, (s.push (.neg u) hu).2, h⟩

private theorem exists_addXor {n : Nat} (s : DagState n) (u v : Nat)
    (hu : u < s.nextWire) (hv : v < s.nextWire) :
    ∃ (s' : DagState n) (w : Nat),
      s'.ops.length = s.ops.length + 4 ∧
      w < s'.nextWire ∧
      s.Extends s' ∧
      ∀ x, s'.val x w = (s.val x u ^^ s.val x v) := by
  obtain ⟨s1, wOr, h1sz, h1wf, h1ext, h1val⟩ := exists_addOr s u v hu hv
  have hu1 : u < s1.nextWire := by dsimp [DagState.nextWire] at hu ⊢; omega
  have hv1 : v < s1.nextWire := by dsimp [DagState.nextWire] at hv ⊢; omega
  obtain ⟨s2, wAnd, h2sz, h2wf, h2ext, h2val⟩ := exists_addAnd s1 u v hu1 hv1
  obtain ⟨s3, wNot, h3sz, h3wf, h3ext, h3val⟩ := exists_addNot s2 wAnd h2wf
  have hor3 : wOr < s3.nextWire := by dsimp [DagState.nextWire] at h1wf ⊢; omega
  obtain ⟨s4, wOut, h4sz, h4wf, h4ext, h4val⟩ := exists_addAnd s3 wNot wOr h3wf hor3
  refine ⟨s4, wOut, by omega, h4wf, h1ext.trans (h2ext.trans (h3ext.trans h4ext)), ?_⟩
  intro x
  rw [h4val x, h3val x, h2val x, h3ext.2 x wOr (by dsimp [DagState.nextWire] at h1wf ⊢; omega),
    h2ext.2 x wOr h1wf, h1val x, h1ext.2 x u hu, h1ext.2 x v hv]
  cases s.val x u <;> cases s.val x v <;> rfl

private theorem exists_vecXor {n : Nat} (s : DagState n) (as bs : List Nat)
    (hlen : as.length = bs.length)
    (has : ∀ w ∈ as, w < s.nextWire) (hbs : ∀ w ∈ bs, w < s.nextWire) :
    ∃ (s' : DagState n) (cs : List Nat),
      s'.ops.length = s.ops.length + 4 * as.length ∧
      cs.length = as.length ∧
      (∀ w ∈ cs, w < s'.nextWire) ∧
      s.Extends s' ∧
      ∀ x, vecPoly s' x cs = vecPoly s x as ^^^ vecPoly s x bs := by
  induction as generalizing s bs with
  | nil =>
    cases bs with
    | nil => exact ⟨s, [], by simp, rfl, by simp, DagState.Extends.refl s, fun _ => by simp [vecPoly]⟩
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      obtain ⟨s1, w, h1sz, h1wf, h1ext, h1val⟩ := exists_addXor s a b (has a (.head _)) (hbs b (.head _))
      have has' : ∀ u ∈ as, u < s1.nextWire := fun u hu => by
        have := has u (.tail _ hu); dsimp [DagState.nextWire] at this ⊢; omega
      have hbs' : ∀ u ∈ bs, u < s1.nextWire := fun u hu => by
        have := hbs u (.tail _ hu); dsimp [DagState.nextWire] at this ⊢; omega
      obtain ⟨s2, cs, h2sz, h2len, h2wf, h2ext, h2ev⟩ := ih s1 bs (by simp at hlen; omega) has' hbs'
      refine ⟨s2, w :: cs, by simp only [List.length_cons]; omega, by simp [h2len], ?_,
        h1ext.trans h2ext, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | htail
        · have := h2ext.1; dsimp [DagState.nextWire] at h1wf ⊢; omega
        · exact h2wf u htail
      · intro x
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_xor, vecPoly_testBit, vecPoly_testBit, vecPoly_testBit]
        cases i with
        | zero =>
          simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
          rw [h2ext.2 x w h1wf, h1val x]
        | succ i =>
          have hsub := congrArg (fun v => v.testBit i) (h2ev x)
          rw [Nat.testBit_xor, vecPoly_testBit, vecPoly_testBit, vecPoly_testBit] at hsub
          simp only [List.length_cons]
          by_cases hi : i < as.length
          · have hi1 : i + 1 < cs.length + 1 := by omega
            have hia : i + 1 < as.length + 1 := by omega
            have hib : i + 1 < bs.length + 1 := by simp at hlen; omega
            have hic : i < cs.length := by omega
            have hib0 : i < bs.length := by simp at hlen; omega
            simp only [hi1, hia, hib, ↓reduceDIte, List.getElem_cons_succ]
            simp only [hic, hi, hib0, ↓reduceDIte] at hsub
            rw [hsub, h1ext.2 x as[i] (has _ (.tail _ (List.getElem_mem hi))),
              h1ext.2 x bs[i] (hbs _ (.tail _ (List.getElem_mem hib0)))]
          · have hi1 : ¬ (i + 1 < cs.length + 1) := by omega
            have hia : ¬ (i + 1 < as.length + 1) := by omega
            have hib : ¬ (i + 1 < bs.length + 1) := by simp at hlen; omega
            simp [hi1, hia, hib]

private theorem clMul_karatsuba_id (h a0 a1 b0 b1 : Nat) :
    let A := a0 ^^^ (a1 <<< h)
    let B := b0 ^^^ (b1 <<< h)
    let P0 := clMul a0 b0
    let P1 := clMul a1 b1
    let P2 := clMul (a0 ^^^ a1) (b0 ^^^ b1)
    let M := P2 ^^^ P0 ^^^ P1
    clMul A B = P0 ^^^ (M <<< h) ^^^ (P1 <<< (2 * h)) := by
  intro A B P0 P1 P2 M
  have hshiftA : a1 <<< h = clMul a1 (2 ^ h) := (clMul_two_pow_right a1 h).symm
  have hshiftB : b1 <<< h = clMul b1 (2 ^ h) := (clMul_two_pow_right b1 h).symm
  have hM : M = clMul a0 b1 ^^^ clMul a1 b0 := by
    dsimp [M, P2, P0, P1]
    rw [clMul_xor_left, clMul_xor_right, clMul_xor_right]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor]
    cases (clMul a0 b0).testBit i <;> cases (clMul a0 b1).testBit i <;>
      cases (clMul a1 b0).testBit i <;> cases (clMul a1 b1).testBit i <;> rfl
  have hAB : clMul A B = clMul a0 b0 ^^^ (clMul a0 b1 <<< h) ^^^
      (clMul a1 b0 <<< h) ^^^ (clMul a1 b1 <<< (2 * h)) := by
    dsimp [A, B]
    rw [hshiftA, hshiftB, clMul_xor_left, clMul_xor_right, clMul_xor_right]
    have ht1 : clMul a0 (clMul b1 (2 ^ h)) = clMul a0 b1 <<< h := by
      rw [← clMul_assoc, clMul_two_pow_right]
    have ht2 : clMul (clMul a1 (2 ^ h)) b0 = clMul a1 b0 <<< h := by
      rw [clMul_assoc, clMul_comm (2 ^ h) b0, ← clMul_assoc, clMul_two_pow_right]
    have ht3 : clMul (clMul a1 (2 ^ h)) (clMul b1 (2 ^ h)) = clMul a1 b1 <<< (2 * h) := by
      rw [clMul_assoc, ← clMul_assoc (2 ^ h) b1 (2 ^ h), clMul_comm (2 ^ h) b1,
        clMul_assoc b1 (2 ^ h) (2 ^ h), ← clMul_assoc a1 b1 _]
      have hpow2 : clMul (2 ^ h) (2 ^ h) = 2 ^ (2 * h) := by
        rw [clMul_two_pow_left, Nat.shiftLeft_eq, ← Nat.pow_add]
        congr 1; omega
      rw [hpow2, clMul_two_pow_right]
    rw [ht1, ht2, ht3]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor]
    cases (clMul a0 b0).testBit i <;> cases (clMul a0 b1 <<< h).testBit i <;>
      cases (clMul a1 b0 <<< h).testBit i <;> cases (clMul a1 b1 <<< (2 * h)).testBit i <;> rfl
  rw [hAB, hM]
  dsimp [P0, P1]
  have hxor_shift : (clMul a0 b1 ^^^ clMul a1 b0) <<< h =
      (clMul a0 b1 <<< h) ^^^ (clMul a1 b0 <<< h) := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor, testBit_shiftLeft_nat]
    by_cases hi : h ≤ i <;> simp [hi]
  rw [hxor_shift]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases (clMul a0 b0).testBit i <;> cases (clMul a0 b1 <<< h).testBit i <;>
    cases (clMul a1 b0 <<< h).testBit i <;> cases (clMul a1 b1 <<< (2 * h)).testBit i <;> rfl

private theorem karatsuba_step_assemble {n : Nat} (s : DagState n) (h : Nat)
    (p0 p1 p2 : List Nat) (hp0 : p0.length = 2 * h) (hp1 : p1.length = 2 * h) (hp2 : p2.length = 2 * h)
    (hp0_wf : ∀ w ∈ p0, w < s.nextWire) (hp1_wf : ∀ w ∈ p1, w < s.nextWire)
    (hp2_wf : ∀ w ∈ p2, w < s.nextWire) :
    ∃ (s' : DagState n) (out : List Nat),
      s'.ops.length = s.ops.length + 24 * h ∧
      out.length = 4 * h ∧
      (∀ w ∈ out, w < s'.nextWire) ∧
      s.Extends s' ∧
      ∀ x, vecPoly s' x out =
        vecPoly s x p0 ^^^ ((vecPoly s x p2 ^^^ vecPoly s x p0 ^^^ vecPoly s x p1) <<< h) ^^^
        (vecPoly s x p1 <<< (2 * h)) := by
  have hwf_up : ∀ {sa sb : DagState n} {vs : List Nat}, sa.Extends sb →
      (∀ w ∈ vs, w < sa.nextWire) → (∀ w ∈ vs, w < sb.nextWire) := fun he hvs w hw => by
    have hw1 := hvs w hw; have he1 := he.1; dsimp [DagState.nextWire] at hw1 ⊢; omega
  obtain ⟨s1, m0, hs1_sz, hm0_len, hm0_wf, hext1, hm0_ev⟩ :=
    exists_vecXor s p2 p0 (by omega) hp2_wf hp0_wf
  obtain ⟨s2, mv, hs2_sz, hmv_len, hmv_wf, hext2, hmv_ev⟩ :=
    exists_vecXor s1 m0 p1 (by omega) hm0_wf (hwf_up hext1 hp1_wf)
  have hext02 : s.Extends s2 := hext1.trans hext2
  let p0Lo := p0.take h
  let p0Hi := p0.drop h
  let p1Lo := p1.take h
  let p1Hi := p1.drop h
  let mLo := mv.take h
  let mHi := mv.drop h
  have hp0Lo_len : p0Lo.length = h := by simp [p0Lo, hp0]; omega
  have hp0Hi_len : p0Hi.length = h := by simp [p0Hi, hp0]; omega
  have hp1Lo_len : p1Lo.length = h := by simp [p1Lo, hp1]; omega
  have hp1Hi_len : p1Hi.length = h := by simp [p1Hi, hp1]; omega
  have hmLo_len : mLo.length = h := by simp [mLo, hmv_len, hm0_len, hp2]; omega
  have hmHi_len : mHi.length = h := by simp [mHi, hmv_len, hm0_len, hp2]; omega
  have hp0Hi_wf : ∀ w ∈ p0Hi, w < s2.nextWire :=
    fun w hw => hwf_up hext02 hp0_wf w (List.mem_of_mem_drop hw)
  have hmLo_wf : ∀ w ∈ mLo, w < s2.nextWire :=
    fun w hw => hmv_wf w (List.mem_of_mem_take hw)
  obtain ⟨s3, mid1, hs3_sz, hmid1_len, hmid1_wf, hext3, hmid1_ev⟩ :=
    exists_vecXor s2 p0Hi mLo (by omega) hp0Hi_wf hmLo_wf
  have hp1Lo_wf : ∀ w ∈ p1Lo, w < s3.nextWire :=
    fun w hw => hwf_up (hext02.trans hext3) hp1_wf w (List.mem_of_mem_take hw)
  have hmHi_wf : ∀ w ∈ mHi, w < s3.nextWire :=
    fun w hw => hwf_up hext3 hmv_wf w (List.mem_of_mem_drop hw)
  obtain ⟨s4, mid2, hs4_sz, hmid2_len, hmid2_wf, hext4, hmid2_ev⟩ :=
    exists_vecXor s3 p1Lo mHi (by omega) hp1Lo_wf hmHi_wf
  have hext24 : s2.Extends s4 := hext3.trans hext4
  have hext04 : s.Extends s4 := hext02.trans hext24
  let out := p0Lo ++ mid1 ++ mid2 ++ p1Hi
  refine ⟨s4, out, ?_, ?_, ?_, hext04, ?_⟩
  · rw [hs4_sz, hs3_sz, hs2_sz, hs1_sz, hp1Lo_len, hp0Hi_len, hm0_len, hp2]; omega
  · simp only [out, List.length_append, hp0Lo_len, hmid1_len, hmid2_len, hp1Hi_len, hp0Hi_len, hp1Lo_len]
    omega
  · intro w hw
    simp only [out, List.mem_append] at hw
    rcases hw with ((hw | hw) | hw) | hw
    · exact hwf_up hext04 hp0_wf w (List.mem_of_mem_take hw)
    · exact hwf_up hext4 hmid1_wf w hw
    · exact hmid2_wf w hw
    · exact hwf_up hext04 hp1_wf w (List.mem_of_mem_drop hw)
  · intro x
    have hvp_mv : vecPoly s2 x mv = vecPoly s x p2 ^^^ vecPoly s x p0 ^^^ vecPoly s x p1 := by
      rw [hmv_ev x, hm0_ev x, vecPoly_extends hext1 p1 hp1_wf x]
    have hp0_eq : vecPoly s x p0 = vecPoly s4 x p0Lo ^^^ (vecPoly s4 x p0Hi <<< h) := by
      calc vecPoly s x p0 = vecPoly s4 x p0 := (vecPoly_extends hext04 p0 hp0_wf x).symm
        _ = vecPoly s4 x (p0Lo ++ p0Hi) := congrArg (vecPoly s4 x) (List.take_append_drop h p0).symm
        _ = vecPoly s4 x p0Lo ^^^ (vecPoly s4 x p0Hi <<< h) := by rw [vecPoly_append, hp0Lo_len]
    have hp1_eq : vecPoly s x p1 = vecPoly s4 x p1Lo ^^^ (vecPoly s4 x p1Hi <<< h) := by
      calc vecPoly s x p1 = vecPoly s4 x p1 := (vecPoly_extends hext04 p1 hp1_wf x).symm
        _ = vecPoly s4 x (p1Lo ++ p1Hi) := congrArg (vecPoly s4 x) (List.take_append_drop h p1).symm
        _ = vecPoly s4 x p1Lo ^^^ (vecPoly s4 x p1Hi <<< h) := by rw [vecPoly_append, hp1Lo_len]
    have hmv_eq : vecPoly s2 x mv = vecPoly s4 x mLo ^^^ (vecPoly s4 x mHi <<< h) := by
      calc vecPoly s2 x mv = vecPoly s4 x mv := (vecPoly_extends hext24 mv hmv_wf x).symm
        _ = vecPoly s4 x (mLo ++ mHi) := congrArg (vecPoly s4 x) (List.take_append_drop h mv).symm
        _ = vecPoly s4 x mLo ^^^ (vecPoly s4 x mHi <<< h) := by rw [vecPoly_append, hmLo_len]
    have hmid1_val : vecPoly s4 x mid1 = vecPoly s4 x p0Hi ^^^ vecPoly s4 x mLo := by
      rw [vecPoly_extends hext4 mid1 hmid1_wf x, hmid1_ev x,
        vecPoly_extends hext24 p0Hi hp0Hi_wf x, vecPoly_extends hext24 mLo hmLo_wf x]
    have hmid2_val : vecPoly s4 x mid2 = vecPoly s4 x p1Lo ^^^ vecPoly s4 x mHi := by
      rw [hmid2_ev x, vecPoly_extends hext4 p1Lo hp1Lo_wf x, vecPoly_extends hext4 mHi hmHi_wf x]
    have hxor_sh : ∀ u v t : Nat, (u ^^^ v) <<< t = (u <<< t) ^^^ (v <<< t) := by
      intro u v t; apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_xor, testBit_shiftLeft_nat]
      by_cases ht : t ≤ i <;> simp [ht]
    have hsh_sh : ∀ u a b : Nat, (u <<< a) <<< b = u <<< (a + b) := by
      intro u a b; simp only [Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_assoc]
    rw [← hvp_mv]
    dsimp only [out]
    rw [vecPoly_append, vecPoly_append, vecPoly_append]
    simp only [List.length_append, hp0Lo_len, hmid1_len, hmid2_len, hp0Hi_len, hp1Lo_len]
    rw [hmid1_val, hmid2_val, hp0_eq, hp1_eq, hmv_eq]
    rw [hxor_sh, hxor_sh, hxor_sh, hxor_sh, hsh_sh, hsh_sh]
    rw [show h + h = 2 * h by omega, show h + 2 * h = 3 * h by omega,
      show 2 * h + h = 3 * h by omega]
    ac_rfl

/-- Recursive Karatsuba carryless multiplier on `2^k`-bit wire vectors using
exactly `karatsubaCost k ≤ 25 * 3^k` De Morgan gates. -/
private theorem exists_karatsubaMul {n : Nat} : ∀ (k : Nat) (s : DagState n) (z0 : Nat),
    z0 < s.nextWire → (∀ x, s.val x z0 = false) →
    ∀ (as bs : List Nat), as.length = 2 ^ k → bs.length = 2 ^ k →
    (∀ w ∈ as, w < s.nextWire) → (∀ w ∈ bs, w < s.nextWire) →
    ∃ (s' : DagState n) (cs : List Nat),
      s'.ops.length = s.ops.length + karatsubaCost k ∧
      cs.length = 2 ^ (k + 1) ∧
      (∀ w ∈ cs, w < s'.nextWire) ∧
      s.Extends s' ∧
      ∀ x, vecPoly s' x cs = clMul (vecPoly s x as) (vecPoly s x bs) := by
  intro k
  induction k with
  | zero =>
    intro s z0 hz0 hz0_val as bs has hbs hwas hwbs
    match as, bs, has, hbs with
    | [a], [b], _, _ =>
      obtain ⟨s1, w, hlen, hwf, hext, hval⟩ := exists_addAnd s a b (hwas a (.head _)) (hwbs b (.head _))
      refine ⟨s1, [w, z0], hlen, rfl, ?_, hext, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | htail
        · exact hwf
        · simp only [List.mem_singleton] at htail
          subst htail
          dsimp [DagState.nextWire] at hz0 ⊢; omega
      · intro x
        simp only [vecPoly, hval x, hext.2 x z0 hz0, hz0_val x, Bool.false_eq_true, ↓reduceIte]
        cases s.val x a <;> cases s.val x b <;> decide
  | succ k ih =>
    intro s z0 hz0 hz0_val as bs has hbs hwas hwbs
    let h := 2 ^ k
    let a0 := as.take h
    let a1 := as.drop h
    let b0 := bs.take h
    let b1 := bs.drop h
    have ha_split : as = a0 ++ a1 := (List.take_append_drop h as).symm
    have hb_split : bs = b0 ++ b1 := (List.take_append_drop h bs).symm
    have h2k : 2 ^ (k + 1) = 2 * h := by rw [Nat.pow_succ]; dsimp [h]; omega
    have ha0_len : a0.length = h := by simp [a0, has, h2k]; omega
    have ha1_len : a1.length = h := by simp [a1, has, h2k]; omega
    have hb0_len : b0.length = h := by simp [b0, hbs, h2k]; omega
    have hb1_len : b1.length = h := by simp [b1, hbs, h2k]; omega
    have ha0_wf : ∀ w ∈ a0, w < s.nextWire := fun w hw => hwas w (List.mem_of_mem_take hw)
    have ha1_wf : ∀ w ∈ a1, w < s.nextWire := fun w hw => hwas w (List.mem_of_mem_drop hw)
    have hb0_wf : ∀ w ∈ b0, w < s.nextWire := fun w hw => hwbs w (List.mem_of_mem_take hw)
    have hb1_wf : ∀ w ∈ b1, w < s.nextWire := fun w hw => hwbs w (List.mem_of_mem_drop hw)
    have hwf_up : ∀ {sa sb : DagState n} {vs : List Nat}, sa.Extends sb →
        (∀ w ∈ vs, w < sa.nextWire) → (∀ w ∈ vs, w < sb.nextWire) := fun he hvs w hw => by
      have hw1 := hvs w hw; have he1 := he.1; dsimp [DagState.nextWire] at hw1 ⊢; omega
    obtain ⟨s1, sa, hs1_sz, hsa_len, hsa_wf, hext1, hsa_ev⟩ :=
      exists_vecXor s a0 a1 (by omega) ha0_wf ha1_wf
    obtain ⟨s2, sb, hs2_sz, hsb_len, hsb_wf, hext2, hsb_ev⟩ :=
      exists_vecXor s1 b0 b1 (by omega) (hwf_up hext1 hb0_wf) (hwf_up hext1 hb1_wf)
    have hext02 : s.Extends s2 := hext1.trans hext2
    obtain ⟨s3, p0, hs3_sz, hp0_len, hp0_wf, hext3, hp0_ev⟩ :=
      ih s2 z0 (by have := hext02.1; dsimp [DagState.nextWire] at hz0 ⊢; omega)
        (fun x => (hext02.2 x z0 hz0).trans (hz0_val x))
        a0 b0 ha0_len hb0_len (hwf_up hext02 ha0_wf) (hwf_up hext02 hb0_wf)
    have hext03 : s.Extends s3 := hext02.trans hext3
    obtain ⟨s4, p1, hs4_sz, hp1_len, hp1_wf, hext4, hp1_ev⟩ :=
      ih s3 z0 (by have := hext03.1; dsimp [DagState.nextWire] at hz0 ⊢; omega)
        (fun x => (hext03.2 x z0 hz0).trans (hz0_val x))
        a1 b1 ha1_len hb1_len (hwf_up hext03 ha1_wf) (hwf_up hext03 hb1_wf)
    have hext04 : s.Extends s4 := hext03.trans hext4
    have hext14 : s1.Extends s4 := hext2.trans (hext3.trans hext4)
    have hext24 : s2.Extends s4 := hext3.trans hext4
    obtain ⟨s5, p2, hs5_sz, hp2_len, hp2_wf, hext5, hp2_ev⟩ :=
      ih s4 z0 (by have := hext04.1; dsimp [DagState.nextWire] at hz0 ⊢; omega)
        (fun x => (hext04.2 x z0 hz0).trans (hz0_val x))
        sa sb (by omega) (by omega) (hwf_up hext14 hsa_wf) (hwf_up hext24 hsb_wf)
    have hext35 : s3.Extends s5 := hext4.trans hext5
    obtain ⟨s6, out, hs6_sz, hout_len, hout_wf, hext6, hout_ev⟩ :=
      karatsuba_step_assemble s5 h p0 p1 p2 (hp0_len.trans h2k) (hp1_len.trans h2k) (hp2_len.trans h2k)
        (hwf_up hext35 hp0_wf) (hwf_up hext5 hp1_wf) hp2_wf
    refine ⟨s6, out, ?_, ?_, hout_wf, hext04.trans (hext5.trans hext6), ?_⟩
    · rw [hs6_sz, hs5_sz, hs4_sz, hs3_sz, hs2_sz, hs1_sz, ha0_len, hb0_len]
      simp only [karatsubaCost]
      change _ = s.ops.length + (3 * karatsubaCost k + 32 * h)
      omega
    · rw [hout_len, Nat.pow_succ, Nat.pow_succ]; dsimp [h]; omega
    · intro x
      rw [hout_ev x, vecPoly_extends hext35 p0 hp0_wf x, vecPoly_extends hext5 p1 hp1_wf x]
      rw [hp0_ev x, hp1_ev x, hp2_ev x]
      rw [vecPoly_extends hext02 a0 ha0_wf x, vecPoly_extends hext02 b0 hb0_wf x,
        vecPoly_extends hext03 a1 ha1_wf x, vecPoly_extends hext03 b1 hb1_wf x,
        vecPoly_extends hext14 sa hsa_wf x, vecPoly_extends hext24 sb hsb_wf x,
        hsa_ev x, hsb_ev x, vecPoly_extends hext1 b0 hb0_wf x, vecPoly_extends hext1 b1 hb1_wf x]
      have ha_poly : vecPoly s x as = vecPoly s x a0 ^^^ (vecPoly s x a1 <<< h) := by
        calc vecPoly s x as = vecPoly s x (a0 ++ a1) := congrArg (vecPoly s x) ha_split
          _ = vecPoly s x a0 ^^^ (vecPoly s x a1 <<< h) := by rw [vecPoly_append, ha0_len]
      have hb_poly : vecPoly s x bs = vecPoly s x b0 ^^^ (vecPoly s x b1 <<< h) := by
        calc vecPoly s x bs = vecPoly s x (b0 ++ b1) := congrArg (vecPoly s x) hb_split
          _ = vecPoly s x b0 ^^^ (vecPoly s x b1 <<< h) := by rw [vecPoly_append, hb0_len]
      rw [ha_poly, hb_poly, clMul_karatsuba_id]

private theorem mem_of_mem_set {α : Type} {xs : List α} {i : Nat} {v w : α}
    (h : w ∈ xs.set i v) : w = v ∨ w ∈ xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at h
      rcases h with rfl | ht
      · exact .inl rfl
      · exact .inr (.tail _ ht)
    | succ i =>
      simp only [List.set_cons_succ, List.mem_cons] at h
      rcases h with rfl | ht
      · exact .inr (.head _)
      · rcases ih ht with rfl | hm
        · exact .inl rfl
        · exact .inr (.tail _ hm)

/-- Top-down reduction modulo `trinomial r = X^(2*3^r) + X^(3^r) + 1`:
reduces a wire vector of length `L ≥ 2 * 3^r` to length `2 * 3^r` using
`8 * (L - 2 * 3^r)` ops. -/
private theorem exists_trinomialReduce {n : Nat} (r : Nat) :
    ∀ (excess : Nat) (s : DagState n) (cs : List Nat),
      cs.length = 2 * 3 ^ r + excess →
      (∀ w ∈ cs, w < s.nextWire) →
      ∃ (s' : DagState n) (ds : List Nat),
        s'.ops.length = s.ops.length + 8 * excess ∧
        ds.length = 2 * 3 ^ r ∧
        (∀ w ∈ ds, w < s'.nextWire) ∧
        s.Extends s' ∧
        ∀ x, vecPoly s' x ds = polyMod (vecPoly s x cs) (trinomial r) := by
  intro excess
  have hQne := trinomial_ne_zero r
  have hdeg := log2_trinomial r
  have h3pos : 0 < 3 ^ r := Nat.pow_pos (by decide : 0 < 3)
  induction excess with
  | zero =>
    intro s cs hlen hwf
    refine ⟨s, cs, by omega, by omega, hwf, DagState.Extends.refl s, ?_⟩
    intro x
    have hlt : vecPoly s x cs < 2 ^ (trinomial r).log2 := by
      rw [hdeg, ← show cs.length = 2 * 3 ^ r by omega]
      exact vecPoly_lt s x cs
    exact (polyMod_eq_self hQne hlt).symm
  | succ exc ih =>
    intro s cs hlen hwf
    let m := 2 * 3 ^ r
    let h := 3 ^ r
    let topIdx := m + exc
    have htop_lt : topIdx < cs.length := by dsimp [topIdx, m]; omega
    let top := cs[topIdx]
    let pref := cs.take topIdx
    have hpref_len : pref.length = topIdx := by simp [pref, hlen, topIdx, m]
    let idx1 := h + exc
    let idx2 := exc
    have hidx1_lt : idx1 < pref.length := by dsimp [idx1, topIdx, m, h]; omega
    have hidx2_lt : idx2 < pref.length := by dsimp [idx2, topIdx, m]; omega
    have hidx_ne : idx1 ≠ idx2 := by dsimp [idx1, idx2, h]; omega
    have htop_wf : top < s.nextWire := hwf top (List.getElem_mem htop_lt)
    have hp1_wf : pref[idx1] < s.nextWire := hwf _ (List.mem_of_mem_take (List.getElem_mem hidx1_lt))
    have hp2_wf : pref[idx2] < s.nextWire := hwf _ (List.mem_of_mem_take (List.getElem_mem hidx2_lt))
    obtain ⟨s1, w1, hs1_sz, hw1_wf, hext1, hw1_val⟩ := exists_addXor s pref[idx1] top hp1_wf htop_wf
    obtain ⟨s2, w2, hs2_sz, hw2_wf, hext2, hw2_val⟩ :=
      exists_addXor s1 pref[idx2] top
        (by have := hext1.1; dsimp [DagState.nextWire] at hp2_wf ⊢; omega)
        (by have := hext1.1; dsimp [DagState.nextWire] at htop_wf ⊢; omega)
    have hext02 : s.Extends s2 := hext1.trans hext2
    let pref' := (pref.set idx1 w1).set idx2 w2
    have hpref'_len : pref'.length = m + exc := by
      simp [pref', hpref_len, topIdx]
    have hpref'_wf : ∀ w ∈ pref', w < s2.nextWire := by
      intro w hw
      rcases mem_of_mem_set hw with rfl | hw1
      · exact hw2_wf
      · rcases mem_of_mem_set hw1 with rfl | hw0
        · have := hext2.1; dsimp [DagState.nextWire] at hw1_wf ⊢; omega
        · have hw0' := hwf w (List.mem_of_mem_take hw0)
          have := hext02.1; dsimp [DagState.nextWire] at hw0' ⊢; omega
    obtain ⟨s3, ds, hs3_sz, hds_len, hds_wf, hext3, hds_ev⟩ := ih s2 pref' hpref'_len hpref'_wf
    refine ⟨s3, ds, by omega, hds_len, hds_wf, hext02.trans hext3, ?_⟩
    intro x
    rw [hds_ev x]
    have hstep_poly : vecPoly s2 x pref' =
        vecPoly s x cs ^^^ (if s.val x top then trinomial r <<< exc else 0) := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor, vecPoly_testBit, vecPoly_testBit]
      have htri_bit : (if s.val x top then trinomial r <<< exc else 0).testBit i =
          (s.val x top && (decide (topIdx = i) ^^ decide (idx1 = i) ^^ decide (idx2 = i))) := by
        cases ht : s.val x top
        · simp
        · simp only [↓reduceIte, Bool.true_and, testBit_shiftLeft_nat, trinomial_testBit]
          by_cases hge : exc ≤ i
          · simp only [hge, decide_true, Bool.true_and]
            have e1 : (2 * 3 ^ r = i - exc) ↔ (topIdx = i) := by dsimp [topIdx, m]; omega
            have e2 : (3 ^ r = i - exc) ↔ (idx1 = i) := by dsimp [idx1, h]; omega
            have e3 : (0 = i - exc) ↔ (idx2 = i) := by dsimp [idx2]; omega
            simp [e1, e2, e3]
          · have n1 : topIdx ≠ i := by dsimp [topIdx, m]; omega
            have n2 : idx1 ≠ i := by dsimp [idx1, h]; omega
            have n3 : idx2 ≠ i := by dsimp [idx2]; omega
            simp [hge, n1, n2, n3]
      rw [htri_bit]
      by_cases hi : i < topIdx
      · have hi_p : i < pref'.length := by omega
        have hi_c : i < cs.length := by omega
        have hcs_i : cs[i] = pref[i] := by simp [pref]
        simp only [hi_p, hi_c, ↓reduceDIte]
        by_cases he2 : i = idx2
        · subst he2
          have hn1 : topIdx ≠ idx2 := by dsimp [topIdx, idx2, m]; omega
          have hn2 : idx1 ≠ idx2 := hidx_ne
          have hget : pref'[idx2] = w2 := by
            dsimp [pref']
            rw [List.getElem_set_self]
          rw [hget, hw2_val x, hext1.2 x pref[idx2] hp2_wf, hext1.2 x top htop_wf, hcs_i]
          rw [decide_eq_false hn1, decide_eq_false hn2, decide_eq_true rfl]
          cases s.val x top <;> simp [idx2]
        · by_cases he1 : i = idx1
          · subst he1
            have hn1 : topIdx ≠ idx1 := by dsimp [topIdx, idx1, m, h]; omega
            have hn3 : idx2 ≠ idx1 := Ne.symm hidx_ne
            have hget : pref'[idx1] = w1 := by
              dsimp [pref']
              rw [List.getElem_set_ne (Ne.symm he2), List.getElem_set_self]
            rw [hget, hext2.2 x w1 hw1_wf, hw1_val x, hcs_i]
            rw [decide_eq_false hn1, decide_eq_true rfl, decide_eq_false hn3]
            simp
          · have hn1 : topIdx ≠ i := by omega
            have hn2 : idx1 ≠ i := Ne.symm he1
            have hn3 : idx2 ≠ i := Ne.symm he2
            have hi_pref : i < pref.length := by rw [hpref_len]; exact hi
            have hget : pref'[i] = pref[i] := by
              dsimp [pref']
              rw [List.getElem_set_ne (Ne.symm he2), List.getElem_set_ne (Ne.symm he1)]
            rw [hget, hext02.2 x pref[i] (hwf _ (List.mem_of_mem_take (List.getElem_mem hi_pref))), hcs_i]
            rw [decide_eq_false hn1, decide_eq_false hn2, decide_eq_false hn3]
            simp
      · by_cases htop_eq : i = topIdx
        · subst htop_eq
          have hi_p : ¬ (topIdx < pref'.length) := by omega
          have hi_c : topIdx < cs.length := htop_lt
          have hn2 : idx1 ≠ topIdx := by dsimp [topIdx, idx1, m, h]; omega
          have hn3 : idx2 ≠ topIdx := by dsimp [topIdx, idx2, m]; omega
          simp only [hi_p, hi_c, ↓reduceDIte, hn2, hn3, decide_true, decide_false,
            Bool.xor_false, Bool.and_true]
          cases s.val x top <;> rfl
        · have hi_p : ¬ (i < pref'.length) := by omega
          have hi_c : ¬ (i < cs.length) := by omega
          have hn1 : topIdx ≠ i := Ne.symm htop_eq
          have hn2 : idx1 ≠ i := by dsimp [idx1, topIdx, m, h] at *; omega
          have hn3 : idx2 ≠ i := by dsimp [idx2, topIdx, m] at *; omega
          simp [hi_p, hi_c, hn1, hn2, hn3]
    rw [hstep_poly, polyMod_xor _ _ _ hQne]
    cases s.val x top
    · simp [polyMod_zero _ hQne]
    · simp only [↓reduceIte]
      rw [← clMul_two_pow_left exc (trinomial r), polyMod_clMul_self _ _ hQne, Nat.xor_zero]

/-! ### Section 5: Wiring `assignmentIndex`, powers, dot product, and `sampler_hasCircuitSize` -/

private theorem assignmentIndex_testBit {n : Nat} (x : Assignment n) (i : Nat) :
    (assignmentIndex x).val.testBit i =
      if h : i < n then x ⟨n - 1 - i, by omega⟩ else false := by
  induction n generalizing i with
  | zero => simp [assignmentIndex]
  | succ m ih =>
    let j := assignmentIndex (fun t => x t.succ)
    have hj_lt : j.val < 2 ^ m := j.isLt
    change (if x 0 then j.val + 2 ^ m else j.val).testBit i = _
    by_cases hi : i < m
    · have hi1 : i < m + 1 := by omega
      have hbit : (if x 0 then j.val + 2 ^ m else j.val).testBit i = j.val.testBit i := by
        cases x 0
        · rfl
        · simp only [↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hpow : 2 ^ m = 2 ^ i * (2 * 2 ^ (m - i - 1)) := by
            rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
          have hdiv : (j.val + 2 ^ m) / 2 ^ i = j.val / 2 ^ i + 2 * 2 ^ (m - i - 1) := by
            calc (j.val + 2 ^ m) / 2 ^ i
                = (j.val + 2 ^ i * (2 * 2 ^ (m - i - 1))) / 2 ^ i :=
                  congrArg (fun t => (j.val + t) / 2 ^ i) hpow
              _ = j.val / 2 ^ i + 2 * 2 ^ (m - i - 1) :=
                  Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)
          rw [hdiv]
          have hmod : (j.val / 2 ^ i + 2 * 2 ^ (m - i - 1)) % 2 = (j.val / 2 ^ i) % 2 := by omega
          simp [hmod]
      rw [hbit, ih (fun t => x t.succ) i, dite_eq_left hi, dite_eq_left hi1]
      congr 1; apply Fin.ext; simp; omega
    · by_cases heq : i = m
      · subst heq
        have hi1 : i < i + 1 := Nat.lt_succ_self i
        rw [dite_eq_left hi1]
        have hidx : (⟨i + 1 - 1 - i, by omega⟩ : Fin (i + 1)) = 0 := by apply Fin.ext; simp
        rw [hidx]
        cases hx : x 0
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact testBit_false_of_lt_two_pow hj_lt (Nat.le_refl i)
        · simp only [↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hdiv : (j.val + 2 ^ i) / 2 ^ i = 1 := by
            have hpos := Nat.two_pow_pos i
            have h1 : (j.val + 2 ^ i * 1) / 2 ^ i = j.val / 2 ^ i + 1 :=
              Nat.add_mul_div_left _ _ hpos
            rw [Nat.mul_one, Nat.div_eq_of_lt hj_lt] at h1
            exact h1
          rw [hdiv]; rfl
      · have hi1 : ¬ (i < m + 1) := by omega
        rw [dite_eq_right hi1]
        apply testBit_false_of_lt_two_pow _ (by omega : m + 1 ≤ i)
        cases x 0
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [Nat.pow_succ]; omega
        · simp only [↓reduceIte]; rw [Nat.pow_succ]; omega

private theorem exists_powers {n : Nat} (s : DagState n) (z0 z1 : Nat)
    (hz0 : z0 < s.nextWire) (hz1 : z1 < s.nextWire)
    (hz0_val : ∀ x, s.val x z0 = false) (hz1_val : ∀ x, s.val x z1 = true)
    (Z : List Nat) (hZ_len : Z.length = 2 ^ padLog n)
    (hZ_wf : ∀ w ∈ Z, w < s.nextWire)
    (hZ_ev : ∀ x, vecPoly s x Z = (assignmentIndex x).val) :
    ∀ K : Nat,
      ∃ (s' : DagState n) (ps : List (List Nat)),
        s'.ops.length ≤ s.ops.length + K * (karatsubaCost (padLog n) + 16 * 2 ^ padLog n) ∧
        ps.length = K ∧
        (∀ P ∈ ps, P.length = fieldDeg n ∧ ∀ w ∈ P, w < s'.nextWire) ∧
        s.Extends s' ∧
        ∀ (j : Nat) (hj : j < ps.length) (x : Assignment n),
          vecPoly s' x ps[j] = powMod (trinomial (rankFor n)) (assignmentIndex x).val j := by
  let r := rankFor n
  let m := fieldDeg n
  let k := padLog n
  let M := 2 ^ k
  have hm_le_M : m ≤ M := fieldDeg_le_two_pow_padLog n
  have hQne := trinomial_ne_zero r
  have hdeg := log2_trinomial r
  have hdeg1 : 1 ≤ (trinomial r).log2 := (trinomial_irreducible r).1
  have hm_pos : 0 < m := by
    change 0 < 2 * 3 ^ r; have := Nat.pow_pos (a := 3) (n := r) (by decide); omega
  intro K
  induction K with
  | zero =>
    exact ⟨s, [], by simp, rfl, by simp, DagState.Extends.refl s, fun j hj => by simp at hj⟩
  | succ K ih =>
    obtain ⟨s1, ps, hs1_sz, hps_len, hps_wf, hext1, hps_ev⟩ := ih
    cases K with
    | zero =>
      -- `P_0 = [z1] ++ replicate (m - 1) z0` (0 extra ops!)
      let p0 := z1 :: List.replicate (m - 1) z0
      have hp0_len : p0.length = m := by simp [p0]; omega
      have hp0_wf : ∀ w ∈ p0, w < s1.nextWire := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | htail
        · have := hext1.1; dsimp [DagState.nextWire] at hz1 ⊢; omega
        · have := (List.mem_replicate.mp htail).2; subst this
          have := hext1.1; dsimp [DagState.nextWire] at hz0 ⊢; omega
      refine ⟨s1, [p0], by omega, rfl, ?_, hext1, ?_⟩
      · intro P hP
        simp only [List.mem_singleton] at hP; subst hP
        exact ⟨hp0_len, hp0_wf⟩
      · intro j hj x
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0
        simp only [List.getElem_cons_zero]
        rw [powMod_zero_of_deg hdeg1]
        apply Nat.eq_of_testBit_eq
        intro i
        rw [vecPoly_testBit, show (1 : Nat) = 2 ^ 0 by rfl, testBit_two_pow_eq]
        cases i with
        | zero =>
          simp only [p0, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero,
            hext1.2 x z1 hz1, hz1_val x, decide_true]
        | succ i =>
          by_cases hi : i + 1 < p0.length
          · simp only [hi, ↓reduceDIte]
            have hget : p0[i + 1] = z0 := by
              simp [p0]
            rw [hget, hext1.2 x z0 hz0, hz0_val x]
            rfl
          · simp [hi]
    | succ K' =>
      -- Multiply `prev := ps[K']` (padded to `M` bits) by `Z`, then reduce mod `trinomial r`!
      have hK'_lt : K' < ps.length := by omega
      let prev := ps[K']
      have ⟨hprev_len, hprev_wf⟩ := hps_wf prev (List.getElem_mem hK'_lt)
      let prevPad := prev ++ List.replicate (M - m) z0
      have hpad_len : prevPad.length = M := by simp [prevPad, hprev_len]; omega
      have hpad_wf : ∀ w ∈ prevPad, w < s1.nextWire := by
        intro w hw
        rcases List.mem_append.mp hw with h1 | h2
        · exact hprev_wf w h1
        · have := (List.mem_replicate.mp h2).2; subst this
          have := hext1.1; dsimp [DagState.nextWire] at hz0 ⊢; omega
      have hZ_wf1 : ∀ w ∈ Z, w < s1.nextWire := fun w hw => by
        have hw0 := hZ_wf w hw; have := hext1.1; dsimp [DagState.nextWire] at hw0 ⊢; omega
      obtain ⟨s2, prod, hs2_sz, hprod_len, hprod_wf, hext2, hprod_ev⟩ :=
        exists_karatsubaMul k s1 z0
          (by have := hext1.1; dsimp [DagState.nextWire] at hz0 ⊢; omega)
          (fun x => (hext1.2 x z0 hz0).trans (hz0_val x))
          prevPad Z hpad_len hZ_len hpad_wf hZ_wf1
      have hprod_split : prod.length = 2 * 3 ^ r + (2 * M - m) := by
        have hM2 : 2 ^ (k + 1) = 2 * M := by rw [Nat.pow_succ]; dsimp [M]; omega
        have hm_eq : m = 2 * 3 ^ r := rfl
        omega
      obtain ⟨s3, nextP, hs3_sz, hnext_len, hnext_wf, hext3, hnext_ev⟩ :=
        exists_trinomialReduce r (2 * M - m) s2 prod hprod_split hprod_wf
      have hext13 : s1.Extends s3 := hext2.trans hext3
      have hext03 : s.Extends s3 := hext1.trans hext13
      refine ⟨s3, ps ++ [nextP], ?_, by simp [hps_len], ?_, hext03, ?_⟩
      · have hred_le : 8 * (2 * M - m) ≤ 16 * M := by omega
        have hstep_le : s3.ops.length ≤ s1.ops.length + (karatsubaCost k + 16 * M) := by omega
        have hKmul : (K' + 1 + 1) * (karatsubaCost k + 16 * M) =
            (K' + 1) * (karatsubaCost k + 16 * M) + (karatsubaCost k + 16 * M) :=
          Nat.succ_mul (K' + 1) _
        change s3.ops.length ≤ s.ops.length + (K' + 1 + 1) * (karatsubaCost k + 16 * M)
        change s1.ops.length ≤ s.ops.length + (K' + 1) * (karatsubaCost k + 16 * M) at hs1_sz
        omega
      · intro P hP
        rcases List.mem_append.mp hP with h1 | h2
        · obtain ⟨hl, hw⟩ := hps_wf P h1
          exact ⟨hl, fun w hwp => by
            have hw0 := hw w hwp; have := hext13.1; dsimp [DagState.nextWire] at hw0 ⊢; omega⟩
        · simp only [List.mem_singleton] at h2; subst h2
          exact ⟨hnext_len, hnext_wf⟩
      · intro j hj x
        by_cases hjlt : j < ps.length
        · rw [List.getElem_append_left hjlt]
          have ⟨_, hw⟩ := hps_wf ps[j] (List.getElem_mem hjlt)
          rw [vecPoly_extends hext13 ps[j] hw x, hps_ev j hjlt x]
        · have hjeq : j = K' + 1 := by simp [hps_len] at hj hjlt; omega
          subst hjeq
          rw [List.getElem_append_right (by omega)]
          have hidx0 : K' + 1 - ps.length = 0 := by omega
          simp only [hidx0, List.getElem_cons_zero]
          rw [hnext_ev x, hprod_ev x]
          have hpad_poly : vecPoly s1 x prevPad = vecPoly s1 x prev := by
            dsimp [prevPad]
            rw [vecPoly_append]
            have hrep0 : vecPoly s1 x (List.replicate (M - m) z0) = 0 := by
              apply Nat.eq_of_testBit_eq
              intro i
              rw [vecPoly_testBit, Nat.zero_testBit]
              by_cases hi : i < (List.replicate (M - m) z0).length
              · simp only [hi, ↓reduceDIte, List.getElem_replicate, hext1.2 x z0 hz0, hz0_val x]
              · rw [dite_eq_right hi]
            rw [hrep0, Nat.zero_shiftLeft, Nat.xor_zero]
          rw [hpad_poly, hps_ev K' hK'_lt x, vecPoly_extends hext1 Z hZ_wf x, hZ_ev x]
          rw [show polyMod (clMul (powMod (trinomial r) (assignmentIndex x).val K') (assignmentIndex x).val) (trinomial r) =
            mulMod (trinomial r) (assignmentIndex x).val (powMod (trinomial r) (assignmentIndex x).val K') from by
              simp [mulMod, clMul_comm]]
          rfl

private theorem exists_xorWireList {n : Nat} (s : DagState n) (z0 : Nat)
    (hz0 : z0 < s.nextWire) (hz0_val : ∀ x, s.val x z0 = false)
    (ws : List Nat) (hws : ∀ w ∈ ws, w < s.nextWire) :
    ∃ (s' : DagState n) (out : Nat),
      s'.ops.length ≤ s.ops.length + 4 * ws.length ∧
      out < s'.nextWire ∧
      s.Extends s' ∧
      ∀ x, s'.val x out = ws.foldr (fun w acc => s.val x w ^^ acc) false := by
  induction ws with
  | nil =>
    exact ⟨s, z0, by simp, hz0, DagState.Extends.refl s, fun x => hz0_val x⟩
  | cons w ws ih =>
    obtain ⟨s1, acc, hs1_sz, hacc_wf, hext1, hacc_val⟩ := ih (fun u hu => hws u (.tail _ hu))
    have hw1 : w < s1.nextWire := by
      have hw0 := hws w (.head _); have := hext1.1; dsimp [DagState.nextWire] at hw0 ⊢; omega
    obtain ⟨s2, out, hs2_sz, hout_wf, hext2, hout_val⟩ := exists_addXor s1 w acc hw1 hacc_wf
    refine ⟨s2, out, by simp only [List.length_cons]; omega, hout_wf, hext1.trans hext2, ?_⟩
    intro x
    rw [hout_val x, hext1.2 x w (hws w (.head _)), hacc_val x]
    rfl

/-- Collect the active wires for `bit₀(mulMod P_r a P_j)` from `P_j`. -/
private def dotWires (r a : Nat) (P : List Nat) : List Nat :=
  (List.finRange P.length).filterMap fun t =>
    if (mulMod (trinomial r) a (2 ^ t.val)).testBit 0 then some P[t] else none

private theorem dotWires_length_le (r a : Nat) (P : List Nat) :
    (dotWires r a P).length ≤ P.length := by
  have hle : ∀ {α β : Type} (f : α → Option β) (xs : List α), (xs.filterMap f).length ≤ xs.length := by
    intro α β f xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filterMap_cons, List.length_cons]
      cases f x <;> simp <;> omega
  exact Nat.le_trans (hle _ _) (by simp)

private theorem dotWires_subset (r a : Nat) (P : List Nat) :
    ∀ w ∈ dotWires r a P, w ∈ P := by
  intro w hw
  obtain ⟨t, _, ht⟩ := List.mem_filterMap.mp hw
  by_cases hb : (mulMod (trinomial r) a (2 ^ t.val)).testBit 0
  · simp only [hb, ↓reduceIte, Option.some.injEq] at ht
    subst ht
    exact List.getElem_mem t.isLt
  · simp [hb] at ht

private theorem dotWires_eval {n : Nat} (s : DagState n) (x : Assignment n)
    (r a : Nat) (P : List Nat) :
    (dotWires r a P).foldr (fun w acc => s.val x w ^^ acc) false =
      (mulMod (trinomial r) a (vecPoly s x P)).testBit 0 := by
  have hQne := trinomial_ne_zero r
  have hfold_fin : ∀ (ts : List (Fin P.length)),
      (ts.filterMap fun t =>
        if (mulMod (trinomial r) a (2 ^ t.val)).testBit 0 then some P[t] else none).foldr
        (fun w acc => s.val x w ^^ acc) false =
      ts.foldr (fun t acc => (s.val x P[t] && (mulMod (trinomial r) a (2 ^ t.val)).testBit 0) ^^ acc) false := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.filterMap_cons, List.foldr_cons]
      cases (mulMod (trinomial r) a (2 ^ t.val)).testBit 0
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_xor]
        exact ih
      · simp only [↓reduceIte, Bool.and_true, List.foldr_cons]
        rw [ih]
  rw [dotWires, hfold_fin]
  have hfinRange : ∀ (k : Nat) (hk : k ≤ P.length),
      ((List.finRange P.length).take k).foldr
        (fun t acc => (s.val x P[t] && (mulMod (trinomial r) a (2 ^ t.val)).testBit 0) ^^ acc) false =
      xorBoolRange (fun i =>
        (vecPoly s x P).testBit i && (mulMod (trinomial r) a (2 ^ i)).testBit 0) k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have htake : (List.finRange P.length).take (k + 1) =
          (List.finRange P.length).take k ++ [⟨k, by omega⟩] := by
        apply List.ext_getElem
        · simp; omega
        · intro i hi1 hi2
          by_cases hik : i < k
          · rw [List.getElem_append_left (by simp; omega)]
            simp
          · have hieq : i = k := by simp at hi1; omega
            rw [List.getElem_append_right (by simp; omega)]
            have hsub : i - ((List.finRange P.length).take k).length = 0 := by simp; omega
            simp only [hsub, List.getElem_cons_zero, List.getElem_take, List.getElem_finRange]
            exact Fin.ext hieq
      rw [htake, List.foldr_append, List.foldr_cons, List.foldr_nil, Bool.xor_false]
      -- Pull the rightmost XOR out of `foldr`
      have hfoldr_xor : ∀ {α : Type} (f : α → Bool) (xs : List α) (init : Bool),
          xs.foldr (fun y acc => f y ^^ acc) init = (xs.foldr (fun y acc => f y ^^ acc) false ^^ init) := by
        intro α f xs init
        induction xs with
        | nil => simp
        | cons y ys ih2 =>
          simp only [List.foldr_cons, ih2]
          cases f y <;> cases ys.foldr (fun y acc => f y ^^ acc) false <;> cases init <;> rfl
      rw [hfoldr_xor, ih (by omega)]
      simp only [xorBoolRange, vecPoly_testBit, show k < P.length by omega, ↓reduceDIte]
      rfl
  have hfull := hfinRange P.length (Nat.le_refl _)
  rw [List.take_of_length_le (by simp)] at hfull
  rw [hfull]
  -- Now relate `xorBoolRange` to `mulMod (trinomial r) a (vecPoly s x P)` using `mulMod_eq_xorBasisMul`!
  rw [mulMod_comm, mulMod_eq_xorBasisMul r (vecPoly s x P) a P.length (vecPoly_lt s x P)]
  have hbit : ∀ k, (xorBasisMulAux r (vecPoly s x P) a k).testBit 0 =
      xorBoolRange (fun i =>
        (vecPoly s x P).testBit i && (mulMod (trinomial r) a (2 ^ i)).testBit 0) k := by
    intro k
    induction k with
    | zero => simp [xorBasisMulAux, xorBoolRange]
    | succ k ih =>
      simp only [xorBasisMulAux, Nat.testBit_xor, ih, xorBoolRange]
      congr 1
      cases (vecPoly s x P).testBit k
      · simp
      · simp [mulMod_comm]
  exact (hbit P.length).symm

/-- Every `y ∈ sampler n K` corresponds to a coefficient list `cs` of length `K`
(each `< 2^(fieldDeg n)`) such that `decodeTruthTable y x = (evalPolyGF (rankFor n) cs (assignmentIndex x).val).testBit 0`. -/
private theorem mem_sampler_exists_coeffs {n K : Nat} {y : Assignment (2 ^ n)}
    (hy : y ∈ sampler n K) :
    ∃ cs : List Nat, cs.length = K ∧ (∀ c ∈ cs, c < 2 ^ fieldDeg n) ∧
      ∀ x : Assignment n,
        decodeTruthTable y x = (evalPolyGF (rankFor n) cs (assignmentIndex x).val).testBit 0 := by
  let r := rankFor n
  let m := fieldDeg n
  have mem_xorFamily_append : ∀ {w : Nat} (xs ys : List (Assignment w)) {z : Assignment w},
      z ∈ ConjunctionSampler.xorFamily (xs ++ ys) →
      ∃ x ∈ ConjunctionSampler.xorFamily xs, ∃ y' ∈ ConjunctionSampler.xorFamily ys,
        ∀ i, z i = (x i ^^ y' i) := by
    intro w xs ys
    induction xs with
    | nil =>
      intro z hz
      exact ⟨fun _ => false, by simp [ConjunctionSampler.xorFamily], z, hz, fun i => by simp⟩
    | cons a xs ih =>
      intro z hz
      simp only [List.cons_append, ConjunctionSampler.xorFamily, List.mem_append, List.mem_map] at hz
      rcases hz with h1 | ⟨z0, hz0, rfl⟩
      · obtain ⟨x, hx, y', hy', heq⟩ := ih h1
        exact ⟨x, List.mem_append_left _ hx, y', hy', heq⟩
      · obtain ⟨x, hx, y', hy', heq⟩ := ih hz0
        refine ⟨fun i => x i ^^ a i, List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩), y', hy', ?_⟩
        intro i
        dsimp only
        rw [heq i]
        cases x i <;> cases y' i <;> cases a i <;> rfl
  -- One `j`-block: `z ∈ xorFamily ((List.range m).map (basisCol r n j))` gives `a < 2^m`
  have mem_block : ∀ (j : Nat) {z : Assignment (2 ^ n)},
      z ∈ ConjunctionSampler.xorFamily ((List.range m).map (basisCol r n j)) →
      ∃ a < 2 ^ m, ∀ i : Fin (2 ^ n),
        z i = (mulMod (trinomial r) a (powMod (trinomial r) i.val j)).testBit 0 := by
    intro j
    have haux : ∀ k {z : Assignment (2 ^ n)},
        z ∈ ConjunctionSampler.xorFamily ((List.range k).map (basisCol r n j)) →
        ∃ a < 2 ^ k, ∀ i : Fin (2 ^ n),
          z i = (mulMod (trinomial r) a (powMod (trinomial r) i.val j)).testBit 0 := by
      intro k
      induction k with
      | zero =>
        intro z hz
        simp only [List.range_zero, List.map_nil, ConjunctionSampler.xorFamily, List.mem_singleton] at hz
        subst hz
        refine ⟨0, Nat.two_pow_pos 0, fun i => ?_⟩
        rw [mulMod_zero_left _ _ (trinomial_ne_zero r)]; rfl
      | succ k ih =>
        intro z hz
        rw [List.range_succ, List.map_append, List.map_singleton] at hz
        obtain ⟨z1, hz1, z2, hz2, hsplit⟩ := mem_xorFamily_append _ _ hz
        obtain ⟨a, ha, ha_ev⟩ := ih hz1
        simp only [ConjunctionSampler.xorFamily, List.map_singleton, List.mem_append, List.mem_singleton] at hz2
        rcases hz2 with rfl | rfl
        · refine ⟨a, Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ k)), fun i => ?_⟩
          rw [hsplit i, ha_ev i]; simp
        · refine ⟨a ^^^ 2 ^ k, xor_lt_two_pow
            (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ k)))
            (by rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega), fun i => ?_⟩
          rw [hsplit i, ha_ev i, mulMod_xor_left _ _ _ _ (trinomial_ne_zero r), Nat.testBit_xor]
          simp [basisCol]
    exact fun {z} hz => haux m hz
  -- Now induct on `K` for `polyCols n K`
  have hblocks : ∀ k {z : Assignment (2 ^ n)},
      z ∈ ConjunctionSampler.xorFamily
        ((List.range k).flatMap fun j => (List.range m).map (basisCol r n j)) →
      ∃ cs : List Nat, cs.length = k ∧ (∀ c ∈ cs, c < 2 ^ m) ∧
        ∀ i : Fin (2 ^ n), z i = (evalPolySumAux r i.val 0 cs).testBit 0 := by
    intro k
    induction k with
    | zero =>
      intro z hz
      simp only [List.range_zero, List.flatMap_nil, ConjunctionSampler.xorFamily, List.mem_singleton] at hz
      subst hz
      exact ⟨[], rfl, by simp, fun _ => by simp [evalPolySumAux]⟩
    | succ k ih =>
      intro z hz
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton] at hz
      obtain ⟨z1, hz1, z2, hz2, hsplit⟩ := mem_xorFamily_append _ _ hz
      obtain ⟨cs, hcs_len, hcs_lt, hcs_ev⟩ := ih hz1
      obtain ⟨a, ha_lt, ha_ev⟩ := mem_block k hz2
      refine ⟨cs ++ [a], by simp [hcs_len], ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.mp hc with h1 | h2
        · exact hcs_lt c h1
        · simp only [List.mem_singleton] at h2; subst h2; exact ha_lt
      · intro i
        have hsum_append : ∀ j (ds : List Nat),
            evalPolySumAux r i.val j (ds ++ [a]) =
              evalPolySumAux r i.val j ds ^^^
              mulMod (trinomial r) a (powMod (trinomial r) i.val (j + ds.length)) := by
          intro j ds
          induction ds generalizing j with
          | nil => simp [evalPolySumAux]
          | cons d ds ih2 =>
            simp only [List.cons_append, evalPolySumAux, ih2 (j + 1), List.length_cons]
            rw [show j + 1 + ds.length = j + (ds.length + 1) by omega, Nat.xor_assoc]
        rw [hsplit i, hcs_ev i, ha_ev i, hsum_append 0 cs, Nat.zero_add, hcs_len, Nat.testBit_xor]
  obtain ⟨cs, hcs_len, hcs_lt, hcs_ev⟩ := hblocks K hy
  refine ⟨cs, hcs_len, hcs_lt, fun x => ?_⟩
  rw [decodeTruthTable, hcs_ev (assignmentIndex x), ← evalPolyGF_eq_sum]

/-- Explicit De Morgan circuit gate budget for every truth table in `sampler n K`. -/
def karatsubaBudget (n K : Nat) : Nat :=
  53 * K * 3 ^ padLog n + 2

/-- Main circuit-size theorem: every truth table in `sampler n K` has a concrete
De Morgan circuit of size at most `karatsubaBudget n K = 53 * K * 3^(padLog n) + 2`. -/
theorem sampler_hasCircuitSize {n K : Nat} {y : Assignment (2 ^ n)}
    (hy : y ∈ sampler n K) :
    HasCircuitSize (decodeTruthTable y) (karatsubaBudget n K) := by
  obtain ⟨cs, hcs_len, _, hcs_ev⟩ := mem_sampler_exists_coeffs hy
  let r := rankFor n
  let m := fieldDeg n
  let k := padLog n
  let M := 2 ^ k
  have hm_le_M : m ≤ M := fieldDeg_le_two_pow_padLog n
  have hn_le_M : n ≤ M := Nat.le_trans (n_le_fieldDeg n) hm_le_M
  let s0 : DagState n := ⟨[], trivial⟩
  obtain ⟨s1, z0, hs1_sz, hz0_wf, hext1, hz0_val⟩ := exists_addConst s0 false
  obtain ⟨s2, z1, hs2_sz, hz1_wf, hext2, hz1_val⟩ := exists_addConst s1 true
  have hz0_wf2 : z0 < s2.nextWire := by have := hext2.1; dsimp [DagState.nextWire] at hz0_wf ⊢; omega
  have hz0_val2 : ∀ x, s2.val x z0 = false := fun x => (hext2.2 x z0 hz0_wf).trans (hz0_val x)
  -- Build input vector `Z` of length `M` representing `(assignmentIndex x).val`
  let Z : List Nat := (List.range M).map fun i => if i < n then n - 1 - i else z0
  have hZ_len : Z.length = M := by simp [Z]
  have hZ_wf : ∀ w ∈ Z, w < s2.nextWire := by
    intro w hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    by_cases hi : i < n
    · rw [ite_eq_left hi]; dsimp [DagState.nextWire]; omega
    · rw [ite_eq_right hi]; exact hz0_wf2
  have hZ_ev : ∀ x, vecPoly s2 x Z = (assignmentIndex x).val := by
    intro x
    apply Nat.eq_of_testBit_eq
    intro i
    rw [vecPoly_testBit, assignmentIndex_testBit]
    by_cases hiM : i < M
    · have hiZ : i < Z.length := by rw [hZ_len]; exact hiM
      simp only [hiZ, ↓reduceDIte]
      have hget : Z[i] = if i < n then n - 1 - i else z0 := by simp [Z]
      rw [hget]
      by_cases hin : i < n
      · rw [ite_eq_left hin, dite_eq_left hin]
        exact evalOps_input x s2.ops ⟨n - 1 - i, by omega⟩
      · rw [ite_eq_right hin, dite_eq_right hin]
        exact hz0_val2 x
    · have hiZ : ¬ (i < Z.length) := by rw [hZ_len]; exact hiM
      have hin : ¬ (i < n) := by omega
      simp [hiZ, hin]
  -- Compute powers `P_0, ..., P_{K-1}`
  obtain ⟨s3, ps, hs3_sz, hps_len, hps_wf, hext3, hps_ev⟩ :=
    exists_powers s2 z0 z1 hz0_wf2 hz1_wf hz0_val2 hz1_val Z hZ_len hZ_wf hZ_ev K
  -- Collect all active dot-product wires across `j = 0, ..., K - 1`
  let allWires : List Nat :=
    (List.finRange K).flatMap fun j => dotWires r cs[j] ps[j]
  have hall_len : allWires.length ≤ K * m := by
    have haux : ∀ (js : List (Fin K)),
        (js.flatMap fun j => dotWires r cs[j] ps[j]).length ≤ js.length * m := by
      intro js
      induction js with
      | nil => simp
      | cons j js ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have h1 : (dotWires r cs[j] ps[j]).length ≤ ps[j].length := dotWires_length_le r cs[j] ps[j]
        have h2 : ps[j].length = m := (hps_wf ps[j] (List.getElem_mem (by omega))).1
        omega
    have hfin := haux (List.finRange K)
    rw [List.length_finRange] at hfin
    exact hfin
  have hall_wf : ∀ w ∈ allWires, w < s3.nextWire := by
    intro w hw
    obtain ⟨j, _, hjw⟩ := List.mem_flatMap.mp hw
    have hmemP := dotWires_subset r cs[j] ps[j] w hjw
    exact (hps_wf ps[j] (List.getElem_mem (by omega))).2 w hmemP
  obtain ⟨s4, out, hs4_sz, hout_wf, hext4, hout_val⟩ :=
    exists_xorWireList s3 z0
      (by have := hext3.1; dsimp [DagState.nextWire] at hz0_wf2 ⊢; omega)
      (fun x => (hext3.2 x z0 hz0_wf2).trans (hz0_val2 x))
      allWires hall_wf
  -- Prove `s4.val x out = decodeTruthTable y x`
  have hout_eq : ∀ x, s4.val x out = decodeTruthTable y x := by
    intro x
    rw [hout_val x, hcs_ev x, evalPolyGF_eq_sum]
    have hfold_append : ∀ (xs ys : List Nat),
        (xs ++ ys).foldr (fun w acc => s3.val x w ^^ acc) false =
        (xs.foldr (fun w acc => s3.val x w ^^ acc) false ^^
         ys.foldr (fun w acc => s3.val x w ^^ acc) false) := by
      intro xs ys
      induction xs with
      | nil => simp
      | cons u us ih =>
        simp only [List.cons_append, List.foldr_cons, ih]
        cases s3.val x u <;> cases us.foldr (fun w acc => s3.val x w ^^ acc) false <;>
          cases ys.foldr (fun w acc => s3.val x w ^^ acc) false <;> rfl
    have hfold_flat : ∀ (js : List (Fin K)),
        (js.flatMap fun j => dotWires r cs[j] ps[j]).foldr (fun w acc => s3.val x w ^^ acc) false =
        js.foldr (fun j acc =>
          (mulMod (trinomial r) cs[j] (powMod (trinomial r) (assignmentIndex x).val j.val)).testBit 0 ^^ acc) false := by
      intro js
      induction js with
      | nil => rfl
      | cons j js ih =>
        simp only [List.flatMap_cons, hfold_append, ih, List.foldr_cons, dotWires_eval]
        have hpj : vecPoly s3 x ps[j] = powMod (trinomial r) (assignmentIndex x).val j.val :=
          hps_ev j.val (by omega) x
        rw [hpj]
    rw [hfold_flat]
    have hsum_drop : ∀ (j : Nat) (hj : j ≤ K),
        ((List.finRange K).drop j).foldr
          (fun t acc =>
            (mulMod (trinomial r) cs[t] (powMod (trinomial r) (assignmentIndex x).val t.val)).testBit 0 ^^ acc)
          false =
        (evalPolySumAux r (assignmentIndex x).val j (cs.drop j)).testBit 0 := by
      intro j hj
      have hdesc : ∀ d, d + j = K →
          ((List.finRange K).drop j).foldr
            (fun t acc =>
              (mulMod (trinomial r) cs[t] (powMod (trinomial r) (assignmentIndex x).val t.val)).testBit 0 ^^ acc)
            false =
          (evalPolySumAux r (assignmentIndex x).val j (cs.drop j)).testBit 0 := by
        intro d
        induction d generalizing j with
        | zero =>
          intro hK
          have hjeq : j = K := by omega
          have hd1 : (List.finRange K).drop j = [] := List.drop_of_length_le (by simp; omega)
          have hd2 : cs.drop j = [] := List.drop_of_length_le (by omega)
          rw [hd1, hd2]
          simp [evalPolySumAux]
        | succ d ih =>
          intro hK
          have hjlt : j < K := by omega
          have hdrop_fin : (List.finRange K).drop j = ⟨j, hjlt⟩ :: (List.finRange K).drop (j + 1) := by
            apply List.ext_getElem
            · simp; omega
            · intro i hi1 hi2
              cases i with
              | zero => simp
              | succ i => simp; omega
          have hdrop_cs : cs.drop j = cs[j]'(by omega) :: cs.drop (j + 1) := by
            apply List.ext_getElem
            · simp
            · intro i hi1 hi2
              cases i with
              | zero => simp
              | succ i =>
                simp only [List.getElem_drop, List.getElem_cons_succ]
                congr 1; omega
          rw [hdrop_fin, hdrop_cs, List.foldr_cons, evalPolySumAux, Nat.testBit_xor,
            ih (j + 1) (by omega) (by omega)]
          rfl
      exact hdesc (K - j) (by omega)
    simpa using hsum_drop 0 (Nat.zero_le K)
  -- Check total gate count `s4.ops.length ≤ karatsubaBudget n K`
  have h2_le_3 : M ≤ 3 ^ k := Nat.pow_le_pow_left (by decide : 2 ≤ 3) k
  have hkar_le : karatsubaCost k ≤ 33 * 3 ^ k := karatsubaCost_le k
  have htotal : s4.ops.length ≤ karatsubaBudget n K := by
    have h1 : K * (karatsubaCost k + 16 * M) ≤ K * (49 * 3 ^ k) :=
      Nat.mul_le_mul_left K (by omega)
    have h2 : 4 * (K * m) ≤ K * (4 * 3 ^ k) := by
      have : m ≤ 3 ^ k := Nat.le_trans hm_le_M h2_le_3
      have hmul := Nat.mul_le_mul_left K (Nat.mul_le_mul_left 4 this)
      have e1 : 4 * (K * m) = K * (4 * m) := by ac_rfl
      omega
    have h3 : K * (49 * 3 ^ k) + K * (4 * 3 ^ k) = 53 * K * 3 ^ k := by
      rw [← Nat.mul_add]
      have : 49 * 3 ^ k + 4 * 3 ^ k = 53 * 3 ^ k := by omega
      rw [this]; ac_rfl
    have h0 : s0.ops.length = 0 := rfl
    have hs3' : s3.ops.length ≤ s2.ops.length + K * (karatsubaCost k + 16 * M) := hs3_sz
    unfold karatsubaBudget
    change s4.ops.length ≤ 53 * K * 3 ^ k + 2
    omega
  exact hasCircuitSize_mono htotal (hasCircuitSize_of_dag s4.ops s4.wf out hout_wf _ hout_eq)

/-! ### Section 6: Pure-`Nat` exponent domination lemmas (zero floats) -/

/-- Exact `8/5`-exponent bound: `(3^(padLog n))^5 ≤ (6 * n)^8` for all `n ≥ 1`,
proved directly from `3^5 = 243 ≤ 256 = 2^8`. -/
theorem three_pow_padLog_pow_five_le {n : Nat} (hn : 0 < n) :
    (3 ^ padLog n) ^ 5 ≤ (6 * n) ^ 8 := by
  calc (3 ^ padLog n) ^ 5
      = (3 ^ 5) ^ padLog n := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    _ ≤ (2 ^ 8) ^ padLog n := Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 2 ^ 8) _
    _ = (2 ^ padLog n) ^ 8 := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    _ ≤ (6 * n) ^ 8 := Nat.pow_le_pow_left (Nat.le_of_lt (two_pow_padLog_lt hn)) 8

/-- Explicit quadratic upper bound for `SharingLadderAudit.QuadraticAddressSampler`:
`karatsubaBudget n K ≤ 1910 * K * (n + 1)^2` for all `n ≥ 1, K ≥ 1`. -/
theorem karatsubaBudget_le_sq {n K : Nat} (hn : 0 < n) (hK : 0 < K) :
    karatsubaBudget n K ≤ 1910 * K * (n + 1) ^ 2 := by
  have h3_le_4 : 3 ^ padLog n ≤ (2 ^ padLog n) ^ 2 := by
    calc 3 ^ padLog n
        ≤ (2 ^ 2) ^ padLog n := Nat.pow_le_pow_left (by decide : 3 ≤ 2 ^ 2) _
      _ = (2 ^ padLog n) ^ 2 := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  have h2_lt : 2 ^ padLog n ≤ 6 * n := Nat.le_of_lt (two_pow_padLog_lt hn)
  have hsq : 3 ^ padLog n ≤ 36 * (n + 1) ^ 2 := by
    calc 3 ^ padLog n
        ≤ (2 ^ padLog n) ^ 2 := h3_le_4
      _ ≤ (6 * n) ^ 2 := Nat.pow_le_pow_left h2_lt 2
      _ = 36 * n ^ 2 := by rw [Nat.mul_pow]
      _ ≤ 36 * (n + 1) ^ 2 := Nat.mul_le_mul_left 36 (Nat.pow_le_pow_left (Nat.le_succ n) 2)
  have hmul : 53 * K * 3 ^ padLog n ≤ 1908 * K * (n + 1) ^ 2 := by
    calc 53 * K * 3 ^ padLog n
        ≤ 53 * K * (36 * (n + 1) ^ 2) := Nat.mul_le_mul_left (53 * K) hsq
      _ = 1908 * K * (n + 1) ^ 2 := by
          have : 53 * 36 = 1908 := by decide
          calc 53 * K * (36 * (n + 1) ^ 2) = (53 * 36) * K * (n + 1) ^ 2 := by ac_rfl
            _ = 1908 * K * (n + 1) ^ 2 := by rw [this]
  have hge1 : 1 ≤ K * (n + 1) ^ 2 := Nat.mul_pos hK (Nat.pow_pos (Nat.succ_pos n))
  unfold karatsubaBudget
  have hsplit : 1910 * K * (n + 1) ^ 2 = 1908 * K * (n + 1) ^ 2 + 2 * (K * (n + 1) ^ 2) := by
    have : 1910 * (K * (n + 1) ^ 2) = 1908 * (K * (n + 1) ^ 2) + 2 * (K * (n + 1) ^ 2) := by omega
    simpa only [Nat.mul_assoc] using this
  omega

/-- Exact `8/5`-threshold domination: for fixed `K, A, B`, there exists `C` such that
`karatsubaBudget n K + A * n + B ≤ s` whenever `n ≥ 1` and `C * n^8 ≤ s^5`. -/
theorem karatsubaBudget_le_of_pow_8_5 (K A B : Nat) :
    ∃ C : Nat, ∀ n ≥ 1, ∀ s : Nat, C * n ^ 8 ≤ s ^ 5 →
      karatsubaBudget n K + A * n + B ≤ s := by
  let M := 53 * K + A + B + 2
  refine ⟨M ^ 5 * 6 ^ 8, fun n hn s hs => ?_⟩
  have hn_le_3 : n ≤ 3 ^ padLog n :=
    Nat.le_trans (Nat.le_trans (n_le_fieldDeg n) (fieldDeg_le_two_pow_padLog n))
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
  have hpos3 : 1 ≤ 3 ^ padLog n := Nat.pow_pos (by decide : 0 < 3)
  have hlin : karatsubaBudget n K + A * n + B ≤ M * 3 ^ padLog n := by
    unfold karatsubaBudget
    have hA : A * n ≤ A * 3 ^ padLog n := Nat.mul_le_mul_left A hn_le_3
    have hB : B + 2 ≤ (B + 2) * 3 ^ padLog n := Nat.le_mul_of_pos_right (B + 2) hpos3
    have hsum : M * 3 ^ padLog n = 53 * K * 3 ^ padLog n + A * 3 ^ padLog n + (B + 2) * 3 ^ padLog n := by
      dsimp [M]; simp only [Nat.add_mul]; omega
    omega
  have h5 : (karatsubaBudget n K + A * n + B) ^ 5 ≤ s ^ 5 := by
    calc (karatsubaBudget n K + A * n + B) ^ 5
        ≤ (M * 3 ^ padLog n) ^ 5 := Nat.pow_le_pow_left hlin 5
      _ = M ^ 5 * (3 ^ padLog n) ^ 5 := Nat.mul_pow M (3 ^ padLog n) 5
      _ ≤ M ^ 5 * (6 * n) ^ 8 := Nat.mul_le_mul_left (M ^ 5) (three_pow_padLog_pow_five_le hn)
      _ = M ^ 5 * 6 ^ 8 * n ^ 8 := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ s ^ 5 := hs
  exact (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp h5

/-- Exact `5/3`-threshold domination: for every fixed `K, A, B`, eventually for all
`n ≥ n₀` and every `s` with `n^5 ≤ s^3` (i.e. `s ≥ ⌈n^{5/3}⌉`),
`karatsubaBudget n K + A * n + B ≤ s`. -/
theorem karatsubaBudget_eventually_le_pow_5_3 (K A B : Nat) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ s : Nat, n ^ 5 ≤ s ^ 3 →
      karatsubaBudget n K + A * n + B ≤ s := by
  obtain ⟨C, hC⟩ := karatsubaBudget_le_of_pow_8_5 K A B
  refine ⟨max 1 (C ^ 3), fun n hn s hs => ?_⟩
  have hn1 : 1 ≤ n := (Nat.max_le.mp hn).1
  have hnC : C ^ 3 ≤ n := (Nat.max_le.mp hn).2
  apply hC n hn1 s
  have h15 : (C * n ^ 8) ^ 3 ≤ (s ^ 5) ^ 3 := by
    calc (C * n ^ 8) ^ 3
        = C ^ 3 * (n ^ 8) ^ 3 := Nat.mul_pow C (n ^ 8) 3
      _ = C ^ 3 * n ^ 24 := by rw [← Nat.pow_mul]
      _ ≤ n * n ^ 24 := Nat.mul_le_mul_right (n ^ 24) hnC
      _ = n ^ 25 := by rw [Nat.mul_comm, ← Nat.pow_succ]
      _ = (n ^ 5) ^ 5 := by rw [← Nat.pow_mul]
      _ ≤ (s ^ 3) ^ 5 := Nat.pow_le_pow_left hs 5
      _ = (s ^ 5) ^ 3 := by rw [← Nat.pow_mul, ← Nat.pow_mul]
  exact (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp h15

/-- Exact `7/4`-threshold domination: for every fixed `K, A, B`, eventually for all
`n ≥ n₀` and every `s` with `n^7 ≤ s^4` (i.e. `s ≥ ⌈n^{7/4}⌉`),
`karatsubaBudget n K + A * n + B ≤ s`. -/
theorem karatsubaBudget_eventually_le_pow_7_4 (K A B : Nat) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ s : Nat, n ^ 7 ≤ s ^ 4 →
      karatsubaBudget n K + A * n + B ≤ s := by
  obtain ⟨n₀, hn₀⟩ := karatsubaBudget_eventually_le_pow_5_3 K A B
  refine ⟨max 1 n₀, fun n hn s hs => ?_⟩
  have hn1 : 1 ≤ n := (Nat.max_le.mp hn).1
  have hn' : n₀ ≤ n := (Nat.max_le.mp hn).2
  apply hn₀ n hn' s
  have h12 : (n ^ 5) ^ 4 ≤ (s ^ 3) ^ 4 := by
    calc (n ^ 5) ^ 4
        = n ^ 20 := by rw [← Nat.pow_mul]
      _ ≤ n ^ 21 := Nat.pow_le_pow_right hn1 (by decide : 20 ≤ 21)
      _ = (n ^ 7) ^ 3 := by rw [← Nat.pow_mul]
      _ ≤ (s ^ 4) ^ 3 := Nat.pow_le_pow_left hs 3
      _ = (s ^ 3) ^ 4 := by rw [← Nat.pow_mul, ← Nat.pow_mul]
  exact (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp h12

end PnpResearch.KaratsubaSampler

