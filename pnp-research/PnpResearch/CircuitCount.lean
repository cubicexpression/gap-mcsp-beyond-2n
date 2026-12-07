import PnpResearch.Circuits

/-!
# A finite cover of small circuits

At each wire width enumerate both constants, every negation, and both
ordered binary gate types. An output selector can stop a program at any
stage. The same function may occur more than once in this cover.
-/

namespace PnpResearch

private def pairWith (f : α → β → γ) (xs : List α) (ys : List β) : List γ :=
  xs.flatMap fun x => ys.map (f x)

private theorem mem_pairWith {f : α → β → γ} {xs : List α} {ys : List β}
    {x : α} {y : β} (hx : x ∈ xs) (hy : y ∈ ys) : f x y ∈ pairWith f xs ys :=
  List.mem_flatMap_of_mem hx (List.mem_map_of_mem hy)

private theorem length_pairWith (f : α → β → γ) (xs : List α) (ys : List β) :
    (pairWith f xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairWith]
  | cons x xs ih =>
    change ((ys.map (f x)) ++ pairWith f xs ys).length = (xs.length + 1) * ys.length
    simp [ih, Nat.add_mul, Nat.add_comm]

private def gateChoices (n : Nat) : List (Gate n) :=
  [.const false, .const true] ++
    ((List.ofFn Gate.neg) ++
      (pairWith Gate.conj (List.finRange n) (List.finRange n) ++
       pairWith Gate.disj (List.finRange n) (List.finRange n)))

private theorem mem_gateChoices {n : Nat} (g : Gate n) : g ∈ gateChoices n := by
  simp only [gateChoices, List.mem_append]
  cases g with
  | const b => cases b <;> simp
  | neg i => exact Or.inr (Or.inl (List.mem_ofFn.mpr ⟨i, rfl⟩))
  | conj i j => exact Or.inr (Or.inr (Or.inl (mem_pairWith (List.mem_finRange i) (List.mem_finRange j))))
  | disj i j => exact Or.inr (Or.inr (Or.inr (mem_pairWith (List.mem_finRange i) (List.mem_finRange j))))

private def programs (n : Nat) : (t : Nat) → List (Circuit n)
  | 0 => List.ofFn Circuit.output
  | t + 1 => List.ofFn Circuit.output ++ pairWith Circuit.gate (gateChoices n) (programs (n+1) t)

private theorem mem_programs {n t : Nat} (c : Circuit n) (hc : c.size ≤ t) :
    c ∈ programs n t := by
  induction t generalizing n with
  | zero =>
    cases c with
    | output i => exact List.mem_ofFn.mpr ⟨i, rfl⟩
    | gate g rest => simp [Circuit.size] at hc
  | succ t ih =>
    cases c with
    | output i => exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    | gate g rest =>
      exact List.mem_append_right _ (mem_pairWith (mem_gateChoices g)
        (ih rest (by simpa [Circuit.size] using hc)))

/-- The conservative bound used in the completion inequality. -/
def circuitCountBound (n t : Nat) : Nat :=
  (t + 1) * (n + t + 2) * (16 * (n + t + 2)^2)^t

/-- A finite list covering all functions represented by at most `t` gates. -/
def smallFunctions (n t : Nat) : List (BoolFunction n) :=
  (programs n t).map Circuit.eval

theorem mem_smallFunctions {n t : Nat} {f : BoolFunction n} (h : HasCircuitSize f t) :
    f ∈ smallFunctions n t := by
  obtain ⟨c, hc, heval⟩ := h
  exact List.mem_map.mpr ⟨c, mem_programs c hc, funext heval⟩

theorem mem_smallFunctions_zero_iff {n : Nat} {f : BoolFunction n} :
    f ∈ smallFunctions n 0 ↔ ∃ i : Fin n, f = fun x => x i := by
  constructor
  · intro h
    obtain ⟨c, hc, heval⟩ := List.mem_map.mp h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    exact ⟨i, heval.symm⟩
  · rintro ⟨i, rfl⟩
    exact mem_smallFunctions ⟨.output i, Nat.le_refl _, fun _ => rfl⟩

private theorem programs_length_le {n t w : Nat} (hw : n + t + 2 ≤ w) :
    (programs n t).length ≤ w * (16 * w^2)^t := by
  induction t generalizing n with
  | zero => simpa [programs] using (show n ≤ w by omega)
  | succ t ih =>
    let k := 16 * w^2
    have hn : n ≤ w := by omega
    have hw1 : 1 ≤ w := by omega
    have hsquare : w ≤ w*w := by simpa using Nat.mul_le_mul_left w hw1
    have hnsquare := Nat.mul_le_mul hn hn
    have hk : 1 ≤ k := by dsimp [k]; rw [Nat.pow_succ, Nat.pow_one]; omega
    have hgate : (gateChoices n).length + 1 ≤ k := by
      simp [gateChoices, length_pairWith, k, Nat.pow_succ]
      omega
    have hsub : (programs (n+1) t).length ≤ w * k^t := ih (by omega)
    have hpow : 0 < k^t := Nat.pow_pos (by omega : 0 < k)
    have hfirst : n ≤ w * k^t := Nat.le_trans hn (by
      simpa using Nat.mul_le_mul_left w (show 1 ≤ k^t by omega))
    simp only [programs, List.length_append, List.length_ofFn, length_pairWith]
    change n + (gateChoices n).length * (programs (n+1) t).length ≤ w * k^(t+1)
    calc
      _ ≤ w * k^t + (gateChoices n).length * (w * k^t) :=
        Nat.add_le_add hfirst (Nat.mul_le_mul_left _ hsub)
      _ = ((gateChoices n).length + 1) * (w * k^t) := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      _ ≤ k * (w * k^t) := Nat.mul_le_mul_right _ hgate
      _ = w * k^(t+1) := by rw [Nat.pow_succ]; ac_rfl

theorem smallFunctions_length_le (n t : Nat) :
    (smallFunctions n t).length ≤ circuitCountBound n t := by
  have h := programs_length_le (n := n) (t := t) (Nat.le_refl _)
  have hw : n + t + 2 ≤ (t+1) * (n+t+2) := by
    simpa using Nat.mul_le_mul_right (n+t+2) (show 1 ≤ t+1 by omega)
  exact Nat.le_trans (by simpa [smallFunctions] using h) (Nat.mul_le_mul_right _ hw)

end PnpResearch
