import PnpResearch.SharingSimulation

namespace PnpResearch

private theorem uses_rename_at {n m : Nat} (c : Circuit n) (ρ : Fin n → Fin m)
    (i : Fin n) (j : Fin m) (h : ∀ z, j = ρ z ↔ i = z) :
    (c.rename ρ).uses j = c.uses i := by
  induction c generalizing m with
  | output z => simp only [Circuit.rename, Circuit.uses, h]
  | gate g rest ih =>
    have hg : (g.rename ρ).uses j = g.uses i := by cases g <;> simp [Gate.uses, Gate.rename, h]
    simp only [Circuit.rename, Circuit.uses, hg]
    rw [ih (liftRename ρ) i.succ j.succ]
    intro z
    exact Fin.cases (by simp [liftRename, Fin.succ_ne_zero])
      (fun a => by simpa [liftRename] using h a) z

private theorem uses_rename_absent {n m : Nat} (c : Circuit n) (ρ : Fin n → Fin m)
    (j : Fin m) (h : ∀ z, j ≠ ρ z) : (c.rename ρ).uses j = 0 := by
  induction c generalizing m with
  | output z => simp [Circuit.rename, Circuit.uses, h]
  | gate g rest ih =>
    have hg : (g.rename ρ).uses j = 0 := by cases g <;> simp [Gate.uses, Gate.rename, h]
    simp only [Circuit.rename, Circuit.uses, hg, Nat.zero_add]
    apply ih
    intro z
    exact Fin.cases (by simp [liftRename, Fin.succ_ne_zero])
      (fun a => by simpa [liftRename] using h a) z

private theorem shared_rename {n m : Nat} (c : Circuit n) (ρ : Fin n → Fin m) :
    (c.rename ρ).sharedGateCount = c.sharedGateCount := by
  induction c generalizing m with
  | output => rfl
  | gate g rest ih =>
    simp only [Circuit.rename, Circuit.sharedGateCount, ih]
    rw [uses_rename_at rest (liftRename ρ) 0 0]
    intro z
    exact Fin.cases (by simp [liftRename])
      (fun _ => by simp [liftRename, Ne.symm (Fin.succ_ne_zero _)]) z

private theorem input_uses {n : Nat} (c : Circuit n) (i j : Fin n) :
    (c.andInput i).uses j = c.uses j + (if j=i then 1 else 0) ∧
    (c.orInput i).uses j = c.uses j + (if j=i then 1 else 0) := by
  induction c with
  | output k =>
    simp [Circuit.andInput, Circuit.orInput, Circuit.uses, Gate.uses, Fin.succ_ne_zero, Nat.add_comm]
  | gate g rest ih =>
    obtain ⟨ha, hb⟩ := ih i.succ j.succ
    simp [Circuit.andInput, Circuit.orInput, Circuit.uses, ha, hb, Nat.add_assoc]

private theorem input_shared {n : Nat} (c : Circuit n) (i : Fin n) :
    (c.andInput i).sharedGateCount = c.sharedGateCount ∧
    (c.orInput i).sharedGateCount = c.sharedGateCount := by
  induction c with
  | output => simp [Circuit.andInput, Circuit.orInput, Circuit.sharedGateCount, Circuit.uses]
  | gate g rest ih =>
    obtain ⟨ha, hb⟩ := ih i.succ
    obtain ⟨ua, ub⟩ := input_uses rest i.succ 0
    simp [Circuit.andInput, Circuit.orInput, Circuit.sharedGateCount, ha, hb, ua, ub,
      Ne.symm (Fin.succ_ne_zero _)]

private theorem binary_uses {n : Nat} (c d : Circuit n) (i : Fin n) :
    (c.andCircuit d).uses i = c.uses i + d.uses i ∧
    (c.orCircuit d).uses i = c.uses i + d.uses i := by
  induction c with
  | output j =>
    simpa [Circuit.andCircuit, Circuit.orCircuit, Circuit.uses, Nat.add_comm] using input_uses d j i
  | gate g rest ih =>
    obtain ⟨ha, hb⟩ := ih (d.rename Fin.succ) i.succ
    have hu := uses_rename_at d Fin.succ i i.succ (fun _ => Fin.succ_inj)
    simp [Circuit.andCircuit, Circuit.orCircuit, Circuit.uses, ha, hb, hu, Nat.add_assoc]

private theorem binary_shared {n : Nat} (c d : Circuit n) :
    (c.andCircuit d).sharedGateCount = c.sharedGateCount + d.sharedGateCount ∧
    (c.orCircuit d).sharedGateCount = c.sharedGateCount + d.sharedGateCount := by
  induction c with
  | output j => simpa [Circuit.andCircuit, Circuit.orCircuit, Circuit.sharedGateCount] using input_shared d j
  | gate g rest ih =>
    obtain ⟨ha, hb⟩ := ih (d.rename Fin.succ)
    obtain ⟨ua, ub⟩ := binary_uses rest (d.rename Fin.succ) 0
    have hz := uses_rename_absent d Fin.succ 0 (fun j => Ne.symm (Fin.succ_ne_zero j))
    simp only [Circuit.andCircuit, Circuit.orCircuit, Circuit.sharedGateCount, ha, hb,
      ua, ub, hz, Nat.add_zero, shared_rename]
    omega

/-- Compile every occurrence separately. The selected output of a subtree
is consumed by exactly one parent, even if input literals repeat. -/
theorem Formula.exists_unshared_circuit {n : Nat} (f : Formula n) :
    ∃ c : Circuit n, c.sharedGateCount = 0 ∧ c.size ≤ 2 * f.leaves ∧
      ∀ x, c.eval x = f.eval x := by
  suffices strong : ∃ c : Circuit n, c.sharedGateCount = 0 ∧ c.size + 1 ≤ 2 * f.leaves ∧
      ∀ x, c.eval x = f.eval x by
    obtain ⟨c, hz, hs, he⟩ := strong
    exact ⟨c, hz, by omega, he⟩
  induction f with
  | literal i p =>
    cases p
    · exact ⟨.gate (.neg i) (.output 0), rfl, by simp [Circuit.size, Formula.leaves], fun _ => rfl⟩
    · exact ⟨.output i, rfl, by simp [Circuit.size, Formula.leaves], fun _ => rfl⟩
  | constant b => exact ⟨Circuit.constant b, rfl,
      by simp [Circuit.constant, Circuit.size, Formula.leaves], fun _ => rfl⟩
  | conj a b ha hb =>
    obtain ⟨u, hu, su, eu⟩ := ha
    obtain ⟨v, hv, sv, ev⟩ := hb
    exact ⟨u.andCircuit v, by simp [(binary_shared u v).1, hu, hv],
      by simp only [Circuit.size_andCircuit, Formula.leaves, Nat.mul_add]; omega,
      fun x => by simp [Circuit.eval_andCircuit, eu, ev, Formula.eval]⟩
  | disj a b ha hb =>
    obtain ⟨u, hu, su, eu⟩ := ha
    obtain ⟨v, hv, sv, ev⟩ := hb
    exact ⟨u.orCircuit v, by simp [(binary_shared u v).2, hu, hv],
      by simp only [Circuit.size_orCircuit, Formula.leaves, Nat.mul_add]; omega,
      fun x => by simp [Circuit.eval_orCircuit, eu, ev, Formula.eval]⟩

end PnpResearch
