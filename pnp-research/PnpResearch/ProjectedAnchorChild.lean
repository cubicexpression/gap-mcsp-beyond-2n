import PnpResearch.AnchorProjectionInterface

namespace PnpResearch.AnchorProjection

open GroupForest PhysicalPinReduction

theorem output_length (d : CutSchedule w) (x : Assignment w) :
    (d.observe x).2.length = selectors d := by
  induction d with
  | outputs ls => simp [CutSchedule.observe,selectors]
  | gate f l r cut rest ih => cases cut <;> exact ih _

theorem full_catalog {m} (cat : List (Assignment m)) (full : ∀ x, x ∈ cat) :
    m ≤ cat.length.log2 := by
  let all := (List.finRange _).map (indexAssignment m)
  have nd : all.Nodup := (List.nodup_finRange _).map _ (fun a b ne eq => ne (by
    simpa only [assignmentIndex_indexAssignment] using congrArg assignmentIndex eq))
  have h := nd.length_le_of_subset (fun x _ => full x)
  have p : 2^m ≤ cat.length := by simpa [all] using h
  exact (Nat.le_log2 (by have := Nat.two_pow_pos m; omega)).mpr p

/-- On a wide instance with a small acceptance catalog, exactly one output
bit can be accepted. This picks the sign used by the projection. -/
theorem accepted_sign (a : Anchored w H L) (wide : H < w) :
    ∃ bit : Bool, ∀ x, a.accept (a.circuit.observe x).2 ↔ (a.circuit.observe x).2 = [bit] := by
  have single (x : Assignment w) : ∃ b, (a.circuit.observe x).2 = [b] := by
    apply List.length_eq_one_iff.mp
    rw [output_length,a.one]
  obtain ⟨b,hb⟩ := single (a.anchors a.first)
  have acceptB := a.accepted a.first
  rw [hb] at acceptB
  refine ⟨b,fun x => ⟨fun hx => ?_,fun eq => eq ▸ acceptB⟩⟩
  obtain ⟨v,hv⟩ := single x
  by_cases same : v=b
  · simpa [same] using hv
  · exfalso
    have full (z : Assignment w) : z ∈ a.catalog := by
      obtain ⟨u,hu⟩ := single z
      apply a.covers
      rw [hu]
      rw [hv] at hx
      cases v <;> cases b <;> cases u <;> simp_all
    have := full_catalog a.catalog full
    have := a.logBound
    omega

/-- Supply a real compiled residual on a signed input map. Every accepted
child must be the projection of an accepted parent. Hence mapping the
parent catalog suffices even if it contains duplicates. A constant child
is terminal because its accepting fiber then occupies its entire cube. -/
theorem child_of_residual (parent : Anchored w H L) (c : Residual u) (env : Fin u → Literal m)
    (base : Fin L → Assignment m) (varies : ∀ j, ∃ i k, base i j ≠ base k j)
    (one : ∀ x : Assignment m, (c.eval (fun i => (env i).value x)).length ≤ 1)
    (yes : ∀ i, c.eval (fun j => (env j).value (base i)) = [true])
    (project : Assignment w → Assignment m)
    (liftYes : ∀ x : Assignment m, c.eval (fun i => (env i).value x) = [true] →
      ∃ y, parent.accept (parent.circuit.observe y).2 ∧ project y = x) :
    (2*m-c.size)*(2*m-c.size) ≤ 100*m*(H+1) ∨
      ∃ child : Anchored m H L, (internalUses child.circuit).length ≤ c.size := by
  obtain ⟨net,decode,tr,sz,agree,arity⟩ := NormalizeBinaryDAG.residual_core_on c env
  let cat := parent.catalog.map project
  have cap : cat.length.log2 ≤ H := by simpa [cat] using parent.logBound
  let acc (bs : List Bool) := decode bs = [true]
  have covered (x : Assignment m) (hx : acc (net.core.observe x).2) : x ∈ cat := by
    obtain ⟨y,hy,h⟩ := liftYes x ((agree x).symm.trans hx)
    exact List.mem_map.mpr ⟨y,parent.covers y hy,h⟩
  have anchors i : acc (net.core.observe (base i)).2 := (agree _).trans (yes i)
  by_cases positive : 0 < selectors net.core
  · have count := Nat.le_trans (arity (base parent.first)) (one (base parent.first))
    exact Or.inr ⟨⟨net.core,by omega,net.core_essential,net.core_trimmed tr,
      acc,parent.first,base,varies,anchors,cat,covered,cap,by simpa [cat] using parent.failureBudget⟩,by simpa [net.core_size] using sz⟩
  · have empty (x : Assignment m) : (net.core.observe x).2 = [] :=
      List.length_eq_zero_iff.mp (by rw [output_length]; omega)
    have anchor := anchors parent.first
    rw [empty] at anchor
    have full := full_catalog cat fun x => covered x (by rw [empty]; exact anchor)
    have small : 2*m-c.size ≤ 2*m := Nat.sub_le _ _
    have rhs : 2*m-c.size ≤ 2*(H+1) := by omega
    have b := Nat.mul_le_mul small rhs
    have sc : 2*m*(2*(H+1)) ≤ 100*m*(H+1) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    exact Or.inl (Nat.le_trans b sc)

end PnpResearch.AnchorProjection
