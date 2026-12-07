import PnpResearch.MarkedBindingBudget
import PnpResearch.ProjectionPolarity
import PnpResearch.ProjectedAnchorChild

namespace PnpResearch.AnchorProjection

open GroupForest RefinedSchedule ProjectionBinding PrivateProjection PhysicalPinReduction

private theorem name_length (d : CutSchedule w) (id : Nat) (name : Fin w → Nat) :
    (AnchorFailure.outputNames d id name).length = selectors d := by
  induction d generalizing id with
  | outputs => simp [AnchorFailure.outputNames,selectors]
  | gate _ _ _ _ _ ih => exact ih _ _

private theorem name_values (d : CutSchedule w) (id : Nat) (name : Fin w → Nat) (v : Nat → Bool)
    (eqs : equations d id name v) :
    (AnchorFailure.outputNames d id name).map v = (d.observe (fun i => v (name i))).2 := by
  induction d generalizing id with
  | outputs => simp [AnchorFailure.outputNames,CutSchedule.observe,List.map_map,Function.comp_def]
  | gate f l r cut rest ih =>
    have h := ih _ _ eqs.2
    have e : (fun i => v (Fin.cases (motive := fun _ => Nat) id name i)) =
        extend (f (v (name l)) (v (name r))) (fun i => v (name i)) :=
      funext (fun i => Fin.cases eqs.1 (fun _ => rfl) i)
    rw [e] at h
    cases cut <;> exact h

private theorem physical_size (d : CutSchedule w) :
    PinMatchingAudit.gates d = (internalUses d).length := by
  induction d <;> simp_all [PinMatchingAudit.gates,internalUses]

/-- Every high-deficit physical parent has a costed smaller child or the
explicit terminal bound, without any projection or counting assumption. -/
theorem physical_lowering : LowersLarge H L := by
  intro w a large as prim traces
  let steps := program as a.circuit
  let names := retained w steps
  let K := ((many a.circuit).map (fun t => (Group.cut as t).failures)).sum
  obtain ⟨bit,polarity⟩ := accepted_sign a (by omega)
  obtain ⟨out,sel⟩ := List.length_eq_one_iff.mp ((name_length a.circuit w Fin.val).trans a.one)
  have v (j : Fin w) : ∃ i k, as i j.val ≠ as k j.val := by
    obtain ⟨i,k,ne⟩ := a.varies j
    exact ⟨i,k,by simpa [prim] using ne⟩
  obtain ⟨s,bind,raw,vary,single,original⟩ := physical_binding as a.first a.circuit
    a.essential traces v out (by simp [sel])
  have ⟨leaves,old,inc⟩ := MarkedBindingBudget.physical_budget as a.circuit a.essential traces a.one a.trimmed bind
  have charged := s.compiled_bit bit (fun i => initialEnv names (as i)) raw single vary (3*K+2)
    (by simpa only [K,Nat.add_assoc] using inc)
  obtain ⟨c,arity,anch,lifts,sz⟩ := charged
  let env : Fin (names.length+1) → Literal names.length := Fin.cases (.fixed false) (fun i => .wire i false)
  have view (x : Assignment names.length) : (fun i => (env i).value x) = extend false x := by
    funext j; exact Fin.cases rfl (fun i => by simp [env,Literal.value,extend]) j
  let base := fun i => project w steps (a.anchors i)
  have anchorView i : initialEnv names (as i) = extend false (base i) := by
    exact (initialEnv_project w steps (as i)).trans (congrArg (fun u => extend false (project w steps u))
      (funext (prim i)))
  have child := child_of_residual a c env base
    (fun j => a.varies ⟨names[j],retained_lt w steps j⟩) (fun x => by simp [arity])
    (fun i => by
      rw [view,← anchorView,anch,original]
      have h := name_values a.circuit w Fin.val (as i) (traces i)
      rw [sel,show (fun j : Fin w => as i j.val) = a.anchors i from funext (prim i),
        (polarity _).mp (a.accepted i)] at h
      simp_all) (project w steps) (fun x hx => by
        rw [view] at hx
        obtain ⟨y,hout,back⟩ := physical_lift as a.circuit a.essential traces out sel s bind x (s.recover _)
        rw [lifts _ hx] at hout
        exact ⟨y,(polarity y).mpr hout,back⟩)
  refine ⟨names.length,c.size,?_,?_,child⟩
  · simpa only [program_selected_width] using physical_width as a.circuit
  · rw [leaves,old,physical_size] at sz
    exact sz

end PnpResearch.AnchorProjection
