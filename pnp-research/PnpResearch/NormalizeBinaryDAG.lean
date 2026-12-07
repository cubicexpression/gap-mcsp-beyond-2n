import PnpResearch.PhysicalPinReduction
import PnpResearch.GroupForestAudit

namespace PnpResearch.NormalizeBinaryDAG

open PhysicalPinReduction (Literal)

/-- The output selector is allowed a free sign or constant. Each charged
gate depends on both of its distinct operands. -/
inductive Net : Nat → Type where
  | outputs (ls : List (Literal w)) : Net w
  | gate (op : SignedPathGate) (left right : Fin w) (distinct : left ≠ right)
      (rest : Net (w+1)) : Net w

def Net.eval : Net w → Assignment w → List Bool
  | .outputs ls, x => ls.map (Literal.value x)
  | .gate f l r _ rest, x => rest.eval (extend (f.eval (x l) (x r)) x)

def Net.size : Net w → Nat
  | .outputs _ => 0
  | .gate _ _ _ _ rest => rest.size+1

private def shift : Literal w → Literal (w+1)
  | .fixed b => .fixed b
  | .wire i s => .wire i.succ s

private theorem shift_eval (a : Literal w) (x : Assignment w) (z : Bool) :
    (shift a).value (extend z x) = a.value x := by cases a <;> rfl

private theorem unary (f : Bool → Bool) (i : Fin w) :
    ∃ a : Literal w, ∀ x, a.value x = f (x i) := by
  cases h₀ : f false <;> cases h₁ : f true
  · exact ⟨.fixed false,fun x => by cases e : x i <;> simp [Literal.value,h₀,h₁]⟩
  · exact ⟨.wire i false,fun x => by cases e : x i <;> simp [Literal.value,e,h₀,h₁]⟩
  · exact ⟨.wire i true,fun x => by cases e : x i <;> simp [Literal.value,e,h₀,h₁]⟩
  · exact ⟨.fixed true,fun x => by cases e : x i <;> simp [Literal.value,h₀,h₁]⟩

private theorem normalizeGate (f : Bool → Bool → Bool) (a b : Literal w) :
    (∃ v : Literal w, ∀ x, v.value x = f (a.value x) (b.value x)) ∨
    (∃ g : SignedPathGate, ∃ i j : Fin w, i ≠ j ∧
      ∀ x, g.eval (x i) (x j) = f (a.value x) (b.value x)) := by
  cases a with
  | fixed v =>
    cases b with
    | fixed u => exact Or.inl ⟨.fixed (f v u),fun _ => rfl⟩
    | wire j s => exact Or.inl (unary (fun z => f v (z ^^ s)) j)
  | wire i t =>
    cases b with
    | fixed u => exact Or.inl (unary (fun z => f (z ^^ t) u) i)
    | wire j s =>
      by_cases same : i=j
      · subst j
        exact Or.inl (unary (fun z => f (z ^^ t) (z ^^ s)) i)
      · let op := fun a b => f (a ^^ t) (b ^^ s)
        by_cases left : ∃ y, op false y ≠ op true y
        · by_cases right : ∃ x, op x false ≠ op x true
          · obtain ⟨g,good⟩ := SignedPathGate.exists_for_essential op left right
            exact Or.inr ⟨g,i,j,same,fun x => good (x i) (x j)⟩
          · obtain ⟨v,good⟩ := unary (fun x => op x false) i
            refine Or.inl ⟨v,fun x => ?_⟩
            rw [good]; change _ = op _ _
            cases bit : x j with
            | false => rfl
            | true => exact Classical.byContradiction (fun h => right ⟨x i,h⟩)
        · obtain ⟨v,good⟩ := unary (op false) j
          refine Or.inl ⟨v,fun x => ?_⟩
          rw [good]; change _ = op _ _
          cases bit : x i with
          | false => rfl
          | true => exact Classical.byContradiction (fun h => left ⟨x j,h⟩)

/-- Compile all sixteen binary gate types using actual frontier aliases.
Every output, including an early or repeated selector, agrees pointwise.
Adding a shared gate makes its one stored value available to all readers. -/
theorem normalize (d : CutSchedule m) (env : Fin m → Literal w) :
    ∃ net : Net w, net.size ≤ PinMatchingAudit.gates d ∧
      ∀ x, net.eval x = (d.observe (fun i => (env i).value x)).2 := by
  induction d generalizing w with
  | outputs outs => exact ⟨.outputs (outs.map env),Nat.le_refl 0,fun _ => by
      simp [Net.eval,CutSchedule.observe,List.map_map,Function.comp_def]⟩
  | gate f l r cut rest ih =>
    rcases normalizeGate f (env l) (env r) with ⟨out,eqn⟩ | ⟨g,i,j,ne,eqn⟩
    · obtain ⟨net,size,agree⟩ := ih (Fin.cases out env)
      refine ⟨net,by simp only [PinMatchingAudit.gates]; omega,fun x => ?_⟩
      have eq : (fun k => ((Fin.cases out env k : Literal w)).value x) =
          extend (f ((env l).value x) ((env r).value x)) (fun k => (env k).value x) := by
        funext k; exact Fin.cases (eqn x) (fun _ => rfl) k
      rw [agree,eq]; cases cut <;> rfl
    · let view : Fin (_+1) → Literal (w+1) :=
        Fin.cases (.wire 0 false) (fun k => shift (env k))
      obtain ⟨net,size,agree⟩ := ih view
      refine ⟨.gate g i j ne net,Nat.succ_le_succ size,fun x => ?_⟩
      change net.eval _ = _
      rw [agree]
      have eq : (fun k => (view k).value (extend (g.eval (x i) (x j)) x)) =
          extend (f ((env l).value x) ((env r).value x)) (fun k => (env k).value x) := by
        funext k
        exact Fin.cases (by simpa [view,Literal.value,extend] using eqn x)
          (fun u => shift_eval (env u) x _) k
      rw [eq]; cases cut <;> rfl

private def flip (sign : Bool) : Literal w → Literal w
  | .fixed b => .fixed (b ^^ sign)
  | .wire i s => .wire i (s ^^ sign)

private def substitute (env : Fin m → Literal w) : Literal m → Literal w
  | .fixed b => .fixed b
  | .wire i s => flip s (env i)

private theorem substitute_eval (a : Literal m) (env : Fin m → Literal w) (x : Assignment w) :
    (substitute env a).value x = a.value (fun i => (env i).value x) := by
  cases a with
  | fixed => rfl
  | wire i s => cases h : env i <;> simp [substitute,flip,h,Literal.value]

/-- Reindex an already normalized DAG through constants and signed
aliases, eliminating any gates that become unary in the process. -/
theorem specialize (d : Net m) (env : Fin m → Literal w) :
    ∃ net : Net w, net.size ≤ d.size ∧ ∀ x, net.eval x = d.eval (fun i => (env i).value x) := by
  induction d generalizing w with
  | outputs outs => exact ⟨.outputs (outs.map (substitute env)),Nat.le_refl 0,fun x => by
      simp [Net.eval,List.map_map,Function.comp_def,substitute_eval]⟩
  | gate f l r ne rest ih =>
    rcases normalizeGate f.eval (env l) (env r) with ⟨out,eqn⟩ | ⟨g,i,j,hij,eqn⟩
    · obtain ⟨net,le,agree⟩ := ih (Fin.cases out env)
      refine ⟨net,by simp only [Net.size]; omega,fun x => ?_⟩
      have eq : (fun k => (Fin.cases (motive := fun _ => Literal w) out env k).value x) =
          extend (f.eval ((env l).value x) ((env r).value x)) (fun k => (env k).value x) := by
        funext k; exact Fin.cases (eqn x) (fun _ => rfl) k
      rw [agree,eq]; rfl
    · let view : Fin (_+1) → Literal (w+1) := Fin.cases (.wire 0 false) (fun k => shift (env k))
      obtain ⟨net,le,agree⟩ := ih view
      refine ⟨.gate g i j hij net,Nat.succ_le_succ le,fun x => ?_⟩
      change net.eval _ = _
      rw [agree]
      have eq : (fun k => (view k).value (extend (g.eval (x i) (x j)) x)) =
          extend (f.eval ((env l).value x) ((env r).value x)) (fun k => (env k).value x) := by
        funext k
        exact Fin.cases (by simpa [view,Literal.value,extend] using eqn x) (fun u => shift_eval (env u) x _) k
      rw [eq]; rfl

private def litReads (i : Fin w) : Literal w → Bool
  | .fixed _ => false
  | .wire j _ => i == j

def Net.uses (d : Net w) (i : Fin w) : Nat :=
  match d with
  | .outputs outs => outs.countP (litReads i)
  | .gate _ l r _ rest => (if i=l then 1 else 0) + (if i=r then 1 else 0) + rest.uses i.succ

def Net.Trimmed : Net w → Prop
  | .outputs _ => True
  | .gate _ _ _ _ rest => 0 < rest.uses 0 ∧ rest.Trimmed

private theorem same_on_used (d : Net w) (x y : Assignment w)
    (same : ∀ i, 0 < d.uses i → x i=y i) : d.eval x = d.eval y := by
  induction d with
  | outputs outs =>
    apply List.map_congr_left
    intro lit hm
    cases lit with
    | fixed => rfl
    | wire j s =>
      have used : 0 < outs.countP (litReads j) := List.countP_pos_iff.mpr
        ⟨.wire j s,hm,by simp [litReads]⟩
      simp [Literal.value,same j used]
  | gate f l r ne rest ih =>
    have sl := same l (by simp [Net.uses]; omega)
    have sr := same r (by simp [Net.uses]; omega)
    apply ih
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp [extend,sl,sr]
    · intro h
      exact same i (by simp only [Net.uses]; omega)

private theorem delete_dead (d : Net w) (bad : ¬d.Trimmed) :
    ∃ net : Net w, net.size < d.size ∧ ∀ x, net.eval x = d.eval x := by
  induction d with
  | outputs => exact False.elim (bad True.intro)
  | @gate m f l r ne rest ih =>
    by_cases live : 0 < rest.uses 0
    · obtain ⟨sm,le,eq⟩ := ih (fun ht => bad ⟨live,ht⟩)
      exact ⟨.gate f l r ne sm,Nat.succ_lt_succ le,fun _ => eq _⟩
    · let env : Fin (m+1) → Literal m := Fin.cases (.fixed false) (fun i => .wire i false)
      obtain ⟨net,le,eq⟩ := specialize rest env
      refine ⟨net,by simp only [Net.size]; omega,fun x => ?_⟩
      rw [eq]
      apply same_on_used
      intro k
      refine Fin.cases ?_ (fun i => ?_) k
      · exact fun h => (live h).elim
      · simp [env,Literal.value,extend]

theorem trim (d : Net w) : ∃ net : Net w, net.Trimmed ∧ net.size ≤ d.size ∧
    ∀ x, net.eval x = d.eval x := by
  classical
  by_cases ok : d.Trimmed
  · exact ⟨d,ok,Nat.le_refl _,fun _ => rfl⟩
  · obtain ⟨sm,lt,same⟩ := delete_dead d ok
    obtain ⟨net,h,le,eq⟩ := trim sm
    exact ⟨net,h,Nat.le_trans le (Nat.le_of_lt lt),fun x => (eq x).trans (same x)⟩
termination_by d.size

theorem normalized_trimmed (d : CutSchedule w) :
    ∃ net : Net w, net.Trimmed ∧ net.size ≤ PinMatchingAudit.gates d ∧
      ∀ x, net.eval x = (d.observe x).2 := by
  obtain ⟨c,le,eval⟩ := normalize d (fun i => Literal.wire i false)
  obtain ⟨net,h,le',eq⟩ := trim c
  exact ⟨net,h,Nat.le_trans le' le,fun x => by simpa [Literal.value] using (eq x).trans (eval x)⟩

private def rawSelectors : List (Literal w) → List (Fin w)
  | [] => []
  | .fixed _ :: rest => rawSelectors rest
  | .wire i _ :: rest => i :: rawSelectors rest

private def decodeSelectors : List (Literal w) → List Bool → List Bool
  | [], _ => []
  | .fixed b :: rest, bits => b :: decodeSelectors rest bits
  | .wire _ sign :: rest, bits => (bits.headD false ^^ sign) :: decodeSelectors rest bits.tail

/-- A normalized core in the same physical model as the group partition.
Constant outputs and selector signs are read by the final predicate. -/
def Net.core : Net w → CutSchedule w
  | .outputs ls => .outputs (rawSelectors ls)
  | .gate op l r _ rest => .gate op.eval l r false rest.core

def Net.decode : Net w → List Bool → List Bool
  | .outputs ls => decodeSelectors ls
  | .gate _ _ _ _ rest => rest.decode

theorem Net.core_eval (d : Net w) (x : Assignment w) :
    d.decode (d.core.observe x).2 = d.eval x := by
  induction d with
  | outputs ls =>
    change decodeSelectors ls ((rawSelectors ls).map x) = ls.map (Literal.value x)
    induction ls with
    | nil => rfl
    | cons a ls ih => cases a <;> simp [decodeSelectors,rawSelectors,Literal.value,ih]
  | gate _ _ _ _ _ ih => exact ih _

theorem Net.core_uses (d : Net w) (i : Fin w) : GroupForest.uses d.core i = d.uses i := by
  induction d with
  | outputs ls =>
    change (rawSelectors ls).count i = ls.countP (litReads i)
    induction ls generalizing i with
    | nil => rfl
    | cons a ls ih =>
      cases a with
      | fixed b => simp [rawSelectors,litReads,ih]
      | wire j sign =>
        by_cases e : i=j <;> simp [rawSelectors,litReads,e,Ne.symm,ih]
  | gate f l r _ _ ih =>
    simp only [core,GroupForest.uses,Net.uses,ih]
    by_cases hl : i=l <;> by_cases hr : i=r <;> simp_all [Ne.symm]

theorem Net.core_trimmed (d : Net w) (ht : d.Trimmed) :
    ∀ k ∈ GroupForest.internalUses d.core, 0 < k := by
  induction d with
  | outputs ls => simp [core,GroupForest.internalUses]
  | gate f l r _ rest ih =>
    change ∀ k ∈ GroupForest.uses rest.core 0 :: _, 0 < k
    intro k hk
    rcases List.mem_cons.mp hk with rfl | h
    · simpa [Net.core_uses] using ht.1
    · exact ih ht.2 k h

theorem Net.core_size (d : Net w) : (GroupForest.internalUses d.core).length = d.size := by
  induction d <;> simp_all [Net.core,GroupForest.internalUses,Net.size]

def Essential : CutSchedule w → Prop
  | .outputs _ => True
  | .gate f l r _ rest => l ≠ r ∧ (∃ op : SignedPathGate, ∀ x y, op.eval x y = f x y) ∧ Essential rest

theorem Net.core_essential (d : Net w) : Essential d.core := by
  induction d with
  | outputs => trivial
  | gate f l r ne rest ih => exact ⟨ne,⟨f,fun _ _ => rfl⟩,ih⟩

private theorem selectors_le (ls : List (Literal w)) : (rawSelectors ls).length ≤ ls.length := by
  induction ls with
  | nil => simp [rawSelectors]
  | cons a ls ih => cases a <;> simp [rawSelectors] <;> omega

theorem Net.selector_bound (net : Net w) (x : Assignment w) :
    GroupForest.selectors net.core ≤ (net.eval x).length := by
  induction net with
  | outputs ls => simpa [Net.core, GroupForest.selectors, Net.eval] using selectors_le ls
  | gate _ _ _ _ _ ih => exact ih _

private def bare : PhysicalPinReduction.Residual w → CutSchedule w
  | .outputs ls => .outputs (rawSelectors ls)
  | .gate f l r rest => .gate f l r false (bare rest)

private def decodeResidual : PhysicalPinReduction.Residual w → List Bool → List Bool
  | .outputs ls => decodeSelectors ls
  | .gate _ _ _ rest => decodeResidual rest

private theorem bare_eval (c : PhysicalPinReduction.Residual w) (x : Assignment w) :
    decodeResidual c ((bare c).observe x).2 = c.eval x := by
  induction c with
  | outputs ls => exact (Net.outputs ls).core_eval x
  | gate _ _ _ _ ih => exact ih _

private theorem bare_size (c : PhysicalPinReduction.Residual w) :
    PinMatchingAudit.gates (bare c) = c.size := by
  induction c <;> simp_all [bare, PinMatchingAudit.gates, PhysicalPinReduction.Residual.size]

private theorem bare_length (c : PhysicalPinReduction.Residual w) (x : Assignment w) :
    ((bare c).observe x).2.length ≤ (c.eval x).length := by
  induction c with
  | outputs ls => simpa [bare, CutSchedule.observe, PhysicalPinReduction.Residual.eval] using selectors_le ls
  | gate _ _ _ _ ih => exact ih _

/-- An arbitrary initial signed input map also permits the fixed sentinel
used by named programs to be eliminated without paying an extra gate. -/
theorem residual_core_on (c : PhysicalPinReduction.Residual u) (env : Fin u → Literal w) :
    ∃ net : Net w, ∃ decode : List Bool → List Bool,
      net.Trimmed ∧ net.size ≤ c.size ∧
      (∀ x, decode (net.core.observe x).2 = c.eval (fun i => (env i).value x)) ∧
      ∀ x, GroupForest.selectors net.core ≤ (c.eval (fun i => (env i).value x)).length := by
  obtain ⟨n,nsz,neval⟩ := normalize (bare c) env
  obtain ⟨net,tr,le,eq⟩ := trim n
  rw [bare_size] at nsz
  have same := fun x => (eq x).trans (neval x)
  exact ⟨net, fun bits => decodeResidual c (net.decode bits), tr, Nat.le_trans le nsz,
    fun x => by dsimp only; rw [net.core_eval,same,bare_eval],
    fun x => by have h := net.selector_bound x; rw [same] at h; exact Nat.le_trans h (bare_length c _)⟩

/-- Normalize and trim the actual residual emitted by the template compiler.
Its final decoder absorbs signed outputs and constants for free. -/
theorem residual_core (c : PhysicalPinReduction.Residual w) :
    ∃ net : Net w, ∃ decode : List Bool → List Bool,
      net.Trimmed ∧ net.size ≤ c.size ∧
      (∀ x, decode (net.core.observe x).2 = c.eval x) ∧
      ∀ x, GroupForest.selectors net.core ≤ (c.eval x).length := by
  simpa [Literal.value] using residual_core_on c (fun i => Literal.wire i false)

end PnpResearch.NormalizeBinaryDAG
