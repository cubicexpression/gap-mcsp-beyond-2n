import PnpResearch.AffineFrontExtraction
import PnpResearch.SameRawNormalization

/-! Topological gate-list intermediate representation (`GateListIR`) bridging
`CutSchedule w` and `AffineFrontExtraction.ordered`. Compiles any well-formed
gate list back to `CutSchedule w` while preserving exact gate count, single
selector, pointwise output, chronological `values`, and `internalUses` (hence
`Trimmed` and `excess`). -/

namespace PnpResearch.GateListIR

open GroupForest PinMatchingAudit AffineFrontExtraction SameRawNormalization
open scoped Classical

/-- Every gate in `gs` reads only already-available wire IDs in `seen`, and `out`
is available at the end. -/
def Ready (seen : List Nat) : List AffineFrontExtraction.Gate → Nat → Prop
  | [], out => out ∈ seen
  | g :: gs, out => g.l ∈ seen ∧ g.r ∈ seen ∧ Ready (g.id :: seen) gs out

/-- All raw IDs `0..w-1` and gate IDs in `gs` are pairwise distinct, and every
gate operand and final output is defined prior to use. -/
def WellFormed (w : Nat) (gs : List AffineFrontExtraction.Gate) (out : Nat) : Prop :=
  (List.range w ++ gs.map AffineFrontExtraction.Gate.id).Nodup ∧
  Ready (List.range w) gs out

/-- Evaluate a gate list sequentially from an initial wire-value environment. -/
def evalFrom (gs : List AffineFrontExtraction.Gate) (env : Nat → Bool) : Nat → Bool :=
  match gs with
  | [] => env
  | g :: rest =>
      let b := g.op (env g.l) (env g.r)
      evalFrom rest (fun v => if v = g.id then b else env v)

/-- Evaluate a gate list on raw input `x : Assignment w`. -/
def evalGates (w : Nat) (gs : List AffineFrontExtraction.Gate) (x : Assignment w) : Nat → Bool :=
  evalFrom gs (fun v => if h : v < w then x ⟨v, h⟩ else false)

/-- Number of physical operand slots (including the final output selector) reading wire `v`. -/
def gateUses (gs : List AffineFrontExtraction.Gate) (out : Nat) (v : Nat) : Nat :=
  (AffineFrontExtraction.reads gs [out]).count v

theorem gateUses_nil (out v : Nat) :
    gateUses [] out v = if out = v then 1 else 0 := by
  by_cases h : out = v <;> simp [gateUses, AffineFrontExtraction.reads, h]

theorem gateUses_cons (g : AffineFrontExtraction.Gate) (gs : List AffineFrontExtraction.Gate)
    (out v : Nat) :
    gateUses (g :: gs) out v =
      (if g.l = v then 1 else 0) + (if g.r = v then 1 else 0) + gateUses gs out v := by
  simp only [gateUses, AffineFrontExtraction.reads, List.flatMap_cons, List.cons_append,
    List.nil_append, List.count_cons]
  by_cases hl : g.l = v <;> by_cases hr : g.r = v <;>
    simp [hl, hr, beq_iff_eq] <;> omega

theorem evalFrom_not_mem (gs : List AffineFrontExtraction.Gate) (env : Nat → Bool) {v : Nat}
    (hnot : v ∉ gs.map AffineFrontExtraction.Gate.id) :
    evalFrom gs env v = env v := by
  induction gs generalizing env with
  | nil => rfl
  | cons g gs ih =>
    have hne : v ≠ g.id := fun eq => hnot (eq ▸ .head _)
    have htail : v ∉ gs.map AffineFrontExtraction.Gate.id := fun hm => hnot (.tail _ hm)
    simp only [evalFrom]
    rw [ih (fun u => if u = g.id then g.op (env g.l) (env g.r) else env u) htail]
    simp [hne]

theorem evalFrom_congr (gs : List AffineFrontExtraction.Gate) (out : Nat) (seen : List Nat)
    (hr : Ready seen gs out) (env₁ env₂ : Nat → Bool)
    (heq : ∀ v ∈ seen, env₁ v = env₂ v) :
    evalFrom gs env₁ out = evalFrom gs env₂ out ∧
      ∀ g ∈ gs, evalFrom gs env₁ g.id = evalFrom gs env₂ g.id := by
  induction gs generalizing seen env₁ env₂ with
  | nil => exact ⟨heq out hr, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons g gs ih =>
    have hb : g.op (env₁ g.l) (env₁ g.r) = g.op (env₂ g.l) (env₂ g.r) := by
      rw [heq g.l hr.1, heq g.r hr.2.1]
    have hnext : ∀ v ∈ g.id :: seen,
        (if v = g.id then g.op (env₁ g.l) (env₁ g.r) else env₁ v) =
        (if v = g.id then g.op (env₂ g.l) (env₂ g.r) else env₂ v) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hmem
      · simp [hb]
      · by_cases eq : v = g.id
        · simp [eq, hb]
        · simp [eq, heq v hmem]
    obtain ⟨hout, hrest⟩ := ih (g.id :: seen) hr.2.2 _ _ hnext
    refine ⟨hout, fun h hh => ?_⟩
    rcases List.mem_cons.mp hh with heq' | htail
    · subst h
      by_cases hdup : g.id ∈ gs.map AffineFrontExtraction.Gate.id
      · obtain ⟨g', hg', hgid⟩ := List.mem_map.mp hdup
        simpa [evalFrom, hgid] using hrest g' hg'
      · simp only [evalFrom, evalFrom_not_mem gs _ hdup, ↓reduceIte, hb]
    · exact hrest h htail

theorem evalFrom_head (g : AffineFrontExtraction.Gate) (gs : List AffineFrontExtraction.Gate)
    (env : Nat → Bool) (hfresh : g.id ∉ gs.map AffineFrontExtraction.Gate.id) :
    evalFrom (g :: gs) env g.id = g.op (env g.l) (env g.r) := by
  simp [evalFrom, evalFrom_not_mem gs _ hfresh]

theorem evalFrom_satisfies (gs : List AffineFrontExtraction.Gate) (seen : List Nat) (out : Nat)
    (hfresh : (seen ++ gs.map AffineFrontExtraction.Gate.id).Nodup)
    (hr : Ready seen gs out) (env : Nat → Bool) :
    ∀ g ∈ gs, evalFrom gs env g.id = g.op (evalFrom gs env g.l) (evalFrom gs env g.r) := by
  induction gs generalizing seen env with
  | nil => intro _ h; contradiction
  | cons g gs ih =>
    have hperm : ((g.id :: seen) ++ gs.map AffineFrontExtraction.Gate.id).Nodup :=
      (List.perm_middle (a := g.id) (l₁ := seen) (l₂ := gs.map AffineFrontExtraction.Gate.id)).nodup_iff.mp hfresh
    have ⟨hnot_seen, hnot_gs⟩ : g.id ∉ seen ∧ g.id ∉ gs.map AffineFrontExtraction.Gate.id := by
      have h1 := (List.nodup_cons.mp hperm).1
      exact ⟨fun h => h1 (List.mem_append_left _ h), fun h => h1 (List.mem_append_right _ h)⟩
    have ⟨_, _, hdisj⟩ := List.nodup_append.mp hfresh
    intro h hh
    rcases List.mem_cons.mp hh with heq' | htail
    · subst h
      have hl_not : g.l ∉ gs.map AffineFrontExtraction.Gate.id :=
        fun hm => hdisj g.l hr.1 g.l (.tail _ hm) rfl
      have hr_not : g.r ∉ gs.map AffineFrontExtraction.Gate.id :=
        fun hm => hdisj g.r hr.2.1 g.r (.tail _ hm) rfl
      have hl_ne : g.l ≠ g.id := fun e => hnot_seen (e ▸ hr.1)
      have hr_ne : g.r ≠ g.id := fun e => hnot_seen (e ▸ hr.2.1)
      simp only [evalFrom, evalFrom_not_mem gs _ hnot_gs, evalFrom_not_mem gs _ hl_not,
        evalFrom_not_mem gs _ hr_not, ↓reduceIte, hl_ne, hr_ne]
    · exact ih (g.id :: seen) hperm hr.2.2 _ h htail

private def slotOf (seen : List Nat) (v : Nat) (hv : v ∈ seen) : Fin seen.length :=
  ⟨seen.idxOf v, List.idxOf_lt_length_of_mem hv⟩

private theorem slotOf_eq {seen : List Nat} (nd : seen.Nodup) {v : Nat} (hv : v ∈ seen)
    (j : Fin seen.length) : slotOf seen v hv = j ↔ v = seen[j] := by
  constructor
  · intro h
    have g : seen[(slotOf seen v hv).val] = v := List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)
    exact g.symm.trans (congrArg (fun k : Fin seen.length => seen[k]) h)
  · intro h
    apply Fin.ext
    simpa [slotOf, h] using nd.idxOf_getElem j.val j.isLt

private def compileAux (seen : List Nat) (gs : List AffineFrontExtraction.Gate) (out : Nat)
    (hr : Ready seen gs out) : CutSchedule seen.length :=
  match gs with
  | [] => .outputs [slotOf seen out hr]
  | g :: rest =>
      .gate g.op (slotOf seen g.l hr.1) (slotOf seen g.r hr.2.1) false
        (compileAux (g.id :: seen) rest out hr.2.2)

private theorem compileAux_spec (seen : List Nat) (gs : List AffineFrontExtraction.Gate) (out : Nat)
    (hr : Ready seen gs out) (hfresh : (seen ++ gs.map AffineFrontExtraction.Gate.id).Nodup) :
    let c := compileAux seen gs out hr
    gates c = gs.length ∧
    selectors c = 1 ∧
    (∀ env : Nat → Bool,
      (c.observe (fun i => env seen[i])).2 = [evalFrom gs env out] ∧
      values c (fun i => env seen[i]) = gs.map (fun g => evalFrom gs env g.id)) ∧
    (∀ j : Fin seen.length, GroupForest.uses c j = gateUses gs out seen[j]) ∧
    internalUses c = gs.map (fun g => gateUses gs out g.id) := by
  have hnd : seen.Nodup := (List.nodup_append.mp hfresh).1
  induction gs generalizing seen with
  | nil =>
    refine ⟨rfl, rfl, fun env => ?_, fun j => ?_, rfl⟩
    · simp [compileAux, CutSchedule.observe, values, evalFrom, slotOf, List.getElem_idxOf]
    · simp only [compileAux, GroupForest.uses, gateUses_nil, List.count_cons, List.count_nil, Nat.zero_add]
      by_cases heq : out = seen[j]
      · have hs : slotOf seen out hr = j := (slotOf_eq hnd hr j).mpr heq
        rw [hs]
        simp [heq]
      · have hs : slotOf seen out hr ≠ j := fun e => heq ((slotOf_eq hnd hr j).mp e)
        have hbf : (slotOf seen out hr == j) = false := by
          cases hb : (slotOf seen out hr == j)
          · rfl
          · exact False.elim (hs (beq_iff_eq.mp hb))
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        simp
        exact heq
  | cons g gs ih =>
    have hperm : ((g.id :: seen) ++ gs.map AffineFrontExtraction.Gate.id).Nodup :=
      (List.perm_middle (a := g.id) (l₁ := seen) (l₂ := gs.map AffineFrontExtraction.Gate.id)).nodup_iff.mp hfresh
    have hnd' : (g.id :: seen).Nodup := (List.nodup_append.mp hperm).1
    have hnot_seen : g.id ∉ seen := (List.nodup_cons.mp hnd').1
    have hnot_gs : g.id ∉ gs.map AffineFrontExtraction.Gate.id :=
      fun hm => (List.nodup_cons.mp hperm).1 (List.mem_append_right _ hm)
    obtain ⟨hsz, hsel, hev, huses, hint⟩ := ih (g.id :: seen) hr.2.2 hperm hnd'
    refine ⟨congrArg (· + 1) hsz, hsel, fun env => ?_, fun j => ?_, ?_⟩
    · let b := g.op (env g.l) (env g.r)
      let env' : Nat → Bool := fun v => if v = g.id then b else env v
      have hl_val : seen[slotOf seen g.l hr.1] = g.l :=
        List.getElem_idxOf (List.idxOf_lt_length_of_mem hr.1)
      have hr_val : seen[slotOf seen g.r hr.2.1] = g.r :=
        List.getElem_idxOf (List.idxOf_lt_length_of_mem hr.2.1)
      have harg : extend (g.op (env seen[slotOf seen g.l hr.1]) (env seen[slotOf seen g.r hr.2.1]))
          (fun i => env seen[i]) = fun i : Fin (g.id :: seen).length => env' (g.id :: seen)[i] := by
        funext i
        refine Fin.cases ?_ (fun k => ?_) i
        · simp [extend, env', b, hl_val, hr_val]
        · have hne : seen[k] ≠ g.id := fun eq => hnot_seen (eq ▸ List.getElem_mem k.isLt)
          have hget : (g.id :: seen)[k.succ] = seen[k] := rfl
          simp only [extend, Fin.cases_succ, env', hget]
          exact (ite_eq_right (fun h => False.elim (hne h))).symm
      obtain ⟨hobs, hvals⟩ := hev env'
      constructor
      · change ((compileAux (g.id :: seen) gs out hr.2.2).observe _).2 = _
        rw [harg, hobs]
        rfl
      · change g.op (env seen[slotOf seen g.l hr.1]) (env seen[slotOf seen g.r hr.2.1]) ::
          values (compileAux (g.id :: seen) gs out hr.2.2) _ = _
        rw [harg, hvals, hl_val, hr_val]
        simp only [List.map_cons, evalFrom, evalFrom_not_mem gs _ hnot_gs, ↓reduceIte, env', b]
    · have htail := huses j.succ
      change GroupForest.uses (compileAux (g.id :: seen) gs out hr.2.2) j.succ = gateUses gs out seen[j] at htail
      have hl := slotOf_eq hnd hr.1 j
      have hr' := slotOf_eq hnd hr.2.1 j
      simp only [compileAux, GroupForest.uses, gateUses_cons, htail]
      by_cases h1 : g.l = seen[j] <;> by_cases h2 : g.r = seen[j]
      · rw [hl.mpr h1, hr'.mpr h2]; simp [h1, h2]
      · rw [hl.mpr h1]
        have hne : slotOf seen g.r hr.2.1 ≠ j := fun e => h2 (hr'.mp e)
        simp only [h1, h2, hne, ↓reduceIte]
      · rw [hr'.mpr h2]
        have hne : slotOf seen g.l hr.1 ≠ j := fun e => h1 (hl.mp e)
        simp only [h1, h2, hne, ↓reduceIte]
      · have hne1 : slotOf seen g.l hr.1 ≠ j := fun e => h1 (hl.mp e)
        have hne2 : slotOf seen g.r hr.2.1 ≠ j := fun e => h2 (hr'.mp e)
        simp only [h1, h2, hne1, hne2, ↓reduceIte]
    · have h0 := huses 0
      change GroupForest.uses (compileAux (g.id :: seen) gs out hr.2.2) 0 = gateUses gs out g.id at h0
      have hl_ne : g.l ≠ g.id := fun e => hnot_seen (e ▸ hr.1)
      have hr_ne : g.r ≠ g.id := fun e => hnot_seen (e ▸ hr.2.1)
      have hmap : gs.map (fun h => gateUses (g :: gs) out h.id) = gs.map (fun h => gateUses gs out h.id) := by
        apply List.map_congr_left
        intro h hh
        have ⟨_, _, hdisj⟩ := List.nodup_append.mp hfresh
        have h1 : g.l ≠ h.id := fun e => hdisj g.l hr.1 h.id (.tail _ (List.mem_map_of_mem hh)) e
        have h2 : g.r ≠ h.id := fun e => hdisj g.r hr.2.1 h.id (.tail _ (List.mem_map_of_mem hh)) e
        simp [gateUses_cons, h1, h2]
      simp only [compileAux, internalUses, List.map_cons, hint, h0]
      rw [hmap, gateUses_cons]
      simp [hl_ne, hr_ne]

private theorem cast_cutSchedule {u v : Nat} (e : u = v) (d : CutSchedule u) :
    gates (e ▸ d) = gates d ∧
    selectors (e ▸ d) = selectors d ∧
    internalUses (e ▸ d) = internalUses d ∧
    (∀ x : Assignment v, ((e ▸ d).observe x).2 = (d.observe (fun i => x (Fin.cast e i))).2 ∧
      values (e ▸ d) x = values d (fun i => x (Fin.cast e i))) ∧
    (∀ j : Fin v, GroupForest.uses (e ▸ d) j = GroupForest.uses d (Fin.cast e.symm j)) := by
  cases e; exact ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

/-- Compile a well-formed gate list `(gs, out)` over width `w` to `CutSchedule w`. -/
def compileGates (w : Nat) (gs : List AffineFrontExtraction.Gate) (out : Nat)
    (hwf : WellFormed w gs out) : CutSchedule w :=
  List.length_range (n := w) ▸ compileAux (List.range w) gs out hwf.2

/-- All five structural and semantic invariants of `compileGates`. -/
theorem compileGates_spec (w : Nat) (gs : List AffineFrontExtraction.Gate) (out : Nat)
    (hwf : WellFormed w gs out) :
    let c := compileGates w gs out hwf
    gates c = gs.length ∧
    selectors c = 1 ∧
    (∀ x : Assignment w,
      (c.observe x).2 = [evalGates w gs x out] ∧
      values c x = gs.map (fun g => evalGates w gs x g.id)) ∧
    (∀ i : Fin w, GroupForest.uses c i = gateUses gs out i.val) ∧
    internalUses c = gs.map (fun g => gateUses gs out g.id) := by
  let core := compileAux (List.range w) gs out hwf.2
  have hcast := cast_cutSchedule (List.length_range (n := w)) core
  have hspec := compileAux_spec (List.range w) gs out hwf.2 hwf.1
  refine ⟨hcast.1.trans hspec.1, hcast.2.1.trans hspec.2.1, fun x => ?_, fun i => ?_,
    hcast.2.2.1.trans hspec.2.2.2.2⟩
  · let env : Nat → Bool := fun v => if h : v < w then x ⟨v, h⟩ else false
    have harg : (fun j : Fin (List.range w).length => x (Fin.cast List.length_range j)) =
        (fun j : Fin (List.range w).length => env (List.range w)[j]) := by
      funext j
      have hj : j.val < w := by simpa using j.isLt
      simp [env, hj, List.getElem_range]
      rfl
    have ⟨ho, hv⟩ := hcast.2.2.2.1 x
    rw [harg] at ho hv
    exact ⟨ho.trans (hspec.2.2.1 env).1, hv.trans (hspec.2.2.1 env).2⟩
  · change GroupForest.uses (List.length_range (n := w) ▸ core) i = gateUses gs out i.val
    rw [hcast.2.2.2.2 i, hspec.2.2.2.1]
    simp

/-- Extract the unique output wire ID of a single-selector `CutSchedule`. -/
def outputID (d : CutSchedule w) (id : Nat) (name : Fin w → Nat) : Nat :=
  (AnchorFailure.outputNames d id name).headD 0

private theorem outputNames_singleton (d : CutSchedule w) (id : Nat) (name : Fin w → Nat)
    (one : selectors d = 1) :
    AnchorFailure.outputNames d id name = [outputID d id name] := by
  induction d generalizing id with
  | outputs ls =>
    obtain ⟨o, rfl⟩ := List.length_eq_one_iff.mp one
    rfl
  | gate _ _ _ _ _ ih => exact ih _ _ one

/-- Decompose an arbitrary single-selector `CutSchedule w` into its exact
equivalent `WellFormed` gate list `(ordered d w Fin.val, outputID d w Fin.val)`. -/
theorem ordered_spec (d : CutSchedule w) (one : selectors d = 1) :
    let gs := ordered d w Fin.val
    let out := outputID d w Fin.val
    WellFormed w gs out ∧
    (∀ x : Assignment w,
      (d.observe x).2 = [evalGates w gs x out] ∧
      values d x = gs.map (fun g => evalGates w gs x g.id)) ∧
    (∀ i : Fin w, GroupForest.uses d i = gateUses gs out i.val) ∧
    internalUses d = gs.map (fun g => gateUses gs out g.id) := by
  have haux : ∀ {u : Nat} (c : CutSchedule u) (id : Nat) (name : Fin u → Nat) (seen : List Nat),
      selectors c = 1 →
      (∀ i, name i ∈ seen) →
      (∀ i, name i < id) →
      Function.Injective name →
      (∀ v ∈ seen, v < id) →
      seen.Nodup →
      let gs := ordered c id name
      let out := outputID c id name
      (seen ++ gs.map AffineFrontExtraction.Gate.id).Nodup ∧
      Ready seen gs out ∧
      (∀ (env : Nat → Bool),
        (c.observe (fun i => env (name i))).2 = [evalFrom gs env out] ∧
        values c (fun i => env (name i)) = gs.map (fun g => evalFrom gs env g.id)) ∧
      (∀ i : Fin u, GroupForest.uses c i = gateUses gs out (name i)) ∧
      internalUses c = gs.map (fun g => gateUses gs out g.id) := by
    intro u c
    induction c with
    | outputs ls =>
      intro id name seen h1 hmem _ hinj _ hnd
      obtain ⟨o, rfl⟩ := List.length_eq_one_iff.mp h1
      refine ⟨by simpa [ordered] using hnd, hmem o, fun env => ⟨rfl, rfl⟩, fun i => ?_, rfl⟩
      simp only [GroupForest.uses, ordered, outputID, AnchorFailure.outputNames, List.map_cons,
        List.map_nil, List.headD_cons, gateUses_nil, List.count_cons, List.count_nil, Nat.zero_add]
      by_cases h : o = i
      · subst h; simp
      · have hne : name o ≠ name i := fun e => h (hinj e)
        simp [h, hne]
    | gate f l r cut tail ih =>
      intro gid name seen h1 hmem hlt hinj hseen_lt hnd
      have hnext_inj : Function.Injective (Fin.cases gid name) := by
        intro a b hab
        cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => rfl
          | succ j => simp at hab; have := hlt j; omega
        | succ i =>
          cases b using Fin.cases with
          | zero => simp at hab; have := hlt i; omega
          | succ j => exact congrArg Fin.succ (hinj hab)
      have hnext_nd : (gid :: seen).Nodup :=
        List.nodup_cons.mpr ⟨fun hm => Nat.lt_irrefl gid (hseen_lt gid hm), hnd⟩
      obtain ⟨hnd_t, hready_t, hev_t, huses_t, hint_t⟩ := ih (gid + 1) (Fin.cases gid name) (gid :: seen) h1
        (fun i => Fin.cases (.head _) (fun j => .tail _ (hmem j)) i)
        (fun i => Fin.cases (Nat.lt_succ_self gid) (fun j => Nat.lt_succ_of_lt (hlt j)) i)
        hnext_inj
        (fun v hv => by
          rcases List.mem_cons.mp hv with heq | htail
          · subst heq; exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (hseen_lt v htail))
        hnext_nd
      have hperm : (seen ++ (gid :: (ordered tail (gid + 1) (Fin.cases gid name)).map AffineFrontExtraction.Gate.id)).Nodup :=
        (List.perm_middle (a := gid) (l₁ := seen) (l₂ := _)).nodup_iff.mpr hnd_t
      have hnot_tail : gid ∉ (ordered tail (gid + 1) (Fin.cases gid name)).map AffineFrontExtraction.Gate.id :=
        fun hm => (List.nodup_cons.mp hnd_t).1 (List.mem_append_right _ hm)
      refine ⟨by simpa [ordered] using hperm, ⟨hmem l, hmem r, hready_t⟩, fun env => ?_, fun i => ?_, ?_⟩
      · let b := f (env (name l)) (env (name r))
        let env' : Nat → Bool := fun v => if v = gid then b else env v
        have harg : extend b (fun i => env (name i)) = fun i => env' (Fin.cases gid name i) := by
          funext i
          refine Fin.cases (by simp [extend, env']) (fun j => ?_) i
          have hne : name j ≠ gid := Nat.ne_of_lt (hlt j)
          simp [extend, env', hne]
        obtain ⟨hobs, hvals⟩ := hev_t env'
        constructor
        · rw [← harg] at hobs
          cases cut <;> exact hobs
        · rw [← harg] at hvals
          simp only [values, ordered, List.map_cons, evalFrom, evalFrom_not_mem _ _ hnot_tail, ↓reduceIte]
          exact congrArg (b :: ·) hvals
      · have htail := huses_t i.succ
        simp only [Fin.cases_succ] at htail
        have hout_eq : outputID (.gate f l r cut tail) gid name =
            outputID tail (gid + 1) (Fin.cases gid name) := rfl
        rw [hout_eq]
        simp only [GroupForest.uses, ordered, gateUses_cons, htail]
        by_cases hl : l = i <;> by_cases hr' : r = i
        · simp [hl, hr']
        · have hne : name r ≠ name i := fun e => hr' (hinj e)
          simp [hl, hr', hne]
        · have hne : name l ≠ name i := fun e => hl (hinj e)
          simp [hl, hr', hne]
        · have hne1 : name l ≠ name i := fun e => hl (hinj e)
          have hne2 : name r ≠ name i := fun e => hr' (hinj e)
          simp [hl, hr', hne1, hne2]
      · have h0 := huses_t 0
        simp only [Fin.cases_zero] at h0
        have hout_eq : outputID (.gate f l r cut tail) gid name =
            outputID tail (gid + 1) (Fin.cases gid name) := rfl
        have hl_ne : name l ≠ gid := Nat.ne_of_lt (hlt l)
        have hr_ne : name r ≠ gid := Nat.ne_of_lt (hlt r)
        have hmap : (ordered tail (gid + 1) (Fin.cases gid name)).map
            (fun h => gateUses (⟨gid, f, name l, name r⟩ :: ordered tail (gid + 1) (Fin.cases gid name))
              (outputID tail (gid + 1) (Fin.cases gid name)) h.id) =
            (ordered tail (gid + 1) (Fin.cases gid name)).map
            (fun h => gateUses (ordered tail (gid + 1) (Fin.cases gid name))
              (outputID tail (gid + 1) (Fin.cases gid name)) h.id) := by
          apply List.map_congr_left
          intro h hh
          have ⟨_, _, hdisj⟩ := List.nodup_append.mp hperm
          have h1 : name l ≠ h.id := fun e => hdisj (name l) (hmem l) h.id (.tail _ (List.mem_map_of_mem hh)) e
          have h2 : name r ≠ h.id := fun e => hdisj (name r) (hmem r) h.id (.tail _ (List.mem_map_of_mem hh)) e
          simp [gateUses_cons, h1, h2]
        rw [hout_eq]
        simp only [internalUses, ordered, List.map_cons, hint_t, h0]
        rw [hmap, gateUses_cons]
        simp [hl_ne, hr_ne]
  obtain ⟨hnd, hready, hev, huses, hint⟩ := haux d w Fin.val (List.range w) one
    (fun i => List.mem_range.mpr i.isLt) (fun i => i.isLt) (fun _ _ h => Fin.ext h)
    (fun _ hv => List.mem_range.mp hv) List.nodup_range
  refine ⟨⟨hnd, hready⟩, fun x => ?_, huses, hint⟩
  let env : Nat → Bool := fun v => if h : v < w then x ⟨v, h⟩ else false
  have harg : (fun i : Fin w => env i.val) = x := funext fun i => by simp [env, i.isLt]
  simpa [harg, evalGates, env] using hev env

end PnpResearch.GateListIR
