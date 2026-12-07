import PnpResearch.CircuitExtremizer
import PnpResearch.GuardedReader
import PnpResearch.ParametricSampler

/-! Extremal properties of private raw readers in a lexicographically minimal
circuit:
1. Every private mixed nonlinear reader is disabled on some menu word
   (`≤ menu.length * H` total).
2. Private raw-pair gates contribute at most `9 * H` unmatched private raws.
3. Every menu-constant private mixed XOR is non-output, has a unique gate
   reader, has an exclusive computed side, and its computed side varies on
   `menu`.
4. Exact physical excess bound `K + 4*w ≤ 2*s + T + (menu.length + 11)*H + 1 + err`. -/

namespace PnpResearch.PrivateGateRewrites

open GroupForest PinMatchingAudit SameRawNormalization NormalizeBinaryDAG
open GateListIR CircuitExtremizer PhysicalPinReduction
open scoped Classical

/-- Whether a binary truth table is XOR or XNOR. -/
def isXorOp (op : Bool → Bool → Bool) : Bool :=
  decide (∀ a b, op a b = ((a ^^ b) ^^ op false false))

/-- Whether a gate in `(gs, out)` is a private mixed XOR/XNOR: one operand is
a raw `< w` with `gateUses gs out = 1`, and the other operand is a computed wire `≥ w`. -/
def isPrivMixedXor (w : Nat) (gs : List AffineFrontExtraction.Gate) (out : Nat)
    (g : AffineFrontExtraction.Gate) : Bool :=
  isXorOp g.op &&
    ((decide (g.l < w) && decide (gateUses gs out g.l = 1) && decide (w ≤ g.r)) ||
     (decide (g.r < w) && decide (gateUses gs out g.r = 1) && decide (w ≤ g.l)))

/-- Whether a gate in `(gs, out)` is a private mixed nonlinear gate. -/
def isPrivMixedNonlin (w : Nat) (gs : List AffineFrontExtraction.Gate) (out : Nat)
    (g : AffineFrontExtraction.Gate) : Bool :=
  !isXorOp g.op &&
    ((decide (g.l < w) && decide (gateUses gs out g.l = 1) && decide (w ≤ g.r)) ||
     (decide (g.r < w) && decide (gateUses gs out g.r = 1) && decide (w ≤ g.l)))

/-- Whether wire `v` varies across `menu` under `evalGates w gs`. -/
noncomputable def variesID (w : Nat) (gs : List AffineFrontExtraction.Gate)
    (menu : List (Assignment w)) (v : Nat) : Bool :=
  decide (∃ a ∈ menu, ∃ b ∈ menu, evalGates w gs a v ≠ evalGates w gs b v)

/-- Menu-constant private mixed XOR gates of `(gs, out)`. -/
noncomputable def constPrivMixedXors (w : Nat) (gs : List AffineFrontExtraction.Gate) (out : Nat)
    (menu : List (Assignment w)) : List AffineFrontExtraction.Gate :=
  gs.filter (fun g => isPrivMixedXor w gs out g && !variesID w gs menu g.id)

private theorem length_internalUses {w : Nat} (d : CutSchedule w) :
    (internalUses d).length = gates d := by
  induction d with
  | outputs => rfl
  | gate _ _ _ _ _ ih => exact congrArg (· + 1) ih

private theorem range_filter_add (n₁ n₂ : Nat) (p : Nat → Bool) :
    ((List.range (n₁ + n₂)).filter p).length =
      ((List.range n₁).filter p).length + ((List.range n₂).filter (fun j => p (n₁ + j))).length := by
  induction n₂ with
  | zero => simp
  | succ n₂ ih =>
    rw [show n₁ + (n₂ + 1) = (n₁ + n₂) + 1 by omega, List.range_succ, List.filter_append,
      List.length_append, ih, List.range_succ, List.filter_append, List.length_append]
    simp only [List.filter_cons, List.filter_nil, Nat.add_assoc]
    cases p (n₁ + n₂) <;> simp

theorem varyingCount_eq_filter_gs {w : Nat} (menu : List (Assignment w))
    (d : CutSchedule w) (one : selectors d = 1) :
    let gs := AffineFrontExtraction.ordered d w Fin.val
    varyingCount menu d = (gs.filter (fun g => variesID w gs menu g.id)).length := by
  intro gs
  have hspec := ordered_spec d one
  have hlen : gs.length = gates d := by
    have h1 := congrArg List.length hspec.2.2.2
    simpa [gs] using h1.symm.trans (length_internalUses d)
  rw [varyingCount, ← hlen]
  have hget : ∀ (x : Assignment w) (i : Nat) (hi : i < gs.length),
      (values d x).getD i false = evalGates w gs x (gs[i]).id := by
    intro x i hi
    rw [(hspec.2.1 x).2]
    have hi' : i < (gs.map (fun g => evalGates w gs x g.id)).length := by simpa using hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some, List.getElem_map]
  have haux : ∀ (ls : List AffineFrontExtraction.Gate) (f : Nat → Bool) (p : AffineFrontExtraction.Gate → Bool),
      (∀ (i : Nat) (hi : i < ls.length), f i = p ls[i]) →
      ((List.range ls.length).filter f).length = (ls.filter p).length := by
    intro ls f p hfp
    have h1 : ∀ (n : Nat) (g : Fin n → AffineFrontExtraction.Gate),
        (∀ i : Fin n, f i.val = p (g i)) →
        ((List.range n).filter f).length = ((List.finRange n).map g |>.filter p).length := by
      intro n
      induction n with
      | zero => intro _ _; simp
      | succ n ih =>
        intro g hf'
        rw [List.range_succ, List.filter_append, List.length_append]
        have hfr : (List.finRange (n + 1)).map g =
            ((List.finRange n).map (fun i => g i.castSucc)) ++ [g ⟨n, Nat.lt_succ_self n⟩] := by
          apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            simp only [List.length_map, List.length_finRange] at hi1
            by_cases hlt : i < n
            · simp [List.getElem_append_left, hlt]
            · have heq : i = n := by omega
              subst heq
              simp [List.getElem_append_right]
        rw [hfr, List.filter_append, List.length_append]
        have htail := ih (fun i => g i.castSucc) (fun i => hf' i.castSucc)
        rw [htail]
        simp only [List.filter_cons, List.filter_nil, hf' ⟨n, Nat.lt_succ_self n⟩]
        cases p (g ⟨n, Nat.lt_succ_self n⟩) <;> simp
    have hls : ls = (List.finRange ls.length).map (fun i => ls[i]) := by
      apply List.ext_getElem <;> simp
    have hres := h1 ls.length (fun i => ls[i]) (fun i => hfp i.val i.isLt)
    rwa [← hls] at hres
  apply haux gs (variesAt menu d) (fun g => variesID w gs menu g.id)
  intro i hi
  simp only [variesAt, variesID]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, b, hb, hne⟩
    exact ⟨a, ha, b, hb, by rw [← hget a i hi, ← hget b i hi]; exact hne⟩
  · rintro ⟨a, ha, b, hb, hne⟩
    exact ⟨a, ha, b, hb, by rw [hget a i hi, hget b i hi]; exact hne⟩

/-- Disjoint nonempty flippable coordinate groups inside `cat` number at most `cat.length.log2`. -/
theorem flippable_groups_le_log2 {w : Nat} (x0 : Assignment w) (cat : List (Assignment w))
    (groups : List (List (Fin w)))
    (hnonempty : ∀ g ∈ groups, g ≠ [])
    (hdisj : groups.Pairwise (fun a b => ∀ i ∈ a, i ∉ b))
    (hacc : ∀ mask : Assignment groups.length,
      (fun i : Fin w => x0 i ^^
        (List.finRange groups.length).any (fun t => mask t && groups[t].contains i)) ∈ cat) :
    groups.length ≤ cat.length.log2 := by
  let flip (mask : Assignment groups.length) : Assignment w :=
    fun i => x0 i ^^ (List.finRange groups.length).any (fun t => mask t && groups[t].contains i)
  have hpairwise_disj : ∀ (t₁ t₂ : Fin groups.length), t₁ ≠ t₂ →
      ∀ i ∈ groups[t₁], i ∉ groups[t₂] := by
    have haux : ∀ (gs : List (List (Fin w))), gs.Pairwise (fun a b => ∀ i ∈ a, i ∉ b) →
        ∀ (a b : Nat) (ha : a < gs.length) (hb : b < gs.length), a ≠ b →
          ∀ i ∈ gs[a], i ∉ gs[b] := by
      intro gs hpw
      induction gs with
      | nil => intro a _ ha; simp at ha
      | cons g gs ih =>
        obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
        intro a b ha hb hab i hi
        cases a with
        | zero =>
          cases b with
          | zero => exact False.elim (hab rfl)
          | succ b => exact hhead (gs[b]'(by simpa using hb)) (List.getElem_mem (by simpa using hb)) i hi
        | succ a =>
          cases b with
          | zero =>
            intro hmem
            exact hhead (gs[a]'(by simpa using ha)) (List.getElem_mem (by simpa using ha)) i hmem hi
          | succ b =>
            exact ih htail a b (by simpa using ha) (by simpa using hb) (by omega) i hi
    intro t₁ t₂ hne
    exact haux groups hdisj t₁.val t₂.val t₁.isLt t₂.isLt (fun h => hne (Fin.ext h))
  have hinj : Function.Injective flip := by
    intro m₁ m₂ heq
    funext t
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil groups[t] (hnonempty groups[t] (List.getElem_mem t.isLt))
    have hbit (m : Assignment groups.length) :
        (List.finRange groups.length).any (fun s => m s && groups[s].contains i) = m t := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, List.contains_iff_mem]
      constructor
      · rintro ⟨s, hms, his⟩
        by_cases hst : s = t
        · exact hst ▸ hms
        · exact False.elim (hpairwise_disj s t hst i his hi)
      · intro hmt
        exact ⟨t, hmt, hi⟩
    have hfi := congrFun heq i
    simp only [flip, hbit] at hfi
    cases h1 : x0 i <;> cases h2 : m₁ t <;> cases h3 : m₂ t <;> simp_all
  let all := (List.finRange (2 ^ groups.length)).map (fun idx => flip (indexAssignment groups.length idx))
  have hnd : all.Nodup := by
    apply List.Pairwise.map _ _ (List.nodup_finRange _)
    intro a b hne heq
    apply hne
    have h1 := hinj heq
    have := congrArg assignmentIndex h1
    simpa [assignmentIndex_indexAssignment] using this
  have hsub : all ⊆ cat := by
    intro x hx
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hx
    exact hacc (indexAssignment groups.length idx)
  have hle : 2 ^ groups.length ≤ cat.length := by
    have := hnd.length_le_of_subset hsub
    simpa [all] using this
  exact (Nat.le_log2 (by have := Nat.two_pow_pos groups.length; omega)).mpr hle

/-! ### Section 2: Gate-list splitting, substitution, and Net compilation -/

/-- Replace every read of wire `src` inside gate `g` by wire `dst` with optional
sign flip `flip`, absorbing the flip into `g.op`. -/
def substGate (src dst : Nat) (flip : Bool) (g : AffineFrontExtraction.Gate) :
    AffineFrontExtraction.Gate :=
  let l' := if g.l = src then dst else g.l
  let r' := if g.r = src then dst else g.r
  let fL := g.l == src && flip
  let fR := g.r == src && flip
  ⟨g.id, fun a b => g.op (a ^^ fL) (b ^^ fR), l', r'⟩

theorem substGate_id (src dst : Nat) (flip : Bool) (g : AffineFrontExtraction.Gate) :
    (substGate src dst flip g).id = g.id := rfl

theorem substGate_map_id (src dst : Nat) (flip : Bool) (gs : List AffineFrontExtraction.Gate) :
    (gs.map (substGate src dst flip)).map AffineFrontExtraction.Gate.id =
      gs.map AffineFrontExtraction.Gate.id := by
  simp [List.map_map, Function.comp_def, substGate_id]

theorem evalFrom_append (gs₁ gs₂ : List AffineFrontExtraction.Gate) (env : Nat → Bool) :
    evalFrom (gs₁ ++ gs₂) env = evalFrom gs₂ (evalFrom gs₁ env) := by
  induction gs₁ generalizing env with
  | nil => rfl
  | cons g gs ih => exact ih _

/-- Collected frontier after running `gs` starting from `seen`. -/
def seenAfter (seen : List Nat) : List AffineFrontExtraction.Gate → List Nat
  | [] => seen
  | g :: gs => seenAfter (g.id :: seen) gs

theorem mem_seenAfter (seen : List Nat) (gs : List AffineFrontExtraction.Gate) (v : Nat) :
    v ∈ seenAfter seen gs ↔ v ∈ seen ∨ v ∈ gs.map AffineFrontExtraction.Gate.id := by
  induction gs generalizing seen with
  | nil => simp [seenAfter]
  | cons g gs ih =>
    rw [seenAfter, ih (g.id :: seen)]
    simp only [List.mem_cons, List.map_cons]
    constructor
    · rintro ((rfl | hs) | hgs)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hs
      · exact Or.inr (Or.inr hgs)
    · rintro (hs | (rfl | hgs))
      · exact Or.inl (Or.inr hs)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hgs

theorem mem_seenAfter_of_ready {s0 : List Nat} {qs : List AffineFrontExtraction.Gate} {o : Nat}
    (hr : Ready s0 qs o) : o ∈ seenAfter s0 qs := by
  induction qs generalizing s0 with
  | nil => exact hr
  | cons q qs ih => exact ih hr.2.2

theorem ready_mono {seen₁ seen₂ : List Nat} {gs : List AffineFrontExtraction.Gate} {out : Nat}
    (hr : Ready seen₁ gs out) (hsub : ∀ v ∈ seen₁, v ∈ seen₂) : Ready seen₂ gs out := by
  induction gs generalizing seen₁ seen₂ with
  | nil => exact hsub out hr
  | cons g gs ih =>
    exact ⟨hsub g.l hr.1, hsub g.r hr.2.1, ih hr.2.2 (fun v hv => by
      rcases List.mem_cons.mp hv with rfl | ht
      · exact .head _
      · exact .tail _ (hsub v ht))⟩

theorem ready_split {seen : List Nat} {gs₁ gs₂ : List AffineFrontExtraction.Gate} {out : Nat}
    (hr : Ready seen (gs₁ ++ gs₂) out) :
    (∀ o ∈ seenAfter seen gs₁, Ready seen gs₁ o) ∧ Ready (seenAfter seen gs₁) gs₂ out := by
  induction gs₁ generalizing seen with
  | nil => exact ⟨fun o ho => ho, hr⟩
  | cons g gs ih =>
    obtain ⟨h1, h2⟩ := ih hr.2.2
    exact ⟨fun o ho => ⟨hr.1, hr.2.1, h1 o ho⟩, h2⟩

theorem ready_join {seen : List Nat} {gs₁ gs₂ : List AffineFrontExtraction.Gate} {out : Nat}
    (h₁ : ∀ o ∈ seenAfter seen gs₁, Ready seen gs₁ o) (h₂ : Ready (seenAfter seen gs₁) gs₂ out) :
    Ready seen (gs₁ ++ gs₂) out := by
  induction gs₁ generalizing seen with
  | nil => exact h₂
  | cons g gs ih =>
    have hmem : g.id ∈ seenAfter (g.id :: seen) gs := (mem_seenAfter ..).mpr (.inl (.head _))
    have hstep := h₁ g.id hmem
    exact ⟨hstep.1, hstep.2.1, ih (fun o ho => (h₁ o ho).2.2) h₂⟩

/-- Number of gate-operand reads (excluding output selector) of wire `v` in `gs`. -/
def gateReads (gs : List AffineFrontExtraction.Gate) (v : Nat) : Nat :=
  (gs.flatMap (fun g => [g.l, g.r])).count v

theorem gateUses_eq_gateReads (gs : List AffineFrontExtraction.Gate) (out v : Nat) :
    gateUses gs out v = gateReads gs v + (if out = v then 1 else 0) := by
  induction gs with
  | nil => simp [gateUses_nil, gateReads]
  | cons g gs ih =>
    simp only [gateUses_cons, gateReads, List.flatMap_cons, List.cons_append, List.nil_append,
      List.count_cons] at ih ⊢
    by_cases h1 : g.l = v <;> by_cases h2 : g.r = v <;>
      simp [h1, h2, beq_iff_eq] at ih ⊢ <;> omega

theorem gateReads_append (gs₁ gs₂ : List AffineFrontExtraction.Gate) (v : Nat) :
    gateReads (gs₁ ++ gs₂) v = gateReads gs₁ v + gateReads gs₂ v := by
  simp [gateReads, List.flatMap_append, List.count_append]

theorem gateReads_cons (g : AffineFrontExtraction.Gate) (gs : List AffineFrontExtraction.Gate) (v : Nat) :
    gateReads (g :: gs) v = (if g.l = v then 1 else 0) + (if g.r = v then 1 else 0) + gateReads gs v := by
  have h := gateUses_cons g gs (v + 1) v
  simp only [gateUses_eq_gateReads, show ¬ v + 1 = v by omega, ↓reduceIte, Nat.add_zero] at h
  exact h

theorem gateReads_substGate (src dst : Nat) (flip : Bool) (gs : List AffineFrontExtraction.Gate) (v : Nat) :
    gateReads (gs.map (substGate src dst flip)) v =
      if v = dst then (if src = dst then gateReads gs dst else gateReads gs dst + gateReads gs src)
      else if v = src then 0 else gateReads gs v := by
  induction gs with
  | nil => simp [gateReads]
  | cons g gs ih =>
    simp only [List.map_cons, gateReads_cons, ih]
    dsimp [substGate]
    by_cases hvd : v = dst <;> by_cases hvs : v = src <;> by_cases hsd : src = dst <;>
      by_cases hl : g.l = src <;> by_cases hr : g.r = src <;>
      by_cases hlv : g.l = v <;> by_cases hrv : g.r = v <;>
      simp_all <;> omega

theorem substGate_ready {src dst : Nat} {flip : Bool} {gs : List AffineFrontExtraction.Gate}
    {out : Nat} {seen seen' : List Nat}
    (hr : Ready seen gs out) (hdst : dst ∈ seen')
    (hsub : ∀ v ∈ seen, v ≠ src → v ∈ seen') :
    Ready seen' (gs.map (substGate src dst flip)) (if out = src then dst else out) := by
  induction gs generalizing seen seen' with
  | nil =>
    by_cases h : out = src
    · simpa [Ready, h] using hdst
    · simpa [Ready, h] using hsub out hr h
  | cons g gs ih =>
    refine ⟨?_, ?_, ?_⟩
    · dsimp [substGate]
      by_cases h : g.l = src
      · simpa [h] using hdst
      · simpa [h] using hsub g.l hr.1 h
    · dsimp [substGate]
      by_cases h : g.r = src
      · simpa [h] using hdst
      · simpa [h] using hsub g.r hr.2.1 h
    · apply ih hr.2.2 (.tail _ hdst)
      intro v hv hne
      rcases List.mem_cons.mp hv with rfl | htail
      · exact .head _
      · exact .tail _ (hsub v htail hne)

theorem substGate_evalFrom {src dst : Nat} {flip : Bool} {gs : List AffineFrontExtraction.Gate}
    {out : Nat} {seen : List Nat}
    (hr : Ready seen gs out)
    (hsrc_not : src ∉ gs.map AffineFrontExtraction.Gate.id)
    (hdst_not : dst ∉ gs.map AffineFrontExtraction.Gate.id)
    (env₁ env₂ : Nat → Bool)
    (hsrc_eq : env₁ src = (env₂ dst ^^ flip))
    (hagree : ∀ v ∈ seen, v ≠ src → env₁ v = env₂ v) :
    (evalFrom (gs.map (substGate src dst flip)) env₂ (if out = src then dst else out) ^^
        (if out = src then flip else false)) = evalFrom gs env₁ out ∧
    ∀ h ∈ gs, evalFrom (gs.map (substGate src dst flip)) env₂ h.id = evalFrom gs env₁ h.id := by
  induction gs generalizing seen env₁ env₂ with
  | nil =>
    constructor
    · by_cases h : out = src
      · subst h; simp [evalFrom, hsrc_eq]
      · simp [evalFrom, h, hagree out hr h]
    · intro _ h; contradiction
  | cons g gs ih =>
    have hsrc_ne : g.id ≠ src := fun e => hsrc_not (e ▸ .head _)
    have hdst_ne : g.id ≠ dst := fun e => hdst_not (e ▸ .head _)
    have hsrc_tail : src ∉ gs.map AffineFrontExtraction.Gate.id := fun hm => hsrc_not (.tail _ hm)
    have hdst_tail : dst ∉ gs.map AffineFrontExtraction.Gate.id := fun hm => hdst_not (.tail _ hm)
    have hb : (substGate src dst flip g).op (env₂ (substGate src dst flip g).l)
          (env₂ (substGate src dst flip g).r) = g.op (env₁ g.l) (env₁ g.r) := by
      have hl : (if g.l = src then env₂ dst ^^ flip else env₂ g.l) = env₁ g.l := by
        by_cases h : g.l = src
        · rw [h]; simp [hsrc_eq]
        · simp [h, hagree g.l hr.1 h]
      have hr' : (if g.r = src then env₂ dst ^^ flip else env₂ g.r) = env₁ g.r := by
        by_cases h : g.r = src
        · rw [h]; simp [hsrc_eq]
        · simp [h, hagree g.r hr.2.1 h]
      dsimp [substGate]
      by_cases h1 : g.l = src <;> by_cases h2 : g.r = src
      · simp [h1, h2] at hl hr' ⊢; rw [hl]
      · have hb2 : (g.r == src) = false := beq_eq_false_iff_ne.mpr h2
        simp [h1, h2, hb2] at hl hr' ⊢; rw [hl, hr']
      · have hb1 : (g.l == src) = false := beq_eq_false_iff_ne.mpr h1
        simp [h1, h2, hb1] at hl hr' ⊢; rw [hl, hr']
      · have hb1 : (g.l == src) = false := beq_eq_false_iff_ne.mpr h1
        have hb2 : (g.r == src) = false := beq_eq_false_iff_ne.mpr h2
        simp [h1, h2, hb1, hb2] at hl hr' ⊢; rw [hl, hr']
    let b := g.op (env₁ g.l) (env₁ g.r)
    let env₁' : Nat → Bool := fun v => if v = g.id then b else env₁ v
    let env₂' : Nat → Bool := fun v => if v = g.id then b else env₂ v
    have hstep := ih hr.2.2 hsrc_tail hdst_tail env₁' env₂'
      (by simp [env₁', env₂', Ne.symm hsrc_ne, Ne.symm hdst_ne, hsrc_eq])
      (fun v hv hne => by
        rcases List.mem_cons.mp hv with rfl | htail
        · simp [env₁', env₂']
        · by_cases eq : v = g.id
          · simp [env₁', env₂', eq]
          · simp [env₁', env₂', eq, hagree v htail hne])
    refine ⟨?_, fun h hh => ?_⟩
    · simpa [evalFrom, substGate_id, hb, b, env₁', env₂'] using hstep.1
    · rcases List.mem_cons.mp hh with heq | htail
      · subst h
        by_cases hdup : g.id ∈ gs.map AffineFrontExtraction.Gate.id
        · obtain ⟨g', hg', hgid⟩ := List.mem_map.mp hdup
          have h1 := hstep.2 g' hg'
          simpa [evalFrom, substGate_id, hb, b, env₁', env₂', hgid] using h1
        · have hdup' : g.id ∉ (gs.map (substGate src dst flip)).map AffineFrontExtraction.Gate.id := by
            rwa [substGate_map_id]
          simp only [List.map_cons, evalFrom, substGate_id, hb,
            evalFrom_not_mem _ _ hdup', evalFrom_not_mem _ _ hdup, ↓reduceIte]
      · simpa [evalFrom, substGate_id, hb, b, env₁', env₂'] using hstep.2 h htail

/-- If wire `v` is never read in `gs` (except possibly not at `out`), changing `env v`
does not change `evalFrom gs env u` for any `u ≠ v`. -/
theorem evalFrom_indep_of_unread (gs : List AffineFrontExtraction.Gate) (env₁ env₂ : Nat → Bool)
    (v : Nat) (hnot_read : gateReads gs v = 0)
    (hagree : ∀ u, u ≠ v → env₁ u = env₂ u) :
    ∀ u, u ≠ v → evalFrom gs env₁ u = evalFrom gs env₂ u := by
  induction gs generalizing env₁ env₂ with
  | nil => exact hagree
  | cons g gs ih =>
    rw [gateReads_cons] at hnot_read
    have hl : g.l ≠ v := by intro e; subst e; simp at hnot_read
    have hr : g.r ≠ v := by intro e; subst e; simp at hnot_read
    have hrest : gateReads gs v = 0 := by omega
    have hb : g.op (env₁ g.l) (env₁ g.r) = g.op (env₂ g.l) (env₂ g.r) := by
      rw [hagree g.l hl, hagree g.r hr]
    apply ih _ _ hrest
    intro u hu
    by_cases eq : u = g.id
    · simp [eq, hb]
    · simp [eq, hagree u hu]

/-! ### Net compilation with constant folding -/

private def shiftLit {w : Nat} : Literal w → Literal (w + 1)
  | .fixed b => .fixed b
  | .wire i s => .wire i.succ s

private theorem shiftLit_value {w : Nat} (a : Literal w) (x : Assignment w) (z : Bool) :
    (shiftLit a).value (extend z x) = a.value x := by
  cases a <;> rfl

private theorem unaryLit {w : Nat} (f : Bool → Bool) (i : Fin w) :
    ∃ a : Literal w, ∀ x, a.value x = f (x i) := by
  cases h₀ : f false <;> cases h₁ : f true
  · exact ⟨.fixed false, fun x => by cases e : x i <;> simp [Literal.value, h₀, h₁]⟩
  · exact ⟨.wire i false, fun x => by cases e : x i <;> simp [Literal.value, e, h₀, h₁]⟩
  · exact ⟨.wire i true, fun x => by cases e : x i <;> simp [Literal.value, e, h₀, h₁]⟩
  · exact ⟨.fixed true, fun x => by cases e : x i <;> simp [Literal.value, h₀, h₁]⟩

/-- Normalize one binary gate applied to two `Literal w`s: if either operand is
`.fixed`, always collapses to a single `Literal w` with zero gate cost. -/
theorem normGate_lit {w : Nat} (f : Bool → Bool → Bool) (a b : Literal w) :
    (∃ v : Literal w, ∀ x, v.value x = f (a.value x) (b.value x)) ∨
    (∃ g : SignedPathGate, ∃ i j : Fin w, i ≠ j ∧
      (∀ c, a ≠ .fixed c) ∧ (∀ c, b ≠ .fixed c) ∧
      ∀ x, g.eval (x i) (x j) = f (a.value x) (b.value x)) := by
  cases a with
  | fixed v =>
    cases b with
    | fixed u => exact Or.inl ⟨.fixed (f v u), fun _ => rfl⟩
    | wire j s => exact Or.inl (unaryLit (fun z => f v (z ^^ s)) j)
  | wire i t =>
    cases b with
    | fixed u => exact Or.inl (unaryLit (fun z => f (z ^^ t) u) i)
    | wire j s =>
      by_cases same : i = j
      · subst j
        exact Or.inl (unaryLit (fun z => f (z ^^ t) (z ^^ s)) i)
      · let op := fun x y => f (x ^^ t) (y ^^ s)
        by_cases left : ∃ y, op false y ≠ op true y
        · by_cases right : ∃ x, op x false ≠ op x true
          · obtain ⟨g, good⟩ := SignedPathGate.exists_for_essential op left right
            exact Or.inr ⟨g, i, j, same, (fun _ h => by cases h), (fun _ h => by cases h),
              fun x => good (x i) (x j)⟩
          · obtain ⟨v, good⟩ := unaryLit (fun x => op x false) i
            refine Or.inl ⟨v, fun x => ?_⟩
            rw [good]; change _ = op _ _
            cases bit : x j with
            | false => rfl
            | true => exact Classical.byContradiction (fun h => right ⟨x i, h⟩)
        · obtain ⟨v, good⟩ := unaryLit (op false) j
          refine Or.inl ⟨v, fun x => ?_⟩
          rw [good]; change _ = op _ _
          cases bit : x i with
          | false => rfl
          | true => exact Classical.byContradiction (fun h => left ⟨x j, h⟩)

/-- Compile a gate list to a `Net w` from a literal environment `env`,
saving one gate for every gate reading a wire in `fixed` (whose literal is `.fixed _`). -/
theorem compileGateList_fixed {w : Nat} (gs : List AffineFrontExtraction.Gate)
    (outs : List Nat) (env : Nat → Literal w) (fixed : List Nat)
    (hfixed_not : ∀ v ∈ fixed, v ∉ gs.map AffineFrontExtraction.Gate.id)
    (hfixed_lit : ∀ v ∈ fixed, ∃ b : Bool, env v = .fixed b) :
    ∃ net : Net w,
      net.size + gs.countP (fun g => decide (g.l ∈ fixed ∨ g.r ∈ fixed)) ≤ gs.length ∧
      ∀ x : Assignment w, net.eval x = outs.map (evalFrom gs (fun v => (env v).value x)) := by
  induction gs generalizing w with
  | nil =>
    exact ⟨.outputs (outs.map env), by simp [Net.size], fun x => by
      simp [Net.eval, evalFrom, List.map_map, Function.comp_def]⟩
  | cons g gs ih =>
    have hfixed_tail : ∀ v ∈ fixed, v ∉ gs.map AffineFrontExtraction.Gate.id :=
      fun v hv hm => hfixed_not v hv (.tail _ hm)
    have hnot_id : ∀ v ∈ fixed, v ≠ g.id :=
      fun v hv heq => hfixed_not v hv (heq ▸ .head _)
    rcases normGate_lit g.op (env g.l) (env g.r) with ⟨lit, hlit⟩ | ⟨op, i, j, hij, hnl, hnr, hop⟩
    · let env' : Nat → Literal w := fun v => if v = g.id then lit else env v
      have hfl' : ∀ v ∈ fixed, ∃ b : Bool, env' v = .fixed b := fun v hv => by
        simpa [env', hnot_id v hv] using hfixed_lit v hv
      obtain ⟨net, hsz, hev⟩ := ih env' hfixed_tail hfl'
      refine ⟨net, ?_, fun x => ?_⟩
      · simp only [List.countP_cons, List.length_cons]
        split <;> omega
      · rw [hev x]
        have henv : (fun v => (env' v).value x) =
            (fun v => if v = g.id then g.op ((env g.l).value x) ((env g.r).value x) else (env v).value x) := by
          funext v
          by_cases eq : v = g.id
          · simp [env', eq, hlit x]
          · simp [env', eq]
        simp only [evalFrom, henv]
    · have hnot_fix : ¬ (g.l ∈ fixed ∨ g.r ∈ fixed) := by
        rintro (hl | hr)
        · obtain ⟨b, hb⟩ := hfixed_lit g.l hl; exact hnl b hb
        · obtain ⟨b, hb⟩ := hfixed_lit g.r hr; exact hnr b hb
      let env' : Nat → Literal (w + 1) :=
        fun v => if v = g.id then .wire 0 false else shiftLit (env v)
      have hfl' : ∀ v ∈ fixed, ∃ b : Bool, env' v = .fixed b := by
        intro v hv
        obtain ⟨b, hb⟩ := hfixed_lit v hv
        exact ⟨b, by simp [env', hnot_id v hv, hb, shiftLit]⟩
      obtain ⟨net, hsz, hev⟩ := ih env' hfixed_tail hfl'
      refine ⟨.gate op i j hij net, ?_, fun x => ?_⟩
      · simp only [Net.size, List.countP_cons, List.length_cons, decide_eq_false hnot_fix,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega
      · change net.eval (extend (op.eval (x i) (x j)) x) = _
        rw [hev]
        have henv : (fun v => (env' v).value (extend (op.eval (x i) (x j)) x)) =
            (fun v => if v = g.id then g.op ((env g.l).value x) ((env g.r).value x) else (env v).value x) := by
          funext v
          by_cases eq : v = g.id
          · simp [env', eq, Literal.value, extend, hop x]
          · simp [env', eq, shiftLit_value]
        simp only [evalFrom, henv]

/-- Combine a 2-output `Net w` into a 1-output `Net w` via an arbitrary binary gate
at cost at most 1 extra gate. -/
theorem net_combine2 {w : Nat} (net : Net w) (f : Bool → Bool → Bool)
    (h2 : ∀ x, (net.eval x).length = 2) :
    ∃ net' : Net w, net'.size ≤ net.size + 1 ∧
      ∀ x, net'.eval x = [f ((net.eval x).getD 0 false) ((net.eval x).getD 1 false)] := by
  induction net with
  | outputs ls =>
    have hlen : ls.length = 2 := by simpa [Net.eval] using h2 (fun _ => false)
    match ls, hlen with
    | [a, b], _ =>
      rcases normGate_lit f a b with ⟨lit, hlit⟩ | ⟨op, i, j, hij, _, _, hop⟩
      · exact ⟨.outputs [lit], by simp [Net.size], fun x => by simp [Net.eval, hlit x]⟩
      · exact ⟨.gate op i j hij (.outputs [.wire 0 false]), by simp [Net.size], fun x => by
          simp [Net.eval, Literal.value, extend, hop x]⟩
  | gate op l r hij rest ih =>
    obtain ⟨rest', hsz, hev⟩ := ih (fun y => by
      -- Wait: `h2` only gives length 2 on reachable `extend ... x`, whereas `Net.eval` length is input-independent!
      have hlen_indep : ∀ {u : Nat} (c : Net u) (a b : Assignment u), (c.eval a).length = (c.eval b).length := by
        intro u c
        induction c with
        | outputs => intro _ _; simp [Net.eval]
        | gate _ _ _ _ _ ihc => intro _ _; exact ihc _ _
      let x0 : Assignment _ := fun i => y i.succ
      rw [hlen_indep rest y (extend (op.eval (x0 l) (x0 r)) x0)]
      exact h2 x0)
    exact ⟨.gate op l r hij rest', Nat.succ_le_succ hsz, fun x => hev _⟩

/-- Every gate in `ordered e w Fin.val` for an `Essential e` has distinct operands
and a `SignedPathGate` truth table, and gate IDs are `≥ w`. -/
theorem essential_ordered {w : Nat} (e : CutSchedule w) (hess : Essential e) :
    ∀ g ∈ AffineFrontExtraction.ordered e w Fin.val,
      w ≤ g.id ∧ g.l ≠ g.r ∧ ∃ op : SignedPathGate, ∀ a b, op.eval a b = g.op a b := by
  have haux : ∀ {u : Nat} (c : CutSchedule u) (gid : Nat) (name : Fin u → Nat),
      Essential c → Function.Injective name → (∀ i, name i < gid) → w ≤ gid →
      ∀ g ∈ AffineFrontExtraction.ordered c gid name,
        w ≤ g.id ∧ g.l ≠ g.r ∧ ∃ op : SignedPathGate, ∀ a b, op.eval a b = g.op a b := by
    intro u c
    induction c with
    | outputs => intro _ _ _ _ _ _ _ h; contradiction
    | gate f l r cut tail ih =>
      intro gid name he hinj hlt hw g hg
      rcases List.mem_cons.mp hg with rfl | htail
      · exact ⟨hw, fun eq => he.1 (hinj eq), he.2.1⟩
      · have hnext_inj : Function.Injective (Fin.cases gid name) := by
          intro a b hab
          cases a using Fin.cases with
          | zero => cases b using Fin.cases with | zero => rfl | succ j => simp at hab; have := hlt j; omega
          | succ i =>
            cases b using Fin.cases with
            | zero => simp at hab; have := hlt i; omega
            | succ j => exact congrArg Fin.succ (hinj hab)
        exact ih (gid + 1) (Fin.cases gid name) he.2.2 hnext_inj
          (fun i => Fin.cases (Nat.lt_succ_self gid) (fun j => Nat.lt_succ_of_lt (hlt j)) i)
          (by omega) g htail
  exact haux e w Fin.val hess (fun _ _ h => Fin.ext h) (fun i => i.isLt) (Nat.le_refl w)

theorem essential_nonlinear_form {f : Bool → Bool → Bool}
    (hop : ∃ op : SignedPathGate, ∀ a b, op.eval a b = f a b)
    (hnl : isXorOp f = false) :
    ∃ lS rS oS : Bool, ∀ a b, f a b = (((a ^^ lS) && (b ^^ rS)) ^^ oS) := by
  obtain ⟨op, heq⟩ := hop
  cases op with
  | xorGate s =>
    exfalso
    have hxor : isXorOp f = true := by
      simp only [isXorOp, decide_eq_true_eq]
      intro a b
      rw [← heq a b, ← heq false false]
      cases a <;> cases b <;> cases s <;> decide
    rw [hxor] at hnl; cases hnl
  | andGate lS rS oS =>
    exact ⟨lS, rS, oS, fun a b => by rw [← heq a b]; rfl⟩

/-! ### Section 3: Rewrite A (Private mixed nonlinear readers) -/

/-- Split a `Nodup` list around any member `g ∈ gs`. -/
theorem split_at_mem {α : Type} {xs : List α} {a : α} (h : a ∈ xs) :
    ∃ pre post, xs = pre ++ a :: post := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | htail
    · exact ⟨[], xs, rfl⟩
    · obtain ⟨pre, post, rfl⟩ := ih htail
      exact ⟨x :: pre, post, rfl⟩

/-- Rewrite A: in a `LexMin`, `Essential` circuit on a menu containing `0^w` and `1^w`,
every private mixed nonlinear gate must be disabled on at least one menu word. -/
theorem private_mixed_nonlinear_disabled {w : Nat} {menu cat : List (Assignment w)}
    {e : CutSchedule w} {outSign : Bool}
    (hlex : LexMin menu cat e outSign) (_hess : Essential e)
    (h0 : (fun _ => false) ∈ menu) (h1 : (fun _ => true) ∈ menu)
    (hsmall : cat.length.log2 < w)
    (g : AffineFrontExtraction.Gate) (hg : g ∈ AffineFrontExtraction.ordered e w Fin.val)
    (r S : Nat) (hr_lt : r < w) (hS_ge : w ≤ S)
    (rS sS oS : Bool)
    (hside : (g.l = r ∧ g.r = S ∧ ∀ a b, g.op a b = (((a ^^ rS) && (b ^^ sS)) ^^ oS)) ∨
             (g.r = r ∧ g.l = S ∧ ∀ a b, g.op a b = (((b ^^ rS) && (a ^^ sS)) ^^ oS))) :
    ∃ a ∈ menu, (evalGates w (AffineFrontExtraction.ordered e w Fin.val) a S ^^ sS) = false := by
  apply Classical.byContradiction
  intro hno
  have hall_en : ∀ a ∈ menu,
      (evalGates w (AffineFrontExtraction.ordered e w Fin.val) a S ^^ sS) = true := by
    intro a ha
    cases hv : (evalGates w (AffineFrontExtraction.ordered e w Fin.val) a S ^^ sS)
    · exact False.elim (hno ⟨a, ha, hv⟩)
    · rfl
  let gs := AffineFrontExtraction.ordered e w Fin.val
  let out := outputID e w Fin.val
  have hspec := ordered_spec e hlex.1.1
  have hwf : WellFormed w gs out := hspec.1
  have hlen_gs : gs.length = gates e := by
    have h1 := congrArg List.length hspec.2.2.2
    simpa [gs] using h1.symm.trans (length_internalUses e)
  obtain ⟨pre, post, hsplit⟩ := split_at_mem hg
  have hsplit_gs : gs = pre ++ g :: post := hsplit
  -- `g.id` is fresh w.r.t. `List.range w`, `pre`, `post`
  have hnd_all : (List.range w ++ (pre ++ g :: post).map AffineFrontExtraction.Gate.id).Nodup := by
    simpa [gs, hsplit] using hwf.1
  have hgid_not_range : g.id ∉ List.range w := by
    have ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd_all
    exact fun hm => hdisj g.id hm g.id (List.mem_map.mpr ⟨g, by simp, rfl⟩) rfl
  have hnd_ids : (pre.map AffineFrontExtraction.Gate.id ++ g.id :: post.map AffineFrontExtraction.Gate.id).Nodup := by
    have h := (List.nodup_append.mp hnd_all).2.1
    simpa [List.map_append, List.map_cons] using h
  have hgid_not_pre : g.id ∉ pre.map AffineFrontExtraction.Gate.id := by
    have ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd_ids
    exact fun hm => hdisj g.id hm g.id (.head _) rfl
  have hgid_not_post : g.id ∉ post.map AffineFrontExtraction.Gate.id :=
    (List.nodup_cons.mp (List.nodup_append.mp hnd_ids).2.1).1
  have hr_not_post : r ∉ post.map AffineFrontExtraction.Gate.id := by
    have ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd_all
    exact fun hm => hdisj r (List.mem_range.mpr hr_lt) r (by simp [List.map_append, List.map_cons, hm]) rfl
  -- Split readiness
  have hready_orig : Ready (List.range w) (pre ++ g :: post) out := by simpa [gs, hsplit] using hwf.2
  obtain ⟨hready_pre, hready_gpost⟩ := ready_split hready_orig
  have hr_seen1 : r ∈ seenAfter (List.range w) pre := (mem_seenAfter ..).mpr (.inl (List.mem_range.mpr hr_lt))
  have hS_seen1 : S ∈ seenAfter (List.range w) pre := by
    rcases hside with ⟨_, hgr, _⟩ | ⟨_, hgl, _⟩
    · exact hgr ▸ hready_gpost.2.1
    · exact hgl ▸ hready_gpost.1
  -- Build Rewrite A gate list: `pre ++ post' ++ [gGuard]` with final output `g.id`
  let flipBit := rS ^^ oS
  let post' := post.map (substGate g.id r flipBit)
  let out' := if out = g.id then r else out
  let gGuard : AffineFrontExtraction.Gate :=
    ⟨g.id, fun a b => (a ^^ sS) && (b == outSign), S, out'⟩
  let newGs := pre ++ post' ++ [gGuard]
  have hwf_new : WellFormed w newGs g.id := by
    constructor
    · -- Permutation of `List.range w ++ gs.map id`
      have hperm : (List.range w ++ (pre ++ g :: post).map AffineFrontExtraction.Gate.id).Perm
          (List.range w ++ newGs.map AffineFrontExtraction.Gate.id) := by
        apply List.Perm.append_left
        simp only [newGs, post', gGuard, List.map_append, List.map_cons, List.map_nil,
          substGate_map_id]
        have h1 : (g.id :: post.map AffineFrontExtraction.Gate.id).Perm
            (post.map AffineFrontExtraction.Gate.id ++ [g.id]) := List.perm_append_singleton .. |>.symm
        simpa [List.append_assoc] using List.Perm.append_left (pre.map AffineFrontExtraction.Gate.id) h1
      exact hperm.nodup_iff.mp hnd_all
    · -- Readiness
      rw [show newGs = pre ++ (post' ++ [gGuard]) by simp [newGs, List.append_assoc]]
      apply ready_join hready_pre
      have hpost'_ready : Ready (seenAfter (List.range w) pre) post' out' :=
        substGate_ready hready_gpost.2.2 hr_seen1 (fun v hv hne => by
          rcases List.mem_cons.mp hv with rfl | ht
          · exact False.elim (hne rfl)
          · exact ht)
      have hseen2_out : out' ∈ seenAfter (seenAfter (List.range w) pre) post' :=
        mem_seenAfter_of_ready hpost'_ready
      have hseen2_S : S ∈ seenAfter (seenAfter (List.range w) pre) post' :=
        (mem_seenAfter ..).mpr (.inl hS_seen1)
      apply ready_join
      · intro o ho
        clear hseen2_out hseen2_S
        have haux : ∀ (s0 : List Nat) (qs : List AffineFrontExtraction.Gate) (o0 : Nat),
            Ready s0 qs o0 → ∀ o ∈ seenAfter s0 qs, Ready s0 qs o := by
          intro s0 qs
          induction qs generalizing s0 with
          | nil => intro _ _ o ho; exact ho
          | cons q qs ih => intro _ hq o ho; exact ⟨hq.1, hq.2.1, ih (q.id :: s0) _ hq.2.2 o ho⟩
        exact haux _ post' out' hpost'_ready o ho
      · exact ⟨hseen2_S, hseen2_out, .head _⟩
  let cNew := compileGates w newGs g.id hwf_new
  have hcNew_spec := compileGates_spec w newGs g.id hwf_new
  have hcNew_gates : gates cNew = gates e := by
    rw [hcNew_spec.1, ← hlen_gs, hsplit_gs]
    simp [newGs, post']
  -- Semantic relation between `evalGates w newGs x` and `evalGates w gs x`
  have hS_not_gpost : S ∉ (g :: post).map AffineFrontExtraction.Gate.id := by
    intro hm
    have hS_in : S ∈ List.range w ∨ S ∈ pre.map AffineFrontExtraction.Gate.id :=
      (mem_seenAfter ..).mp hS_seen1
    rcases hS_in with h1 | h1
    · have := List.mem_range.mp h1; omega
    · have ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd_ids
      exact hdisj S h1 S (by simpa using hm) rfl
  have hS_not_post' : S ∉ post'.map AffineFrontExtraction.Gate.id := by
    rw [substGate_map_id]
    exact fun hm => hS_not_gpost (.tail _ hm)
  have hr_not_pre : r ∉ pre.map AffineFrontExtraction.Gate.id := by
    have ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd_all
    exact fun hm => hdisj r (List.mem_range.mpr hr_lt) r (by simp [List.map_append, hm]) rfl
  have hS_eval (x : Assignment w) :
      evalFrom pre (fun v => if h : v < w then x ⟨v, h⟩ else false) S = evalGates w gs x S := by
    unfold evalGates; rw [hsplit_gs, evalFrom_append, evalFrom_not_mem (g :: post) _ hS_not_gpost]
  have hr_eval (x : Assignment w) :
      evalFrom pre (fun v => if h : v < w then x ⟨v, h⟩ else false) r = x ⟨r, hr_lt⟩ := by
    rw [evalFrom_not_mem pre _ hr_not_pre]
    simp [hr_lt]
  have hnew_eval (x : Assignment w) :
      evalGates w newGs x g.id = true ↔
        (evalGates w gs x S ^^ sS) = true ∧ evalGates w gs x out = outSign := by
    let env0 : Nat → Bool := fun v => if h : v < w then x ⟨v, h⟩ else false
    let env1 := evalFrom pre env0
    let env2 := evalFrom post' env1
    have hnew_g : evalGates w newGs x g.id = ((env2 S ^^ sS) && (env2 out' == outSign)) := by
      change evalFrom ((pre ++ post') ++ [gGuard]) env0 g.id = _
      rw [evalFrom_append, evalFrom_append]
      simp [evalFrom, gGuard, env1, env2]
    have hS2 : env2 S = evalGates w gs x S := by
      dsimp only [env2]; rw [evalFrom_not_mem post' _ hS_not_post']; exact hS_eval x
    rw [hnew_g, hS2, Bool.and_eq_true, beq_iff_eq]
    have hout_ne : out ≠ g.id := by
      intro heq
      have hval0 : evalGates w gs (fun _ => false) g.id = (false ^^ flipBit) := by
        unfold evalGates; rw [hsplit_gs, evalFrom_append, evalFrom_head g post _ hgid_not_post]
        have hs0 : (evalGates w gs (fun _ => false) S ^^ sS) = true := hall_en (fun _ => false) h0
        rcases hside with ⟨hgl, hgr, hop⟩ | ⟨hgr, hgl, hop⟩
        · rw [hgl, hgr, hop, hS_eval (fun _ => false), hs0, Bool.and_true, hr_eval (fun _ => false)]; cases rS <;> cases oS <;> rfl
        · rw [hgl, hgr, hop, hS_eval (fun _ => false), hs0, Bool.and_true, hr_eval (fun _ => false)]; cases rS <;> cases oS <;> rfl
      have hval1 : evalGates w gs (fun _ => true) g.id = (true ^^ flipBit) := by
        unfold evalGates; rw [hsplit_gs, evalFrom_append, evalFrom_head g post _ hgid_not_post]
        have hs1 : (evalGates w gs (fun _ => true) S ^^ sS) = true := hall_en (fun _ => true) h1
        rcases hside with ⟨hgl, hgr, hop⟩ | ⟨hgr, hgl, hop⟩
        · rw [hgl, hgr, hop, hS_eval (fun _ => true), hs1, Bool.and_true, hr_eval (fun _ => true)]; cases rS <;> cases oS <;> rfl
        · rw [hgl, hgr, hop, hS_eval (fun _ => true), hs1, Bool.and_true, hr_eval (fun _ => true)]; cases rS <;> cases oS <;> rfl
      have hm0 : evalGates w gs (fun _ => false) out = outSign := by
        have := (hspec.2.1 (fun _ => false)).1
        rw [hlex.1.2.2.1 _ h0] at this; exact List.cons.inj this |>.1.symm
      have hm1 : evalGates w gs (fun _ => true) out = outSign := by
        have := (hspec.2.1 (fun _ => true)).1
        rw [hlex.1.2.2.1 _ h1] at this; exact List.cons.inj this |>.1.symm
      rw [heq, hval0] at hm0; rw [heq, hval1] at hm1
      cases flipBit <;> simp_all
    constructor
    · rintro ⟨hen, hout'⟩
      refine ⟨hen, ?_⟩
      have hS1 : env1 S = evalGates w gs x S := hS_eval x
      have hg_val : g.op (env1 g.l) (env1 g.r) = (env1 r ^^ flipBit) := by
        rcases hside with ⟨hgl, hgr, hop⟩ | ⟨hgr, hgl, hop⟩
        · rw [hgl, hgr, hop, hS1, hen, Bool.and_true]
          cases env1 r <;> cases rS <;> cases oS <;> rfl
        · rw [hgl, hgr, hop, hS1, hen, Bool.and_true]
          cases env1 r <;> cases rS <;> cases oS <;> rfl
      have hsub := substGate_evalFrom (src := g.id) (dst := r) (flip := flipBit)
        hready_gpost.2.2 hgid_not_post hr_not_post
        (fun v => if v = g.id then g.op (env1 g.l) (env1 g.r) else env1 v) env1
        (by simp [hg_val]) (fun v _ hne => by simp [hne])
      have h1 := hsub.1
      simp only [hout_ne, ↓reduceIte, Bool.xor_false] at h1
      simp only [env2, out', post', hout_ne, ↓reduceIte] at hout'
      unfold evalGates; rw [hsplit_gs, evalFrom_append]
      exact h1.symm.trans hout'
    · rintro ⟨hen, hout⟩
      refine ⟨hen, ?_⟩
      have hS1 : env1 S = evalGates w gs x S := hS_eval x
      have hg_val : g.op (env1 g.l) (env1 g.r) = (env1 r ^^ flipBit) := by
        rcases hside with ⟨hgl, hgr, hop⟩ | ⟨hgr, hgl, hop⟩
        · rw [hgl, hgr, hop, hS1, hen, Bool.and_true]
          cases env1 r <;> cases rS <;> cases oS <;> rfl
        · rw [hgl, hgr, hop, hS1, hen, Bool.and_true]
          cases env1 r <;> cases rS <;> cases oS <;> rfl
      have hsub := substGate_evalFrom (src := g.id) (dst := r) (flip := flipBit)
        hready_gpost.2.2 hgid_not_post hr_not_post
        (fun v => if v = g.id then g.op (env1 g.l) (env1 g.r) else env1 v) env1
        (by simp [hg_val]) (fun v _ hne => by simp [hne])
      have h1 := hsub.1
      simp only [hout_ne, ↓reduceIte, Bool.xor_false] at h1
      simp only [env2, out', post', hout_ne, ↓reduceIte]
      unfold evalGates at hout; rw [hsplit_gs, evalFrom_append] at hout
      exact h1.trans hout
  have hcNew_yes : ∀ x ∈ menu, (cNew.observe x).2 = [true] := by
    intro x hx
    rw [(hcNew_spec.2.2.1 x).1]
    congr 1
    apply (hnew_eval x).mpr
    refine ⟨hall_en x hx, ?_⟩
    have := (hspec.2.1 x).1
    rw [hlex.1.2.2.1 x hx] at this
    exact (List.cons.inj this).1.symm
  have hcNew_cov : ∀ x, (cNew.observe x).2 = [true] → x ∈ cat := by
    intro x hx
    rw [(hcNew_spec.2.2.1 x).1] at hx
    have h2 := ((hnew_eval x).mp (List.cons.inj hx).1).2
    apply hlex.1.2.2.2 x
    rw [(hspec.2.1 x).1, h2]
  have hne_menu : menu ≠ [] := fun h => by rw [h] at h0; cases h0
  by_cases htr_new : Trimmed cNew
  · -- `cNew` is admissible with `gates cNew = gates e` and STRICTLY fewer varying gates!
    have hadm_new : Admissible menu cat cNew true := ⟨hcNew_spec.2.1, htr_new, hcNew_yes, hcNew_cov⟩
    have hvar_ge := hlex.2.2.1 cNew true hadm_new hcNew_gates
    -- Compare `varyingCount` directly on `values cNew` vs `values e`
    have hvar_lt : varyingCount menu cNew < varyingCount menu e := by
      -- For every `x ∈ menu`: `values cNew x` equals `(pre values) ++ (post values) ++ [true]`,
      -- while `values e x` equals `(pre values) ++ [g value] ++ (post values)`,
      -- and `g` varies on `{0^w, 1^w} ⊆ menu` while `gGuard` is constant `true`!
      have hval_new (x : Assignment w) (hx : x ∈ menu) :
          values cNew x = pre.map (fun h => evalGates w gs x h.id) ++
            post.map (fun h => evalGates w gs x h.id) ++ [true] := by
        rw [(hcNew_spec.2.2.1 x).2]
        simp only [newGs, post', List.map_append, List.map_cons, List.map_nil, List.map_map,
          Function.comp_def, substGate_id, gGuard]
        have hg_true : evalGates w newGs x g.id = true :=
          (hnew_eval x).mpr ⟨hall_en x hx, by
            have := (hspec.2.1 x).1; rw [hlex.1.2.2.1 x hx] at this; exact (List.cons.inj this).1.symm⟩
        rw [hg_true]
        congr 1; congr 1
        · apply List.map_congr_left
          intro h hh
          have hnot_post' : h.id ∉ (post' ++ [gGuard]).map AffineFrontExtraction.Gate.id := by
            simp only [post', List.map_append, List.map_cons, List.map_nil, substGate_map_id,
              List.mem_append, List.mem_singleton, gGuard]
            have ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd_ids
            rintro (hp | heq)
            · exact hdisj h.id (List.mem_map_of_mem hh) h.id (.tail _ hp) rfl
            · exact hgid_not_pre (heq ▸ List.mem_map_of_mem hh)
          have hnot_gpost : h.id ∉ (g :: post).map AffineFrontExtraction.Gate.id := by
            have ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd_ids
            exact fun hm => hdisj h.id (List.mem_map_of_mem hh) h.id (by simpa using hm) rfl
          unfold evalGates
          rw [hsplit_gs, List.append_assoc]
          rw [evalFrom_append pre (post' ++ [gGuard]), evalFrom_append pre (g :: post),
            evalFrom_not_mem _ _ hnot_post', evalFrom_not_mem _ _ hnot_gpost]
        · apply List.map_congr_left
          intro h hh
          have hne_g : h.id ≠ g.id := fun eq => hgid_not_post (eq ▸ List.mem_map_of_mem hh)
          let env0 : Nat → Bool := fun v => if hlt : v < w then x ⟨v, hlt⟩ else false
          let env1 := evalFrom pre env0
          have hS1 : env1 S = evalGates w gs x S := hS_eval x
          have hg_val : g.op (env1 g.l) (env1 g.r) = (env1 r ^^ flipBit) := by
            have hen : (evalGates w gs x S ^^ sS) = true := hall_en x hx
            rcases hside with ⟨hgl, hgr, hop⟩ | ⟨hgr, hgl, hop⟩
            · rw [hgl, hgr, hop, hS1, hen, Bool.and_true]; cases env1 r <;> cases rS <;> cases oS <;> rfl
            · rw [hgl, hgr, hop, hS1, hen, Bool.and_true]; cases env1 r <;> cases rS <;> cases oS <;> rfl
          have hsub := substGate_evalFrom (src := g.id) (dst := r) (flip := flipBit)
            hready_gpost.2.2 hgid_not_post hr_not_post
            (fun v => if v = g.id then g.op (env1 g.l) (env1 g.r) else env1 v) env1
            (by simp [hg_val]) (fun v _ hne => by simp [hne])
          unfold evalGates
          rw [hsplit_gs]
          change evalFrom ((pre ++ post') ++ [gGuard]) env0 h.id = evalFrom (pre ++ g :: post) env0 h.id
          rw [evalFrom_append, evalFrom_append, evalFrom_append]
          have hnot1 : h.id ∉ [gGuard].map AffineFrontExtraction.Gate.id := by simpa [gGuard] using hne_g
          rw [evalFrom_not_mem [gGuard] _ hnot1]
          exact hsub.2 h hh
      have hval_old (x : Assignment w) :
          values e x = pre.map (fun h => evalGates w gs x h.id) ++
            [evalGates w gs x g.id] ++ post.map (fun h => evalGates w gs x h.id) := by
        rw [(hspec.2.1 x).2]
        have h1 : gs.map (fun h => evalGates w gs x h.id) =
            (pre ++ g :: post).map (fun h => evalGates w gs x h.id) := by rw [hsplit_gs]
        rw [h1]
        simp [List.map_append, List.map_cons, List.append_assoc]
      -- Count varying indices in `cNew` vs `e`
      let f_new := fun i => variesAt menu cNew i
      let f_old := fun i => variesAt menu e i
      have hlen_pre_post : pre.length + post.length + 1 = gates e := by
        rw [← hlen_gs, hsplit_gs]; simp; omega
      have hnew_var : varyingCount menu cNew =
          ((List.range pre.length).filter f_new).length +
          ((List.range post.length).filter (fun j => f_new (pre.length + j))).length +
          ((List.range 1).filter (fun j => f_new (pre.length + post.length + j))).length := by
        unfold varyingCount
        rw [hcNew_gates, ← hlen_pre_post, range_filter_add (pre.length + post.length) 1,
          range_filter_add pre.length post.length]
      have hold_var : varyingCount menu e =
          ((List.range pre.length).filter f_old).length +
          ((List.range 1).filter (fun j => f_old (pre.length + j))).length +
          ((List.range post.length).filter (fun j => f_old (pre.length + 1 + j))).length := by
        unfold varyingCount
        have heq_len : gates e = (pre.length + 1) + post.length := by omega
        rw [heq_len, range_filter_add (pre.length + 1) post.length, range_filter_add pre.length 1]
      have hpre_eq : ∀ i ∈ List.range pre.length, f_new i = f_old i := by
        intro i hi
        have hilt : i < pre.length := List.mem_range.mp hi
        simp only [f_new, f_old, variesAt]
        congr 1; apply propext
        refine ⟨fun ⟨a, ha, b, hb, hne⟩ => ⟨a, ha, b, hb, ?_⟩,
          fun ⟨a, ha, b, hb, hne⟩ => ⟨a, ha, b, hb, ?_⟩⟩
        · rw [hval_new a ha, hval_new b hb] at hne
          rw [hval_old a, hval_old b]
          simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left, hilt] using hne
        · rw [hval_old a, hval_old b] at hne
          rw [hval_new a ha, hval_new b hb]
          simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left, hilt] using hne
      have hpost_eq : ∀ j ∈ List.range post.length, f_new (pre.length + j) = f_old (pre.length + 1 + j) := by
        intro j hj
        have hjlt : j < post.length := List.mem_range.mp hj
        simp only [f_new, f_old, variesAt]
        congr 1; apply propext
        have get_new (x : Assignment w) (hx : x ∈ menu) :
            (values cNew x).getD (pre.length + j) false = evalGates w gs x post[j].id := by
          rw [hval_new x hx]
          have hlt1 : pre.length + j < (pre.map (fun h => evalGates w gs x h.id) ++
              post.map (fun h => evalGates w gs x h.id)).length := by simp; omega
          have hle1 : (pre.map (fun h => evalGates w gs x h.id)).length ≤ pre.length + j := by simp
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1,
            List.getElem?_append_right hle1]
          have hj' : pre.length + j - (pre.map (fun h => evalGates w gs x h.id)).length = j := by simp
          rw [hj', List.getElem?_eq_getElem (by simpa using hjlt), Option.getD_some, List.getElem_map]
        have get_old (x : Assignment w) :
            (values e x).getD (pre.length + 1 + j) false = evalGates w gs x post[j].id := by
          rw [hval_old x]
          have hle : (pre.map (fun h => evalGates w gs x h.id) ++ [evalGates w gs x g.id]).length ≤
              pre.length + 1 + j := by simp
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hle]
          have hj' : pre.length + 1 + j -
              (pre.map (fun h => evalGates w gs x h.id) ++ [evalGates w gs x g.id]).length = j := by simp
          rw [hj', List.getElem?_eq_getElem (by simpa using hjlt), Option.getD_some, List.getElem_map]
        exact ⟨fun ⟨a, ha, b, hb, hne⟩ => ⟨a, ha, b, hb, by rw [get_new a ha, get_new b hb] at hne; rw [get_old a, get_old b]; exact hne⟩,
          fun ⟨a, ha, b, hb, hne⟩ => ⟨a, ha, b, hb, by rw [get_old a, get_old b] at hne; rw [get_new a ha, get_new b hb]; exact hne⟩⟩
      have hguard_const : f_new (pre.length + post.length + 0) = false := by
        simp only [f_new, variesAt, Nat.add_zero, decide_eq_false_iff_not]
        rintro ⟨a, ha, b, hb, hne⟩
        have get_end (x : Assignment w) (hx : x ∈ menu) :
            (values cNew x).getD (pre.length + post.length) false = true := by
          rw [hval_new x hx]
          simp [List.getD_eq_getElem?_getD]
        rw [get_end a ha, get_end b hb] at hne
        exact hne rfl
      have hg_varies : f_old (pre.length + 0) = true := by
        simp only [f_old, variesAt, Nat.add_zero, decide_eq_true_eq]
        refine ⟨fun _ => false, h0, fun _ => true, h1, ?_⟩
        have get_g (x : Assignment w) : (values e x).getD pre.length false = evalGates w gs x g.id := by
          rw [hval_old x]
          simp [List.getD_eq_getElem?_getD]
        rw [get_g, get_g]
        have hval0 : evalGates w gs (fun _ => false) g.id = (false ^^ flipBit) := by
          unfold evalGates; rw [hsplit_gs, evalFrom_append, evalFrom_head g post _ hgid_not_post]
          have hs0 : (evalGates w gs (fun _ => false) S ^^ sS) = true := hall_en (fun _ => false) h0
          rcases hside with ⟨hgl, hgr, hop⟩ | ⟨hgr, hgl, hop⟩
          · rw [hgl, hgr, hop, hS_eval (fun _ => false), hs0, Bool.and_true, hr_eval (fun _ => false)]; cases rS <;> cases oS <;> rfl
          · rw [hgl, hgr, hop, hS_eval (fun _ => false), hs0, Bool.and_true, hr_eval (fun _ => false)]; cases rS <;> cases oS <;> rfl
        have hval1 : evalGates w gs (fun _ => true) g.id = (true ^^ flipBit) := by
          unfold evalGates; rw [hsplit_gs, evalFrom_append, evalFrom_head g post _ hgid_not_post]
          have hs1 : (evalGates w gs (fun _ => true) S ^^ sS) = true := hall_en (fun _ => true) h1
          rcases hside with ⟨hgl, hgr, hop⟩ | ⟨hgr, hgl, hop⟩
          · rw [hgl, hgr, hop, hS_eval (fun _ => true), hs1, Bool.and_true, hr_eval (fun _ => true)]; cases rS <;> cases oS <;> rfl
          · rw [hgl, hgr, hop, hS_eval (fun _ => true), hs1, Bool.and_true, hr_eval (fun _ => true)]; cases rS <;> cases oS <;> rfl
        rw [hval0, hval1]
        cases flipBit <;> decide
      have hfilt1 : (List.range pre.length).filter f_new = (List.range pre.length).filter f_old :=
        List.filter_congr hpre_eq
      have hfilt2 : (List.range post.length).filter (fun j => f_new (pre.length + j)) =
          (List.range post.length).filter (fun j => f_old (pre.length + 1 + j)) :=
        List.filter_congr hpost_eq
      rw [hnew_var, hold_var, hfilt1, hfilt2, show List.range 1 = [0] from rfl]
      simp only [List.filter_cons, List.filter_nil, hguard_const, hg_varies, Bool.false_eq_true,
        ↓reduceIte, List.length_nil, List.length_cons]
      omega
    omega
  · have hlt := untrimmed_size_gt_of_lexMin hlex hne_menu hsmall cNew hcNew_spec.2.1 true
      hcNew_yes hcNew_cov htr_new
    omega

/-! ### Helper: invariance of gate-list evaluation under safe input flips -/

/-- If `x` and `a` satisfy that every gate `g ∈ gs` produces the same value when
its raw operands come from `x` and its gate operands come from `evalGates w gs a`
as when all operands come from `a`, then every computed wire `v ≥ w` evaluates
identically on `x` and `a`. -/
theorem evalGates_invariant_on_flip {w : Nat} (gs : List AffineFrontExtraction.Gate) (out : Nat)
    (hwf : WellFormed w gs out) (a x : Assignment w)
    (hgate_eq : ∀ g ∈ gs,
      g.op (if h : g.l < w then x ⟨g.l, h⟩ else evalGates w gs a g.l)
           (if h : g.r < w then x ⟨g.r, h⟩ else evalGates w gs a g.r) =
      g.op (if h : g.l < w then a ⟨g.l, h⟩ else evalGates w gs a g.l)
           (if h : g.r < w then a ⟨g.r, h⟩ else evalGates w gs a g.r)) :
    ∀ v, w ≤ v → evalGates w gs x v = evalGates w gs a v := by
  have haux : ∀ (seen : List Nat) (ls : List AffineFrontExtraction.Gate) (env_x env_a : Nat → Bool),
      (seen ++ ls.map AffineFrontExtraction.Gate.id).Nodup →
      Ready seen ls out →
      (∀ g ∈ ls, w ≤ g.id) →
      (∀ i : Fin w, env_x i.val = x i ∧ env_a i.val = a i) →
      (∀ v, w ≤ v → env_x v = env_a v) →
      (∀ g ∈ ls,
        g.op (if h : g.l < w then x ⟨g.l, h⟩ else evalFrom ls env_a g.l)
             (if h : g.r < w then x ⟨g.r, h⟩ else evalFrom ls env_a g.r) =
        g.op (if h : g.l < w then a ⟨g.l, h⟩ else evalFrom ls env_a g.l)
             (if h : g.r < w then a ⟨g.r, h⟩ else evalFrom ls env_a g.r)) →
      ∀ v, w ≤ v → evalFrom ls env_x v = evalFrom ls env_a v := by
    intro seen ls
    induction ls generalizing seen with
    | nil => intro _ _ _ _ _ _ hge _ v hv; exact hge v hv
    | cons g ls ih =>
      intro env_x env_a hnd hr hids hraw hge hgeq v hv
      have hperm : ((g.id :: seen) ++ ls.map AffineFrontExtraction.Gate.id).Nodup :=
        (List.perm_middle (a := g.id) (l₁ := seen) (l₂ := ls.map AffineFrontExtraction.Gate.id)).nodup_iff.mp hnd
      have ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd
      have hnot_seen : g.id ∉ seen := (List.nodup_cons.mp (List.nodup_append.mp hperm).1).1
      have hnot_ls : g.id ∉ ls.map AffineFrontExtraction.Gate.id :=
        fun hm => (List.nodup_cons.mp hperm).1 (List.mem_append_right _ hm)
      have hop_stable (u : Nat) (hu : u ∈ seen) : evalFrom (g :: ls) env_a u = env_a u := by
        have hne : u ≠ g.id := fun e => hnot_seen (e ▸ hu)
        have hnot : u ∉ ls.map AffineFrontExtraction.Gate.id :=
          fun hm => hdisj u hu u (.tail _ hm) rfl
        simp only [evalFrom, evalFrom_not_mem ls _ hnot, hne, ↓reduceIte]
      have hgl_a : env_a g.l = (if h : g.l < w then a ⟨g.l, h⟩ else evalFrom (g :: ls) env_a g.l) := by
        by_cases hlt : g.l < w
        · simp [hlt, (hraw ⟨g.l, hlt⟩).2]
        · simp [hlt, hop_stable g.l hr.1]
      have hgr_a : env_a g.r = (if h : g.r < w then a ⟨g.r, h⟩ else evalFrom (g :: ls) env_a g.r) := by
        by_cases hlt : g.r < w
        · simp [hlt, (hraw ⟨g.r, hlt⟩).2]
        · simp [hlt, hop_stable g.r hr.2.1]
      have hgl_x : env_x g.l = (if h : g.l < w then x ⟨g.l, h⟩ else evalFrom (g :: ls) env_a g.l) := by
        by_cases hlt : g.l < w
        · simp [hlt, (hraw ⟨g.l, hlt⟩).1]
        · simp only [hlt, ↓reduceDIte, hop_stable g.l hr.1]
          exact hge g.l (by omega)
      have hgr_x : env_x g.r = (if h : g.r < w then x ⟨g.r, h⟩ else evalFrom (g :: ls) env_a g.r) := by
        by_cases hlt : g.r < w
        · simp [hlt, (hraw ⟨g.r, hlt⟩).1]
        · simp only [hlt, ↓reduceDIte, hop_stable g.r hr.2.1]
          exact hge g.r (by omega)
      have hb : g.op (env_x g.l) (env_x g.r) = g.op (env_a g.l) (env_a g.r) := by
        rw [hgl_x, hgr_x, hgl_a, hgr_a]
        exact hgeq g (.head _)
      have hgid : w ≤ g.id := hids g (.head _)
      let b := g.op (env_a g.l) (env_a g.r)
      let ex' : Nat → Bool := fun u => if u = g.id then b else env_x u
      let ea' : Nat → Bool := fun u => if u = g.id then b else env_a u
      have hres := ih (g.id :: seen) ex' ea' hperm hr.2.2
        (fun h hh => hids h (.tail _ hh))
        (fun i => by
          have hne : i.val ≠ g.id := by omega
          exact ⟨by simp [ex', hne, (hraw i).1], by simp [ea', hne, (hraw i).2]⟩)
        (fun u hu => by by_cases eq : u = g.id <;> simp [ex', ea', eq, hge u hu])
        (fun h hh => by simpa [evalFrom, ea', b] using hgeq h (.tail _ hh))
        v hv
      simpa [evalFrom, hb, b, ex', ea'] using hres
  have hids : ∀ g ∈ gs, w ≤ g.id := by
    intro g hg
    have ⟨_, _, hdisj⟩ := List.nodup_append.mp hwf.1
    apply Classical.byContradiction
    intro hlt
    exact hdisj g.id (List.mem_range.mpr (by omega)) g.id (List.mem_map_of_mem hg) rfl
  exact haux (List.range w) gs _ _ hwf.1 hwf.2 hids
    (fun i => by simp [i.isLt])
    (fun v hv => by simp [show ¬ v < w by omega])
    hgate_eq

/-- Helper: if two gates in `gs` share a private raw input `r` (`gateUses gs out r = 1`),
they must be the same gate. -/
theorem eq_of_shared_private_raw {gs : List AffineFrontExtraction.Gate} {out : Nat}
    (hnd : (gs.map AffineFrontExtraction.Gate.id).Nodup)
    {r : Nat} (hpriv : gateUses gs out r = 1)
    {g₁ g₂ : AffineFrontExtraction.Gate} (h₁ : g₁ ∈ gs) (h₂ : g₂ ∈ gs)
    (hr₁ : g₁.l = r ∨ g₁.r = r) (hr₂ : g₂.l = r ∨ g₂.r = r) :
    g₁ = g₂ := by
  have hreads : gateReads gs r ≤ 1 := by rw [gateUses_eq_gateReads] at hpriv; omega
  have haux : ∀ (ls : List AffineFrontExtraction.Gate), (ls.map AffineFrontExtraction.Gate.id).Nodup →
      gateReads ls r ≤ 1 →
      ∀ a ∈ ls, ∀ b ∈ ls, (a.l = r ∨ a.r = r) → (b.l = r ∨ b.r = r) → a = b := by
    intro ls
    induction ls with
    | nil => intro _ _ _ h; contradiction
    | cons g ls ih =>
      intro hnd' hle a ha b hb hra hrb
      have hhead_ge (c : AffineFrontExtraction.Gate) (hc : c ∈ ls) (hrc : c.l = r ∨ c.r = r) :
          1 ≤ gateReads ls r := by
        clear ih hnd' hle a b ha hb hra hrb
        induction ls with
        | nil => contradiction
        | cons x xs ih2 =>
          rw [gateReads_cons]
          rcases List.mem_cons.mp hc with rfl | ht
          · rcases hrc with h | h <;> simp [h] <;> omega
          · have := ih2 ht; omega
      rw [gateReads_cons] at hle
      rcases List.mem_cons.mp ha with hae | hat <;> rcases List.mem_cons.mp hb with hbe | hbt
      · rw [hae, hbe]
      · exfalso; subst a
        have h1 : 1 ≤ (if g.l = r then 1 else 0) + (if g.r = r then 1 else 0) := by
          rcases hra with h | h <;> simp [h] <;> omega
        have h2 := hhead_ge b hbt hrb
        omega
      · exfalso; subst b
        have h1 : 1 ≤ (if g.l = r then 1 else 0) + (if g.r = r then 1 else 0) := by
          rcases hrb with h | h <;> simp [h] <;> omega
        have h2 := hhead_ge a hat hra
        omega
      · exact ih (List.nodup_cons.mp hnd').2 (by omega) a hat b hbt hra hrb
  exact haux gs hnd hreads g₁ h₁ g₂ h₂ hr₁ hr₂

/-- Extract the raw operand `< w` of a mixed gate (returns `⟨0, hw⟩` if neither). -/
private def mixedRawOf {w : Nat} (hw : 0 < w) (g : AffineFrontExtraction.Gate) : Fin w :=
  if h : g.l < w then ⟨g.l, h⟩
  else if h' : g.r < w then ⟨g.r, h'⟩
  else ⟨0, hw⟩

/-- At most `menu.length * H` private mixed nonlinear gates exist in a `LexMin`,
`Essential` circuit over a menu containing `0^w` and `1^w`. -/
theorem private_mixed_nonlinear_count_le {w H : Nat} {menu cat : List (Assignment w)}
    {e : CutSchedule w} {outSign : Bool}
    (hlex : LexMin menu cat e outSign) (hess : Essential e)
    (h0 : (fun _ => false) ∈ menu) (h1 : (fun _ => true) ∈ menu)
    (hsmall : cat.length.log2 < w) (hcap : cat.length.log2 ≤ H) :
    let gs := AffineFrontExtraction.ordered e w Fin.val
    let out := outputID e w Fin.val
    (gs.filter (isPrivMixedNonlin w gs out)).length ≤ menu.length * H := by
  intro gs out
  have hw_pos : 0 < w := by omega
  have hspec := ordered_spec e hlex.1.1
  have hnd_gs : (gs.map AffineFrontExtraction.Gate.id).Nodup := (List.nodup_append.mp hspec.1.1).2.1
  have hconst_01 : (e.observe (fun _ => false)).2 = (e.observe (fun _ => true)).2 := by
    rw [hlex.1.2.2.1 _ h0, hlex.1.2.2.1 _ h1]
  have hout_ge : w ≤ out := (selector_is_gate e hlex.1.1 hconst_01).1
  let bad := gs.filter (isPrivMixedNonlin w gs out)
  -- Define predicate `disabledAt a g`: `g` is a private mixed nonlinear gate whose computed side
  -- disables `g` on `a` (so flipping its private raw leaves `g.op` unchanged when computed side = eval a)
  let disabledAt (a : Assignment w) (g : AffineFrontExtraction.Gate) : Bool :=
    decide (∀ b₁ b₂ : Bool,
      if g.l < w then g.op b₁ (evalGates w gs a g.r) = g.op b₂ (evalGates w gs a g.r)
      else g.op (evalGates w gs a g.l) b₁ = g.op (evalGates w gs a g.l) b₂)
  -- Step 1: Every `g ∈ bad` has some `a ∈ menu` with `disabledAt a g = true`
  have hcover : ∀ g ∈ bad, ∃ a ∈ menu, disabledAt a g = true := by
    intro g hg
    obtain ⟨hg_in, hpmn⟩ := List.mem_filter.mp hg
    obtain ⟨hnl, hor⟩ := Bool.and_eq_true_iff.mp hpmn
    have hnl' : isXorOp g.op = false := by cases h : isXorOp g.op <;> simp_all
    obtain ⟨_, _, hop⟩ := essential_ordered e hess g hg_in
    obtain ⟨lS, rS, oS, hform⟩ := essential_nonlinear_form hop hnl'
    rcases Bool.or_eq_true_iff.mp hor with hleft | hright
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hleft
      obtain ⟨⟨hl_lt, _⟩, hr_ge⟩ := hleft
      obtain ⟨a, ha, hdis⟩ := private_mixed_nonlinear_disabled hlex hess h0 h1 hsmall g hg_in
        g.l g.r hl_lt hr_ge lS rS oS (Or.inl ⟨rfl, rfl, hform⟩)
      have hdis' : (evalGates w gs a g.r ^^ rS) = false := hdis
      refine ⟨a, ha, decide_eq_true (fun b₁ b₂ => ?_)⟩
      simp only [hl_lt, ↓reduceIte, hform, hdis', Bool.and_false]
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hright
      obtain ⟨⟨hr_lt, _⟩, hl_ge⟩ := hright
      obtain ⟨a, ha, hdis⟩ := private_mixed_nonlinear_disabled hlex hess h0 h1 hsmall g hg_in
        g.r g.l hr_lt hl_ge rS lS oS (Or.inr ⟨rfl, rfl, fun x y => by rw [hform, Bool.and_comm]⟩)
      have hdis' : (evalGates w gs a g.l ^^ lS) = false := hdis
      refine ⟨a, ha, decide_eq_true (fun b₁ b₂ => ?_)⟩
      have hnl_lt : ¬ g.l < w := by omega
      simp only [hnl_lt, ↓reduceIte, hform, hdis', Bool.false_and]
  -- Step 2: For any fixed `a ∈ menu`, `(bad.filter (disabledAt a)).length ≤ H`
  have hper_a : ∀ a ∈ menu, (bad.filter (disabledAt a)).length ≤ H := by
    intro a ha
    let sub := bad.filter (disabledAt a)
    have hsub_nd : (sub.map AffineFrontExtraction.Gate.id).Nodup :=
      hnd_gs.sublist (((List.filter_sublist.trans List.filter_sublist)).map _)
    -- Map each `g ∈ sub` to its singleton `[mixedRawOf hw_pos g]`
    have hraw_prop (g : AffineFrontExtraction.Gate) (hg : g ∈ sub) :
        g ∈ gs ∧
        ((g.l = (mixedRawOf hw_pos g).val ∧ w ≤ g.r) ∨ (g.r = (mixedRawOf hw_pos g).val ∧ w ≤ g.l)) ∧
        gateUses gs out (mixedRawOf hw_pos g).val = 1 := by
      have hg_bad := (List.mem_filter.mp hg).1
      obtain ⟨hg_in, hpmn⟩ := List.mem_filter.mp hg_bad
      have hor := (Bool.and_eq_true_iff.mp hpmn).2
      rcases Bool.or_eq_true_iff.mp hor with hleft | hright
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hleft
        refine ⟨hg_in, Or.inl ⟨by simp [mixedRawOf, hleft.1.1], hleft.2⟩, ?_⟩
        simpa [mixedRawOf, hleft.1.1] using hleft.1.2
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hright
        have hnl_lt : ¬ g.l < w := by omega
        refine ⟨hg_in, Or.inr ⟨by simp [mixedRawOf, hnl_lt, hright.1.1], hright.2⟩, ?_⟩
        simpa [mixedRawOf, hnl_lt, hright.1.1] using hright.1.2
    let groups : List (List (Fin w)) := sub.map (fun g => [mixedRawOf hw_pos g])
    have hdisj : groups.Pairwise (fun u v => ∀ i ∈ u, i ∉ v) := by
      have hpw_sub : sub.Pairwise (· ≠ ·) := by
        have haux : ∀ (ls : List AffineFrontExtraction.Gate), (ls.map AffineFrontExtraction.Gate.id).Nodup →
            ls.Pairwise (· ≠ ·) := by
          intro ls hnd
          induction ls with
          | nil => exact .nil
          | cons x xs ih =>
            obtain ⟨hnot, ht⟩ := List.nodup_cons.mp hnd
            exact List.pairwise_cons.mpr ⟨fun y hy heq => hnot (heq ▸ List.mem_map_of_mem hy), ih ht⟩
        exact haux sub hsub_nd
      -- Pairwise distinct raw operands
      have hpw_raw : sub.Pairwise (fun g₁ g₂ => mixedRawOf hw_pos g₁ ≠ mixedRawOf hw_pos g₂) := by
        have haux : ∀ (ls : List AffineFrontExtraction.Gate),
            (∀ g ∈ ls, g ∈ sub) → ls.Pairwise (· ≠ ·) →
            ls.Pairwise (fun g₁ g₂ => mixedRawOf hw_pos g₁ ≠ mixedRawOf hw_pos g₂) := by
          intro ls hls hpw
          induction ls with
          | nil => exact .nil
          | cons g₁ ls ih =>
            obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpw
            apply List.pairwise_cons.mpr
            refine ⟨fun g₂ hg₂ heq => ?_, ih (fun g hg => hls g (.tail _ hg)) htail⟩
            have hp1 := hraw_prop g₁ (hls g₁ (.head _))
            have hp2 := hraw_prop g₂ (hls g₂ (.tail _ hg₂))
            have hr1 : g₁.l = (mixedRawOf hw_pos g₁).val ∨ g₁.r = (mixedRawOf hw_pos g₁).val :=
              hp1.2.1.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
            have hr2 : g₂.l = (mixedRawOf hw_pos g₁).val ∨ g₂.r = (mixedRawOf hw_pos g₁).val := by
              rw [heq]; exact hp2.2.1.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
            exact hhead g₂ hg₂ (eq_of_shared_private_raw hnd_gs hp1.2.2 hp1.1 hp2.1 hr1 hr2)
        exact haux sub (fun _ h => h) hpw_sub
      exact List.Pairwise.map (fun g => [mixedRawOf hw_pos g])
        (fun g₁ g₂ hne i hi hm => hne ((List.mem_singleton.mp hi).symm.trans (List.mem_singleton.mp hm)))
        hpw_raw
    have hacc : ∀ mask : Assignment groups.length,
        (fun i : Fin w => a i ^^
          (List.finRange groups.length).any (fun t => mask t && groups[t].contains i)) ∈ cat := by
      intro mask
      let x : Assignment w :=
        fun i => a i ^^ (List.finRange groups.length).any (fun t => mask t && groups[t].contains i)
      apply hlex.1.2.2.2 x
      rw [(hspec.2.1 x).1]
      have hout_eq : evalGates w gs x out = evalGates w gs a out := by
        apply evalGates_invariant_on_flip gs out hspec.1 a x _ out hout_ge
        intro g hg
        by_cases hgl_chg : ∃ (hl : g.l < w), x ⟨g.l, hl⟩ ≠ a ⟨g.l, hl⟩
        · obtain ⟨hl, hne⟩ := hgl_chg
          have hbit : (List.finRange groups.length).any (fun t => mask t && groups[t].contains ⟨g.l, hl⟩) = true := by
            cases hb : (List.finRange groups.length).any (fun t => mask t && groups[t].contains ⟨g.l, hl⟩)
            · exfalso; apply hne; dsimp only [x]; rw [hb]; simp
            · rfl
          obtain ⟨t, _, ht⟩ := List.any_eq_true.mp hbit
          have hmem_t : ⟨g.l, hl⟩ ∈ groups[t] := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp ht).2
          have ht_lt : t.val < sub.length := by simpa [groups] using t.isLt
          have hraw_eq : ⟨g.l, hl⟩ = mixedRawOf hw_pos sub[t.val] := by
            have h1 : groups[t] = [mixedRawOf hw_pos sub[t.val]] := by simp [groups]
            rw [h1] at hmem_t; exact List.mem_singleton.mp hmem_t
          have hg_sub := hraw_prop sub[t.val] (List.getElem_mem ht_lt)
          have hsub_g : sub[t.val] = g := eq_of_shared_private_raw hnd_gs hg_sub.2.2 hg_sub.1 hg
            (hg_sub.2.1.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
            (Or.inl (congrArg Fin.val hraw_eq))
          have hg_in_sub : g ∈ sub := hsub_g ▸ List.getElem_mem ht_lt
          have hdis_g := of_decide_eq_true (List.mem_filter.mp hg_in_sub).2
          have hgr_ge : w ≤ g.r := by
            rcases hg_sub.2.1 with ⟨_, hrge⟩ | ⟨hr_eq, hlge⟩
            · exact hsub_g ▸ hrge
            · exfalso; rw [hsub_g] at hlge; omega
          have hnr_lt : ¬ g.r < w := by omega
          simp only [hl, hnr_lt, ↓reduceDIte]
          have h1 := hdis_g (x ⟨g.l, hl⟩) (a ⟨g.l, hl⟩)
          simpa [hl] using h1
        · by_cases hgr_chg : ∃ (hr : g.r < w), x ⟨g.r, hr⟩ ≠ a ⟨g.r, hr⟩
          · obtain ⟨hr, hne⟩ := hgr_chg
            have hbit : (List.finRange groups.length).any (fun t => mask t && groups[t].contains ⟨g.r, hr⟩) = true := by
              cases hb : (List.finRange groups.length).any (fun t => mask t && groups[t].contains ⟨g.r, hr⟩)
              · exfalso; apply hne; dsimp only [x]; rw [hb]; simp
              · rfl
            obtain ⟨t, _, ht⟩ := List.any_eq_true.mp hbit
            have hmem_t : ⟨g.r, hr⟩ ∈ groups[t] := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp ht).2
            have ht_lt : t.val < sub.length := by simpa [groups] using t.isLt
            have hraw_eq : ⟨g.r, hr⟩ = mixedRawOf hw_pos sub[t.val] := by
              have h1 : groups[t] = [mixedRawOf hw_pos sub[t.val]] := by simp [groups]
              rw [h1] at hmem_t; exact List.mem_singleton.mp hmem_t
            have hg_sub := hraw_prop sub[t.val] (List.getElem_mem ht_lt)
            have hsub_g : sub[t.val] = g := eq_of_shared_private_raw hnd_gs hg_sub.2.2 hg_sub.1 hg
              (hg_sub.2.1.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
              (Or.inr (congrArg Fin.val hraw_eq))
            have hg_in_sub : g ∈ sub := hsub_g ▸ List.getElem_mem ht_lt
            have hdis_g := of_decide_eq_true (List.mem_filter.mp hg_in_sub).2
            have hgl_ge : w ≤ g.l := by
              rcases hg_sub.2.1 with ⟨hl_eq, hrge⟩ | ⟨_, hlge⟩
              · exfalso; rw [hsub_g] at hrge; omega
              · exact hsub_g ▸ hlge
            have hnl_lt : ¬ g.l < w := by omega
            simp only [hr, hnl_lt, ↓reduceDIte]
            have h1 := hdis_g (x ⟨g.r, hr⟩) (a ⟨g.r, hr⟩)
            simpa [hnl_lt] using h1
          · -- Neither raw operand changed
            have hl_eq : (if h : g.l < w then x ⟨g.l, h⟩ else evalGates w gs a g.l) =
                (if h : g.l < w then a ⟨g.l, h⟩ else evalGates w gs a g.l) := by
              split
              next hl => exact Classical.byContradiction (fun hne => hgl_chg ⟨hl, hne⟩)
              next => rfl
            have hr_eq : (if h : g.r < w then x ⟨g.r, h⟩ else evalGates w gs a g.r) =
                (if h : g.r < w then a ⟨g.r, h⟩ else evalGates w gs a g.r) := by
              split
              next hr => exact Classical.byContradiction (fun hne => hgr_chg ⟨hr, hne⟩)
              next => rfl
            rw [hl_eq, hr_eq]
      rw [hout_eq]
      have ha_acc := hlex.1.2.2.1 a ha
      rw [(hspec.2.1 a).1] at ha_acc
      exact ha_acc
    have hlog := flippable_groups_le_log2 a cat groups
      (fun u hu => by obtain ⟨g, _, rfl⟩ := List.mem_map.mp hu; simp) hdisj hacc
    simpa [groups] using Nat.le_trans hlog hcap
  -- Step 3: Union bound over `a ∈ menu`
  have hunion : ∀ (bs : List AffineFrontExtraction.Gate) (ms : List (Assignment w)),
      (∀ g ∈ bs, ∃ a ∈ ms, disabledAt a g = true) →
      bs.length ≤ (ms.map (fun a => (bs.filter (disabledAt a)).length)).sum := by
    intro bs ms
    induction bs with
    | nil => intro _; simp
    | cons g bs ih =>
      intro hcov
      obtain ⟨a, ha, hda⟩ := hcov g (.head _)
      have htail := ih (fun x hx => hcov x (.tail _ hx))
      have hinc : ∀ (xs : List (Assignment w)), a ∈ xs →
          (xs.map (fun b => (bs.filter (disabledAt b)).length)).sum + 1 ≤
          (xs.map (fun b => ((g :: bs).filter (disabledAt b)).length)).sum := by
        intro xs hax
        induction xs with
        | nil => contradiction
        | cons x xs ih2 =>
          rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.filter_cons]
          rcases List.mem_cons.mp hax with rfl | ht
          · simp only [hda, ↓reduceIte, List.length_cons]
            have hle_rest : (xs.map (fun b => (bs.filter (disabledAt b)).length)).sum ≤
                (xs.map (fun b => ((g :: bs).filter (disabledAt b)).length)).sum := by
              clear ih2 hax hda htail hcov
              induction xs with
              | nil => simp
              | cons y ys ihy =>
                rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.filter_cons]
                cases disabledAt y g <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
            omega
          · have h2 := ih2 ht
            cases disabledAt x g <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      have := hinc ms ha
      simp only [List.length_cons]
      omega
  have hsum_le : (menu.map (fun a => (bad.filter (disabledAt a)).length)).sum ≤ menu.length * H := by
    have haux : ∀ (ms : List (Assignment w)), (∀ a ∈ ms, (bad.filter (disabledAt a)).length ≤ H) →
        (ms.map (fun a => (bad.filter (disabledAt a)).length)).sum ≤ ms.length * H := by
      intro ms hms
      induction ms with
      | nil => simp
      | cons a ms ih =>
        have h1 := hms a (.head _)
        have h2 := ih (fun x hx => hms x (.tail _ hx))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
    exact haux menu hper_a
  exact Nat.le_trans (hunion bad menu hcover) hsum_le

/-! ### Section 4: Structure of menu-constant private mixed XOR gates (Rewrite C) -/

/-- Helper: extract the private raw `< w` and computed side `≥ w` of a `isPrivMixedXor` gate. -/
theorem privMixedXor_decomp {w : Nat} {gs : List AffineFrontExtraction.Gate} {out : Nat}
    {g : AffineFrontExtraction.Gate} (h : isPrivMixedXor w gs out g = true) :
    (∀ a b, g.op a b = ((a ^^ b) ^^ g.op false false)) ∧
    ∃ r S : Nat, r < w ∧ gateUses gs out r = 1 ∧ w ≤ S ∧
      ((g.l = r ∧ g.r = S) ∨ (g.r = r ∧ g.l = S)) := by
  obtain ⟨hxor, hor⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true hxor, ?_⟩
  rcases Bool.or_eq_true_iff.mp hor with hleft | hright
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hleft
    exact ⟨g.l, g.r, hleft.1.1, hleft.1.2, hleft.2, Or.inl ⟨rfl, rfl⟩⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hright
    exact ⟨g.r, g.l, hright.1.1, hright.1.2, hright.2, Or.inr ⟨rfl, rfl⟩⟩

/-- 4.1: The computed side `S` of a menu-constant private mixed XOR gate MUST vary on `{0^w, 1^w} ⊆ menu`. -/
theorem const_priv_mixed_xor_varies_side {w : Nat} {menu : List (Assignment w)}
    {e : CutSchedule w} (one : selectors e = 1)
    (h0 : (fun _ => false) ∈ menu) (h1 : (fun _ => true) ∈ menu)
    {g : AffineFrontExtraction.Gate}
    (hg : g ∈ constPrivMixedXors w (AffineFrontExtraction.ordered e w Fin.val) (outputID e w Fin.val) menu)
    {r S : Nat} (hr_lt : r < w) (hside : (g.l = r ∧ g.r = S) ∨ (g.r = r ∧ g.l = S)) :
    variesID w (AffineFrontExtraction.ordered e w Fin.val) menu S = true := by
  let gs := AffineFrontExtraction.ordered e w Fin.val
  let out := outputID e w Fin.val
  have hspec := ordered_spec e one
  obtain ⟨hg_in, hfilt⟩ := List.mem_filter.mp hg
  obtain ⟨hpmx, hnot_var⟩ := Bool.and_eq_true_iff.mp hfilt
  have hxor := (privMixedXor_decomp hpmx).1
  have hconst_g : evalGates w gs (fun _ => false) g.id = evalGates w gs (fun _ => true) g.id := by
    apply Classical.byContradiction
    intro hne
    have hv : variesID w gs menu g.id = true :=
      decide_eq_true ⟨fun _ => false, h0, fun _ => true, h1, hne⟩
    rw [hv] at hnot_var; cases hnot_var
  have hsat0 := evalFrom_satisfies gs (List.range w) out hspec.1.1 hspec.1.2
    (fun v => if h : v < w then (fun _ : Fin w => false) ⟨v, h⟩ else false) g hg_in
  have hsat1 := evalFrom_satisfies gs (List.range w) out hspec.1.1 hspec.1.2
    (fun v => if h : v < w then (fun _ : Fin w => true) ⟨v, h⟩ else false) g hg_in
  have hr_not : r ∉ gs.map AffineFrontExtraction.Gate.id := by
    have ⟨_, _, hdisj⟩ := List.nodup_append.mp hspec.1.1
    exact fun hm => hdisj r (List.mem_range.mpr hr_lt) r hm rfl
  have hr0 : evalGates w gs (fun _ => false) r = false := by
    unfold evalGates; rw [evalFrom_not_mem gs _ hr_not]; simp [hr_lt]
  have hr1 : evalGates w gs (fun _ => true) r = true := by
    unfold evalGates; rw [evalFrom_not_mem gs _ hr_not]; simp [hr_lt]
  have hS_ne : evalGates w gs (fun _ => false) S ≠ evalGates w gs (fun _ => true) S := by
    intro hSeq
    change evalGates w gs (fun _ => false) g.id =
      g.op (evalGates w gs (fun _ => false) g.l) (evalGates w gs (fun _ => false) g.r) at hsat0
    change evalGates w gs (fun _ => true) g.id =
      g.op (evalGates w gs (fun _ => true) g.l) (evalGates w gs (fun _ => true) g.r) at hsat1
    rw [hsat0, hsat1] at hconst_g
    rcases hside with ⟨hgl, hgr⟩ | ⟨hgr, hgl⟩
    · rw [hgl, hgr, hr0, hr1, hSeq, hxor false, hxor true] at hconst_g
      cases evalGates w gs (fun _ => true) S <;> cases g.op false false <;> simp_all
    · rw [hgl, hgr, hr0, hr1, hSeq, hxor _ false, hxor _ true] at hconst_g
      cases evalGates w gs (fun _ => true) S <;> cases g.op false false <;> simp_all
  exact decide_eq_true ⟨fun _ => false, h0, fun _ => true, h1, hS_ne⟩

/-- 4.2: No private mixed XOR gate can be the final output wire once `cat.length.log2 + 2 ≤ w`. -/
theorem priv_mixed_xor_ne_out {w : Nat} {menu cat : List (Assignment w)}
    {e : CutSchedule w} {outSign : Bool}
    (hlex : LexMin menu cat e outSign) (hsmall : cat.length.log2 + 2 ≤ w)
    {g : AffineFrontExtraction.Gate}
    (hg : g ∈ AffineFrontExtraction.ordered e w Fin.val)
    (hpmx : isPrivMixedXor w (AffineFrontExtraction.ordered e w Fin.val) (outputID e w Fin.val) g = true) :
    g.id ≠ outputID e w Fin.val := by
  intro heq_out
  let gs := AffineFrontExtraction.ordered e w Fin.val
  let out := outputID e w Fin.val
  have hspec := ordered_spec e hlex.1.1
  obtain ⟨hxor, r, S, hr_lt, hr_u, hS_ge, hside⟩ := privMixedXor_decomp hpmx
  obtain ⟨pre, post, hsplit⟩ := split_at_mem hg
  have hsplit_gs : gs = pre ++ g :: post := hsplit
  have heq_out' : g.id = out := heq_out
  have hreads_r : gateReads gs r = 1 := by
    rw [gateUses_eq_gateReads] at hr_u
    have hne : out ≠ r := by
      have ⟨_, _, hdisj⟩ := List.nodup_append.mp hspec.1.1
      intro e
      exact hdisj r (List.mem_range.mpr hr_lt) g.id (List.mem_map_of_mem hg) (heq_out'.trans e).symm
    have hne' : outputID e w Fin.val ≠ r := hne
    simp only [hne', ↓reduceIte, Nat.add_zero] at hr_u
    exact hr_u
  have hreads_pre : gateReads pre r = 0 := by
    have h1 : gateReads (pre ++ g :: post) r = 1 := by simpa [gs, hsplit] using hreads_r
    rw [gateReads_append, gateReads_cons] at h1
    have hg_r : 1 ≤ (if g.l = r then 1 else 0) + (if g.r = r then 1 else 0) := by
      rcases hside with ⟨hgl, _⟩ | ⟨hgr, _⟩
      · simp [hgl]
      · simp [hgr]
    omega
  have hr_not_gs : r ∉ gs.map AffineFrontExtraction.Gate.id := by
    have ⟨_, _, hdisj⟩ := List.nodup_append.mp hspec.1.1
    exact fun hm => hdisj r (List.mem_range.mpr hr_lt) r hm rfl
  have hS_seen1 : S ∈ seenAfter (List.range w) pre := by
    have hready_orig : Ready (List.range w) (pre ++ g :: post) out := by simpa [gs, hsplit] using hspec.1.2
    obtain ⟨_, hgp⟩ := ready_split hready_orig
    rcases hside with ⟨_, hgr⟩ | ⟨_, hgl⟩
    · exact hgr ▸ hgp.2.1
    · exact hgl ▸ hgp.1
  have hS_not_gpost : S ∉ (g :: post).map AffineFrontExtraction.Gate.id := by
    have hnd_all : (List.range w ++ (pre ++ g :: post).map AffineFrontExtraction.Gate.id).Nodup := by
      simpa [gs, hsplit] using hspec.1.1
    have hnd_ids : (pre.map AffineFrontExtraction.Gate.id ++ (g :: post).map AffineFrontExtraction.Gate.id).Nodup := by
      have h := (List.nodup_append.mp hnd_all).2.1
      simpa [List.map_append] using h
    rcases (mem_seenAfter ..).mp hS_seen1 with h1 | h1
    · have := List.mem_range.mp h1; omega
    · have ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd_ids
      exact fun hm => hdisj S h1 S hm rfl
  -- Flipping bit `r` preserves `evalGates w gs x S` and flips `evalGates w gs x out`!
  let rFin : Fin w := ⟨r, hr_lt⟩
  let flipAt (x : Assignment w) : Assignment w := fun i => if i = rFin then !x i else x i
  have hS_same (x : Assignment w) : evalGates w gs (flipAt x) S = evalGates w gs x S := by
    unfold evalGates
    rw [hsplit_gs, evalFrom_append, evalFrom_append, evalFrom_not_mem (g :: post) _ hS_not_gpost,
      evalFrom_not_mem (g :: post) _ hS_not_gpost]
    apply evalFrom_indep_of_unread pre _ _ r hreads_pre
    · intro u hu
      by_cases hlt : u < w
      · have hne : (⟨u, hlt⟩ : Fin w) ≠ rFin := fun eq => hu (congrArg Fin.val eq)
        simp [hlt, flipAt, hne]
      · simp [hlt]
    · omega
  have hout_flip (x : Assignment w) : evalGates w gs (flipAt x) out = !evalGates w gs x out := by
    rw [← heq_out']
    have h1 := evalFrom_satisfies gs (List.range w) out hspec.1.1 hspec.1.2
      (fun v => if h : v < w then flipAt x ⟨v, h⟩ else false) g hg
    have h2 := evalFrom_satisfies gs (List.range w) out hspec.1.1 hspec.1.2
      (fun v => if h : v < w then x ⟨v, h⟩ else false) g hg
    change evalGates w gs (flipAt x) g.id = g.op (evalGates w gs (flipAt x) g.l) (evalGates w gs (flipAt x) g.r) at h1
    change evalGates w gs x g.id = g.op (evalGates w gs x g.l) (evalGates w gs x g.r) at h2
    have hr_val (y : Assignment w) : evalGates w gs y r = y rFin := by
      unfold evalGates; rw [evalFrom_not_mem gs _ hr_not_gs]; simp [hr_lt, rFin]
    rw [h1, h2]
    rcases hside with ⟨hgl, hgr⟩ | ⟨hgr, hgl⟩
    · rw [hgl, hgr, hr_val, hr_val, hS_same x, hxor (flipAt x rFin), hxor (x rFin)]
      simp [flipAt]
    · rw [hgl, hgr, hr_val, hr_val, hS_same x, hxor _ (flipAt x rFin), hxor _ (x rFin)]
      simp [flipAt]
  -- Inject `Assignment (w - 1)` into `cat` by choosing the bit at `rFin` making `out = outSign`
  have hw1 : w - 1 + 1 = w := by omega
  let embed1 (y : Assignment (w - 1)) (b : Bool) : Assignment w :=
    fun i =>
      if hlt : i.val < r then y ⟨i.val, by omega⟩
      else if i.val = r then b
      else y ⟨i.val - 1, by omega⟩
  let pick (y : Assignment (w - 1)) : Assignment w :=
    if evalGates w gs (embed1 y false) out = outSign then embed1 y false else embed1 y true
  have hpick_mem (y : Assignment (w - 1)) : pick y ∈ cat := by
    apply hlex.1.2.2.2 (pick y)
    rw [(hspec.2.1 (pick y)).1]
    dsimp [pick]
    split
    next h => rw [h]
    next h =>
      have hfl : flipAt (embed1 y false) = embed1 y true := by
        funext i
        dsimp [flipAt, embed1, rFin]
        by_cases h1 : i.val < r
        · have hne : i ≠ ⟨r, hr_lt⟩ := fun e => by have := congrArg Fin.val e; simp at this; omega
          simp [h1, hne]
        · by_cases h2 : i.val = r
          · have heq : i = ⟨r, hr_lt⟩ := Fin.ext h2
            simp [heq]
          · have hne : i ≠ ⟨r, hr_lt⟩ := fun e => h2 (congrArg Fin.val e)
            simp [h1, h2, hne]
      have h3 := hout_flip (embed1 y false)
      rw [hfl] at h3
      cases ho : evalGates w gs (embed1 y false) out <;> cases outSign <;> simp_all
  have hpick_inj : Function.Injective pick := by
    intro y₁ y₂ heq
    funext j
    by_cases hlt : j.val < r
    · have hjw : j.val < w := by omega
      have h1 := congrFun heq ⟨j.val, hjw⟩
      have hemb (y : Assignment (w - 1)) (b : Bool) : embed1 y b ⟨j.val, hjw⟩ = y j := by
        simp [embed1, hlt]
      dsimp [pick] at h1
      split at h1 <;> split at h1 <;> simpa [hemb] using h1
    · have hjw : j.val + 1 < w := by omega
      have h1 := congrFun heq ⟨j.val + 1, hjw⟩
      have hnotlt : ¬ j.val + 1 < r := by omega
      have hne : j.val + 1 ≠ r := by omega
      have hemb (y : Assignment (w - 1)) (b : Bool) : embed1 y b ⟨j.val + 1, hjw⟩ = y j := by
        simp [embed1, hnotlt, hne]
      dsimp [pick] at h1
      split at h1 <;> split at h1 <;> simpa [hemb] using h1
  let all := (List.finRange (2 ^ (w - 1))).map (fun idx => pick (indexAssignment (w - 1) idx))
  have hnd : all.Nodup := by
    apply List.Pairwise.map _ _ (List.nodup_finRange _)
    intro a b hne heq
    apply hne
    have h1 := hpick_inj heq
    have := congrArg assignmentIndex h1
    simpa [assignmentIndex_indexAssignment] using this
  have hle : 2 ^ (w - 1) ≤ cat.length := by
    have := hnd.length_le_of_subset (fun x hx => by
      obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hx; exact hpick_mem _)
    simpa [all] using this
  have hlog := (Nat.le_log2 (by have := Nat.two_pow_pos (w - 1); omega)).mpr hle
  omega

/-- Helper: in an `Essential` gate list, `gateReads ls v` is at most
`ls.countP (fun h => decide (h.l = v ∨ h.r = v))`. -/
theorem gateReads_le_countP_reads {ls : List AffineFrontExtraction.Gate}
    (hdist : ∀ h ∈ ls, h.l ≠ h.r) (v : Nat) :
    gateReads ls v ≤ ls.countP (fun h => decide (h.l = v ∨ h.r = v)) := by
  induction ls with
  | nil => simp [gateReads]
  | cons h ls ih =>
    have hne := hdist h (.head _)
    have ht := ih (fun x hx => hdist x (.tail _ hx))
    rw [gateReads_cons, List.countP_cons]
    by_cases h1 : h.l = v <;> by_cases h2 : h.r = v
    · exact False.elim (hne (h1.trans h2.symm))
    · simp only [h1, h2, true_or, decide_true, ↓reduceIte]; omega
    · simp only [h1, h2, or_true, decide_true, ↓reduceIte]; omega
    · simp only [h1, h2, or_self, decide_false, ↓reduceIte]; omega

/-- 4.3: Every menu-constant private mixed XOR gate has `gateUses gs out g.id = 1`. -/
theorem const_priv_mixed_xor_unique_use {w : Nat} {menu cat : List (Assignment w)}
    {e : CutSchedule w} {outSign : Bool}
    (hlex : LexMin menu cat e outSign) (hess : Essential e)
    (h0 : (fun _ => false) ∈ menu) (hsmall : cat.length.log2 + 2 ≤ w)
    {g : AffineFrontExtraction.Gate}
    (hg : g ∈ constPrivMixedXors w (AffineFrontExtraction.ordered e w Fin.val) (outputID e w Fin.val) menu) :
    gateUses (AffineFrontExtraction.ordered e w Fin.val) (outputID e w Fin.val) g.id = 1 := by
  let gs := AffineFrontExtraction.ordered e w Fin.val
  let out := outputID e w Fin.val
  have hspec := ordered_spec e hlex.1.1
  obtain ⟨hg_in, hfilt⟩ := List.mem_filter.mp hg
  obtain ⟨hpmx, hnot_var⟩ := Bool.and_eq_true_iff.mp hfilt
  have hne_out : g.id ≠ out := priv_mixed_xor_ne_out hlex hsmall hg_in hpmx
  have htr_g : 0 < gateUses gs out g.id := by
    have hmem : gateUses gs out g.id ∈ internalUses e := by
      rw [hspec.2.2.2]; exact List.mem_map_of_mem hg_in
    exact hlex.1.2.1 _ hmem
  apply Classical.byContradiction
  intro hne1
  have hne1' : gateUses gs out g.id ≠ 1 := hne1
  have hge2 : 2 ≤ gateUses gs out g.id := by omega
  have hreads_ge2 : 2 ≤ gateReads gs g.id := by
    rw [gateUses_eq_gateReads] at hge2
    simp only [Ne.symm hne_out, ↓reduceIte, Nat.add_zero] at hge2
    exact hge2
  obtain ⟨pre, post, hsplit⟩ := split_at_mem hg_in
  have hsplit_gs : gs = pre ++ g :: post := hsplit
  have hnd_all : (List.range w ++ (pre ++ g :: post).map AffineFrontExtraction.Gate.id).Nodup := by
    simpa [gs, hsplit] using hspec.1.1
  have hnd_ids : (pre.map AffineFrontExtraction.Gate.id ++ g.id :: post.map AffineFrontExtraction.Gate.id).Nodup := by
    have h := (List.nodup_append.mp hnd_all).2.1
    simpa [List.map_append, List.map_cons] using h
  have hgid_not_pre : g.id ∉ pre.map AffineFrontExtraction.Gate.id := by
    have ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd_ids
    exact fun hm => hdisj g.id hm g.id (.head _) rfl
  have hgid_not_post : g.id ∉ post.map AffineFrontExtraction.Gate.id :=
    (List.nodup_cons.mp (List.nodup_append.mp hnd_ids).2.1).1
  have hgid_not_range : g.id ∉ List.range w := by
    have ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd_all
    exact fun hm => hdisj g.id hm g.id (List.mem_map_of_mem (by simp)) rfl
  -- `g.id` is never read in `pre` or by `g` itself
  have hready_orig : Ready (List.range w) (pre ++ g :: post) out := by simpa [gs, hsplit] using hspec.1.2
  have hreads_pre0 : gateReads pre g.id = 0 := by
    have haux : ∀ (seen : List Nat) (ls : List AffineFrontExtraction.Gate) (o : Nat),
        Ready seen ls o → g.id ∉ seen → g.id ∉ ls.map AffineFrontExtraction.Gate.id → gateReads ls g.id = 0 := by
      intro seen ls
      induction ls generalizing seen with
      | nil => intro _ _ _ _; simp [gateReads]
      | cons h ls ih =>
        intro o hr hns hnl
        have hne_id : g.id ≠ h.id := fun eq => hnl (eq ▸ .head _)
        have hl : h.l ≠ g.id := fun eq => hns (eq ▸ hr.1)
        have hr' : h.r ≠ g.id := fun eq => hns (eq ▸ hr.2.1)
        rw [gateReads_cons, ih (h.id :: seen) o hr.2.2 (by simp [hne_id, hns]) (fun hm => hnl (.tail _ hm))]
        simp [hl, hr']
    obtain ⟨h1, _⟩ := ready_split hready_orig
    -- Note `pre` is ready for any `o ∈ seenAfter (List.range w) pre`; pick `out` if `pre = []` or first element
    have hpre_r : ∀ o ∈ seenAfter (List.range w) pre, Ready (List.range w) pre o := h1
    cases hpre : pre with
    | nil => simp [gateReads]
    | cons p ps =>
      have hp_in : p.id ∈ seenAfter (List.range w) (p :: ps) := (mem_seenAfter ..).mpr (.inr (.head _))
      exact haux (List.range w) (p :: ps) p.id (hpre ▸ hpre_r p.id (hpre ▸ hp_in))
        hgid_not_range (hpre ▸ hgid_not_pre)
  have hg_self : g.l ≠ g.id ∧ g.r ≠ g.id := by
    obtain ⟨_, hgp⟩ := ready_split hready_orig
    have hnot_s1 : g.id ∉ seenAfter (List.range w) pre := by
      intro hm
      rcases (mem_seenAfter ..).mp hm with h1 | h1
      · exact hgid_not_range h1
      · exact hgid_not_pre h1
    exact ⟨fun eq => hnot_s1 (eq ▸ hgp.1), fun eq => hnot_s1 (eq ▸ hgp.2.1)⟩
  have hreads_post : 2 ≤ gateReads post g.id := by
    have h1 : gateReads (pre ++ g :: post) g.id = gateReads gs g.id := by rw [hsplit_gs]
    rw [gateReads_append, gateReads_cons, hreads_pre0] at h1
    simp only [hg_self.1, hg_self.2, ↓reduceIte, Nat.zero_add] at h1
    omega
  have hcnt_post : 2 ≤ post.countP (fun h => decide (h.l = g.id ∨ h.r = g.id)) :=
    Nat.le_trans hreads_post (gateReads_le_countP_reads (fun h hh =>
      (essential_ordered e hess h (by rw [hsplit]; simp [hh])).2.1) g.id)
  -- Constant value `c` of `g.id` on `menu`
  let c := evalGates w gs (fun _ => false) g.id
  have hg_const : ∀ a ∈ menu, evalGates w gs a g.id = c := by
    intro a ha
    apply Classical.byContradiction
    intro hne
    have hv : variesID w gs menu g.id = true := decide_eq_true ⟨a, ha, fun _ => false, h0, hne⟩
    rw [hv] at hnot_var; cases hnot_var
  -- Fresh guard wire ID strictly above `w`, `out`, and every gate ID in `gs`
  let gFresh := (w :: out :: gs.map AffineFrontExtraction.Gate.id).foldl max 0 + 1
  have hfresh_gt : ∀ v ∈ (w :: out :: gs.map AffineFrontExtraction.Gate.id), v < gFresh := by
    have hfold : ∀ (ls : List Nat) (acc : Nat), acc ≤ ls.foldl max acc ∧ ∀ v ∈ ls, v ≤ ls.foldl max acc := by
      intro ls
      induction ls with
      | nil => intro acc; exact ⟨Nat.le_refl _, fun _ h => False.elim (List.not_mem_nil h)⟩
      | cons x xs ih =>
        intro acc
        obtain ⟨h1, h2⟩ := ih (max acc x)
        refine ⟨Nat.le_trans (Nat.le_max_left ..) h1, fun v hv => ?_⟩
        rcases List.mem_cons.mp hv with rfl | ht
        · exact Nat.le_trans (Nat.le_max_right ..) h1
        · exact h2 v ht
    intro v hv
    have := (hfold (w :: out :: gs.map AffineFrontExtraction.Gate.id) 0).2 v hv
    exact Nat.lt_succ_of_le this
  have hfresh_ne_g : gFresh ≠ g.id := Nat.ne_of_gt (hfresh_gt g.id (.tail _ (.tail _ (List.mem_map_of_mem hg_in))))
  have hfresh_not_post : gFresh ∉ post.map AffineFrontExtraction.Gate.id := fun hm =>
    Nat.lt_irrefl gFresh (hfresh_gt gFresh
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by rw [hsplit_gs]; simp [hm]))))
  let g' : AffineFrontExtraction.Gate := ⟨gFresh, g.op, g.l, g.r⟩
  let gs' := pre ++ g' :: post
  let env0 : Nat → Literal w := fun v =>
    if h : v < w then .wire ⟨v, h⟩ false
    else if v = g.id then .fixed c
    else .fixed false
  have hgid_not_gs' : g.id ∉ gs'.map AffineFrontExtraction.Gate.id := by
    simp only [gs', g', List.map_append, List.map_cons, List.mem_append, List.mem_cons]
    rintro (h1 | h2 | h3)
    · exact hgid_not_pre h1
    · exact hfresh_ne_g h2.symm
    · exact hgid_not_post h3
  have hgid_lit : ∃ b, env0 g.id = .fixed b := by
    have hge : ¬ g.id < w := fun h => hgid_not_range (List.mem_range.mpr h)
    exact ⟨c, by simp [env0, hge]⟩
  obtain ⟨net, hnet_sz, hnet_ev⟩ := compileGateList_fixed gs' [gFresh, out] env0 [g.id]
    (fun v hv => (List.mem_singleton.mp hv) ▸ hgid_not_gs')
    (fun v hv => (List.mem_singleton.mp hv) ▸ hgid_lit)
  have hcnt_gs' : 2 ≤ gs'.countP (fun h => decide (h.l ∈ [g.id] ∨ h.r ∈ [g.id])) := by
    simp only [gs', List.countP_append, List.countP_cons, List.mem_singleton]
    omega
  have hlen_gs : gs.length = gates e := by
    have h1 := congrArg List.length hspec.2.2.2
    simpa [gs] using h1.symm.trans (length_internalUses e)
  have hnet_small : net.size + 2 ≤ gates e := by
    have hlen' : gs'.length = gs.length := by rw [hsplit_gs]; simp [gs']
    omega
  obtain ⟨net', hnet'_sz, hnet'_ev⟩ := net_combine2 net (fun a b => (a == c) && (b == outSign))
    (fun x => by simp [hnet_ev x])
  have hnet'_eval_iff (x : Assignment w) :
      net'.eval x = [true] ↔ evalGates w gs x g.id = c ∧ evalGates w gs x out = outSign := by
    rw [hnet'_ev x, hnet_ev x]
    simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
      List.cons.injEq, and_true, Bool.and_eq_true, beq_iff_eq]
    let eRaw : Nat → Bool := fun v => if h : v < w then x ⟨v, h⟩ else false
    let eLit : Nat → Bool := fun v => (env0 v).value x
    have hpre_eq : ∀ u, u ≠ g.id → evalFrom pre eLit u = evalFrom pre eRaw u := by
      apply evalFrom_indep_of_unread pre eLit eRaw g.id hreads_pre0
      intro u hu
      by_cases hlt : u < w
      · simp [eLit, eRaw, env0, hlt, Literal.value]
      · simp [eLit, eRaw, env0, hlt, hu, Literal.value]
    have hg_eq : evalFrom gs' eLit gFresh = evalGates w gs x g.id := by
      unfold evalGates; rw [hsplit_gs]
      change evalFrom (pre ++ g' :: post) eLit gFresh = evalFrom (pre ++ g :: post) eRaw g.id
      rw [evalFrom_append, evalFrom_append, evalFrom_head g' post _ hfresh_not_post,
        evalFrom_head g post _ hgid_not_post]
      dsimp [g']
      rw [hpre_eq g.l hg_self.1, hpre_eq g.r hg_self.2]
    rw [hg_eq]
    have hpost_agree_of (hgc : evalGates w gs x g.id = c) :
        evalFrom gs' eLit out = evalGates w gs x out := by
      have hpost_agree : evalFrom post (evalFrom (pre ++ [g']) eLit) out =
          evalFrom post (evalFrom (pre ++ [g]) eRaw) out := by
        obtain ⟨_, hgp⟩ := ready_split hready_orig
        refine (evalFrom_congr post out (g.id :: seenAfter (List.range w) pre) hgp.2.2 _ _ ?_).1
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hs1
        · have hnot1 : g.id ∉ (pre ++ [g']).map AffineFrontExtraction.Gate.id := by
            simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, g']
            rintro (h1 | h2)
            · exact hgid_not_pre h1
            · exact hfresh_ne_g h2.symm
          rw [evalFrom_not_mem (pre ++ [g']) eLit hnot1]
          have hge : ¬ g.id < w := fun h => hgid_not_range (List.mem_range.mpr h)
          have hval_g : evalFrom (pre ++ [g]) eRaw g.id = c := by
            rw [← hgc]; unfold evalGates; rw [hsplit_gs]
            change evalFrom (pre ++ [g]) eRaw g.id = evalFrom (pre ++ g :: post) eRaw g.id
            rw [evalFrom_append, evalFrom_append, evalFrom_head g [] _ (by simp), evalFrom_head g post _ hgid_not_post]
          rw [hval_g]; simp [eLit, env0, hge, Literal.value]
        · have hne_g : v ≠ g.id := fun e => by
            subst e
            rcases (mem_seenAfter ..).mp hs1 with h1 | h1
            · exact hgid_not_range h1
            · exact hgid_not_pre h1
          have hne_f : v ≠ gFresh := by
            rcases (mem_seenAfter ..).mp hs1 with h1 | h1
            · have := List.mem_range.mp h1; have := hfresh_gt w (.head _); omega
            · exact Nat.ne_of_lt (hfresh_gt v
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by rw [hsplit_gs]; simp [h1]))))
          rw [evalFrom_append, evalFrom_append]
          simp [evalFrom, g', hne_f, hne_g, hpre_eq v hne_g]
      unfold evalGates; rw [hsplit_gs]
      have h1 : gs' = (pre ++ [g']) ++ post := by simp [gs', List.append_assoc]
      have h2 : pre ++ g :: post = (pre ++ [g]) ++ post := by simp [List.append_assoc]
      rw [h1, h2, evalFrom_append (pre ++ [g']) post, evalFrom_append (pre ++ [g]) post]
      exact hpost_agree
    constructor
    · rintro ⟨hgc, hout'⟩
      exact ⟨hgc, (hpost_agree_of hgc).symm.trans hout'⟩
    · rintro ⟨hgc, hout⟩
      exact ⟨hgc, (hpost_agree_of hgc).trans hout⟩
  have hne_menu : menu ≠ [] := fun h => by rw [h] at h0; cases h0
  have hge_min := net_size_ge_of_lexMin hlex hne_menu (by omega) net' (fun bs => bs = [true])
    (fun x => by simp [hnet'_ev x])
    (fun x hx => (hnet'_eval_iff x).mpr ⟨hg_const x hx, by
      have := (hspec.2.1 x).1; rw [hlex.1.2.2.1 x hx] at this; exact (List.cons.inj this).1.symm⟩)
    (fun x hx => hlex.1.2.2.2 x (by rw [(hspec.2.1 x).1, ((hnet'_eval_iff x).mp hx).2]))
  omega

end PnpResearch.PrivateGateRewrites

