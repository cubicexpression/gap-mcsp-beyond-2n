import PnpResearch.PrivateXorRewriteC

/-! Move 1 (Private-XOR forest projection):
Given a `LexMin`, `Essential` circuit `e` on width `w` with `T` menu-constant
private mixed XOR gates (`constPrivMixedXors`), we:
1. Extract per-gate witnesses `(r(g), S(g), q(g))` via `const_priv_mixed_xor_structure`.
2. Prove chronological acyclicity (`pos(S(g)) < pos(g.id) < pos(q(g).id)`) and
   2-color the resulting out-degree-`≤ 1` DAG to obtain an independent sublist
   `I` with `2 * I.length ≥ T` and `q(g₁).id ≠ S(g₂)` for all `g₁, g₂ ∈ I`.
3. Thin to `J := I.take (w / 2)` of size `v := J.length` (`2 * v ≤ w`,
   `2 * v ≥ min T (w - 1)`), delete `{g.id, S(g) : g ∈ J}`, and constant-fold
   `g.id ↦ c(g)` via `compileGateList_fixed`, obtaining a child `Net (w - v)`
   with `2 * net.size + 5 * v ≤ 2 * gates e`.
4. Construct the chronological injective lift `lift : Assignment (w - v) → Assignment w`
   satisfying `proj (lift y) = y`, `lift (proj x) = x` on `menu`, and
   `net.eval y = (e.observe (lift y)).2`, thereby preserving both acceptance of
   every projected menu word and the catalog size `cat.length`. -/

namespace PnpResearch.PrivateXorForest

open GroupForest PinMatchingAudit SameRawNormalization NormalizeBinaryDAG
open GateListIR CircuitExtremizer PrivateGateRewrites PrivateXorRewriteC PhysicalPinReduction
open scoped Classical

/-! ### Section 1: Chronological index & reverse-greedy 2-coloring -/

private theorem idxOf_cons_of_ne {α : Type} [DecidableEq α] {z a : α} (zs : List α) (hne : z ≠ a) :
    (z :: zs).idxOf a = zs.idxOf a + 1 := by
  have hbeq : (z == a) = false := beq_eq_false_iff_ne.mpr hne
  simp [List.idxOf_cons, hbeq]

private theorem idxOf_lt_of_mem_split {α : Type} [DecidableEq α] {a b : α}
    {l₁ l₂ l₃ : List α} (hnd : (l₁ ++ a :: l₂ ++ b :: l₃).Nodup) :
    (l₁ ++ a :: l₂ ++ b :: l₃).idxOf a < (l₁ ++ a :: l₂ ++ b :: l₃).idxOf b := by
  have haux : ∀ (xs : List α) (x y : α), xs.Nodup →
      (∃ p q r, xs = p ++ x :: q ++ y :: r) → xs.idxOf x < xs.idxOf y := by
    intro xs x y hnd' ⟨p, q, r, heq⟩
    subst heq
    induction p with
    | nil =>
      have hne : x ≠ y := by
        obtain ⟨hnot, _⟩ := List.nodup_cons.mp hnd'
        intro e; subst e; exact hnot (by simp)
      simp only [List.nil_append, List.cons_append, List.idxOf_cons_self]
      rw [idxOf_cons_of_ne _ hne]
      omega
    | cons z zs ih =>
      obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hnd'
      have hzx : z ≠ x := fun e => hnot (e ▸ by simp)
      have hzy : z ≠ y := fun e => hnot (e ▸ by simp)
      have h1 := ih htail
      simp only [List.cons_append]
      rw [idxOf_cons_of_ne _ hzx, idxOf_cons_of_ne _ hzy]
      omega
  exact haux (l₁ ++ a :: l₂ ++ b :: l₃) a b hnd ⟨l₁, l₂, l₃, rfl⟩

/-- If `WellFormed w gs out`, `h ∈ gs`, `v ≥ w`, and `h` reads `v`, then `v`
appears strictly earlier than `h.id` in `gs.map Gate.id`. -/
theorem id_idxOf_lt_of_reads {w : Nat} {gs : List AffineFrontExtraction.Gate} {out : Nat}
    (hwf : WellFormed w gs out) {h : AffineFrontExtraction.Gate} (hh : h ∈ gs)
    {v : Nat} (hv_ge : w ≤ v) (hreads : h.l = v ∨ h.r = v) :
    (gs.map AffineFrontExtraction.Gate.id).idxOf v <
      (gs.map AffineFrontExtraction.Gate.id).idxOf h.id := by
  obtain ⟨pre, post, hsplit⟩ := split_at_mem hh
  have hready : Ready (List.range w) (pre ++ h :: post) out := hsplit ▸ hwf.2
  obtain ⟨_, hhp⟩ := ready_split hready
  have hv_seen : v ∈ seenAfter (List.range w) pre := by
    rcases hreads with hl | hr
    · exact hl ▸ hhp.1
    · exact hr ▸ hhp.2.1
  have hv_pre : v ∈ pre.map AffineFrontExtraction.Gate.id := by
    rcases (mem_seenAfter ..).mp hv_seen with hr | hp
    · have := List.mem_range.mp hr; omega
    · exact hp
  obtain ⟨gV, hgV_in, hgV_id⟩ := List.mem_map.mp hv_pre
  obtain ⟨p1, p2, hpre_split⟩ := split_at_mem hgV_in
  have hgs_eq : gs.map AffineFrontExtraction.Gate.id =
      p1.map AffineFrontExtraction.Gate.id ++ v :: p2.map AffineFrontExtraction.Gate.id ++
        h.id :: post.map AffineFrontExtraction.Gate.id := by
    rw [hsplit, hpre_split, ← hgV_id]; simp [List.map_append, List.map_cons, List.append_assoc]
  have hnd : (gs.map AffineFrontExtraction.Gate.id).Nodup := (List.nodup_append.mp hwf.1).2.1
  rw [hgs_eq] at hnd ⊢
  exact idxOf_lt_of_mem_split hnd

/-- Reverse-greedy 2-coloring of a `Nodup` ordered list with forward-only edges of out-degree ≤ 1. -/
theorem independent_sublist_of_forward_outdeg_le_one {α : Type} [DecidableEq α]
    (xs : List α) (hnd : xs.Nodup) (src dst : α → Nat)
    (hdst_inj : ∀ a ∈ xs, ∀ b ∈ xs, dst a = dst b → a = b)
    (hforward : ∀ (p q : List α) (a b : α),
      (∃ r, xs = p ++ a :: q ++ b :: r) → src b ≠ dst a)
    (hirrefl : ∀ a ∈ xs, src a ≠ dst a) :
    ∃ I : List α, I.Sublist xs ∧ 2 * I.length ≥ xs.length ∧
      ∀ a ∈ I, ∀ b ∈ I, src a ≠ dst b := by
  have hcolor : ∀ (ls : List α), ls.Nodup →
      (∀ a ∈ ls, ∀ b ∈ ls, dst a = dst b → a = b) →
      (∀ (p q : List α) (a b : α), (∃ r, ls = p ++ a :: q ++ b :: r) → src b ≠ dst a) →
      (∀ a ∈ ls, src a ≠ dst a) →
      ∃ col : α → Bool, ∀ a ∈ ls, ∀ b ∈ ls, src a = dst b → col a ≠ col b := by
    intro ls
    induction ls with
    | nil => intro _ _ _ _; exact ⟨fun _ => false, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons x rest ih =>
      intro hnd' hinj hfwd hirr
      obtain ⟨hx_not, hnd_rest⟩ := List.nodup_cons.mp hnd'
      have hne_head : ∀ b ∈ rest, src b ≠ dst x := by
        intro b hb
        obtain ⟨q, r, rfl⟩ := split_at_mem hb
        exact hfwd [] q x b ⟨r, rfl⟩
      obtain ⟨col, hcol⟩ := ih hnd_rest
        (fun a ha b hb => hinj a (.tail _ ha) b (.tail _ hb))
        (fun p q a b ⟨r, heq⟩ => hfwd (x :: p) q a b ⟨r, by simp [heq]⟩)
        (fun a ha => hirr a (.tail _ ha))
      let target := rest.find? (fun b => decide (dst b = src x))
      let cx : Bool := match target with | some b => !col b | none => false
      let col' : α → Bool := fun a => if a = x then cx else col a
      refine ⟨col', fun a ha b hb heq => ?_⟩
      rcases List.mem_cons.mp ha with rfl | hat <;> rcases List.mem_cons.mp hb with rfl | hbt
      · exact False.elim (hirr b (.head _) heq)
      · have hbx : b ≠ a := fun e => hx_not (e ▸ hbt)
        have hfind : target = some b := by
          cases htf : target with
          | none =>
            exfalso
            have hnone := List.find?_eq_none.mp htf b hbt
            simp [heq] at hnone
          | some b' =>
            have hmb' : b' ∈ rest := List.mem_of_find?_eq_some htf
            have hs := List.find?_some htf
            have hdb' : dst b' = src a := of_decide_eq_true hs
            have heqb : b' = b := hinj b' (.tail _ hmb') b (.tail _ hbt) (hdb'.trans heq)
            rw [heqb]
        simp only [col', ↓reduceIte, hbx, cx, hfind]
        cases col b <;> decide
      · exact False.elim (hne_head a hat heq)
      · have hax : a ≠ x := fun e => hx_not (e ▸ hat)
        have hbx : b ≠ x := fun e => hx_not (e ▸ hbt)
        simp only [col', hax, hbx, ↓reduceIte]
        exact hcol a hat b hbt heq
  obtain ⟨col, hcol⟩ := hcolor xs hnd hdst_inj hforward hirrefl
  let cT := xs.filter (fun a => col a)
  let cF := xs.filter (fun a => !col a)
  have hsum : cT.length + cF.length = xs.length := by
    dsimp [cT, cF]
    clear hcol hnd hdst_inj hforward hirrefl
    induction xs with
    | nil => rfl
    | cons a ls ih =>
      simp only [List.filter_cons, List.length_cons]
      cases col a <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons] <;> omega
  by_cases hge : cF.length ≤ cT.length
  · refine ⟨cT, List.filter_sublist, by omega, fun a ha b hb heq => ?_⟩
    obtain ⟨ha_xs, ha_c⟩ := List.mem_filter.mp ha
    obtain ⟨hb_xs, hb_c⟩ := List.mem_filter.mp hb
    exact hcol a ha_xs b hb_xs heq (ha_c.trans hb_c.symm)
  · refine ⟨cF, List.filter_sublist, by omega, fun a ha b hb heq => ?_⟩
    obtain ⟨ha_xs, ha_c⟩ := List.mem_filter.mp ha
    obtain ⟨hb_xs, hb_c⟩ := List.mem_filter.mp hb
    have h1 : col a = false := by cases h : col a <;> simp_all
    have h2 : col b = false := by cases h : col b <;> simp_all
    exact hcol a ha_xs b hb_xs heq (h1.trans h2.symm)

/-! ### Section 2: General list & filter counting lemmas -/

private theorem length_filter_not_contains {α : Type} [DecidableEq α]
    (xs del : List α) (hnd_x : xs.Nodup) (hnd_d : del.Nodup) (hsub : ∀ d ∈ del, d ∈ xs) :
    (xs.filter (fun x => !del.contains x)).length + del.length = xs.length := by
  have haux : ∀ (ls : List α),
      (ls.filter (fun x => !del.contains x)).length + (ls.filter (fun x => del.contains x)).length = ls.length := by
    intro ls
    induction ls with
    | nil => rfl
    | cons a ls ih =>
      rw [List.filter_cons, List.filter_cons, List.length_cons]
      cases hc : del.contains a <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true,
        ↓reduceIte, List.length_cons] <;> omega
  have hfilt_perm : (xs.filter (fun x => del.contains x)).length = del.length := by
    have hnd1 : (xs.filter (fun x => del.contains x)).Nodup := hnd_x.filter _
    have hle1 : (xs.filter (fun x => del.contains x)).length ≤ del.length :=
      hnd1.length_le_of_subset (fun x hx => List.contains_iff_mem.mp (List.mem_filter.mp hx).2)
    have hle2 : del.length ≤ (xs.filter (fun x => del.contains x)).length :=
      hnd_d.length_le_of_subset (fun d hd =>
        List.mem_filter.mpr ⟨hsub d hd, List.contains_iff_mem.mpr hd⟩)
    omega
  have := haux xs
  omega

private theorem length_filter_map_not_contains {α β : Type} [DecidableEq β]
    (xs : List α) (f : α → β) (del : List β)
    (hnd_x : (xs.map f).Nodup) (hnd_d : del.Nodup) (hsub : ∀ d ∈ del, d ∈ xs.map f) :
    (xs.filter (fun x => !del.contains (f x))).length + del.length = xs.length := by
  have h1 : (xs.filter (fun x => !del.contains (f x))).length =
      ((xs.map f).filter (fun b => !del.contains b)).length := by
    rw [List.filter_map, List.length_map]
    rfl
  rw [h1, ← List.length_map (f := f)]
  exact length_filter_not_contains (xs.map f) del hnd_x hnd_d hsub

/-- Double counting: total reads of a `Nodup` list `fixed` across gates `rem` is at most
twice the number of gates in `rem` reading at least one element of `fixed`. -/
private theorem sum_gateReads_le_twice_countP (rem : List AffineFrontExtraction.Gate)
    (fixed : List Nat) (hnd : fixed.Nodup) :
    (fixed.map (fun v => gateReads rem v)).sum ≤
      2 * rem.countP (fun h => decide (h.l ∈ fixed ∨ h.r ∈ fixed)) := by
  have hswap : ∀ (ls : List AffineFrontExtraction.Gate),
      (fixed.map (fun v => gateReads ls v)).sum =
      (ls.map (fun h => (if h.l ∈ fixed then 1 else 0) + (if h.r ∈ fixed then 1 else 0))).sum := by
    intro ls
    induction ls with
    | nil =>
      simp only [List.map_nil, List.sum_nil]
      have h0 : ∀ (xs : List Nat), (xs.map (fun v => gateReads [] v)).sum = 0 := by
        intro xs; induction xs with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; rfl
      exact h0 fixed
    | cons h ls ih =>
      simp only [List.map_cons, List.sum_cons, ← ih]
      have hstep : ∀ (xs : List Nat), xs.Nodup →
          (xs.map (fun v => gateReads (h :: ls) v)).sum =
          (if h.l ∈ xs then 1 else 0) + (if h.r ∈ xs then 1 else 0) +
          (xs.map (fun v => gateReads ls v)).sum := by
        intro xs hnd'
        induction xs with
        | nil => simp
        | cons x xs ih2 =>
          obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hnd'
          have ht := ih2 htail
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, gateReads_cons, ht]
          by_cases h1 : h.l = x <;> by_cases h2 : h.r = x <;>
            by_cases h3 : h.l ∈ xs <;> by_cases h4 : h.r ∈ xs
          all_goals try exact False.elim (hnot (h1 ▸ h3))
          all_goals try exact False.elim (hnot (h2 ▸ h4))
          all_goals simp_all [List.mem_cons] <;> omega
      exact hstep fixed hnd
  rw [hswap rem]
  clear hswap hnd
  induction rem with
  | nil => simp
  | cons h ls ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    by_cases h1 : h.l ∈ fixed <;> by_cases h2 : h.r ∈ fixed <;>
      simp only [h1, h2, true_or, or_true, or_self, decide_true, decide_false, ↓reduceIte] <;> omega

private theorem sublist_split_pair {α : Type} {xs ys : List α} (hsub : xs.Sublist ys)
    {p q r : List α} {a b : α} (heq : xs = p ++ a :: q ++ b :: r) :
    ∃ p' q' r', ys = p' ++ a :: q' ++ b :: r' := by
  have h1 : [a, b].Sublist xs := by
    rw [heq]
    have h2 : ([a] ++ [b]).Sublist (p ++ (a :: q) ++ (b :: r)) := by
      have ha : [a].Sublist (p ++ (a :: q)) := by
        have := List.sublist_append_right p (a :: q)
        exact List.Sublist.trans (List.Sublist.cons_cons a (List.nil_sublist q)) this
      have hb : [b].Sublist (b :: r) := List.Sublist.cons_cons b (List.nil_sublist r)
      exact List.Sublist.append ha hb
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using h2
  have h2 : [a, b].Sublist ys := h1.trans hsub
  clear h1 hsub heq p q r xs
  induction ys with
  | nil => cases h2
  | cons y ys ih =>
    cases h2 with
    | cons _ htail =>
      obtain ⟨p', q', r', rfl⟩ := ih htail
      exact ⟨y :: p', q', r', rfl⟩
    | cons_cons _ htail =>
      have hb_mem : b ∈ ys := htail.subset (.head _)
      obtain ⟨q', r', rfl⟩ := split_at_mem hb_mem
      exact ⟨[], q', r', rfl⟩

/-! ### Section 3: Main Move 1 theorem (`private_xor_forest_projection`) -/

private theorem length_internalUses {w : Nat} (d : CutSchedule w) :
    (internalUses d).length = gates d := by
  induction d with
  | outputs => rfl
  | gate _ _ _ _ _ ih => exact congrArg (· + 1) ih

/-- Move 1 (Private-XOR forest projection): given `LexMin`, `Essential` circuit `e`
on width `w` with `T` menu-constant private mixed XOR gates, produce a child `Net (w - v)`
over `w - v` surviving coordinates (with `2 * v ≤ w`, `min T (w - 1) ≤ 2 * v`) saving
at least `5v/2` gates (`2 * net.size + 5 * v ≤ 2 * gates e`) and preserving acceptance
on every projected `menu` word and catalog cover `cat.map proj`. -/
theorem private_xor_forest_projection {w : Nat} {menu cat : List (Assignment w)}
    {e : CutSchedule w} {outSign : Bool}
    (hlex : LexMin menu cat e outSign) (hess : Essential e)
    (h0 : (fun _ => false) ∈ menu) (h1 : (fun _ => true) ∈ menu)
    (hsmall : cat.length.log2 + 2 ≤ w) :
    let gs := AffineFrontExtraction.ordered e w Fin.val
    let out := outputID e w Fin.val
    let T := (constPrivMixedXors w gs out menu).length
    ∃ v : Nat, ∃ embedChild : Fin (w - v) → Fin w, ∃ net : Net (w - v),
      2 * v ≤ w ∧
      min T (w - 1) ≤ 2 * v ∧
      Function.Injective embedChild ∧
      2 * net.size + 5 * v ≤ 2 * gates e ∧
      (∀ y : Assignment (w - v), (net.eval y).length = 1) ∧
      (∀ x ∈ menu, net.eval (fun k => x (embedChild k)) = [outSign]) ∧
      (∀ y : Assignment (w - v), net.eval y = [outSign] →
        y ∈ cat.map (fun x k => x (embedChild k))) := by
  intro gs out T
  have hspec := ordered_spec e hlex.1.1
  have hwf : WellFormed w gs out := hspec.1
  have hnd_gs : (gs.map AffineFrontExtraction.Gate.id).Nodup := (List.nodup_append.mp hwf.1).2.1
  have hlen_gs : gs.length = gates e := by
    have h1 := congrArg List.length hspec.2.2.2
    simpa [gs] using h1.symm.trans (length_internalUses e)
  have hconst_01 : (e.observe (fun _ => false)).2 = (e.observe (fun _ => true)).2 := by
    rw [hlex.1.2.2.1 _ h0, hlex.1.2.2.1 _ h1]
  have hout_ge : w ≤ out := (selector_is_gate e hlex.1.1 hconst_01).1
  let xs := constPrivMixedXors w gs out menu
  have hxs_sub : xs.Sublist gs := List.filter_sublist
  have hxs_nd_ids : (xs.map AffineFrontExtraction.Gate.id).Nodup := hnd_gs.sublist (hxs_sub.map _)
  have hxs_nd : xs.Nodup := by
    have haux : ∀ (ls : List AffineFrontExtraction.Gate), (ls.map AffineFrontExtraction.Gate.id).Nodup → ls.Nodup := by
      intro ls hnd; induction ls with
      | nil => exact .nil
      | cons a ls ih =>
        obtain ⟨hn, ht⟩ := List.nodup_cons.mp hnd
        exact List.nodup_cons.mpr ⟨fun hm => hn (List.mem_map_of_mem hm), ih ht⟩
    exact haux xs hxs_nd_ids
  -- Per-gate witnesses on `xs` via Classical.choose over `const_priv_mixed_xor_structure`
  have hwit_ex (g : AffineFrontExtraction.Gate) :
      g ∈ xs → ∃ r S : Nat, ∃ q : AffineFrontExtraction.Gate,
        r < w ∧ gateUses gs out r = 1 ∧
        w ≤ S ∧ gateUses gs out S = 1 ∧
        variesID w gs menu S = true ∧
        ((g.l = r ∧ g.r = S) ∨ (g.r = r ∧ g.l = S)) ∧
        (∀ a b, g.op a b = ((a ^^ b) ^^ g.op false false)) ∧
        g.id ≠ out ∧ gateUses gs out g.id = 1 ∧
        q ∈ gs ∧ (q.l = g.id ∨ q.r = g.id) := fun hg =>
    const_priv_mixed_xor_structure hlex hess h0 h1 hsmall hg
  let rOf (g : AffineFrontExtraction.Gate) : Nat :=
    if h : g ∈ xs then (hwit_ex g h).choose else 0
  let SOf (g : AffineFrontExtraction.Gate) : Nat :=
    if h : g ∈ xs then (hwit_ex g h).choose_spec.choose else 0
  let qOf (g : AffineFrontExtraction.Gate) : AffineFrontExtraction.Gate :=
    if h : g ∈ xs then (hwit_ex g h).choose_spec.choose_spec.choose else g
  let cOf (g : AffineFrontExtraction.Gate) : Bool :=
    evalGates w gs (fun _ => false) g.id
  have hwit (g : AffineFrontExtraction.Gate) (hg : g ∈ xs) :
      rOf g < w ∧ gateUses gs out (rOf g) = 1 ∧
      w ≤ SOf g ∧ gateUses gs out (SOf g) = 1 ∧
      variesID w gs menu (SOf g) = true ∧
      ((g.l = rOf g ∧ g.r = SOf g) ∨ (g.r = rOf g ∧ g.l = SOf g)) ∧
      (∀ a b, g.op a b = ((a ^^ b) ^^ g.op false false)) ∧
      g.id ≠ out ∧ gateUses gs out g.id = 1 ∧
      qOf g ∈ gs ∧ ((qOf g).l = g.id ∨ (qOf g).r = g.id) := by
    simp only [rOf, SOf, qOf, hg, ↓reduceDIte]
    exact (hwit_ex g hg).choose_spec.choose_spec.choose_spec
  have hg_const (g : AffineFrontExtraction.Gate) (hg : g ∈ xs) :
      ∀ a ∈ menu, evalGates w gs a g.id = cOf g := by
    intro a ha
    have hnv : (!variesID w gs menu g.id) = true := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hg).2).2
    apply Classical.byContradiction
    intro hne
    have hv : variesID w gs menu g.id = true := decide_eq_true ⟨a, ha, fun _ => false, h0, hne⟩
    rw [hv] at hnv; cases hnv
  have hg_in_gs (g : AffineFrontExtraction.Gate) (hg : g ∈ xs) : g ∈ gs := hxs_sub.subset hg
  have hgid_ge (g : AffineFrontExtraction.Gate) (hg : g ∈ gs) : w ≤ g.id := by
    have ⟨_, _, hdisj⟩ := List.nodup_append.mp hwf.1
    apply Classical.byContradiction
    intro hlt
    exact hdisj g.id (List.mem_range.mpr (by omega)) g.id (List.mem_map_of_mem hg) rfl
  -- Step 1: Disjointness & chronological order
  have hr_inj : ∀ a ∈ xs, ∀ b ∈ xs, rOf a = rOf b → a = b := by
    intro a ha b hb heq
    have hwa := hwit a ha; have hwb := hwit b hb
    exact eq_of_shared_private_raw hnd_gs hwa.2.1 (hg_in_gs a ha) (hg_in_gs b hb)
      (hwa.2.2.2.2.2.1.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
      (heq ▸ hwb.2.2.2.2.2.1.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
  have hS_inj : ∀ a ∈ xs, ∀ b ∈ xs, SOf a = SOf b → a = b := by
    intro a ha b hb heq
    have hwa := hwit a ha; have hwb := hwit b hb
    exact eq_of_shared_private_raw hnd_gs hwa.2.2.2.1 (hg_in_gs a ha) (hg_in_gs b hb)
      (hwa.2.2.2.2.2.1.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2))
      (heq ▸ hwb.2.2.2.2.2.1.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2))
  have hS_ne_id : ∀ a ∈ xs, ∀ b ∈ xs, SOf a ≠ b.id := by
    intro a ha b hb heq
    have hvar := (hwit a ha).2.2.2.2.1
    have hnv : (!variesID w gs menu b.id) = true := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hb).2).2
    rw [heq] at hvar; rw [hvar] at hnv; cases hnv
  have hq_ne_id : ∀ a ∈ xs, ∀ b ∈ xs, (qOf a).id ≠ b.id := by
    intro a ha b hb heq
    have hwa := hwit a ha; have hwb := hwit b hb
    have hq_eq_b : qOf a = b := by
      have h1 := List.mem_map_of_mem (f := AffineFrontExtraction.Gate.id) hwa.2.2.2.2.2.2.2.2.2.1
      -- Distinct elements of `gs` have distinct IDs
      clear h1
      have haux : ∀ (ls : List AffineFrontExtraction.Gate), (ls.map AffineFrontExtraction.Gate.id).Nodup →
          ∀ x ∈ ls, ∀ y ∈ ls, x.id = y.id → x = y := by
        intro ls hnd'; induction ls with
        | nil => intro _ h; contradiction
        | cons z zs ih =>
          obtain ⟨hn, ht⟩ := List.nodup_cons.mp hnd'
          intro x hx y hy e
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · rfl
          · exact False.elim (hn (e ▸ List.mem_map_of_mem hy'))
          · exact False.elim (hn (e.symm ▸ List.mem_map_of_mem hx'))
          · exact ih ht x hx' y hy' e
      exact haux gs hnd_gs (qOf a) hwa.2.2.2.2.2.2.2.2.2.1 b (hg_in_gs b hb) heq
    have hbreads : b.l = a.id ∨ b.r = a.id := hq_eq_b ▸ hwa.2.2.2.2.2.2.2.2.2.2
    have ha_ge : w ≤ a.id := hgid_ge a (hg_in_gs a ha)
    have hS_eq : SOf b = a.id := by
      rcases hwb.2.2.2.2.2.1 with ⟨hl, hr⟩ | ⟨hr, hl⟩
      · rcases hbreads with h | h
        · omega
        · exact hr.symm.trans h
      · rcases hbreads with h | h
        · exact hl.symm.trans h
        · omega
    exact hS_ne_id b hb a ha hS_eq
  have hS_ne_out : ∀ a ∈ xs, SOf a ≠ out := by
    intro a ha heq
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := of_decide_eq_true (hwit a ha).2.2.2.2.1
    have h1 : evalGates w gs x₁ out = outSign := by
      have := (hspec.2.1 x₁).1; rw [hlex.1.2.2.1 x₁ hx₁] at this; exact (List.cons.inj this).1.symm
    have h2 : evalGates w gs x₂ out = outSign := by
      have := (hspec.2.1 x₂).1; rw [hlex.1.2.2.1 x₂ hx₂] at this; exact (List.cons.inj this).1.symm
    rw [heq] at hne; exact hne (h1.trans h2.symm)
  have hpos_S_lt_g (a : AffineFrontExtraction.Gate) (ha : a ∈ xs) :
      (gs.map AffineFrontExtraction.Gate.id).idxOf (SOf a) <
      (gs.map AffineFrontExtraction.Gate.id).idxOf a.id := by
    have hwa := hwit a ha
    exact id_idxOf_lt_of_reads hwf (hg_in_gs a ha) hwa.2.2.1
      (hwa.2.2.2.2.2.1.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2))
  have hpos_g_lt_q (a : AffineFrontExtraction.Gate) (ha : a ∈ xs) :
      (gs.map AffineFrontExtraction.Gate.id).idxOf a.id <
      (gs.map AffineFrontExtraction.Gate.id).idxOf (qOf a).id := by
    have hwa := hwit a ha
    exact id_idxOf_lt_of_reads hwf hwa.2.2.2.2.2.2.2.2.2.1 (hgid_ge a (hg_in_gs a ha))
      hwa.2.2.2.2.2.2.2.2.2.2
  -- Step 2: 2-color `xs` into an independent sublist `I` with `2 * I.length ≥ T`
  obtain ⟨I, hI_sub, hI_len, hI_indep⟩ :=
    independent_sublist_of_forward_outdeg_le_one xs hxs_nd (fun g => (qOf g).id) SOf hS_inj
      (fun p q a b ⟨r, heq⟩ hbad => by
        obtain ⟨p', q', r', hgs_sp⟩ := sublist_split_pair hxs_sub heq
        have ha : a ∈ xs := by rw [heq]; simp
        have hb : b ∈ xs := by rw [heq]; simp
        have hab_lt : (gs.map AffineFrontExtraction.Gate.id).idxOf a.id <
            (gs.map AffineFrontExtraction.Gate.id).idxOf b.id := by
          have hmap : gs.map AffineFrontExtraction.Gate.id =
              p'.map AffineFrontExtraction.Gate.id ++ a.id :: q'.map AffineFrontExtraction.Gate.id ++
                b.id :: r'.map AffineFrontExtraction.Gate.id := by
            rw [hgs_sp]; simp [List.map_append, List.map_cons, List.append_assoc]
          have hnd' := hnd_gs
          rw [hmap] at hnd' ⊢
          exact idxOf_lt_of_mem_split hnd'
        have h1 := hpos_S_lt_g a ha
        have h2 := hpos_g_lt_q b hb
        rw [← hbad] at h1
        omega)
      (fun a ha hbad => by
        have h1 := hpos_S_lt_g a ha
        have h2 := hpos_g_lt_q a ha
        rw [← hbad] at h1
        omega)
  -- Step 3: Thin to `J := I.take (w / 2)` of size `v := J.length`
  let J := I.take (w / 2)
  let v := J.length
  have hJ_sub_I : J.Sublist I := List.take_sublist _ _
  have hJ_sub_xs : J.Sublist xs := hJ_sub_I.trans hI_sub
  have hJ_sub_gs : J.Sublist gs := hJ_sub_xs.trans hxs_sub
  have hv_le : 2 * v ≤ w := by
    have : v ≤ w / 2 := by dsimp [v, J]; rw [List.length_take]; exact Nat.min_le_left _ _
    omega
  have hv_ge : min T (w - 1) ≤ 2 * v := by
    have hlen_J : v = min (w / 2) I.length := by dsimp [v, J]; exact List.length_take
    change min xs.length (w - 1) ≤ 2 * v
    omega
  have hJ_nd : J.Nodup := hxs_nd.sublist hJ_sub_xs
  have hJ_in_xs : ∀ g ∈ J, g ∈ xs := fun g hg => hJ_sub_xs.subset hg
  -- Step 4: Build deleted gate IDs `delIDs := J.map id ++ J.map SOf` and remaining gates `rem`
  let fixed := J.map AffineFrontExtraction.Gate.id
  let delS := J.map SOf
  let delIDs := fixed ++ delS
  have hfixed_nd : fixed.Nodup := hxs_nd_ids.sublist (hJ_sub_xs.map _)
  have hdelS_nd : delS.Nodup := by
    have haux : ∀ (ls : List AffineFrontExtraction.Gate), ls.Nodup → (∀ g ∈ ls, g ∈ xs) → (ls.map SOf).Nodup := by
      intro ls hnd' hls
      induction ls with
      | nil => exact .nil
      | cons g ls ih =>
        obtain ⟨hn, ht⟩ := List.nodup_cons.mp hnd'
        refine List.nodup_cons.mpr ⟨fun hm => ?_, ih ht (fun x hx => hls x (.tail _ hx))⟩
        obtain ⟨g', hg', heq⟩ := List.mem_map.mp hm
        have := hS_inj g' (hls g' (.tail _ hg')) g (hls g (.head _)) heq
        exact hn (this ▸ hg')
    exact haux J hJ_nd hJ_in_xs
  have hdelIDs_nd : delIDs.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hfixed_nd, hdelS_nd, fun a ha b hb heq => ?_⟩
    obtain ⟨g₁, hg₁, rfl⟩ := List.mem_map.mp ha
    obtain ⟨g₂, hg₂, rfl⟩ := List.mem_map.mp hb
    exact hS_ne_id g₂ (hJ_in_xs g₂ hg₂) g₁ (hJ_in_xs g₁ hg₁) heq.symm
  have hdelIDs_sub : ∀ d ∈ delIDs, d ∈ gs.map AffineFrontExtraction.Gate.id := by
    intro d hd
    rcases List.mem_append.mp hd with h1 | h2
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h1
      exact List.mem_map_of_mem (hJ_sub_gs.subset hg)
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h2
      have hwa := hwit g (hJ_in_xs g hg)
      obtain ⟨pre, post, hsp⟩ := split_at_mem (hJ_sub_gs.subset hg)
      have hready : Ready (List.range w) (pre ++ g :: post) out := hsp ▸ hwf.2
      obtain ⟨_, hgp⟩ := ready_split hready
      have hS_seen : SOf g ∈ seenAfter (List.range w) pre :=
        hwa.2.2.2.2.2.1.elim (fun h => h.2 ▸ hgp.2.1) (fun h => h.2 ▸ hgp.1)
      rcases (mem_seenAfter ..).mp hS_seen with hr | hp
      · have := List.mem_range.mp hr; omega
      · rw [hsp]; simp [hp]
  let rem := gs.filter (fun h => !delIDs.contains h.id)
  have hrem_len : rem.length + 2 * v = gates e := by
    have h1 := length_filter_map_not_contains gs AffineFrontExtraction.Gate.id delIDs
      hnd_gs hdelIDs_nd hdelIDs_sub
    have h2 : delIDs.length = 2 * v := by simp [delIDs, fixed, delS, v]; omega
    rw [hlen_gs] at h1
    change rem.length + delIDs.length = gates e at h1
    omega
  -- Every `qOf g` (`g ∈ J`) survives in `rem`!
  have hq_in_rem (g : AffineFrontExtraction.Gate) (hg : g ∈ J) : qOf g ∈ rem := by
    apply List.mem_filter.mpr
    refine ⟨(hwit g (hJ_in_xs g hg)).2.2.2.2.2.2.2.2.2.1, ?_⟩
    have hnot : (qOf g).id ∉ delIDs := by
      intro hm
      rcases List.mem_append.mp hm with h1 | h2
      · obtain ⟨g', hg', heq⟩ := List.mem_map.mp h1
        exact hq_ne_id g (hJ_in_xs g hg) g' (hJ_in_xs g' hg') heq.symm
      · obtain ⟨g', hg', heq⟩ := List.mem_map.mp h2
        exact hI_indep g (hJ_sub_I.subset hg) g' (hJ_sub_I.subset hg') heq.symm
    have hf : delIDs.contains (qOf g).id = false := by
      cases h : delIDs.contains (qOf g).id
      · rfl
      · exact False.elim (hnot (List.contains_iff_mem.mp h))
    rw [hf]; rfl
  -- Count of gates in `rem` reading `fixed`: `v ≤ 2 * countP`
  have hv_le_2cnt : v ≤ 2 * rem.countP (fun h => decide (h.l ∈ fixed ∨ h.r ∈ fixed)) := by
    have hge_each : ∀ g ∈ J, 1 ≤ gateReads rem g.id := by
      intro g hg
      have hqr := hq_in_rem g hg
      have hreads := (hwit g (hJ_in_xs g hg)).2.2.2.2.2.2.2.2.2.2
      obtain ⟨p1, p2, hsp⟩ := split_at_mem hqr
      rw [hsp, gateReads_append, gateReads_cons]
      rcases hreads with h | h <;> simp [h] <;> omega
    have hsum_ge : v ≤ (fixed.map (fun u => gateReads rem u)).sum := by
      dsimp [v, fixed]; rw [List.map_map]
      have haux : ∀ (ls : List AffineFrontExtraction.Gate), (∀ g ∈ ls, 1 ≤ gateReads rem g.id) →
          ls.length ≤ (ls.map (fun g => gateReads rem g.id)).sum := by
        intro ls hls; induction ls with
        | nil => simp
        | cons g ls ih =>
          have h1 := hls g (.head _); have h2 := ih (fun x hx => hls x (.tail _ hx))
          simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
      simpa [Function.comp_def] using haux J hge_each
    exact Nat.le_trans hsum_ge (sum_gateReads_le_twice_countP rem fixed hfixed_nd)
  -- Step 5: Surviving raw inputs `surv` (length `w - v`) and `embedChild`
  let dropRaws := J.map rOf
  have hdrop_nd : dropRaws.Nodup := by
    have haux : ∀ (ls : List AffineFrontExtraction.Gate), ls.Nodup → (∀ g ∈ ls, g ∈ xs) → (ls.map rOf).Nodup := by
      intro ls hnd' hls
      induction ls with
      | nil => exact .nil
      | cons g ls ih =>
        obtain ⟨hn, ht⟩ := List.nodup_cons.mp hnd'
        refine List.nodup_cons.mpr ⟨fun hm => ?_, ih ht (fun x hx => hls x (.tail _ hx))⟩
        obtain ⟨g', hg', heq⟩ := List.mem_map.mp hm
        have := hr_inj g' (hls g' (.tail _ hg')) g (hls g (.head _)) heq
        exact hn (this ▸ hg')
    exact haux J hJ_nd hJ_in_xs
  let surv : List (Fin w) := (List.finRange w).filter (fun i => !dropRaws.contains i.val)
  have hsurv_len : surv.length = w - v := by
    have hsub : ∀ d ∈ dropRaws, d ∈ (List.finRange w).map Fin.val := by
      intro d hd
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hd
      exact List.mem_map.mpr ⟨⟨rOf g, (hwit g (hJ_in_xs g hg)).1⟩, List.mem_finRange _, rfl⟩
    have hnd_fr : ((List.finRange w).map Fin.val).Nodup :=
      List.Pairwise.map Fin.val (fun _ _ hne eq => hne (Fin.ext eq)) (List.nodup_finRange w)
    have h1 := length_filter_map_not_contains (List.finRange w) Fin.val dropRaws hnd_fr hdrop_nd hsub
    have h2 : dropRaws.length = v := by simp [dropRaws, v]
    have h3 : (List.finRange w).length = w := List.length_finRange
    change surv.length + dropRaws.length = (List.finRange w).length at h1
    omega
  let embedChild : Fin (w - v) → Fin w := fun k => surv[k.val]'(by omega)
  have hembed_inj : Function.Injective embedChild := by
    have hnd_surv : surv.Nodup := (List.nodup_finRange w).filter _
    have hinj_get : ∀ (ls : List (Fin w)), ls.Nodup →
        ∀ (i j : Nat) (hi : i < ls.length) (hj : j < ls.length), ls[i] = ls[j] → i = j := by
      intro ls hnd'; induction ls with
      | nil => intro i _ hi; simp at hi
      | cons a ls ih =>
        obtain ⟨hn, ht⟩ := List.nodup_cons.mp hnd'
        intro i j hi hj eq
        cases i with
        | zero =>
          cases j with
          | zero => rfl
          | succ j' =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at eq
            exact False.elim (hn (eq ▸ List.getElem_mem _))
        | succ i' =>
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at eq
            exact False.elim (hn (eq.symm ▸ List.getElem_mem _))
          | succ j' => exact congrArg Nat.succ (ih ht i' j' (by simpa using hi) (by simpa using hj) eq)
    intro a b heq
    exact Fin.ext (hinj_get surv hnd_surv a.val b.val (by omega) (by omega) heq)
  have hembed_not_drop (k : Fin (w - v)) : (embedChild k).val ∉ dropRaws := by
    have hmem : embedChild k ∈ surv := List.getElem_mem (by omega)
    have hfilt := (List.mem_filter.mp hmem).2
    intro hm
    have hc : dropRaws.contains (embedChild k).val = true := List.contains_iff_mem.mpr hm
    rw [hc] at hfilt; cases hfilt
  -- Step 6: Build `envChild : Nat → Literal (w - v)` and compile `rem` via `compileGateList_fixed`
  let envChild : Nat → Literal (w - v) := fun u =>
    if h : ∃ k : Fin (w - v), (embedChild k).val = u then .wire h.choose false
    else match J.find? (fun g => decide (g.id = u)) with
      | some g => .fixed (cOf g)
      | none => .fixed false
  have hfixed_not_rem : ∀ u ∈ fixed, u ∉ rem.map AffineFrontExtraction.Gate.id := by
    intro u hu hm
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hm
    have hfilt := (List.mem_filter.mp hh).2
    have hc : delIDs.contains h.id = true := List.contains_iff_mem.mpr (List.mem_append_left _ hu)
    rw [hc] at hfilt; cases hfilt
  have hfixed_lit : ∀ u ∈ fixed, ∃ b : Bool, envChild u = .fixed b := by
    intro u hu
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hu
    have hge : w ≤ g.id := hgid_ge g (hJ_sub_gs.subset hg)
    have hnot_ex : ¬ ∃ k : Fin (w - v), (embedChild k).val = g.id := by
      rintro ⟨k, hk⟩; have := (embedChild k).isLt; omega
    have hfind : J.find? (fun h => decide (h.id = g.id)) = some g := by
      cases hf : J.find? (fun h => decide (h.id = g.id)) with
      | none =>
        exfalso
        have := List.find?_eq_none.mp hf g hg
        simp at this
      | some g' =>
        have hg' : g' ∈ J := List.mem_of_find?_eq_some hf
        have hs := List.find?_some hf
        have hid : g'.id = g.id := of_decide_eq_true hs
        have haux : ∀ (ls : List AffineFrontExtraction.Gate), (ls.map AffineFrontExtraction.Gate.id).Nodup →
            ∀ x ∈ ls, ∀ y ∈ ls, x.id = y.id → x = y := by
          intro ls hnd'; induction ls with
          | nil => intro _ h; contradiction
          | cons z zs ih =>
            obtain ⟨hn, ht⟩ := List.nodup_cons.mp hnd'
            intro x hx y hy e
            rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
            · rfl
            · exact False.elim (hn (e ▸ List.mem_map_of_mem hy'))
            · exact False.elim (hn (e.symm ▸ List.mem_map_of_mem hx'))
            · exact ih ht x hx' y hy' e
        have := haux gs hnd_gs g' (hJ_sub_gs.subset hg') g (hJ_sub_gs.subset hg) hid
        rw [this]
    exact ⟨cOf g, by simp [envChild, hnot_ex, hfind]⟩
  obtain ⟨net, hnet_sz, hnet_ev⟩ := compileGateList_fixed rem [out] envChild fixed hfixed_not_rem hfixed_lit
  have hnet_cost : 2 * net.size + 5 * v ≤ 2 * gates e := by omega
  -- Step 7: Chronological injective lift `lift : Assignment (w - v) → Assignment w`
  -- Start from `baseFill y` (sets surviving raws to `y`, dropped raws to `false`), then update
  -- each `rOf g` in chronological order `J` so that `evalGates w gs x g.id = cOf g`!
  let baseFill (y : Assignment (w - v)) : Assignment w := fun i =>
    if h : ∃ k : Fin (w - v), embedChild k = i then y h.choose else false
  let setGateBit (g : AffineFrontExtraction.Gate) (x : Assignment w) : Assignment w :=
    if h : rOf g < w then
      let b := evalGates w gs x (SOf g) ^^ cOf g ^^ g.op false false
      fun i => if i = ⟨rOf g, h⟩ then b else x i
    else x
  let liftAux (ls : List AffineFrontExtraction.Gate) (x : Assignment w) : Assignment w :=
    ls.foldl (fun acc g => setGateBit g acc) x
  let lift (y : Assignment (w - v)) : Assignment w := liftAux J (baseFill y)
  -- Key property of `setGateBit g`: only modifies `rOf g`, which is private to `g`!
  -- Therefore modifying `rOf g` NEVER changes `evalGates w gs x u` for any `u` occurring
  -- strictly BEFORE `g` in `gs` (nor any raw `≠ rOf g`)!
  have h_private_raw_indep (g : AffineFrontExtraction.Gate) (hg : g ∈ xs)
      (x₁ x₂ : Assignment w) (hagree : ∀ i : Fin w, i.val ≠ rOf g → x₁ i = x₂ i) :
      ∀ (pre post : List AffineFrontExtraction.Gate), gs = pre ++ g :: post →
      ∀ u ∈ seenAfter (List.range w) pre, u ≠ rOf g →
        evalGates w gs x₁ u = evalGates w gs x₂ u := by
    intro pre post hsp u hu hne
    have hwa := hwit g hg
    have hreads_r : gateReads gs (rOf g) = 1 := by
      have h1 := hwa.2.1
      rw [gateUses_eq_gateReads] at h1
      have hno : out ≠ rOf g := by omega
      simp only [hno, ↓reduceIte, Nat.add_zero] at h1
      exact h1
    have hreads_pre : gateReads pre (rOf g) = 0 := by
      rw [hsp, gateReads_append, gateReads_cons] at hreads_r
      have hge1 : 1 ≤ (if g.l = rOf g then 1 else 0) + (if g.r = rOf g then 1 else 0) := by
        rcases hwa.2.2.2.2.2.1 with ⟨hl, _⟩ | ⟨hr, _⟩
        · simp [hl]
        · simp [hr]
      omega
    have hu_not_gp : u ∉ (g :: post).map AffineFrontExtraction.Gate.id := by
      rcases (mem_seenAfter ..).mp hu with hr | hp
      · have ⟨_, _, hdisj⟩ := List.nodup_append.mp hwf.1
        exact fun hm => hdisj u hr u (by rw [hsp, List.map_append]; exact List.mem_append_right _ hm) rfl
      · have hnd_sp : (pre.map AffineFrontExtraction.Gate.id ++ (g :: post).map AffineFrontExtraction.Gate.id).Nodup := by
          simpa [hsp, List.map_append] using hnd_gs
        have ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd_sp
        exact fun hm => hdisj u hp u hm rfl
    unfold evalGates
    rw [hsp, evalFrom_append, evalFrom_append, evalFrom_not_mem (g :: post) _ hu_not_gp,
      evalFrom_not_mem (g :: post) _ hu_not_gp]
    apply evalFrom_indep_of_unread pre _ _ (rOf g) hreads_pre _ u hne
    intro v hv
    by_cases hlt : v < w
    · simp only [hlt, ↓reduceDIte]; exact hagree ⟨v, hlt⟩ hv
    · simp only [hlt, ↓reduceDIte]
  -- Changing `rOf g` makes `evalGates w gs (setGateBit g x) g.id = cOf g` and preserves `SOf g` and all earlier `g' ∈ J`!
  have hset_g_val (g : AffineFrontExtraction.Gate) (hg : g ∈ xs) (x : Assignment w) :
      evalGates w gs (setGateBit g x) g.id = cOf g := by
    have hwa := hwit g hg
    obtain ⟨pre, post, hsp⟩ := split_at_mem (hg_in_gs g hg)
    have hready : Ready (List.range w) (pre ++ g :: post) out := hsp ▸ hwf.2
    obtain ⟨_, hgp⟩ := ready_split hready
    have hS_seen : SOf g ∈ seenAfter (List.range w) pre :=
      hwa.2.2.2.2.2.1.elim (fun h => h.2 ▸ hgp.2.1) (fun h => h.2 ▸ hgp.1)
    have hS_eq : evalGates w gs (setGateBit g x) (SOf g) = evalGates w gs x (SOf g) := by
      apply h_private_raw_indep g hg _ _ _ pre post hsp (SOf g) hS_seen (by omega)
      intro i hi
      have hne : i ≠ ⟨rOf g, hwa.1⟩ := fun eq => hi (congrArg Fin.val eq)
      simp [setGateBit, hwa.1, hne]
    have hr_not_gs : rOf g ∉ gs.map AffineFrontExtraction.Gate.id := by
      have ⟨_, _, hdisj⟩ := List.nodup_append.mp hwf.1
      exact fun hm => hdisj (rOf g) (List.mem_range.mpr hwa.1) (rOf g) hm rfl
    have hr_eq : evalGates w gs (setGateBit g x) (rOf g) =
        (evalGates w gs x (SOf g) ^^ cOf g ^^ g.op false false) := by
      unfold evalGates; rw [evalFrom_not_mem gs _ hr_not_gs]
      simp only [hwa.1, ↓reduceDIte, setGateBit, ↓reduceIte]
      rfl
    have hsat := evalFrom_satisfies gs (List.range w) out hwf.1 hwf.2
      (fun u => if h : u < w then setGateBit g x ⟨u, h⟩ else false) g (hg_in_gs g hg)
    change evalGates w gs (setGateBit g x) g.id =
      g.op (evalGates w gs (setGateBit g x) g.l) (evalGates w gs (setGateBit g x) g.r) at hsat
    rw [hsat]
    rcases hwa.2.2.2.2.2.1 with ⟨hgl, hgr⟩ | ⟨hgr, hgl⟩
    · rw [hgl, hgr, hr_eq, hS_eq, hwa.2.2.2.2.2.2.1]
      cases evalGates w gs x (SOf g) <;> cases cOf g <;> cases g.op false false <;> rfl
    · rw [hgl, hgr, hr_eq, hS_eq, hwa.2.2.2.2.2.2.1]
      cases evalGates w gs x (SOf g) <;> cases cOf g <;> cases g.op false false <;> rfl
  -- Modifying `rOf g₂` where `g₂` appears strictly AFTER `g₁` in `gs` leaves `evalGates w gs x g₁.id` unchanged!
  have hset_later_preserves (g₁ g₂ : AffineFrontExtraction.Gate) (hg₁ : g₁ ∈ xs) (hg₂ : g₂ ∈ xs)
      (p q r : List AffineFrontExtraction.Gate) (hsp : gs = p ++ g₁ :: q ++ g₂ :: r) (x : Assignment w) :
      evalGates w gs (setGateBit g₂ x) g₁.id = evalGates w gs x g₁.id := by
    have hwa2 := hwit g₂ hg₂
    have hsp2 : gs = (p ++ g₁ :: q) ++ g₂ :: r := by simp [hsp, List.append_assoc]
    have hg₁_seen : g₁.id ∈ seenAfter (List.range w) (p ++ g₁ :: q) :=
      (mem_seenAfter ..).mpr (.inr (by simp))
    have hne : g₁.id ≠ rOf g₂ := by have := hgid_ge g₁ (hg_in_gs g₁ hg₁); omega
    apply h_private_raw_indep g₂ hg₂ _ _ _ (p ++ g₁ :: q) r hsp2 g₁.id hg₁_seen hne
    intro i hi
    have hnei : i ≠ ⟨rOf g₂, hwa2.1⟩ := fun eq => hi (congrArg Fin.val eq)
    simp [setGateBit, hwa2.1, hnei]
  -- Prove the 2 properties of `liftAux`:
  -- (A) Preserves every coordinate `i ∉ ls.map rOf`
  -- (B) Sets `evalGates w gs (liftAux ls x) g.id = cOf g` for all `g ∈ ls` (when `ls.Sublist gs` and `∀ g ∈ ls, g ∈ xs`)
  have hliftAux_props : ∀ (ls : List AffineFrontExtraction.Gate) (x : Assignment w),
      ls.Sublist gs → (∀ g ∈ ls, g ∈ xs) →
      (∀ i : Fin w, i.val ∉ ls.map rOf → liftAux ls x i = x i) ∧
      (∀ g ∈ ls, evalGates w gs (liftAux ls x) g.id = cOf g) := by
    intro ls
    induction ls with
    | nil => intro x _ _; exact ⟨fun _ _ => rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons g rest ih =>
      intro x hsub hls
      have hg_xs : g ∈ xs := hls g (.head _)
      have hwa := hwit g hg_xs
      have hrest_sub : rest.Sublist gs := (List.sublist_cons_self g rest).trans hsub
      have hrest_xs : ∀ h ∈ rest, h ∈ xs := fun h hh => hls h (.tail _ hh)
      obtain ⟨hpres, hset⟩ := ih (setGateBit g x) hrest_sub hrest_xs
      refine ⟨fun i hi => ?_, fun h hh => ?_⟩
      · have hi_ne : i.val ≠ rOf g := fun eq => hi (eq ▸ .head _)
        have hi_rest : i.val ∉ rest.map rOf := fun hm => hi (.tail _ hm)
        change liftAux rest (setGateBit g x) i = x i
        rw [hpres i hi_rest]
        have hnei : i ≠ ⟨rOf g, hwa.1⟩ := fun eq => hi_ne (congrArg Fin.val eq)
        simp [setGateBit, hwa.1, hnei]
      · rcases List.mem_cons.mp hh with rfl | hht
        · -- `h = g`: `setGateBit h x` has `eval h = cOf h`, and every `g' ∈ rest` occurs strictly AFTER `h` in `gs`!
          have hstay : ∀ (rs : List AffineFrontExtraction.Gate) (y : Assignment w),
              (∀ g' ∈ rs, g' ∈ xs ∧ ∃ p q r, gs = p ++ h :: q ++ g' :: r) →
              evalGates w gs (liftAux rs y) h.id = evalGates w gs y h.id := by
            intro rs; induction rs with
            | nil => intro _ _; rfl
            | cons g' rs' ih2 =>
              intro y hrs
              obtain ⟨hg'_xs, p, q, r, hgs_sp⟩ := hrs g' (.head _)
              change evalGates w gs (liftAux rs' (setGateBit g' y)) h.id = _
              rw [ih2 (setGateBit g' y) (fun z hz => hrs z (.tail _ hz))]
              exact hset_later_preserves h g' hg_xs hg'_xs p q r hgs_sp y
          change evalGates w gs (liftAux rest (setGateBit h x)) h.id = cOf h
          rw [hstay rest (setGateBit h x) (fun g' hg' => by
            obtain ⟨q1, r1, hsp_r⟩ := split_at_mem hg'
            have hcons : h :: rest = [] ++ h :: q1 ++ g' :: r1 := by simp [hsp_r]
            obtain ⟨p', q', r', hgs_sp⟩ := sublist_split_pair hsub hcons
            exact ⟨hrest_xs g' hg', p', q', r', hgs_sp⟩)]
          exact hset_g_val h hg_xs x
        · exact hset h hht
  have hlift_proj (y : Assignment (w - v)) (k : Fin (w - v)) : lift y (embedChild k) = y k := by
    have h1 := (hliftAux_props J (baseFill y) hJ_sub_gs hJ_in_xs).1 (embedChild k) (hembed_not_drop k)
    dsimp only [lift]
    rw [h1]
    have hex : ∃ k' : Fin (w - v), embedChild k' = embedChild k := ⟨k, rfl⟩
    simp only [baseFill, hex, ↓reduceDIte]
    have hch : hex.choose = k := hembed_inj hex.choose_spec
    rw [hch]
  have hlift_const (y : Assignment (w - v)) (g : AffineFrontExtraction.Gate) (hg : g ∈ J) :
      evalGates w gs (lift y) g.id = cOf g :=
    (hliftAux_props J (baseFill y) hJ_sub_gs hJ_in_xs).2 g hg
  -- Step 8: For any `x ∈ menu`, `lift (fun k => x (embedChild k)) = x`!
  have hlift_on_menu (x : Assignment w) (hx : x ∈ menu) :
      lift (fun k => x (embedChild k)) = x := by
    -- By induction on `ls` (any suffix of `J`), if `y` agrees with `x` on every coordinate
    -- NOT in `ls.map rOf`, then `liftAux ls y = x`!
    have haux : ∀ (ls : List AffineFrontExtraction.Gate) (y : Assignment w),
        ls.Sublist gs → (∀ g ∈ ls, g ∈ xs) → ls.Nodup →
        (∀ i : Fin w, i.val ∉ ls.map rOf → y i = x i) →
        liftAux ls y = x := by
      intro ls
      induction ls with
      | nil => intro y _ _ _ hagree; dsimp only [liftAux, List.foldl_nil]; funext i; exact hagree i (by simp)
      | cons g rest ih =>
        intro y hsub hls hnd' hagree
        obtain ⟨hg_not_rest, hnd_rest⟩ := List.nodup_cons.mp hnd'
        have hg_xs : g ∈ xs := hls g (.head _)
        have hwa := hwit g hg_xs
        have hrest_sub : rest.Sublist gs := (List.sublist_cons_self g rest).trans hsub
        have hrest_xs : ∀ h ∈ rest, h ∈ xs := fun h hh => hls h (.tail _ hh)
        dsimp only [liftAux, List.foldl_cons]
        apply ih (setGateBit g y) hrest_sub hrest_xs hnd_rest
        intro i hi
        by_cases hir : i.val = rOf g
        · -- `i = rOf g`: show `setGateBit g y i = x i`!
          have hi_eq : i = ⟨rOf g, hwa.1⟩ := Fin.ext hir
          rw [hi_eq]
          simp only [setGateBit, hwa.1, ↓reduceDIte, ↓reduceIte]
          -- Show `evalGates w gs y (SOf g) = evalGates w gs x (SOf g)`!
          -- Every coordinate where `y` and `x` differ is `rOf g'` for some `g' ∈ g :: rest`,
          -- which is read ONLY by `g'` (occurring at or after `g` in `gs`), NEVER in `pre` before `g`!
          obtain ⟨pre, post, hsp⟩ := split_at_mem (hg_in_gs g hg_xs)
          have hready : Ready (List.range w) (pre ++ g :: post) out := hsp ▸ hwf.2
          obtain ⟨_, hgp⟩ := ready_split hready
          have hS_seen : SOf g ∈ seenAfter (List.range w) pre :=
            hwa.2.2.2.2.2.1.elim (fun h => h.2 ▸ hgp.2.1) (fun h => h.2 ▸ hgp.1)
          have hS_not_gp : SOf g ∉ (g :: post).map AffineFrontExtraction.Gate.id := by
            have hnd_sp : (pre.map AffineFrontExtraction.Gate.id ++ (g :: post).map AffineFrontExtraction.Gate.id).Nodup := by
              simpa [hsp, List.map_append] using hnd_gs
            rcases (mem_seenAfter ..).mp hS_seen with hr | hp
            · have := List.mem_range.mp hr; omega
            · have ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd_sp
              exact fun hm => hdisj (SOf g) hp (SOf g) hm rfl
          have hS_eq : evalGates w gs y (SOf g) = evalGates w gs x (SOf g) := by
            unfold evalGates
            rw [hsp, evalFrom_append, evalFrom_append, evalFrom_not_mem (g :: post) _ hS_not_gp,
              evalFrom_not_mem (g :: post) _ hS_not_gp]
            have hreads_pre_zero (g' : AffineFrontExtraction.Gate) (hg' : g' ∈ g :: rest) :
                gateReads pre (rOf g') = 0 ∧ rOf g' < w := by
              have hg'_xs := hls g' hg'
              have hwa' := hwit g' hg'_xs
              have hreads_r : gateReads gs (rOf g') = 1 := by
                have h1 := hwa'.2.1; rw [gateUses_eq_gateReads] at h1
                have hno : out ≠ rOf g' := by omega
                simp only [hno, ↓reduceIte, Nat.add_zero] at h1; exact h1
              have hg'_in_gpost : g' ∈ g :: post := by
                rcases List.mem_cons.mp hg' with rfl | hgt
                · exact .head _
                · obtain ⟨q1, r1, hsp_r⟩ := split_at_mem hgt
                  obtain ⟨p', q', r', hgs_sp⟩ := sublist_split_pair hsub (show g :: rest = [] ++ g :: q1 ++ g' :: r1 by simp [hsp_r])
                  have hmap1 : gs.map AffineFrontExtraction.Gate.id =
                      p'.map AffineFrontExtraction.Gate.id ++ g.id :: q'.map AffineFrontExtraction.Gate.id ++
                        g'.id :: r'.map AffineFrontExtraction.Gate.id := by
                    rw [hgs_sp]; simp [List.map_append, List.map_cons, List.append_assoc]
                  have hidx := idxOf_lt_of_mem_split (hmap1 ▸ hnd_gs)
                  rw [← hmap1] at hidx
                  have hg'_in_gs : g' ∈ gs := hsub.subset hg'
                  rw [hsp] at hg'_in_gs
                  rcases List.mem_append.mp hg'_in_gs with hpre_m | hgp_m
                  · exfalso
                    obtain ⟨p1, p2, hpre_sp⟩ := split_at_mem hpre_m
                    have hmap : gs.map AffineFrontExtraction.Gate.id =
                        p1.map AffineFrontExtraction.Gate.id ++ g'.id :: p2.map AffineFrontExtraction.Gate.id ++
                          g.id :: post.map AffineFrontExtraction.Gate.id := by
                      rw [hsp, hpre_sp]; simp [List.map_append, List.map_cons, List.append_assoc]
                    have hidx2 := idxOf_lt_of_mem_split (hmap ▸ hnd_gs)
                    rw [← hmap] at hidx2
                    omega
                  · exact hgp_m
              obtain ⟨q1, q2, hgp_sp⟩ := split_at_mem hg'_in_gpost
              rw [hsp, hgp_sp, gateReads_append, gateReads_append, gateReads_cons] at hreads_r
              have hge1 : 1 ≤ (if g'.l = rOf g' then 1 else 0) + (if g'.r = rOf g' then 1 else 0) := by
                rcases hwa'.2.2.2.2.2.1 with ⟨hl, _⟩ | ⟨hr, _⟩
                · simp [hl]
                · simp [hr]
              exact ⟨by omega, hwa'.1⟩
            have hstep_r : ∀ (rs : List AffineFrontExtraction.Gate) (z : Assignment w),
                (∀ g' ∈ rs, gateReads pre (rOf g') = 0 ∧ rOf g' < w) →
                (∀ i : Fin w, i.val ∉ rs.map rOf → z i = x i) →
                evalFrom pre (fun v => if h : v < w then z ⟨v, h⟩ else false) (SOf g) =
                evalFrom pre (fun v => if h : v < w then x ⟨v, h⟩ else false) (SOf g) := by
              intro rs
              induction rs with
              | nil =>
                intro z _ hag
                have : z = x := funext (fun i => hag i (by simp))
                rw [this]
              | cons g' rs' ihr =>
                intro z hzr hag
                let z' : Assignment w := fun i => if i.val = rOf g' then x i else z i
                have hz_eq : evalFrom pre (fun v => if h : v < w then z ⟨v, h⟩ else false) (SOf g) =
                    evalFrom pre (fun v => if h : v < w then z' ⟨v, h⟩ else false) (SOf g) := by
                  have ⟨hz0, hlt'⟩ := hzr g' (.head _)
                  apply evalFrom_indep_of_unread pre _ _ (rOf g') hz0 _ (SOf g) (by omega)
                  intro v hv
                  by_cases hlt : v < w
                  · simp [hlt, z', hv]
                  · simp [hlt]
                rw [hz_eq]
                apply ihr z' (fun u hu => hzr u (.tail _ hu))
                intro i hi
                by_cases eq : i.val = rOf g'
                · simp [z', eq]
                · simp [z', eq]; exact hag i (fun hm => by rcases List.mem_cons.mp hm with h | h; exact eq h; exact hi h)
            exact hstep_r (g :: rest) y hreads_pre_zero hagree
          -- Now from `evalGates w gs x g.id = cOf g` and `hS_eq`:
          have hsat := evalFrom_satisfies gs (List.range w) out hwf.1 hwf.2
            (fun u => if h : u < w then x ⟨u, h⟩ else false) g (hg_in_gs g hg_xs)
          change evalGates w gs x g.id = g.op (evalGates w gs x g.l) (evalGates w gs x g.r) at hsat
          rw [hg_const g hg_xs x hx] at hsat
          have hr_not_gs : rOf g ∉ gs.map AffineFrontExtraction.Gate.id := by
            have ⟨_, _, hdisj⟩ := List.nodup_append.mp hwf.1
            exact fun hm => hdisj (rOf g) (List.mem_range.mpr hwa.1) (rOf g) hm rfl
          have hr_x : evalGates w gs x (rOf g) = x ⟨rOf g, hwa.1⟩ := by
            unfold evalGates; rw [evalFrom_not_mem gs _ hr_not_gs]; simp [hwa.1]
          rw [hS_eq]
          rcases hwa.2.2.2.2.2.1 with ⟨hgl, hgr⟩ | ⟨hgr, hgl⟩
          · rw [hgl, hgr, hr_x, hwa.2.2.2.2.2.2.1] at hsat
            cases hx_b : x ⟨rOf g, hwa.1⟩ <;> cases hS_b : evalGates w gs x (SOf g) <;>
              cases hc_b : cOf g <;> cases h0_b : g.op false false <;>
              simp [hx_b, hS_b, hc_b, h0_b] at hsat ⊢
          · rw [hgl, hgr, hr_x, hwa.2.2.2.2.2.2.1] at hsat
            cases hx_b : x ⟨rOf g, hwa.1⟩ <;> cases hS_b : evalGates w gs x (SOf g) <;>
              cases hc_b : cOf g <;> cases h0_b : g.op false false <;>
              simp [hx_b, hS_b, hc_b, h0_b] at hsat ⊢
        · have hnei : i ≠ ⟨rOf g, hwa.1⟩ := fun eq => hir (congrArg Fin.val eq)
          simp only [setGateBit, hwa.1, hnei, ↓reduceDIte, ↓reduceIte]
          exact hagree i (fun hm => by rcases List.mem_cons.mp hm with h | h; exact hir h; exact hi h)
    apply haux J (baseFill (fun k => x (embedChild k))) hJ_sub_gs hJ_in_xs hJ_nd
    intro i hi
    have hi_surv : i ∈ surv := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_finRange i, ?_⟩
      have hf : dropRaws.contains i.val = false := by
        cases h : dropRaws.contains i.val
        · rfl
        · exact False.elim (hi (List.contains_iff_mem.mp h))
      rw [hf]; rfl
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hi_surv
    have hidx' : idx < w - v := by omega
    have hex : ∃ k : Fin (w - v), embedChild k = i := ⟨⟨idx, hidx'⟩, hget⟩
    simp only [baseFill, hex, ↓reduceDIte]
    rw [hex.choose_spec]
  -- Step 9: Semantic agreement `evalFrom rem eChild out = evalGates w gs (lift y) out`!
  have hnet_eq_parent (y : Assignment (w - v)) :
      net.eval y = (e.observe (lift y)).2 := by
    rw [hnet_ev y, (hspec.2.1 (lift y)).1]
    simp only [List.map_cons, List.map_nil]
    congr 1
    let x := lift y
    let eChild : Nat → Bool := fun u => (envChild u).value y
    let eFull : Nat → Bool := fun u => if h : u < w then x ⟨u, h⟩ else false
    -- For every wire `u` NOT in `dropRaws ++ delS` (so `u` is a surviving raw, or `g.id` for `g ∈ J`,
    -- or a gate in `rem`), `evalFrom rem eChild u = evalFrom gs eFull u`!
    -- Even cleaner: prove by induction on suffix `ls` of `gs`!
    have hwire_valid : ∀ (u : Nat), u ∈ List.range w ∨ u ∈ gs.map AffineFrontExtraction.Gate.id →
        u ∉ dropRaws → u ∉ delS →
        (u < w → eChild u = eFull u) ∧
        (u ∈ fixed → eChild u = evalGates w gs x u) := by
      intro u _ hndrop _
      refine ⟨fun hlt => ?_, fun hfix => ?_⟩
      · have hi_surv : ⟨u, hlt⟩ ∈ surv := by
          apply List.mem_filter.mpr
          refine ⟨List.mem_finRange _, ?_⟩
          have hf : dropRaws.contains u = false := by
            cases h : dropRaws.contains u
            · rfl
            · exact False.elim (hndrop (List.contains_iff_mem.mp h))
          rw [hf]; rfl
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hi_surv
        have hex : ∃ k : Fin (w - v), (embedChild k).val = u :=
          ⟨⟨idx, by omega⟩, congrArg Fin.val hget⟩
        simp only [eChild, envChild, hex, ↓reduceDIte, Literal.value, Bool.xor_false, eFull, hlt]
        have h1 := hlift_proj y hex.choose
        have h2 : embedChild hex.choose = ⟨u, hlt⟩ := Fin.ext hex.choose_spec
        rw [h2] at h1
        exact h1.symm
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hfix
        have hge : w ≤ g.id := hgid_ge g (hJ_sub_gs.subset hg)
        have hnot_ex : ¬ ∃ k : Fin (w - v), (embedChild k).val = g.id := by
          rintro ⟨k, hk⟩; have := (embedChild k).isLt; omega
        have hfind : J.find? (fun h => decide (h.id = g.id)) = some g := by
          cases hf : J.find? (fun h => decide (h.id = g.id)) with
          | none => exfalso; have := List.find?_eq_none.mp hf g hg; simp at this
          | some g' =>
            have hg' : g' ∈ J := List.mem_of_find?_eq_some hf
            have hs := List.find?_some hf
            have hid : g'.id = g.id := of_decide_eq_true hs
            have haux : ∀ (ls : List AffineFrontExtraction.Gate), (ls.map AffineFrontExtraction.Gate.id).Nodup →
                ∀ a ∈ ls, ∀ b ∈ ls, a.id = b.id → a = b := by
              intro ls hnd'; induction ls with
              | nil => intro _ h; contradiction
              | cons z zs ih =>
                obtain ⟨hn, ht⟩ := List.nodup_cons.mp hnd'
                intro a ha b hb eq
                rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
                · rfl
                · exact False.elim (hn (eq ▸ List.mem_map_of_mem hb'))
                · exact False.elim (hn (eq.symm ▸ List.mem_map_of_mem ha'))
                · exact ih ht a ha' b hb' eq
            rw [haux gs hnd_gs g' (hJ_sub_gs.subset hg') g (hJ_sub_gs.subset hg) hid]
        simp only [eChild, envChild, hnot_ex, ↓reduceDIte, hfind, Literal.value]
        exact (hlift_const y g hg).symm
    -- Every gate `h ∈ rem` reads NEITHER any `rOf g` (`g ∈ J`) NOR any `SOf g` (`g ∈ J`)!
    have hrem_safe (h : AffineFrontExtraction.Gate) (hh : h ∈ rem) :
        h.l ∉ dropRaws ∧ h.r ∉ dropRaws ∧ h.l ∉ delS ∧ h.r ∉ delS := by
      obtain ⟨hh_gs, hh_filt⟩ := List.mem_filter.mp hh
      have hh_not_del : h.id ∉ delIDs := by
        intro hm; have hc : delIDs.contains h.id = true := List.contains_iff_mem.mpr hm
        rw [hc] at hh_filt; cases hh_filt
      have hnot_r (u : Nat) (hu : h.l = u ∨ h.r = u) : u ∉ dropRaws := by
        intro hm
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
        have hwa := hwit g (hJ_in_xs g hg)
        have heq : h = g := eq_of_shared_private_raw hnd_gs hwa.2.1 hh_gs (hJ_sub_gs.subset hg) hu
          (hwa.2.2.2.2.2.1.elim (fun p => Or.inl p.1) (fun p => Or.inr p.1))
        exact hh_not_del (heq ▸ List.mem_append_left _ (List.mem_map_of_mem hg))
      have hnot_S (u : Nat) (hu : h.l = u ∨ h.r = u) : u ∉ delS := by
        intro hm
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
        have hwa := hwit g (hJ_in_xs g hg)
        have heq : h = g := eq_of_shared_private_raw hnd_gs hwa.2.2.2.1 hh_gs (hJ_sub_gs.subset hg) hu
          (hwa.2.2.2.2.2.1.elim (fun p => Or.inr p.2) (fun p => Or.inl p.2))
        exact hh_not_del (heq ▸ List.mem_append_left _ (List.mem_map_of_mem hg))
      exact ⟨hnot_r h.l (Or.inl rfl), hnot_r h.r (Or.inr rfl),
             hnot_S h.l (Or.inl rfl), hnot_S h.r (Or.inr rfl)⟩
    -- Induction along `gs` proving that `evalFrom (ls.filter (!delIDs.contains ·.id))` agrees
    -- with `evalFrom ls` on every wire `u ∈ seenAfter seen ls` with `u ∉ dropRaws` and `u ∉ delS`!
    have hsim : ∀ (seen : List Nat) (ls : List AffineFrontExtraction.Gate) (ec ef : Nat → Bool),
        (seen ++ ls.map AffineFrontExtraction.Gate.id).Nodup →
        Ready seen ls out →
        (∀ h ∈ ls, h ∈ gs) →
        (∀ u ∈ seen, u ∉ dropRaws → u ∉ delS → ec u = ef u) →
        (∀ u ∈ fixed, u ∈ ls.map AffineFrontExtraction.Gate.id → ec u = evalGates w gs x u) →
        (∀ h ∈ ls, h.id ∈ fixed → evalFrom ls ef h.id = evalGates w gs x h.id) →
        ∀ u ∈ seenAfter seen ls, u ∉ dropRaws → u ∉ delS →
          evalFrom (ls.filter (fun h => !delIDs.contains h.id)) ec u = evalFrom ls ef u := by
      intro seen ls
      induction ls generalizing seen with
      | nil =>
        intro ec ef _ _ _ hag _ _ u hu h1 h2
        exact hag u hu h1 h2
      | cons h ls ih =>
        intro ec ef hnd hr hsub hag hfix_ec hfix_ef u hu hndrop hndelS
        have hperm : ((h.id :: seen) ++ ls.map AffineFrontExtraction.Gate.id).Nodup :=
          (List.perm_middle (a := h.id) (l₁ := seen) (l₂ := ls.map AffineFrontExtraction.Gate.id)).nodup_iff.mp hnd
        have hnot_ls : h.id ∉ ls.map AffineFrontExtraction.Gate.id :=
          fun hm => (List.nodup_cons.mp hperm).1 (List.mem_append_right _ hm)
        have hfix_ef_tail : ∀ h' ∈ ls, h'.id ∈ fixed →
            evalFrom ls (fun v => if v = h.id then h.op (ef h.l) (ef h.r) else ef v) h'.id =
              evalGates w gs x h'.id := fun h' hh' hf => hfix_ef h' (.tail _ hh') hf
        simp only [List.filter_cons]
        cases hkeep : !delIDs.contains h.id with
        | true =>
          -- `h` is KEPT in `rem`!
          have hh_rem : h ∈ rem := List.mem_filter.mpr ⟨hsub h (.head _), hkeep⟩
          have hsafe := hrem_safe h hh_rem
          have hl_eq : ec h.l = ef h.l := hag h.l hr.1 hsafe.1 hsafe.2.2.1
          have hr_eq : ec h.r = ef h.r := hag h.r hr.2.1 hsafe.2.1 hsafe.2.2.2
          have hb : h.op (ec h.l) (ec h.r) = h.op (ef h.l) (ef h.r) := by rw [hl_eq, hr_eq]
          simp only [↓reduceIte, evalFrom]
          apply ih (h.id :: seen)
            (fun v => if v = h.id then h.op (ec h.l) (ec h.r) else ec v)
            (fun v => if v = h.id then h.op (ef h.l) (ef h.r) else ef v)
            hperm hr.2.2 (fun z hz => hsub z (.tail _ hz))
            (fun v hv hv1 hv2 => by
              rcases List.mem_cons.mp hv with rfl | hvs
              · simp [hb]
              · by_cases e : v = h.id
                · simp [e, hb]
                · simp [e, hag v hvs hv1 hv2])
            (fun v hv hvm => by
              have hne : v ≠ h.id := fun e => hnot_ls (e ▸ hvm)
              simp only [hne, ↓reduceIte]
              exact hfix_ec v hv (.tail _ hvm))
            hfix_ef_tail u hu hndrop hndelS
        | false =>
          -- `h` is DELETED (`h.id ∈ delIDs = fixed ++ delS`)!
          have hh_del : h.id ∈ delIDs := by
            have hc : delIDs.contains h.id = true := by
              cases hc' : delIDs.contains h.id with
              | true => rfl
              | false => rw [hc'] at hkeep; cases hkeep
            exact List.contains_iff_mem.mp hc
          simp only [Bool.false_eq_true, ↓reduceIte, evalFrom]
          apply ih (h.id :: seen) ec
            (fun v => if v = h.id then h.op (ef h.l) (ef h.r) else ef v)
            hperm hr.2.2 (fun z hz => hsub z (.tail _ hz))
            (fun v hv hv1 hv2 => by
              rcases List.mem_cons.mp hv with rfl | hvs
              · -- `v = h.id` and `v ∉ delS`, so `h.id ∈ fixed`!
                have hfix_h : h.id ∈ fixed := (List.mem_append.mp hh_del).resolve_right hv2
                have he1 : ec h.id = evalGates w gs x h.id := hfix_ec h.id hfix_h (.head _)
                have he2 : evalFrom (h :: ls) ef h.id = evalGates w gs x h.id := hfix_ef h (.head _) hfix_h
                rw [evalFrom_head h ls ef hnot_ls] at he2
                simp only [↓reduceIte]
                exact he1.trans he2.symm
              · have hne : v ≠ h.id := fun e => (List.nodup_cons.mp hperm).1 (List.mem_append_left _ (e ▸ hvs))
                simp only [hne, ↓reduceIte]
                exact hag v hvs hv1 hv2)
            (fun v hv hvm => hfix_ec v hv (.tail _ hvm))
            hfix_ef_tail u hu hndrop hndelS
    have hout_not_drop : out ∉ dropRaws := by
      intro hm; obtain ⟨g, hg, heq⟩ := List.mem_map.mp hm
      have := (hwit g (hJ_in_xs g hg)).1; omega
    have hout_not_delS : out ∉ delS := by
      intro hm; obtain ⟨g, hg, heq⟩ := List.mem_map.mp hm
      exact hS_ne_out g (hJ_in_xs g hg) heq
    have hres := hsim (List.range w) gs eChild eFull hwf.1 hwf.2 (fun _ h => h)
      (fun u hu h1 h2 => (hwire_valid u (Or.inl hu) h1 h2).1 (List.mem_range.mp hu))
      (fun u hu hm => (hwire_valid u (Or.inr hm)
        (fun hd => by
          obtain ⟨g, hg, heq⟩ := List.mem_map.mp hd
          obtain ⟨g', hg', heq'⟩ := List.mem_map.mp hu
          have := (hwit g (hJ_in_xs g hg)).1
          have := hgid_ge g' (hJ_sub_gs.subset hg')
          omega)
        (fun hs => by
          obtain ⟨g, hg, heq⟩ := List.mem_map.mp hs
          obtain ⟨g', hg', heq'⟩ := List.mem_map.mp hu
          exact hS_ne_id g (hJ_in_xs g hg) g' (hJ_in_xs g' hg') (heq.trans heq'.symm))).2 hu)
      (fun _ _ _ => rfl)
      out (mem_seenAfter_of_ready hwf.2) hout_not_drop hout_not_delS
    exact hres
  -- Assemble all conclusions!
  refine ⟨v, embedChild, net, hv_le, hv_ge, hembed_inj, hnet_cost, ?_, ?_, ?_⟩
  · intro y; simp [hnet_ev y]
  · intro x hx
    rw [hnet_eq_parent, hlift_on_menu x hx]
    exact hlex.1.2.2.1 x hx
  · intro y hy
    rw [hnet_eq_parent y] at hy
    have hmem : lift y ∈ cat := hlex.1.2.2.2 (lift y) hy
    refine List.mem_map.mpr ⟨lift y, hmem, ?_⟩
    funext k
    exact hlift_proj y k

end PnpResearch.PrivateXorForest
