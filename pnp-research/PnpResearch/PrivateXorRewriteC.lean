import PnpResearch.PrivateGateRewrites
import PnpResearch.PrivateXorProjection

/-! Completion of the extremal private-reader analysis:
1. Rewrite C (`const_priv_mixed_xor_exclusive_side`): every menu-constant
   private mixed XOR has an exclusive computed side (`gateUses gs out S = 1`),
   bundled into `const_priv_mixed_xor_structure`.
2. Raw-pair and unused-raw bounds:
   - unused raw inputs `≤ H`,
   - doubly-private raw-pair XORs `≤ H`,
   - nonlinear raw-pair gates with a private raw `≤ 4 * H`,
   - every raw-pair XOR varies on a 2-row-rich menu.
3. Construction of `PrivateXorProjection.Chart` for all varying private-raw XOR
   gates and the physical excess bound:
   `excess e + 4 * w ≤ 2 * gates e + T + (menu.length + 11) * H + 1 + err`
   with `err * err ≤ 100 * w * (menu.length * H + 1)`. -/

namespace PnpResearch.PrivateXorRewriteC

open GroupForest PinMatchingAudit SameRawNormalization NormalizeBinaryDAG
open GateListIR CircuitExtremizer PrivateGateRewrites PhysicalPinReduction
open scoped Classical

/-! ### Section 1: List & Gate-IR helpers -/

private theorem perm_sum_map {α : Type} {xs ys : List α} (h : xs.Perm ys) (f : α → Nat) :
    (xs.map f).sum = (ys.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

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

/-- If `v ∉ seen` and `v ∉ ls.map id` and `Ready seen ls o`, then `gateReads ls v = 0`. -/
theorem gateReads_zero_of_not_seen {seen : List Nat} {ls : List AffineFrontExtraction.Gate} {o v : Nat}
    (hr : Ready seen ls o) (hns : v ∉ seen) (hnl : v ∉ ls.map AffineFrontExtraction.Gate.id) :
    gateReads ls v = 0 := by
  induction ls generalizing seen with
  | nil => simp [gateReads]
  | cons h ls ih =>
    have hne : v ≠ h.id := fun eq => hnl (eq ▸ .head _)
    have hl : h.l ≠ v := fun eq => hns (eq ▸ hr.1)
    have hr' : h.r ≠ v := fun eq => hns (eq ▸ hr.2.1)
    rw [gateReads_cons, ih hr.2.2 (by simp [hne, hns]) (fun hm => hnl (.tail _ hm))]
    simp [hl, hr']

/-- If `gateReads ls v = 1` and every gate in `ls` has distinct operands,
`ls` splits uniquely as `mid ++ q :: tail` with `q` reading `v` once and
`gateReads mid v = 0 ∧ gateReads tail v = 0`. -/
theorem split_unique_reader {ls : List AffineFrontExtraction.Gate} {v : Nat}
    (hdist : ∀ h ∈ ls, h.l ≠ h.r) (h1 : gateReads ls v = 1) :
    ∃ mid q tail, ls = mid ++ q :: tail ∧ (q.l = v ∨ q.r = v) ∧
      gateReads mid v = 0 ∧ gateReads tail v = 0 := by
  induction ls with
  | nil => simp [gateReads] at h1
  | cons h ls ih =>
    rw [gateReads_cons] at h1
    by_cases hr : h.l = v ∨ h.r = v
    · have hne := hdist h (.head _)
      have hc : (if h.l = v then 1 else 0) + (if h.r = v then 1 else 0) = 1 := by
        rcases hr with hl | hr'
        · have hnr : h.r ≠ v := fun e => hne (hl.trans e.symm)
          simp [hl, hnr]
        · have hnl : h.l ≠ v := fun e => hne (e.trans hr'.symm)
          simp [hnl, hr']
      exact ⟨[], h, ls, rfl, hr, rfl, by omega⟩
    · have hnl : h.l ≠ v := fun e => hr (Or.inl e)
      have hnr : h.r ≠ v := fun e => hr (Or.inr e)
      simp only [hnl, hnr, ↓reduceIte, Nat.add_zero, Nat.zero_add] at h1
      obtain ⟨mid, q, tail, rfl, hq, hm, ht⟩ := ih (fun x hx => hdist x (.tail _ hx)) h1
      refine ⟨h :: mid, q, tail, rfl, hq, ?_, ht⟩
      rw [gateReads_cons, hm]; simp [hnl, hnr]

private theorem ready_all_seenAfter {s0 : List Nat} {qs : List AffineFrontExtraction.Gate} {o0 : Nat}
    (hr : Ready s0 qs o0) : ∀ o ∈ seenAfter s0 qs, Ready s0 qs o := by
  induction qs generalizing s0 with
  | nil => intro o ho; exact ho
  | cons q qs ih => intro o ho; exact ⟨hr.1, hr.2.1, ih hr.2.2 o ho⟩

/-- Strict drop of sum over a `Nodup` list when `s` strictly drops, an optional
pair `(u, q)` has `f u + f q ≤ g u + g q` (or `f q ≤ g q` when `uOpt = none`),
and all other elements satisfy `f x ≤ g x`. -/
private theorem sum_strict_lt_of_pair {xs : List Nat} (hnd : xs.Nodup)
    (f g : Nat → Nat) (s q : Nat) (hs : s ∈ xs) (hq : q ∈ xs) (hsq : s ≠ q)
    (uOpt : Option Nat)
    (hS_lt : f s < g s)
    (hother : ∀ x ∈ xs, x ≠ s → x ≠ q → (∀ u, uOpt = some u → x ≠ u) → f x ≤ g x)
    (hpair : match uOpt with
      | none => f q ≤ g q
      | some u => u ∈ xs ∧ u ≠ s ∧ u ≠ q ∧ f u + f q ≤ g u + g q) :
    (xs.map f).sum < (xs.map g).sum := by
  have extract (ys : List Nat) (nd : ys.Nodup) (a : Nat) (ha : a ∈ ys) :
      ∃ rest, ys.Perm (a :: rest) ∧ a ∉ rest ∧ rest.Nodup := by
    obtain ⟨p1, p2, rfl⟩ := split_at_mem ha
    have hp : (p1 ++ a :: p2).Perm (a :: (p1 ++ p2)) := List.perm_middle
    have hnd' := hp.nodup_iff.mp nd
    exact ⟨p1 ++ p2, hp, (List.nodup_cons.mp hnd').1, (List.nodup_cons.mp hnd').2⟩
  obtain ⟨r1, hp1, hns1, hnd1⟩ := extract xs hnd s hs
  have hq1 : q ∈ r1 := (List.mem_cons.mp (hp1.subset hq)).resolve_left (Ne.symm hsq)
  obtain ⟨r2, hp2, hnq2, hnd2⟩ := extract r1 hnd1 q hq1
  have hperm2 : xs.Perm (s :: q :: r2) := hp1.trans (hp2.cons s)
  have hmono : ∀ (ls : List Nat), (∀ x ∈ ls, f x ≤ g x) → (ls.map f).sum ≤ (ls.map g).sum := by
    intro ls hfg
    induction ls with
    | nil => exact Nat.le_refl _
    | cons x ls ih => exact Nat.add_le_add (hfg x (.head _)) (ih (fun y hy => hfg y (.tail _ hy)))
  cases uOpt with
  | none =>
    rw [perm_sum_map hperm2 f, perm_sum_map hperm2 g]
    simp only [List.map_cons, List.sum_cons]
    have hrest : (r2.map f).sum ≤ (r2.map g).sum := hmono r2 (fun x hx => by
      have hx_xs : x ∈ xs := hperm2.symm.subset (.tail _ (.tail _ hx))
      have hxs : x ≠ s := fun e => hns1 (e ▸ hp2.symm.subset (.tail _ hx))
      have hxq : x ≠ q := fun e => hnq2 (e ▸ hx)
      exact hother x hx_xs hxs hxq (fun _ heq => by cases heq))
    omega
  | some u =>
    obtain ⟨hu_xs, hus, huq, hsum_uq⟩ := hpair
    have hu_in : u ∈ r2 := by
      have h1 := hperm2.subset hu_xs
      exact (List.mem_cons.mp ((List.mem_cons.mp h1).resolve_left hus)).resolve_left huq
    obtain ⟨r3, hp3, hnu3, _⟩ := extract r2 hnd2 u hu_in
    have hperm3 : xs.Perm (s :: q :: u :: r3) := hperm2.trans ((hp3.cons q).cons s)
    rw [perm_sum_map hperm3 f, perm_sum_map hperm3 g]
    simp only [List.map_cons, List.sum_cons]
    have hrest : (r3.map f).sum ≤ (r3.map g).sum := hmono r3 (fun x hx => by
      have hx_xs : x ∈ xs := hperm3.symm.subset (.tail _ (.tail _ (.tail _ hx)))
      have hxs : x ≠ s := fun e => hns1 (e ▸ hp2.symm.subset (.tail _ (hp3.symm.subset (.tail _ hx))))
      have hxq : x ≠ q := fun e => hnq2 (e ▸ hp3.symm.subset (.tail _ hx))
      have hxu : x ≠ u := fun e => hnu3 (e ▸ hx)
      exact hother x hx_xs hxs hxq (fun u' heq => by cases heq; exact hxu))
    omega

/-! ### Section 2: Rewrite C (Exclusive computed side of menu-constant private mixed XOR) -/

/-- Property 4.4 (Rewrite C): every menu-constant private mixed XOR gate in a
`LexMin`, `Essential` circuit has an exclusive computed side (`gateUses gs out S = 1`). -/
theorem const_priv_mixed_xor_exclusive_side {w : Nat} {menu cat : List (Assignment w)}
    {e : CutSchedule w} {outSign : Bool}
    (hlex : LexMin menu cat e outSign) (hess : Essential e)
    (h0 : (fun _ => false) ∈ menu) (h1 : (fun _ => true) ∈ menu)
    (hsmall : cat.length.log2 + 2 ≤ w)
    {g : AffineFrontExtraction.Gate}
    (hg : g ∈ constPrivMixedXors w (AffineFrontExtraction.ordered e w Fin.val) (outputID e w Fin.val) menu)
    {r S : Nat} (hr_lt : r < w) (hr_priv : gateUses (AffineFrontExtraction.ordered e w Fin.val) (outputID e w Fin.val) r = 1)
    (hS_ge : w ≤ S) (hside : (g.l = r ∧ g.r = S) ∨ (g.r = r ∧ g.l = S)) :
    gateUses (AffineFrontExtraction.ordered e w Fin.val) (outputID e w Fin.val) S = 1 := by
  let gs := AffineFrontExtraction.ordered e w Fin.val
  let out := outputID e w Fin.val
  have hspec := ordered_spec e hlex.1.1
  have hwf : WellFormed w gs out := hspec.1
  have hlen_gs : gs.length = gates e := by
    have h1 := congrArg List.length hspec.2.2.2
    simpa [gs] using h1.symm.trans (length_internalUses e)
  obtain ⟨hg_in, hfilt⟩ := List.mem_filter.mp hg
  obtain ⟨hpmx, hnot_var⟩ := Bool.and_eq_true_iff.mp hfilt
  have hxor := (privMixedXor_decomp hpmx).1
  have hg_ne_out : g.id ≠ out := priv_mixed_xor_ne_out hlex hsmall hg_in hpmx
  have hg_use1 : gateUses gs out g.id = 1 := const_priv_mixed_xor_unique_use hlex hess h0 hsmall hg
  have hS_varies : variesID w gs menu S = true :=
    const_priv_mixed_xor_varies_side hlex.1.1 h0 h1 hg hr_lt hside
  have hout_ne_S : out ≠ S := by
    intro eq
    obtain ⟨a, ha, b, hb, hne⟩ := of_decide_eq_true hS_varies
    have ha' : evalGates w gs a out = outSign := by
      have := (hspec.2.1 a).1; rw [hlex.1.2.2.1 a ha] at this; exact (List.cons.inj this).1.symm
    have hb' : evalGates w gs b out = outSign := by
      have := (hspec.2.1 b).1; rw [hlex.1.2.2.1 b hb] at this; exact (List.cons.inj this).1.symm
    rw [← eq] at hne; exact hne (ha'.trans hb'.symm)
  -- Split `gs = pre ++ g :: post`
  obtain ⟨pre, post, hsplit⟩ := split_at_mem hg_in
  have hsplit_gs : gs = pre ++ g :: post := hsplit
  have hnd_all : (List.range w ++ (pre ++ g :: post).map AffineFrontExtraction.Gate.id).Nodup := by
    simpa [gs, hsplit_gs] using hwf.1
  have hnd_ids : (pre.map AffineFrontExtraction.Gate.id ++ g.id :: post.map AffineFrontExtraction.Gate.id).Nodup := by
    have h := (List.nodup_append.mp hnd_all).2.1
    simpa [List.map_append, List.map_cons] using h
  have hgid_not_range : g.id ∉ List.range w := by
    have ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd_all
    exact fun hm => hdisj g.id hm g.id (List.mem_map_of_mem (by simp)) rfl
  have hgid_not_pre : g.id ∉ pre.map AffineFrontExtraction.Gate.id := by
    have ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd_ids
    exact fun hm => hdisj g.id hm g.id (.head _) rfl
  have hgid_not_post : g.id ∉ post.map AffineFrontExtraction.Gate.id :=
    (List.nodup_cons.mp (List.nodup_append.mp hnd_ids).2.1).1
  have hready_orig : Ready (List.range w) (pre ++ g :: post) out := by simpa [gs, hsplit_gs] using hwf.2
  obtain ⟨hready_pre, hready_gpost⟩ := ready_split hready_orig
  have hS_seen1 : S ∈ seenAfter (List.range w) pre := by
    rcases hside with ⟨_, hgr⟩ | ⟨_, hgl⟩
    · exact hgr ▸ hready_gpost.2.1
    · exact hgl ▸ hready_gpost.1
  have hS_in_pre_ids : S ∈ pre.map AffineFrontExtraction.Gate.id := by
    rcases (mem_seenAfter ..).mp hS_seen1 with h | h
    · have := List.mem_range.mp h; omega
    · exact h
  obtain ⟨sGate, hsGate_in, hsGate_id⟩ := List.mem_map.mp hS_in_pre_ids
  have hS_tr : 0 < gateUses gs out S := by
    have hmem : gateUses gs out S ∈ internalUses e := by
      rw [hspec.2.2.2, ← hsGate_id]
      exact List.mem_map_of_mem (by rw [hsplit]; simp [hsGate_in])
    exact hlex.1.2.1 _ hmem
  -- Assume for contradiction `gateUses gs out S ≠ 1` (hence `≥ 2`)
  apply Classical.byContradiction
  intro hS_ne1
  have hS_ne1' : gateUses gs out S ≠ 1 := hS_ne1
  have hS_ge2 : 2 ≤ gateUses gs out S := by omega
  -- Locate the unique reader `q ∈ post` of `g.id`
  have hreads_g_pre0 : gateReads pre g.id = 0 := by
    cases hpre : pre with
    | nil => simp [gateReads]
    | cons p ps =>
      have hp_in : p.id ∈ seenAfter (List.range w) (p :: ps) := (mem_seenAfter ..).mpr (.inr (.head _))
      exact gateReads_zero_of_not_seen (hpre ▸ hready_pre p.id (hpre ▸ hp_in))
        hgid_not_range (hpre ▸ hgid_not_pre)
  have hg_not_s1 : g.id ∉ seenAfter (List.range w) pre := by
    intro hm; rcases (mem_seenAfter ..).mp hm with h | h
    · exact hgid_not_range h
    · exact hgid_not_pre h
  have hg_self : g.l ≠ g.id ∧ g.r ≠ g.id :=
    ⟨fun eq => hg_not_s1 (eq ▸ hready_gpost.1), fun eq => hg_not_s1 (eq ▸ hready_gpost.2.1)⟩
  have hreads_g_post : gateReads post g.id = 1 := by
    have h1 : gateReads gs g.id = 1 := by
      rw [gateUses_eq_gateReads] at hg_use1
      simp only [Ne.symm hg_ne_out, ↓reduceIte, Nat.add_zero] at hg_use1
      exact hg_use1
    rw [hsplit_gs, gateReads_append, gateReads_cons, hreads_g_pre0] at h1
    simp only [hg_self.1, hg_self.2, ↓reduceIte, Nat.zero_add] at h1
    exact h1
  obtain ⟨mid, q, tail, hpost_split, hq_reads_g, hreads_g_mid0, hreads_g_tail0⟩ :=
    split_unique_reader (fun h hh => (essential_ordered e hess h (by rw [hsplit]; simp [hh])).2.1)
      hreads_g_post
  -- `g.id` is constant `c` on `menu`
  let c := evalGates w gs (fun _ => false) g.id
  have hg_const : ∀ a ∈ menu, evalGates w gs a g.id = c := by
    intro a ha
    apply Classical.byContradiction
    intro hne
    have hv : variesID w gs menu g.id = true := decide_eq_true ⟨a, ha, fun _ => false, h0, hne⟩
    rw [hv] at hnot_var; cases hnot_var
  -- Identify the other operand `u` of `q` and the unary restriction `fq`
  have hq_in_gs : q ∈ gs := by rw [hsplit_gs, hpost_split]; simp
  have hq_dist : q.l ≠ q.r := (essential_ordered e hess q hq_in_gs).2.1
  let u : Nat := if q.l = g.id then q.r else q.l
  let fq : Bool → Bool := fun b => if q.l = g.id then q.op c b else q.op b c
  have hu_ne_g : u ≠ g.id := by
    dsimp [u]
    rcases hq_reads_g with hl | hr
    · simp only [hl, ↓reduceIte]
      intro eq; exact hq_dist (hl.trans eq.symm)
    · have hnl : q.l ≠ g.id := fun eq => hq_dist (eq.trans hr.symm)
      simp [hnl]
  have hq_eval_eq (env : Nat → Bool) (hgc : env g.id = c) :
      q.op (env q.l) (env q.r) = fq (env u) := by
    dsimp [u, fq]
    rcases hq_reads_g with hl | hr
    · simp [hl, hgc]
    · have hnl : q.l ≠ g.id := fun eq => hq_dist (eq.trans hr.symm)
      simp [hnl, hr, hgc]
  -- Useful non-membership / nodup facts on `pre`, `g`, `mid`, `q`, `tail`
  have hr_not_gs : r ∉ gs.map AffineFrontExtraction.Gate.id := by
    have ⟨_, _, hdisj⟩ := List.nodup_append.mp hwf.1
    exact fun hm => hdisj r (List.mem_range.mpr hr_lt) r hm rfl
  have hS_not_gpost : S ∉ (g :: post).map AffineFrontExtraction.Gate.id := by
    have ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd_ids
    exact fun hm => hdisj S hS_in_pre_ids S (by simpa using hm) rfl
  have hS_ne_g : S ≠ g.id := fun eq => hS_not_gpost (eq ▸ .head _)
  have hS_not_post : S ∉ post.map AffineFrontExtraction.Gate.id := fun hm => hS_not_gpost (.tail _ hm)
  have hS_not_mid : S ∉ mid.map AffineFrontExtraction.Gate.id := fun hm =>
    hS_not_post (by rw [hpost_split]; simp [hm])
  have hS_ne_q : S ≠ q.id := fun eq => hS_not_post (by rw [hpost_split]; simp [eq])
  have hS_not_tail : S ∉ tail.map AffineFrontExtraction.Gate.id := fun hm =>
    hS_not_post (by rw [hpost_split]; simp [hm])
  have hnd_post : (mid.map AffineFrontExtraction.Gate.id ++ q.id :: tail.map AffineFrontExtraction.Gate.id).Nodup := by
    have h1 := (List.nodup_cons.mp (List.nodup_append.mp hnd_ids).2.1).2
    simpa [hpost_split, List.map_append, List.map_cons] using h1
  have hqid_not_pre : q.id ∉ pre.map AffineFrontExtraction.Gate.id := by
    have ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd_ids
    exact fun hm => hdisj q.id hm q.id (by rw [hpost_split]; simp) rfl
  have hqid_ne_g : q.id ≠ g.id := fun eq => hgid_not_post (by rw [hpost_split]; simp [eq])
  have hqid_not_mid : q.id ∉ mid.map AffineFrontExtraction.Gate.id := by
    have ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd_post
    exact fun hm => hdisj q.id hm q.id (.head _) rfl
  have hqid_not_tail : q.id ∉ tail.map AffineFrontExtraction.Gate.id :=
    (List.nodup_cons.mp (List.nodup_append.mp hnd_post).2.1).1
  have hqid_not_range : q.id ∉ List.range w := by
    have ⟨_, _, hdisj⟩ := List.nodup_append.mp hwf.1
    exact fun hm => hdisj q.id hm q.id (List.mem_map_of_mem hq_in_gs) rfl
  have hne_menu : menu ≠ [] := fun h => by rw [h] at h0; cases h0
  -- Case split on whether `fq` is constant or bijective (`b ^^ fSign`)
  by_cases hfq_const : fq false = fq true
  · -- CASE A: `fq` is constant `cq := fq false`!
    let cq := fq false
    have hfq_eq (b : Bool) : fq b = cq := by cases b <;> simp [cq, hfq_const]
    by_cases hq_out : q.id = out
    · -- Subcase A1: `q.id = out`, so every `x` with `eval g = c` has `eval out = cq = outSign`,
      -- injecting `2^(w-1)` inputs into `cat`!
      have hcq_sign : cq = outSign := by
        have h0_out : evalGates w gs (fun _ => false) out = outSign := by
          have := (hspec.2.1 (fun _ => false)).1
          rw [hlex.1.2.2.1 _ h0] at this; exact (List.cons.inj this).1.symm
        have hsat := evalFrom_satisfies gs (List.range w) out hwf.1 hwf.2
          (fun v => if h : v < w then (fun _ : Fin w => false) ⟨v, h⟩ else false) q hq_in_gs
        change evalGates w gs (fun _ => false) q.id =
          q.op (evalGates w gs (fun _ => false) q.l) (evalGates w gs (fun _ => false) q.r) at hsat
        rw [hq_out, h0_out] at hsat
        have h1 := hq_eval_eq (evalGates w gs (fun _ => false)) rfl
        rw [h1, hfq_eq] at hsat
        exact hsat.symm
      have hreads_r : gateReads gs r = 1 := by
        have hne_or : out ≠ r := by
          intro eq; rw [← hq_out] at eq; exact hqid_not_range (eq ▸ List.mem_range.mpr hr_lt)
        rw [gateUses_eq_gateReads] at hr_priv
        have hne_or' : outputID e w Fin.val ≠ r := hne_or
        simp only [hne_or', ↓reduceIte, Nat.add_zero] at hr_priv
        exact hr_priv
      have hreads_pre_r : gateReads pre r = 0 := by
        have h1 : gateReads (pre ++ g :: post) r = 1 := by rw [← hsplit_gs]; exact hreads_r
        rw [gateReads_append, gateReads_cons] at h1
        have hg_r : 1 ≤ (if g.l = r then 1 else 0) + (if g.r = r then 1 else 0) := by
          rcases hside with ⟨hgl, _⟩ | ⟨hgr, _⟩
          · simp [hgl]
          · simp [hgr]
        omega
      let rFin : Fin w := ⟨r, hr_lt⟩
      let flipAt (x : Assignment w) : Assignment w := fun i => if i = rFin then !x i else x i
      have hS_same (x : Assignment w) : evalGates w gs (flipAt x) S = evalGates w gs x S := by
        unfold evalGates
        rw [hsplit_gs, evalFrom_append, evalFrom_append, evalFrom_not_mem (g :: post) _ hS_not_gpost,
          evalFrom_not_mem (g :: post) _ hS_not_gpost]
        apply evalFrom_indep_of_unread pre _ _ r hreads_pre_r
        · intro v hv
          by_cases hlt : v < w
          · have hne : (⟨v, hlt⟩ : Fin w) ≠ rFin := fun eq => hv (congrArg Fin.val eq)
            simp [hlt, flipAt, hne]
          · simp [hlt]
        · omega
      have hg_flip (x : Assignment w) : evalGates w gs (flipAt x) g.id = !evalGates w gs x g.id := by
        have h1 := evalFrom_satisfies gs (List.range w) out hwf.1 hwf.2
          (fun v => if h : v < w then flipAt x ⟨v, h⟩ else false) g hg_in
        have h2 := evalFrom_satisfies gs (List.range w) out hwf.1 hwf.2
          (fun v => if h : v < w then x ⟨v, h⟩ else false) g hg_in
        change evalGates w gs (flipAt x) g.id =
          g.op (evalGates w gs (flipAt x) g.l) (evalGates w gs (flipAt x) g.r) at h1
        change evalGates w gs x g.id =
          g.op (evalGates w gs x g.l) (evalGates w gs x g.r) at h2
        have hr_val (y : Assignment w) : evalGates w gs y r = y rFin := by
          unfold evalGates; rw [evalFrom_not_mem gs _ hr_not_gs]; simp [hr_lt, rFin]
        rw [h1, h2]
        rcases hside with ⟨hgl, hgr⟩ | ⟨hgr, hgl⟩
        · rw [hgl, hgr, hr_val, hr_val, hS_same x, hxor (flipAt x rFin), hxor (x rFin)]; simp [flipAt]
        · rw [hgl, hgr, hr_val, hr_val, hS_same x, hxor _ (flipAt x rFin), hxor _ (x rFin)]; simp [flipAt]
      let embed1 (y : Assignment (w - 1)) (b : Bool) : Assignment w :=
        fun i => if hlt : i.val < r then y ⟨i.val, by omega⟩
                 else if i.val = r then b else y ⟨i.val - 1, by omega⟩
      let pick (y : Assignment (w - 1)) : Assignment w :=
        if evalGates w gs (embed1 y false) g.id = c then embed1 y false else embed1 y true
      have hpick_mem (y : Assignment (w - 1)) : pick y ∈ cat := by
        have hgc : evalGates w gs (pick y) g.id = c := by
          dsimp [pick]
          split
          next h => exact h
          next h =>
            have hfl : flipAt (embed1 y false) = embed1 y true := by
              funext i; dsimp [flipAt, embed1, rFin]
              by_cases h1 : i.val < r
              · have hne : i ≠ ⟨r, hr_lt⟩ := fun eq => by have := congrArg Fin.val eq; simp at this; omega
                simp [h1, hne]
              · by_cases h2 : i.val = r
                · have heq : i = ⟨r, hr_lt⟩ := Fin.ext h2; simp [heq]
                · have hne : i ≠ ⟨r, hr_lt⟩ := fun eq => h2 (congrArg Fin.val eq); simp [h1, h2, hne]
            have h3 := hg_flip (embed1 y false)
            rw [hfl] at h3
            cases hv : evalGates w gs (embed1 y false) g.id <;> cases hc : c <;>
              simp [hv, hc] at h h3 ⊢
            · exact h3
            · exact h3
        apply hlex.1.2.2.2 (pick y)
        rw [(hspec.2.1 (pick y)).1]
        congr 1
        have hsat := evalFrom_satisfies gs (List.range w) out hwf.1 hwf.2
          (fun v => if h : v < w then pick y ⟨v, h⟩ else false) q hq_in_gs
        change evalGates w gs (pick y) q.id =
          q.op (evalGates w gs (pick y) q.l) (evalGates w gs (pick y) q.r) at hsat
        rw [hq_out] at hsat
        rw [hsat, hq_eval_eq (evalGates w gs (pick y)) hgc, hfq_eq, hcq_sign]
      have hpick_inj : Function.Injective pick := by
        intro y₁ y₂ heq; funext j
        by_cases hlt : j.val < r
        · have hjw : j.val < w := by omega
          have h1 := congrFun heq ⟨j.val, hjw⟩
          have hemb (y : Assignment (w - 1)) (b : Bool) : embed1 y b ⟨j.val, hjw⟩ = y j := by simp [embed1, hlt]
          dsimp [pick] at h1; split at h1 <;> split at h1 <;> simpa [hemb] using h1
        · have hjw : j.val + 1 < w := by omega
          have h1 := congrFun heq ⟨j.val + 1, hjw⟩
          have hnotlt : ¬ j.val + 1 < r := by omega
          have hne : j.val + 1 ≠ r := by omega
          have hemb (y : Assignment (w - 1)) (b : Bool) : embed1 y b ⟨j.val + 1, hjw⟩ = y j := by
            simp [embed1, hnotlt, hne]
          dsimp [pick] at h1; split at h1 <;> split at h1 <;> simpa [hemb] using h1
      let all := (List.finRange (2 ^ (w - 1))).map (fun idx => pick (indexAssignment (w - 1) idx))
      have hnd : all.Nodup := List.Pairwise.map _ (fun a b hne heq => hne (by
        have := congrArg assignmentIndex (hpick_inj heq); simpa [assignmentIndex_indexAssignment] using this))
        (List.nodup_finRange _)
      have hle : 2 ^ (w - 1) ≤ cat.length := by
        simpa [all] using hnd.length_le_of_subset (fun x hx => by
          obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hx; exact hpick_mem _)
      have hlog := (Nat.le_log2 (by have := Nat.two_pow_pos (w - 1); omega)).mpr hle
      omega
    · -- Subcase A2: `q.id ≠ out`, so `q` has `≥ 1` reader in `tail`; delete `q`,
      -- constant-fold `q.id ↦ cq` via `compileGateList_fixed`, and combine `(g == c) && (out == outSign)`
      -- for size `≤ gates e - 1`!
      have hq_tr : 0 < gateUses gs out q.id := by
        have hmem : gateUses gs out q.id ∈ internalUses e := by
          rw [hspec.2.2.2]; exact List.mem_map_of_mem hq_in_gs
        exact hlex.1.2.1 _ hmem
      have hreads_q_premid : gateReads (pre ++ g :: mid) q.id = 0 := by
        have hready1 : Ready (List.range w) ((pre ++ g :: mid) ++ q :: tail) out := by
          rw [show (pre ++ g :: mid) ++ q :: tail = pre ++ g :: post by rw [hpost_split]; simp [List.append_assoc]]
          exact hready_orig
        obtain ⟨h1, _⟩ := ready_split hready1
        have hq_not_pm : q.id ∉ (pre ++ g :: mid).map AffineFrontExtraction.Gate.id := by
          simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]
          rintro (h | h | h)
          · exact hqid_not_pre h
          · exact hqid_ne_g h
          · exact hqid_not_mid h
        have hg_in_pm : g.id ∈ seenAfter (List.range w) (pre ++ g :: mid) :=
          (mem_seenAfter ..).mpr (.inr (by simp))
        exact gateReads_zero_of_not_seen (h1 g.id hg_in_pm) hqid_not_range hq_not_pm
      have hq_self : q.l ≠ q.id ∧ q.r ≠ q.id := by
        have hready1 : Ready (List.range w) ((pre ++ g :: mid) ++ q :: tail) out := by
          rw [show (pre ++ g :: mid) ++ q :: tail = pre ++ g :: post by rw [hpost_split]; simp [List.append_assoc]]
          exact hready_orig
        obtain ⟨_, hqt⟩ := ready_split hready1
        have hq_not_s : q.id ∉ seenAfter (List.range w) (pre ++ g :: mid) := by
          intro hm; rcases (mem_seenAfter ..).mp hm with h | h
          · exact hqid_not_range h
          · simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at h
            rcases h with h | h | h
            · exact hqid_not_pre h
            · exact hqid_ne_g h
            · exact hqid_not_mid h
        exact ⟨fun eq => hq_not_s (eq ▸ hqt.1), fun eq => hq_not_s (eq ▸ hqt.2.1)⟩
      have hreads_q_tail : 1 ≤ gateReads tail q.id := by
        have h1 : 1 ≤ gateReads gs q.id := by
          rw [gateUses_eq_gateReads] at hq_tr
          simp only [Ne.symm hq_out, ↓reduceIte, Nat.add_zero] at hq_tr
          exact hq_tr
        have hgs_eq : gs = (pre ++ g :: mid) ++ q :: tail := by
          rw [hsplit_gs, hpost_split]; simp [List.append_assoc]
        rw [hgs_eq, gateReads_append, gateReads_cons, hreads_q_premid] at h1
        simp only [hq_self.1, hq_self.2, ↓reduceIte, Nat.zero_add] at h1
        omega
      have hcnt_tail : 1 ≤ tail.countP (fun h => decide (h.l = q.id ∨ h.r = q.id)) :=
        Nat.le_trans hreads_q_tail (gateReads_le_countP_reads (fun h hh =>
          (essential_ordered e hess h (by rw [hsplit, hpost_split]; simp [hh])).2.1) q.id)
      let gs' := pre ++ g :: mid ++ tail
      let env0 : Nat → Literal w := fun v =>
        if h : v < w then .wire ⟨v, h⟩ false
        else if v = q.id then .fixed cq
        else .fixed false
      have hqid_not_gs' : q.id ∉ gs'.map AffineFrontExtraction.Gate.id := by
        simp only [gs', List.map_append, List.map_cons, List.mem_append, List.mem_cons]
        rintro ((h | h | h) | h)
        · exact hqid_not_pre h
        · exact hqid_ne_g h
        · exact hqid_not_mid h
        · exact hqid_not_tail h
      have hqid_lit : ∃ b, env0 q.id = .fixed b := by
        have hge : ¬ q.id < w := fun h => hqid_not_range (List.mem_range.mpr h)
        exact ⟨cq, by simp [env0, hge]⟩
      obtain ⟨net, hnet_sz, hnet_ev⟩ := compileGateList_fixed gs' [g.id, out] env0 [q.id]
        (fun v hv => (List.mem_singleton.mp hv) ▸ hqid_not_gs')
        (fun v hv => (List.mem_singleton.mp hv) ▸ hqid_lit)
      have hcnt_gs' : 1 ≤ gs'.countP (fun h => decide (h.l ∈ [q.id] ∨ h.r ∈ [q.id])) := by
        simp only [gs', List.countP_append, List.countP_cons, List.mem_singleton]
        omega
      have hlen_gs' : gs'.length + 1 = gates e := by
        rw [← hlen_gs, hsplit_gs, hpost_split]; simp [gs']; omega
      obtain ⟨net', hnet'_sz, hnet'_ev⟩ := net_combine2 net (fun a b => (a == c) && (b == outSign))
        (fun x => by simp [hnet_ev x])
      have hnet'_eval_iff (x : Assignment w) :
          net'.eval x = [true] ↔ evalGates w gs x g.id = c ∧ evalGates w gs x out = outSign := by
        rw [hnet'_ev x, hnet_ev x]
        simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
          List.cons.injEq, and_true, Bool.and_eq_true, beq_iff_eq]
        let eRaw : Nat → Bool := fun v => if h : v < w then x ⟨v, h⟩ else false
        let eLit : Nat → Bool := fun v => (env0 v).value x
        have hpm_eq : ∀ v, v ≠ q.id → evalFrom (pre ++ g :: mid) eLit v = evalFrom (pre ++ g :: mid) eRaw v := by
          apply evalFrom_indep_of_unread (pre ++ g :: mid) eLit eRaw q.id hreads_q_premid
          intro v hv
          by_cases hlt : v < w
          · simp [eLit, eRaw, env0, hlt, Literal.value]
          · simp [eLit, eRaw, env0, hlt, hv, Literal.value]
        have hg_eq : evalFrom gs' eLit g.id = evalGates w gs x g.id := by
          have h1 : gs' = (pre ++ g :: mid) ++ tail := rfl
          have h2 : gs = (pre ++ g :: mid) ++ q :: tail := by rw [hsplit_gs, hpost_split]; simp [List.append_assoc]
          have hgn_tail : g.id ∉ tail.map AffineFrontExtraction.Gate.id := fun hm =>
            hgid_not_post (by rw [hpost_split]; simp [hm])
          have hgn_qtail : g.id ∉ (q :: tail).map AffineFrontExtraction.Gate.id := by
            intro hm; rcases List.mem_cons.mp hm with heq | ht
            · exact hqid_ne_g heq.symm
            · exact hgn_tail ht
          unfold evalGates; rw [h1, h2, evalFrom_append (pre ++ g :: mid) tail,
            evalFrom_append (pre ++ g :: mid) (q :: tail),
            evalFrom_not_mem tail _ hgn_tail, evalFrom_not_mem (q :: tail) _ hgn_qtail]
          exact hpm_eq g.id (Ne.symm hqid_ne_g)
        rw [hg_eq]
        have hout_of (hgc : evalGates w gs x g.id = c) :
            evalFrom gs' eLit out = evalGates w gs x out := by
          have hready1 : Ready (List.range w) ((pre ++ g :: mid) ++ q :: tail) out := by
            rw [show (pre ++ g :: mid) ++ q :: tail = pre ++ g :: post by rw [hpost_split]; simp [List.append_assoc]]
            exact hready_orig
          obtain ⟨_, hqt⟩ := ready_split hready1
          have h1 : gs' = (pre ++ g :: mid) ++ tail := rfl
          have h2 : gs = (pre ++ g :: mid) ++ q :: tail := by rw [hsplit_gs, hpost_split]; simp [List.append_assoc]
          unfold evalGates; rw [h1, h2, evalFrom_append (pre ++ g :: mid) tail,
            evalFrom_append (pre ++ g :: mid) (q :: tail)]
          refine (evalFrom_congr tail out (q.id :: seenAfter (List.range w) (pre ++ g :: mid)) hqt.2.2 _ _ ?_).1
          intro v hv
          rcases List.mem_cons.mp hv with rfl | hs
          · have hq_not_pm : q.id ∉ (pre ++ g :: mid).map AffineFrontExtraction.Gate.id := by
              simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]
              rintro (h | h | h)
              · exact hqid_not_pre h
              · exact hqid_ne_g h
              · exact hqid_not_mid h
            rw [evalFrom_not_mem (pre ++ g :: mid) eLit hq_not_pm]
            have hge : ¬ q.id < w := fun h => hqid_not_range (List.mem_range.mpr h)
            simp only [eLit, env0, hge, ↓reduceDIte, ↓reduceIte, Literal.value]
            have hpm_g : evalFrom (pre ++ g :: mid) eRaw g.id = c := by
              rw [← hgc]; unfold evalGates; rw [h2, evalFrom_append (pre ++ g :: mid) (q :: tail)]
              have hgn_qtail : g.id ∉ (q :: tail).map AffineFrontExtraction.Gate.id := by
                intro hm; rcases List.mem_cons.mp hm with heq | ht
                · exact hqid_ne_g heq.symm
                · exact hgid_not_post (by rw [hpost_split]; simp [ht])
              rw [evalFrom_not_mem (q :: tail) _ hgn_qtail]
            rw [hq_eval_eq (evalFrom (pre ++ g :: mid) eRaw) hpm_g, hfq_eq]
          · have hne : v ≠ q.id := by
              intro eq; subst eq
              rcases (mem_seenAfter ..).mp hs with h | h
              · exact hqid_not_range h
              · simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at h
                rcases h with h | h | h
                · exact hqid_not_pre h
                · exact hqid_ne_g h
                · exact hqid_not_mid h
            simp only [hne, ↓reduceIte]
            exact hpm_eq v hne
        exact ⟨fun ⟨hgc, ho⟩ => ⟨hgc, (hout_of hgc).symm.trans ho⟩,
               fun ⟨hgc, ho⟩ => ⟨hgc, (hout_of hgc).trans ho⟩⟩
      have hge_min := net_size_ge_of_lexMin hlex hne_menu (by omega) net' (fun bs => bs = [true])
        (fun x => by simp [hnet'_ev x])
        (fun x hx => (hnet'_eval_iff x).mpr ⟨hg_const x hx, by
          have := (hspec.2.1 x).1; rw [hlex.1.2.2.1 x hx] at this; exact (List.cons.inj this).1.symm⟩)
        (fun x hx => hlex.1.2.2.2 x (by rw [(hspec.2.1 x).1, ((hnet'_eval_iff x).mp hx).2]))
      omega
  · -- CASE B: `fq false ≠ fq true`, so `∀ b, fq b = b ^^ fSign`!
    let fSign := fq false
    have hfq_eq (b : Bool) : fq b = (b ^^ fSign) := by
      cases b with
      | false => simp [fSign]
      | true =>
        cases h0f : fq false <;> cases h1f : fq true
        · exact False.elim (hfq_const (h0f.trans h1f.symm))
        · simp [fSign, h0f]
        · simp [fSign, h0f]
        · exact False.elim (hfq_const (h0f.trans h1f.symm))
    -- Split `pre = pre₁ ++ sGate :: pre₂` around `sGate` (where `sGate.id = S`)
    obtain ⟨pre₁, pre₂, hpre_split⟩ := split_at_mem hsGate_in
    let flipS : Bool := c ^^ g.op false false
    let u' : Nat := if u = S then r else u
    let flipQ : Bool := if u = S then flipS ^^ fSign else fSign
    let pre₂' := pre₂.map (substGate S r flipS)
    let mid' := mid.map (substGate S r flipS)
    let tail₁ := tail.map (substGate S r flipS)
    let tail₂ := tail₁.map (substGate q.id u' flipQ)
    let out₂ : Nat := if out = q.id then u' else out
    let outSign' : Bool := outSign ^^ (if out = q.id then flipQ else false)
    let gGuard : AffineFrontExtraction.Gate :=
      ⟨q.id, fun a b => (a == c) && (b == outSign'), g.id, out₂⟩
    let prefixNew := pre₁ ++ sGate :: pre₂' ++ g :: mid' ++ tail₂
    let newGs := prefixNew ++ [gGuard]
    -- Basic nodup / distinctness facts for `pre₁, sGate, pre₂, g, mid, q, tail`
    have hnd_pre : (pre₁.map AffineFrontExtraction.Gate.id ++ S :: pre₂.map AffineFrontExtraction.Gate.id).Nodup := by
      have h1 := (List.nodup_append.mp hnd_ids).1
      simpa [hpre_split, hsGate_id, List.map_append, List.map_cons] using h1
    have hS_not_pre₁ : S ∉ pre₁.map AffineFrontExtraction.Gate.id := by
      have ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd_pre
      exact fun hm => hdisj S hm S (.head _) rfl
    have hS_not_pre₂ : S ∉ pre₂.map AffineFrontExtraction.Gate.id :=
      (List.nodup_cons.mp (List.nodup_append.mp hnd_pre).2.1).1
    have hr_not_pre₂ : r ∉ pre₂.map AffineFrontExtraction.Gate.id := fun hm =>
      hr_not_gs (by rw [hsplit_gs, hpre_split]; simp [hm])
    have hr_not_mid : r ∉ mid.map AffineFrontExtraction.Gate.id := fun hm =>
      hr_not_gs (by rw [hsplit_gs, hpost_split]; simp [hm])
    have hr_not_tail : r ∉ tail.map AffineFrontExtraction.Gate.id := fun hm =>
      hr_not_gs (by rw [hsplit_gs, hpost_split]; simp [hm])
    -- Readiness splits
    have hready_full : Ready (List.range w) ((pre₁ ++ [sGate]) ++ pre₂ ++ g :: mid ++ q :: tail) out := by
      have heq : (pre₁ ++ [sGate]) ++ pre₂ ++ g :: mid ++ q :: tail = pre ++ g :: post := by
        rw [hpre_split, hpost_split]; simp [List.append_assoc]
      rw [heq]; exact hready_orig
    have hready_split1 : Ready (List.range w) ((pre₁ ++ [sGate]) ++ (pre₂ ++ g :: mid ++ q :: tail)) out := by
      simpa [List.append_assoc] using hready_full
    obtain ⟨hready_p1s, hready_after_s⟩ := ready_split hready_split1
    have hready_p2_split : Ready (seenAfter (List.range w) (pre₁ ++ [sGate])) (pre₂ ++ (g :: mid ++ q :: tail)) out := by
      simpa [List.append_assoc] using hready_after_s
    obtain ⟨hready_p2, hready_from_g⟩ := ready_split hready_p2_split
    have hseen_pre_eq : seenAfter (seenAfter (List.range w) (pre₁ ++ [sGate])) pre₂ =
        seenAfter (List.range w) pre := by
      have haux : ∀ (s : List Nat) (a b : List AffineFrontExtraction.Gate),
          seenAfter (seenAfter s a) b = seenAfter s (a ++ b) := by
        intro s a b; induction a generalizing s with
        | nil => rfl
        | cons x xs ih => exact ih (x.id :: s)
      rw [haux, hpre_split]; simp [List.append_assoc]
    have hready_mid_split : Ready (g.id :: seenAfter (List.range w) pre) (mid ++ q :: tail) out := by
      rw [← hseen_pre_eq]; exact hready_from_g.2.2
    obtain ⟨hready_mid, hready_qtail⟩ := ready_split hready_mid_split
    have hu_seen_before_q : u ∈ seenAfter (g.id :: seenAfter (List.range w) pre) mid := by
      dsimp [u]; by_cases h : q.l = g.id
      · simp [h]; exact hready_qtail.2.1
      · simp [h]; exact hready_qtail.1
    have hu_not_tail : u ∉ tail.map AffineFrontExtraction.Gate.id := by
      intro hm
      have h1 := (mem_seenAfter ..).mp hu_seen_before_q
      rcases h1 with h1 | h1
      · rcases List.mem_cons.mp h1 with h2 | h2
        · exact hu_ne_g h2
        · rcases (mem_seenAfter ..).mp h2 with h3 | h3
          · have ⟨_, _, hdisj⟩ := List.nodup_append.mp hwf.1
            exact hdisj u h3 u (by rw [hsplit_gs, hpost_split]; simp [hm]) rfl
          · have ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd_ids
            exact hdisj u h3 u (by rw [hpost_split]; simp [hm]) rfl
      · have ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd_post
        exact hdisj u h1 u (.tail _ hm) rfl
    have hu'_not_tail : u' ∉ tail.map AffineFrontExtraction.Gate.id := by
      dsimp [u']; by_cases h : u = S
      · simp [h, hr_not_tail]
      · simp [h, hu_not_tail]
    have hu'_ne_S : u' ≠ S := by
      dsimp [u']; by_cases h : u = S
      · simp [h]; omega
      · simp [h]
    have hu'_ne_q : u' ≠ q.id := by
      dsimp [u']; by_cases h : u = S
      · simp [h]; intro eq; exact hqid_not_range (eq ▸ List.mem_range.mpr hr_lt)
      · simp only [h, ↓reduceIte]
        intro eq
        have hq_seen : q.id ∈ seenAfter (g.id :: seenAfter (List.range w) pre) mid := eq ▸ hu_seen_before_q
        rcases (mem_seenAfter ..).mp hq_seen with h1 | h1
        · rcases List.mem_cons.mp h1 with h2 | h2
          · exact hqid_ne_g h2
          · rcases (mem_seenAfter ..).mp h2 with h3 | h3
            · exact hqid_not_range h3
            · exact hqid_not_pre h3
        · exact hqid_not_mid h1
    have hu'_ne_g : u' ≠ g.id := by
      dsimp [u']; by_cases h : u = S
      · simp [h]; intro eq; exact hgid_not_range (eq ▸ List.mem_range.mpr hr_lt)
      · simp [h, hu_ne_g]
    -- Seen-frontier equalities for `newGs`
    have hseen_app (s : List Nat) (a b : List AffineFrontExtraction.Gate) :
        seenAfter s (a ++ b) = seenAfter (seenAfter s a) b := by
      induction a generalizing s with
      | nil => rfl
      | cons x xs ih => exact ih (x.id :: s)
    have hseen_map_id (s : List Nat) (ls : List AffineFrontExtraction.Gate) (src dst : Nat) (fl : Bool) :
        seenAfter s (ls.map (substGate src dst fl)) = seenAfter s ls := by
      induction ls generalizing s with
      | nil => rfl
      | cons x xs ih => exact ih (x.id :: s)
    -- Prove `WellFormed w newGs q.id`
    have hperm_ids : (gs.map AffineFrontExtraction.Gate.id).Perm (newGs.map AffineFrontExtraction.Gate.id) := by
      have hgs_eq : gs = pre₁ ++ sGate :: pre₂ ++ g :: mid ++ q :: tail := by
        rw [hsplit_gs, hpre_split, hpost_split]; simp [List.append_assoc]
      have hnew_eq : newGs = pre₁ ++ sGate :: pre₂' ++ g :: mid' ++ tail₂ ++ [gGuard] := rfl
      rw [hgs_eq, hnew_eq]
      simp only [List.map_append, List.map_cons, List.map_nil, pre₂', mid', tail₂, tail₁,
        substGate_map_id, gGuard]
      have h1 : (q.id :: tail.map AffineFrontExtraction.Gate.id).Perm
          (tail.map AffineFrontExtraction.Gate.id ++ [q.id]) := (List.perm_append_singleton ..).symm
      have h2 := List.Perm.append_left
        (pre₁.map AffineFrontExtraction.Gate.id ++ sGate.id :: pre₂.map AffineFrontExtraction.Gate.id ++
          g.id :: mid.map AffineFrontExtraction.Gate.id) h1
      simpa [List.append_assoc] using h2
    have hwf_new : WellFormed w newGs q.id := by
      constructor
      · exact (List.Perm.append_left (List.range w) hperm_ids).nodup_iff.mp hwf.1
      · have hnew_split : newGs = (pre₁ ++ [sGate]) ++ (pre₂' ++ ([g] ++ (mid' ++ (tail₂ ++ [gGuard])))) := by
          simp [newGs, prefixNew, List.append_assoc]
        rw [hnew_split]
        apply ready_join hready_p1s
        let s1 := seenAfter (List.range w) (pre₁ ++ [sGate])
        have hr_s1 : r ∈ s1 := (mem_seenAfter ..).mpr (.inl (List.mem_range.mpr hr_lt))
        have hS_s1 : S ∈ s1 := (mem_seenAfter ..).mpr (.inr (by simp [hsGate_id]))
        have hp2'_r : Ready s1 pre₂' r := by
          have hr_orig_p2 : Ready s1 pre₂ r := hready_p2 r ((mem_seenAfter ..).mpr (.inl hr_s1))
          have h1 := substGate_ready (src := S) (flip := flipS) hr_orig_p2 hr_s1 (fun v hv _ => hv)
          simpa [show ¬ r = S by omega] using h1
        apply ready_join (ready_all_seenAfter hp2'_r)
        have hs2_eq : seenAfter s1 pre₂' = seenAfter (List.range w) pre := by
          dsimp [s1, pre₂']; rw [hseen_map_id, hseen_pre_eq]
        rw [hs2_eq]
        have hg_ready : Ready (seenAfter (List.range w) pre) [g] g.id :=
          ⟨hready_gpost.1, hready_gpost.2.1, .head _⟩
        apply ready_join (ready_all_seenAfter hg_ready)
        change Ready (g.id :: seenAfter (List.range w) pre) (mid' ++ (tail₂ ++ [gGuard])) q.id
        let s3 := g.id :: seenAfter (List.range w) pre
        have hr_s3 : r ∈ s3 := .tail _ ((mem_seenAfter ..).mpr (.inl (List.mem_range.mpr hr_lt)))
        have hmid'_r : Ready s3 mid' r := by
          have hr_orig_m : Ready s3 mid r := hready_mid r ((mem_seenAfter ..).mpr (.inl hr_s3))
          have h1 := substGate_ready (src := S) (flip := flipS) hr_orig_m hr_s3 (fun v hv _ => hv)
          simpa [show ¬ r = S by omega] using h1
        apply ready_join (ready_all_seenAfter hmid'_r)
        have hs4_eq : seenAfter s3 mid' = seenAfter s3 mid := hseen_map_id s3 mid S r flipS
        rw [hs4_eq]
        let s4 := seenAfter s3 mid
        have hr_s4 : r ∈ s4 := (mem_seenAfter ..).mpr (.inl hr_s3)
        have hu'_s4 : u' ∈ s4 := by
          dsimp [u']; by_cases h : u = S
          · simp [h, hr_s4]
          · simp [h]; exact hu_seen_before_q
        have htail1_r : Ready (q.id :: s4) tail₁ out := by
          have h1 := substGate_ready (src := S) (dst := r) (flip := flipS) hready_qtail.2.2 (.tail _ hr_s4) (fun v hv _ => hv)
          simpa [tail₁, hout_ne_S] using h1
        have htail2_r : Ready s4 tail₂ out₂ := by
          have h1 := substGate_ready (src := q.id) (dst := u') (flip := flipQ) htail1_r hu'_s4
            (fun v hv hne => (List.mem_cons.mp hv).resolve_left hne)
          simpa [tail₂, out₂] using h1
        apply ready_join (ready_all_seenAfter htail2_r)
        have hg_s5 : g.id ∈ seenAfter s4 tail₂ :=
          (mem_seenAfter ..).mpr (.inl ((mem_seenAfter ..).mpr (.inl (.head _))))
        exact ⟨hg_s5, mem_seenAfter_of_ready htail2_r, .head _⟩
    let cNew := compileGates w newGs q.id hwf_new
    have hcNew_spec := compileGates_spec w newGs q.id hwf_new
    have hcNew_gates : gates cNew = gates e := by
      rw [hcNew_spec.1, ← hlen_gs]
      have := hperm_ids.length_eq
      simpa using this.symm
    -- Semantic equivalence of `newGs` and `gs` whenever `eval g = c`
    have hr_eval_from (ls : List AffineFrontExtraction.Gate) (hrn : r ∉ ls.map AffineFrontExtraction.Gate.id)
        (x : Assignment w) :
        evalFrom ls (fun v => if h : v < w then x ⟨v, h⟩ else false) r = x ⟨r, hr_lt⟩ := by
      rw [evalFrom_not_mem ls _ hrn]; simp [hr_lt]
    have hprefix_agree (x : Assignment w) (hgc : evalGates w gs x g.id = c) :
        let env0 : Nat → Bool := fun v => if h : v < w then x ⟨v, h⟩ else false
        evalFrom prefixNew env0 out₂ = (evalGates w gs x out ^^ (if out = q.id then flipQ else false)) ∧
        evalFrom prefixNew env0 g.id = c ∧
        (∀ h ∈ pre₁ ++ sGate :: pre₂, evalFrom prefixNew env0 h.id = evalGates w gs x h.id) ∧
        (∀ h ∈ mid, evalFrom prefixNew env0 h.id = evalGates w gs x h.id) ∧
        (∀ h ∈ tail, evalFrom prefixNew env0 h.id = evalGates w gs x h.id) := by
      intro env0
      have hgs_eq : gs = (pre₁ ++ [sGate]) ++ pre₂ ++ g :: mid ++ q :: tail := by
        rw [hsplit_gs, hpre_split, hpost_split]; simp [List.append_assoc]
      let e1 := evalFrom (pre₁ ++ [sGate]) env0
      let e2_old := evalFrom pre₂ e1
      let e2_new := evalFrom pre₂' e1
      have hS_val_eq : e1 S = (e1 r ^^ flipS) := by
        have hS_e1 : e1 S = evalGates w gs x S := by
          unfold evalGates; rw [hgs_eq, show (pre₁ ++ [sGate]) ++ pre₂ ++ g :: mid ++ q :: tail =
            (pre₁ ++ [sGate]) ++ (pre₂ ++ g :: mid ++ q :: tail) by simp [List.append_assoc], evalFrom_append]
          have hnot : S ∉ (pre₂ ++ g :: mid ++ q :: tail).map AffineFrontExtraction.Gate.id := by
            simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]
            rintro ((h | h | h) | (h | h))
            · exact hS_not_pre₂ h
            · exact hS_ne_g h
            · exact hS_not_mid h
            · exact hS_ne_q h
            · exact hS_not_tail h
          rw [evalFrom_not_mem _ _ hnot]
        have hr_e1 : e1 r = evalGates w gs x r := by
          have hr_not_p1 : r ∉ (pre₁ ++ [sGate]).map AffineFrontExtraction.Gate.id := by
            intro hm
            apply hr_not_gs
            rw [hsplit_gs, hpre_split]
            simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
              List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
            rcases hm with h1 | h2
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr (Or.inl h2))
          unfold evalGates; dsimp only [e1]
          rw [evalFrom_not_mem gs _ hr_not_gs, evalFrom_not_mem (pre₁ ++ [sGate]) _ hr_not_p1]
        have hsat := evalFrom_satisfies gs (List.range w) out hwf.1 hwf.2 env0 g hg_in
        change evalGates w gs x g.id = g.op (evalGates w gs x g.l) (evalGates w gs x g.r) at hsat
        rw [hgc] at hsat
        rw [hS_e1, hr_e1]
        rcases hside with ⟨hgl, hgr⟩ | ⟨hgr, hgl⟩
        · rw [hgl, hgr, hxor (evalGates w gs x r) (evalGates w gs x S)] at hsat
          dsimp only [flipS]
          cases hr_b : evalGates w gs x r <;> cases hS_b : evalGates w gs x S <;>
            cases h0_b : g.op false false <;> cases hc_b : c <;> simp [hr_b, hS_b, h0_b, hc_b] at hsat ⊢
        · rw [hgl, hgr, hxor (evalGates w gs x S) (evalGates w gs x r)] at hsat
          dsimp only [flipS]
          cases hr_b : evalGates w gs x r <;> cases hS_b : evalGates w gs x S <;>
            cases h0_b : g.op false false <;> cases hc_b : c <;> simp [hr_b, hS_b, h0_b, hc_b] at hsat ⊢
      -- Step 1: `pre₂'` vs `pre₂`
      let s1 := seenAfter (List.range w) (pre₁ ++ [sGate])
      have hp2_sub := substGate_evalFrom (src := S) (dst := r) (flip := flipS)
        (hready_p2 r ((mem_seenAfter ..).mpr (.inl ((mem_seenAfter ..).mpr (.inl (List.mem_range.mpr hr_lt))))))
        hS_not_pre₂ hr_not_pre₂ e1 e1 hS_val_eq (fun _ _ _ => rfl)
      have he2_agree : ∀ v ∈ seenAfter (List.range w) pre, v ≠ S → e2_old v = e2_new v := by
        intro v hv hne
        rw [← hseen_pre_eq] at hv
        rcases (mem_seenAfter ..).mp hv with hs | hp2
        · by_cases hvp : v ∈ pre₂.map AffineFrontExtraction.Gate.id
          · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hvp; exact (hp2_sub.2 h hh).symm
          · have hvp' : v ∉ pre₂'.map AffineFrontExtraction.Gate.id := by rwa [substGate_map_id]
            dsimp [e2_old, e2_new]; rw [evalFrom_not_mem pre₂ _ hvp, evalFrom_not_mem pre₂' _ hvp']
        · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hp2; exact (hp2_sub.2 h hh).symm
      have he2_S : e2_old S = e1 S ∧ e2_new S = e1 S := by
        have hnot' : S ∉ pre₂'.map AffineFrontExtraction.Gate.id := by rwa [substGate_map_id]
        exact ⟨evalFrom_not_mem pre₂ _ hS_not_pre₂, evalFrom_not_mem pre₂' _ hnot'⟩
      have he2_r : e2_old r = e1 r ∧ e2_new r = e1 r := by
        have hnot' : r ∉ pre₂'.map AffineFrontExtraction.Gate.id := by rwa [substGate_map_id]
        exact ⟨evalFrom_not_mem pre₂ _ hr_not_pre₂, evalFrom_not_mem pre₂' _ hnot'⟩
      have he2_g_val : g.op (e2_new g.l) (e2_new g.r) = g.op (e2_old g.l) (e2_old g.r) := by
        rcases hside with ⟨hgl, hgr⟩ | ⟨hgr, hgl⟩
        · rw [hgl, hgr, he2_r.1, he2_r.2, he2_S.1, he2_S.2]
        · rw [hgl, hgr, he2_r.1, he2_r.2, he2_S.1, he2_S.2]
      have hg_old_eq_c : g.op (e2_old g.l) (e2_old g.r) = c := by
        rw [← hgc]; unfold evalGates; rw [hsplit_gs, evalFrom_append, evalFrom_head g post _ hgid_not_post]
        have heq_pre : evalFrom pre env0 = e2_old := by
          dsimp [e2_old, e1]; rw [hpre_split, show pre₁ ++ sGate :: pre₂ = (pre₁ ++ [sGate]) ++ pre₂ by simp [List.append_assoc],
            evalFrom_append]
        rw [heq_pre]
      let e3_old := evalFrom [g] e2_old
      let e3_new := evalFrom [g] e2_new
      have he3_S : e3_old S = (e3_new r ^^ flipS) := by
        dsimp [e3_old, e3_new, evalFrom]
        have hr_ne_g : r ≠ g.id := fun eq => hgid_not_range (eq ▸ List.mem_range.mpr hr_lt)
        simp only [hS_ne_g, hr_ne_g, ↓reduceIte, he2_S.1, he2_r.2]
        exact hS_val_eq
      have he3_agree : ∀ v ∈ g.id :: seenAfter (List.range w) pre, v ≠ S → e3_old v = e3_new v := by
        intro v hv hne
        dsimp [e3_old, e3_new, evalFrom]
        rcases List.mem_cons.mp hv with rfl | hsp
        · simp [he2_g_val]
        · by_cases eq : v = g.id
          · simp [eq, he2_g_val]
          · simp [eq, he2_agree v hsp hne]
      -- Step 2: `mid'` vs `mid`
      let s3 := g.id :: seenAfter (List.range w) pre
      have hmid_sub := substGate_evalFrom (src := S) (dst := r) (flip := flipS)
        (hready_mid r ((mem_seenAfter ..).mpr (.inl (.tail _ ((mem_seenAfter ..).mpr (.inl (List.mem_range.mpr hr_lt)))))))
        hS_not_mid hr_not_mid e3_old e3_new he3_S he3_agree
      let e4_old := evalFrom mid e3_old
      let e4_new := evalFrom mid' e3_new
      have he4_agree : ∀ v ∈ seenAfter s3 mid, v ≠ S → e4_old v = e4_new v := by
        intro v hv hne
        rcases (mem_seenAfter ..).mp hv with hs | hm
        · by_cases hvm : v ∈ mid.map AffineFrontExtraction.Gate.id
          · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hvm; exact (hmid_sub.2 h hh).symm
          · have hvm' : v ∉ mid'.map AffineFrontExtraction.Gate.id := by rwa [substGate_map_id]
            dsimp [e4_old, e4_new]; rw [evalFrom_not_mem mid _ hvm, evalFrom_not_mem mid' _ hvm']
            exact he3_agree v hs hne
        · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hm; exact (hmid_sub.2 h hh).symm
      have he4_S : e4_old S = (e4_new r ^^ flipS) := by
        have hr_not_m' : r ∉ mid'.map AffineFrontExtraction.Gate.id := by rwa [substGate_map_id]
        dsimp [e4_old, e4_new]; rw [evalFrom_not_mem mid _ hS_not_mid, evalFrom_not_mem mid' _ hr_not_m']
        exact he3_S
      have he4_g : e4_old g.id = c ∧ e4_new g.id = c := by
        have hg_not_m : g.id ∉ mid.map AffineFrontExtraction.Gate.id := fun hm =>
          hgid_not_post (by rw [hpost_split]; simp [hm])
        have hg_not_m' : g.id ∉ mid'.map AffineFrontExtraction.Gate.id := by rwa [substGate_map_id]
        have h1 : e3_old g.id = c := by dsimp [e3_old, evalFrom]; simp [hg_old_eq_c]
        have h2 : e3_new g.id = c := by dsimp [e3_new, evalFrom]; simp [he2_g_val, hg_old_eq_c]
        exact ⟨by dsimp [e4_old]; rw [evalFrom_not_mem mid _ hg_not_m, h1],
               by dsimp [e4_new]; rw [evalFrom_not_mem mid' _ hg_not_m', h2]⟩
      -- Step 3: `tail` → `tail₁` → `tail₂`
      let e5_old := evalFrom [q] e4_old
      have hq_val_eq : e5_old q.id = (e4_new u' ^^ flipQ) := by
        dsimp [e5_old, evalFrom]; simp only [↓reduceIte]
        rw [hq_eval_eq e4_old he4_g.1, hfq_eq]
        dsimp [u', flipQ]
        by_cases huS : u = S
        · simp only [huS, ↓reduceIte, he4_S]; cases e4_new r <;> cases flipS <;> cases fSign <;> rfl
        · simp only [huS, ↓reduceIte, he4_agree u hu_seen_before_q huS]
      -- Intermediate env `e5_mid`: same as `e4_new` except `q.id ↦ e5_old q.id`
      let e5_mid : Nat → Bool := fun v => if v = q.id then e5_old q.id else e4_new v
      have htail1_sub := substGate_evalFrom (src := S) (dst := r) (flip := flipS)
        hready_qtail.2.2 hS_not_tail hr_not_tail e5_old e5_mid
        (by
          have hr_ne_q : r ≠ q.id := fun eq => hqid_not_range (eq ▸ List.mem_range.mpr hr_lt)
          simp only [e5_mid, hr_ne_q, ↓reduceIte]
          dsimp [e5_old, evalFrom]; simp only [hS_ne_q, ↓reduceIte]; exact he4_S)
        (fun v hv hneS => by
          rcases List.mem_cons.mp hv with rfl | hsm
          · simp [e5_mid]
          · by_cases hqeq : v = q.id
            · simp [e5_mid, hqeq]
            · simp only [e5_mid, hqeq, ↓reduceIte]
              dsimp [e5_old, evalFrom]; simp only [hqeq, ↓reduceIte]
              exact he4_agree v hsm hneS)
      have htail1_r : Ready (q.id :: seenAfter s3 mid) tail₁ out := by
        have h1 := substGate_ready (src := S) (dst := r) (flip := flipS) hready_qtail.2.2
          (.tail _ ((mem_seenAfter ..).mpr (.inl (.tail _ ((mem_seenAfter ..).mpr (.inl (List.mem_range.mpr hr_lt)))))))
          (fun v hv _ => hv)
        simpa [tail₁, hout_ne_S] using h1
      have htail2_sub := substGate_evalFrom (src := q.id) (dst := u') (flip := flipQ)
        htail1_r (by rwa [substGate_map_id]) (by rwa [substGate_map_id]) e5_mid e4_new
        (by simp [e5_mid, hq_val_eq])
        (fun v _ hneq => by simp [e5_mid, hneq])
      have hpref_eval : evalFrom prefixNew env0 = evalFrom tail₂ e4_new := by
        have hp_eq : prefixNew = ((((pre₁ ++ [sGate]) ++ pre₂') ++ [g]) ++ mid') ++ tail₂ := by
          simp [prefixNew, List.append_assoc]
        rw [hp_eq, evalFrom_append _ tail₂, evalFrom_append _ mid',
          evalFrom_append _ [g], evalFrom_append _ pre₂']
      have hgs_eval : evalGates w gs x = evalFrom tail e5_old := by
        unfold evalGates
        have h1 : gs = (((((pre₁ ++ [sGate]) ++ pre₂) ++ [g]) ++ mid) ++ [q]) ++ tail := by
          rw [hgs_eq]; simp [List.append_assoc]
        rw [h1, evalFrom_append _ tail, evalFrom_append _ [q], evalFrom_append _ mid,
          evalFrom_append _ [g], evalFrom_append _ pre₂]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · -- `out₂`
        rw [hpref_eval, hgs_eval]
        have h1 := htail1_sub.1
        simp only [hout_ne_S, ↓reduceIte, Bool.xor_false] at h1
        have h2 := htail2_sub.1
        change (evalFrom tail₂ e4_new out₂ ^^ (if out = q.id then flipQ else false)) = evalFrom tail₁ e5_mid out at h2
        have h3 := h2.trans h1
        cases hf : (if out = q.id then flipQ else false) <;>
          cases ha : evalFrom tail₂ e4_new out₂ <;>
          cases hb : evalFrom tail e5_old out <;>
          simp [hf, ha, hb] at h3 ⊢
      · -- `g.id`
        rw [hpref_eval]
        have hgn : g.id ∉ tail₂.map AffineFrontExtraction.Gate.id := by
          dsimp [tail₂, tail₁]; rw [substGate_map_id, substGate_map_id]
          exact fun hm => hgid_not_post (by rw [hpost_split]; simp [hm])
        rw [evalFrom_not_mem tail₂ _ hgn, he4_g.2]
      · -- `pre₁ ++ sGate :: pre₂`
        intro h hh
        have hn_tail : h.id ∉ (g :: mid ++ q :: tail).map AffineFrontExtraction.Gate.id := by
          have ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd_ids
          have hh_pre : h ∈ pre := by rw [hpre_split]; exact hh
          exact fun hm => hdisj h.id (List.mem_map_of_mem hh_pre) h.id (by rw [hpost_split]; simpa using hm) rfl
        have hn_tail_new : h.id ∉ (g :: mid' ++ tail₂).map AffineFrontExtraction.Gate.id := by
          simp only [List.map_cons, List.map_append, mid', tail₂, tail₁, substGate_map_id,
            List.mem_cons, List.mem_append]
          rintro ((h1 | h1) | h1)
          · exact hn_tail (h1 ▸ .head _)
          · exact hn_tail (List.mem_cons_of_mem _ (by simp [h1]))
          · exact hn_tail (List.mem_cons_of_mem _ (by simp [h1]))
        have hp_eq : prefixNew = ((pre₁ ++ [sGate]) ++ pre₂') ++ (g :: mid' ++ tail₂) := by
          simp [prefixNew, List.append_assoc]
        have hgs_eq2 : gs = ((pre₁ ++ [sGate]) ++ pre₂) ++ (g :: mid ++ q :: tail) := by
          rw [hgs_eq]; simp [List.append_assoc]
        unfold evalGates
        rw [hp_eq, hgs_eq2,
          evalFrom_append ((pre₁ ++ [sGate]) ++ pre₂') (g :: mid' ++ tail₂),
          evalFrom_append ((pre₁ ++ [sGate]) ++ pre₂) (g :: mid ++ q :: tail),
          evalFrom_not_mem _ _ hn_tail_new, evalFrom_not_mem _ _ hn_tail,
          evalFrom_append (pre₁ ++ [sGate]) pre₂', evalFrom_append (pre₁ ++ [sGate]) pre₂]
        change e2_new h.id = e2_old h.id
        by_cases hS_eq : h.id = S
        · rw [hS_eq, he2_S.1, he2_S.2]
        · exact (he2_agree h.id ((mem_seenAfter ..).mpr (.inr (List.mem_map_of_mem (hpre_split ▸ hh)))) hS_eq).symm
      · -- `mid`
        intro h hh
        have hnot_qt : h.id ∉ (q :: tail).map AffineFrontExtraction.Gate.id := by
          have ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd_post
          exact fun hm => hdisj h.id (List.mem_map_of_mem hh) h.id hm rfl
        have hnot_t2 : h.id ∉ tail₂.map AffineFrontExtraction.Gate.id := by
          dsimp [tail₂, tail₁]; rw [substGate_map_id, substGate_map_id]
          exact fun hm => hnot_qt (.tail _ hm)
        rw [hpref_eval, hgs_eval, evalFrom_not_mem tail₂ _ hnot_t2]
        have hnot_t : h.id ∉ tail.map AffineFrontExtraction.Gate.id := fun hm => hnot_qt (.tail _ hm)
        have hne_q : h.id ≠ q.id := fun eq => hnot_qt (eq ▸ .head _)
        rw [evalFrom_not_mem tail _ hnot_t]
        dsimp [e5_old, evalFrom]; simp only [hne_q, ↓reduceIte]
        exact hmid_sub.2 h hh
      · -- `tail`
        intro h hh
        rw [hpref_eval, hgs_eval]
        exact (htail2_sub.2 (substGate S r flipS h) (List.mem_map_of_mem hh)).trans (htail1_sub.2 h hh)
    -- Unconditional equality `evalFrom prefixNew env0 g.id = evalGates w gs x g.id`
    have hprefix_g_uncond (x : Assignment w) :
        let env0 : Nat → Bool := fun v => if h : v < w then x ⟨v, h⟩ else false
        evalFrom prefixNew env0 g.id = evalGates w gs x g.id := by
      intro env0
      have hgn_mt : g.id ∉ (mid' ++ tail₂).map AffineFrontExtraction.Gate.id := by
        simp only [List.map_append, mid', tail₂, tail₁, substGate_map_id, List.mem_append]
        rintro (hm | hm)
        · exact hgid_not_post (by rw [hpost_split]; simp [hm])
        · exact hgid_not_post (by rw [hpost_split]; simp [hm])
      have hp_eq : prefixNew = ((pre₁ ++ [sGate]) ++ pre₂') ++ g :: (mid' ++ tail₂) := by
        simp [prefixNew, List.append_assoc]
      have hgs_eq2 : gs = ((pre₁ ++ [sGate]) ++ pre₂) ++ g :: post := by
        rw [hsplit_gs, hpre_split]; simp [List.append_assoc]
      unfold evalGates
      rw [hp_eq, hgs_eq2,
        evalFrom_append ((pre₁ ++ [sGate]) ++ pre₂') (g :: (mid' ++ tail₂)),
        evalFrom_append ((pre₁ ++ [sGate]) ++ pre₂) (g :: post),
        evalFrom_head g (mid' ++ tail₂) _ hgn_mt, evalFrom_head g post _ hgid_not_post,
        evalFrom_append (pre₁ ++ [sGate]) pre₂', evalFrom_append (pre₁ ++ [sGate]) pre₂]
      have hS_not_p2' : S ∉ pre₂'.map AffineFrontExtraction.Gate.id := by rwa [substGate_map_id]
      have hr_not_p2' : r ∉ pre₂'.map AffineFrontExtraction.Gate.id := by rwa [substGate_map_id]
      rcases hside with ⟨hgl, hgr⟩ | ⟨hgr, hgl⟩
      · rw [hgl, hgr, evalFrom_not_mem pre₂' _ hr_not_p2', evalFrom_not_mem pre₂ _ hr_not_pre₂,
          evalFrom_not_mem pre₂' _ hS_not_p2', evalFrom_not_mem pre₂ _ hS_not_pre₂]
      · rw [hgl, hgr, evalFrom_not_mem pre₂' _ hr_not_p2', evalFrom_not_mem pre₂ _ hr_not_pre₂,
          evalFrom_not_mem pre₂' _ hS_not_p2', evalFrom_not_mem pre₂ _ hS_not_pre₂]
    -- Exact acceptance equivalence for `newGs`
    have hnew_eval (x : Assignment w) :
        evalGates w newGs x q.id = true ↔
          evalGates w gs x g.id = c ∧ evalGates w gs x out = outSign := by
      let env0 : Nat → Bool := fun v => if h : v < w then x ⟨v, h⟩ else false
      have hval_q : evalGates w newGs x q.id =
          ((evalFrom prefixNew env0 g.id == c) && (evalFrom prefixNew env0 out₂ == outSign')) := by
        unfold evalGates; dsimp [newGs]
        rw [evalFrom_append]; simp [evalFrom, gGuard, env0]
      rw [hval_q, hprefix_g_uncond x, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
      constructor
      · rintro ⟨hgc, ho⟩
        refine ⟨hgc, ?_⟩
        have h1 := (hprefix_agree x hgc).1
        rw [h1] at ho
        dsimp only [outSign'] at ho
        cases hf : (if out = q.id then flipQ else false) <;>
          cases hb : evalGates w gs x out <;> cases hs : outSign <;>
          simp [hf, hb, hs] at ho ⊢
      · rintro ⟨hgc, ho⟩
        refine ⟨hgc, ?_⟩
        rw [(hprefix_agree x hgc).1, ho]
    have hcNew_yes : ∀ x ∈ menu, (cNew.observe x).2 = [true] := by
      intro x hx
      rw [(hcNew_spec.2.2.1 x).1]
      congr 1
      exact (hnew_eval x).mpr ⟨hg_const x hx, by
        have := (hspec.2.1 x).1; rw [hlex.1.2.2.1 x hx] at this; exact (List.cons.inj this).1.symm⟩
    have hcNew_cov : ∀ x, (cNew.observe x).2 = [true] → x ∈ cat := by
      intro x hx
      rw [(hcNew_spec.2.2.1 x).1] at hx
      apply hlex.1.2.2.2 x
      rw [(hspec.2.1 x).1, ((hnew_eval x).mp (List.cons.inj hx).1).2]
    by_cases htr_new : Trimmed cNew
    · have hadm_new : Admissible menu cat cNew true := ⟨hcNew_spec.2.1, htr_new, hcNew_yes, hcNew_cov⟩
      -- Step B1: `varyingCount menu cNew ≤ varyingCount menu e`
      have hvar_le : varyingCount menu cNew ≤ varyingCount menu e := by
        let front := pre ++ g :: mid
        have hfront_eq : front = pre₁ ++ sGate :: pre₂ ++ g :: mid := by
          dsimp [front]; rw [hpre_split]
        have hval_new (x : Assignment w) (hx : x ∈ menu) :
            values cNew x = front.map (fun h => evalGates w gs x h.id) ++
              tail.map (fun h => evalGates w gs x h.id) ++ [true] := by
          rw [(hcNew_spec.2.2.1 x).2]
          have hgc := hg_const x hx
          have hag := hprefix_agree x hgc
          have hq_true : evalGates w newGs x q.id = true :=
            (hnew_eval x).mpr ⟨hgc, by
              have := (hspec.2.1 x).1; rw [hlex.1.2.2.1 x hx] at this; exact (List.cons.inj this).1.symm⟩
          have hpref_not_q (v : Nat) (hne : v ≠ q.id) :
              evalGates w newGs x v = evalFrom prefixNew (fun i => if h : i < w then x ⟨i, h⟩ else false) v := by
            unfold evalGates; dsimp [newGs]; rw [evalFrom_append]; simp [evalFrom, gGuard, hne]
          have hp_eq : newGs.map (fun h => evalGates w newGs x h.id) =
              ((pre₁ ++ sGate :: pre₂') ++ [g] ++ mid' ++ tail₂ ++ [gGuard]).map (fun h => evalGates w newGs x h.id) :=
            congrArg (List.map (fun h => evalGates w newGs x h.id))
              (show newGs = (pre₁ ++ sGate :: pre₂') ++ [g] ++ mid' ++ tail₂ ++ [gGuard] by
                simp [newGs, prefixNew, List.append_assoc])
          have hf_eq : front = (pre₁ ++ sGate :: pre₂) ++ [g] ++ mid := by
            rw [hfront_eq]; simp [List.append_assoc]
          rw [hp_eq, hf_eq]
          simp only [List.map_append, List.map_cons, List.map_nil, pre₂', mid', tail₂, tail₁,
            List.map_map, Function.comp_def, substGate_id, gGuard]
          rw [hq_true]
          have h1a : pre₁.map (fun h => evalGates w newGs x h.id) =
              pre₁.map (fun h => evalGates w gs x h.id) := by
            apply List.map_congr_left; intro h hh
            have hh_p : h ∈ pre₁ ++ sGate :: pre₂ := by simp [hh]
            have hne : h.id ≠ q.id := fun eq => hqid_not_pre (eq ▸ (by rw [hpre_split]; exact List.mem_map_of_mem hh_p))
            rw [hpref_not_q h.id hne]; exact hag.2.2.1 h hh_p
          have h1s : evalGates w newGs x sGate.id = evalGates w gs x sGate.id := by
            have hh_p : sGate ∈ pre₁ ++ sGate :: pre₂ := by simp
            have hne : sGate.id ≠ q.id := hsGate_id ▸ hS_ne_q
            rw [hpref_not_q sGate.id hne]; exact hag.2.2.1 sGate hh_p
          have h1b : pre₂.map (fun h => evalGates w newGs x h.id) =
              pre₂.map (fun h => evalGates w gs x h.id) := by
            apply List.map_congr_left; intro h hh
            have hh_p : h ∈ pre₁ ++ sGate :: pre₂ := by simp [hh]
            have hne : h.id ≠ q.id := fun eq => hqid_not_pre (eq ▸ (by rw [hpre_split]; exact List.mem_map_of_mem hh_p))
            rw [hpref_not_q h.id hne]; exact hag.2.2.1 h hh_p
          have h2 : evalGates w newGs x g.id = evalGates w gs x g.id := by
            rw [hpref_not_q g.id (Ne.symm hqid_ne_g), hag.2.1, hgc]
          have h3 : mid.map (fun h => evalGates w newGs x h.id) =
              mid.map (fun h => evalGates w gs x h.id) := by
            apply List.map_congr_left
            intro h hh
            have hne : h.id ≠ q.id := fun eq => hqid_not_mid (eq ▸ List.mem_map_of_mem hh)
            rw [hpref_not_q h.id hne]
            exact hag.2.2.2.1 h hh
          have h4 : tail.map (fun h => evalGates w newGs x h.id) =
              tail.map (fun h => evalGates w gs x h.id) := by
            apply List.map_congr_left
            intro h hh
            have hne : h.id ≠ q.id := fun eq => hqid_not_tail (eq ▸ List.mem_map_of_mem hh)
            rw [hpref_not_q h.id hne]
            exact hag.2.2.2.2 h hh
          rw [h1a, h1s, h1b, h2, h3, h4]
        have hval_old (x : Assignment w) :
            values e x = front.map (fun h => evalGates w gs x h.id) ++
              [evalGates w gs x q.id] ++ tail.map (fun h => evalGates w gs x h.id) := by
          rw [(hspec.2.1 x).2]
          have h1 : gs = front ++ q :: tail := by rw [hsplit_gs, hpost_split]; simp [front, List.append_assoc]
          have h2 : gs.map (fun h => evalGates w gs x h.id) =
              (front ++ q :: tail).map (fun h => evalGates w gs x h.id) := by rw [h1]
          rw [h2]; simp [List.map_append, List.map_cons, List.append_assoc]
        let fn := fun i => variesAt menu cNew i
        let fo := fun i => variesAt menu e i
        have hlen_ft : front.length + tail.length + 1 = gates e := by
          rw [← hlen_gs, hsplit_gs, hpost_split]; simp [front]; omega
        have hnew_var : varyingCount menu cNew =
            ((List.range front.length).filter fn).length +
            ((List.range tail.length).filter (fun j => fn (front.length + j))).length +
            ((List.range 1).filter (fun j => fn (front.length + tail.length + j))).length := by
          unfold varyingCount
          rw [hcNew_gates, ← hlen_ft, range_filter_add (front.length + tail.length) 1,
            range_filter_add front.length tail.length]
        have hold_var : varyingCount menu e =
            ((List.range front.length).filter fo).length +
            ((List.range 1).filter (fun j => fo (front.length + j))).length +
            ((List.range tail.length).filter (fun j => fo (front.length + 1 + j))).length := by
          unfold varyingCount
          rw [show gates e = (front.length + 1) + tail.length by omega,
            range_filter_add (front.length + 1) tail.length, range_filter_add front.length 1]
        have hfront_var : ∀ i ∈ List.range front.length, fn i = fo i := by
          intro i hi
          have hilt : i < front.length := List.mem_range.mp hi
          simp only [fn, fo, variesAt]; congr 1; apply propext
          refine ⟨fun ⟨a, ha, b, hb, hne⟩ => ⟨a, ha, b, hb, ?_⟩,
            fun ⟨a, ha, b, hb, hne⟩ => ⟨a, ha, b, hb, ?_⟩⟩
          · rw [hval_new a ha, hval_new b hb] at hne; rw [hval_old a, hval_old b]
            simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left, hilt] using hne
          · rw [hval_old a, hval_old b] at hne; rw [hval_new a ha, hval_new b hb]
            simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left, hilt] using hne
        have htail_var : ∀ j ∈ List.range tail.length, fn (front.length + j) = fo (front.length + 1 + j) := by
          intro j hj
          have hjlt : j < tail.length := List.mem_range.mp hj
          simp only [fn, fo, variesAt]; congr 1; apply propext
          have get_n (x : Assignment w) (hx : x ∈ menu) :
              (values cNew x).getD (front.length + j) false = evalGates w gs x tail[j].id := by
            rw [hval_new x hx]
            have hlt1 : front.length + j < (front.map (fun h => evalGates w gs x h.id) ++
                tail.map (fun h => evalGates w gs x h.id)).length := by simp; omega
            have hle1 : (front.map (fun h => evalGates w gs x h.id)).length ≤ front.length + j := by simp
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1, List.getElem?_append_right hle1]
            have hj' : front.length + j - (front.map (fun h => evalGates w gs x h.id)).length = j := by simp
            rw [hj', List.getElem?_eq_getElem (by simpa using hjlt), Option.getD_some, List.getElem_map]
          have get_o (x : Assignment w) :
              (values e x).getD (front.length + 1 + j) false = evalGates w gs x tail[j].id := by
            rw [hval_old x]
            have hle : (front.map (fun h => evalGates w gs x h.id) ++ [evalGates w gs x q.id]).length ≤
                front.length + 1 + j := by simp
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hle]
            have hj' : front.length + 1 + j -
                (front.map (fun h => evalGates w gs x h.id) ++ [evalGates w gs x q.id]).length = j := by simp
            rw [hj', List.getElem?_eq_getElem (by simpa using hjlt), Option.getD_some, List.getElem_map]
          exact ⟨fun ⟨a, ha, b, hb, hne⟩ => ⟨a, ha, b, hb, by rw [get_n a ha, get_n b hb] at hne; rw [get_o a, get_o b]; exact hne⟩,
            fun ⟨a, ha, b, hb, hne⟩ => ⟨a, ha, b, hb, by rw [get_o a, get_o b] at hne; rw [get_n a ha, get_n b hb]; exact hne⟩⟩
        have hguard_const : fn (front.length + tail.length + 0) = false := by
          simp only [fn, variesAt, Nat.add_zero, decide_eq_false_iff_not]
          rintro ⟨a, ha, b, hb, hne⟩
          have get_end (x : Assignment w) (hx : x ∈ menu) :
              (values cNew x).getD (front.length + tail.length) false = true := by
            rw [hval_new x hx]; simp [List.getD_eq_getElem?_getD]
          rw [get_end a ha, get_end b hb] at hne; exact hne rfl
        rw [hnew_var, hold_var, List.filter_congr hfront_var, List.filter_congr htail_var,
          show List.range 1 = [0] from rfl]
        simp only [List.filter_cons, List.filter_nil, hguard_const, Bool.false_eq_true, ↓reduceIte,
          List.length_nil]
        omega
      have hvar_ge := hlex.2.2.1 cNew true hadm_new hcNew_gates
      have hvar_eq : varyingCount menu cNew = varyingCount menu e := by omega
      -- Step B2: `excess cNew < excess e`!
      have hex_ge := hlex.2.2.2 cNew true hadm_new hcNew_gates hvar_eq
      have hex_lt : excess cNew < excess e := by
        unfold excess
        rw [hcNew_spec.2.2.2.2, hspec.2.2.2]
        simp only [List.map_map, Function.comp_def]
        have h1 : (newGs.map (fun h => gateUses newGs q.id h.id - 1)).sum =
            ((gs.map AffineFrontExtraction.Gate.id).map (fun v => gateUses newGs q.id v - 1)).sum := by
          have h2 := perm_sum_map hperm_ids.symm (fun v => gateUses newGs q.id v - 1)
          simpa [List.map_map, Function.comp_def] using h2
        have h2 : (gs.map (fun h => gateUses gs out h.id - 1)).sum =
            ((gs.map AffineFrontExtraction.Gate.id).map (fun v => gateUses gs out v - 1)).sum := by
          simp [List.map_map, Function.comp_def]
        rw [h1, h2]
        -- Helper: `gateUses newGs q.id v` vs `gateUses gs out v` for any `v ∈ gs.map id` (so `v ≥ w`, `v ≠ r`)
        have hv_ne_r (v : Nat) (hv : v ∈ gs.map AffineFrontExtraction.Gate.id) : v ≠ r :=
          fun eq => hr_not_gs (eq ▸ hv)
        have hgs_reads_split (v : Nat) :
            gateReads gs v = gateReads (pre₁ ++ [sGate]) v + gateReads pre₂ v +
              (if g.l = v then 1 else 0) + (if g.r = v then 1 else 0) +
              gateReads mid v + (if q.l = v then 1 else 0) + (if q.r = v then 1 else 0) +
              gateReads tail v := by
          have hgs_eq : gs = (pre₁ ++ [sGate]) ++ pre₂ ++ g :: mid ++ q :: tail := by
            rw [hsplit_gs, hpre_split, hpost_split]; simp [List.append_assoc]
          rw [hgs_eq]
          simp only [gateReads_append, gateReads_cons]
          omega
        have hnew_reads_split (v : Nat) :
            gateReads newGs v = gateReads (pre₁ ++ [sGate]) v + gateReads pre₂' v +
              (if g.l = v then 1 else 0) + (if g.r = v then 1 else 0) +
              gateReads mid' v + gateReads tail₂ v +
              (if g.id = v then 1 else 0) + (if out₂ = v then 1 else 0) := by
          have hn_eq : newGs = (pre₁ ++ [sGate]) ++ pre₂' ++ g :: mid' ++ tail₂ ++ [gGuard] := by
            simp [newGs, prefixNew, List.append_assoc]
          rw [hn_eq]
          simp only [gateReads_append, gateReads_cons, gGuard]
          have h0_r : gateReads [] v = 0 := rfl
          omega
        -- `pre₁ ++ [sGate]` never reads `S`
        have hreads_p1s_S : gateReads (pre₁ ++ [sGate]) S = 0 := by
          have hS_not_range : S ∉ List.range w := fun hm => by have := List.mem_range.mp hm; omega
          have hp1_r : ∀ o ∈ seenAfter (List.range w) pre₁, Ready (List.range w) pre₁ o := by
            have h1 := ready_split (show Ready (List.range w) (pre₁ ++ sGate :: (pre₂ ++ g :: mid ++ q :: tail)) out by
              simpa [List.append_assoc] using hready_full)
            exact h1.1
          have hreads_p1 : gateReads pre₁ S = 0 := by
            cases hp1 : pre₁ with
            | nil => simp [gateReads]
            | cons a as =>
              have ha_in : a.id ∈ seenAfter (List.range w) (a :: as) := (mem_seenAfter ..).mpr (.inr (.head _))
              exact gateReads_zero_of_not_seen (hp1 ▸ hp1_r a.id (hp1 ▸ ha_in)) hS_not_range (hp1 ▸ hS_not_pre₁)
          have hsg_self : sGate.l ≠ S ∧ sGate.r ≠ S := by
            have h1 := (ready_split (show Ready (List.range w) (pre₁ ++ sGate :: (pre₂ ++ g :: mid ++ q :: tail)) out by
              simpa [List.append_assoc] using hready_full)).2
            have hnot_s : S ∉ seenAfter (List.range w) pre₁ := by
              intro hm; rcases (mem_seenAfter ..).mp hm with h | h
              · exact hS_not_range h
              · exact hS_not_pre₁ h
            exact ⟨fun eq => hnot_s (eq ▸ h1.1), fun eq => hnot_s (eq ▸ h1.2.1)⟩
          rw [gateReads_append, gateReads_cons, hreads_p1]
          simp [gateReads, hsg_self.1, hsg_self.2]
        -- `pre ++ g :: mid` never reads `q.id` and `q` does not read `q.id`
        have hreads_pm_q : gateReads (pre₁ ++ [sGate]) q.id = 0 ∧ gateReads pre₂ q.id = 0 ∧
            g.l ≠ q.id ∧ g.r ≠ q.id ∧ gateReads mid q.id = 0 ∧ q.l ≠ q.id ∧ q.r ≠ q.id := by
          have hready1 : Ready (List.range w) ((pre ++ g :: mid) ++ q :: tail) out := by
            rw [show (pre ++ g :: mid) ++ q :: tail = pre ++ g :: post by rw [hpost_split]; simp [List.append_assoc]]
            exact hready_orig
          obtain ⟨h1, hqt⟩ := ready_split hready1
          have hq_not_pm : q.id ∉ (pre ++ g :: mid).map AffineFrontExtraction.Gate.id := by
            simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons]
            rintro (h | h | h)
            · exact hqid_not_pre h
            · exact hqid_ne_g h
            · exact hqid_not_mid h
          have hzero : gateReads (pre ++ g :: mid) q.id = 0 :=
            gateReads_zero_of_not_seen (h1 g.id ((mem_seenAfter ..).mpr (.inr (by simp)))) hqid_not_range hq_not_pm
          have hpm_eq : pre ++ g :: mid = (pre₁ ++ [sGate]) ++ pre₂ ++ g :: mid := by
            rw [hpre_split]; simp [List.append_assoc]
          rw [hpm_eq, gateReads_append, gateReads_append, gateReads_cons] at hzero
          have hq_not_s : q.id ∉ seenAfter (List.range w) (pre ++ g :: mid) := by
            intro hm; rcases (mem_seenAfter ..).mp hm with h | h
            · exact hqid_not_range h
            · exact hq_not_pm h
          refine ⟨by omega, by omega, ?_, ?_, by omega,
            fun eq => hq_not_s (eq ▸ hqt.1), fun eq => hq_not_s (eq ▸ hqt.2.1)⟩
          · intro eq; simp [eq] at hzero
          · intro eq; simp [eq] at hzero
        -- Evaluate `gateUses newGs q.id v` for `v = S`, `v = q.id`, `v = u'`, and all other `v ∈ gs.map id`
        have hnew_S : gateUses newGs q.id S = 1 := by
          rw [gateUses_eq_gateReads, hnew_reads_split S, hreads_p1s_S]
          have hp2' : gateReads pre₂' S = 0 := by
            dsimp [pre₂']; rw [gateReads_substGate]; simp [show ¬ S = r by omega]
          have hm' : gateReads mid' S = 0 := by
            dsimp [mid']; rw [gateReads_substGate]; simp [show ¬ S = r by omega]
          have ht1 : gateReads tail₁ S = 0 := by
            dsimp [tail₁]; rw [gateReads_substGate]; simp [show ¬ S = r by omega]
          have ht2 : gateReads tail₂ S = 0 := by
            dsimp [tail₂]; rw [gateReads_substGate]; simp [Ne.symm hu'_ne_S, hS_ne_q, ht1]
          have hout2_ne_S : out₂ ≠ S := by
            dsimp [out₂]; by_cases h : out = q.id
            · simp [h, hu'_ne_S]
            · simp [h, hout_ne_S]
          have hg_S : (if g.l = S then 1 else 0) + (if g.r = S then 1 else 0) = 1 := by
            rcases hside with ⟨hgl, hgr⟩ | ⟨hgr, hgl⟩
            · simp [hgl, hgr, show ¬ r = S by omega]
            · simp [hgl, hgr, show ¬ r = S by omega]
          simp only [hp2', hm', ht2, Ne.symm hS_ne_g, hout2_ne_S, Ne.symm hS_ne_q, ↓reduceIte]
          omega
        have hnew_q : gateUses newGs q.id q.id = 1 := by
          rw [gateUses_eq_gateReads, hnew_reads_split q.id, hreads_pm_q.1]
          have hp2' : gateReads pre₂' q.id = 0 := by
            dsimp [pre₂']; rw [gateReads_substGate]
            simp [show q.id ≠ r from hv_ne_r q.id (List.mem_map_of_mem hq_in_gs), Ne.symm hS_ne_q, hreads_pm_q.2.1]
          have hm' : gateReads mid' q.id = 0 := by
            dsimp [mid']; rw [gateReads_substGate]
            simp [show q.id ≠ r from hv_ne_r q.id (List.mem_map_of_mem hq_in_gs), Ne.symm hS_ne_q, hreads_pm_q.2.2.2.2.1]
          have ht2 : gateReads tail₂ q.id = 0 := by
            dsimp [tail₂]; rw [gateReads_substGate]; simp [Ne.symm hu'_ne_q]
          have hout2_ne_q : out₂ ≠ q.id := by
            dsimp [out₂]; by_cases h : out = q.id
            · simp [h, hu'_ne_q]
            · simp [h]
          simp only [hp2', hm', ht2, hreads_pm_q.2.2.1, hreads_pm_q.2.2.2.1,
            Ne.symm hqid_ne_g, hout2_ne_q, ↓reduceIte]
        have hnew_other (v : Nat) (hv : v ∈ gs.map AffineFrontExtraction.Gate.id)
            (hvS : v ≠ S) (hvq : v ≠ q.id) (hvu : v ≠ u') :
            gateUses newGs q.id v = gateUses gs out v := by
          have hvr : v ≠ r := hv_ne_r v hv
          rw [gateUses_eq_gateReads, gateUses_eq_gateReads, hnew_reads_split v, hgs_reads_split v]
          have hp2' : gateReads pre₂' v = gateReads pre₂ v := by
            dsimp [pre₂']; rw [gateReads_substGate]; simp [hvr, hvS]
          have hm' : gateReads mid' v = gateReads mid v := by
            dsimp [mid']; rw [gateReads_substGate]; simp [hvr, hvS]
          have ht1 : gateReads tail₁ v = gateReads tail v := by
            dsimp [tail₁]; rw [gateReads_substGate]; simp [hvr, hvS]
          have ht2 : gateReads tail₂ v = gateReads tail v := by
            dsimp [tail₂]; rw [gateReads_substGate]; simp [hvu, hvq, ht1]
          have hout2_iff : (out₂ = v) ↔ (out = v) := by
            dsimp [out₂]; by_cases h : out = q.id
            · simp [h, Ne.symm hvu, Ne.symm hvq]
            · simp [h]
          have hq_pair : (if q.l = v then 1 else 0) + (if q.r = v then 1 else 0) = (if g.id = v then 1 else 0) := by
            have hu_ne_v : u ≠ v := by
              intro eq; subst eq
              have hu_ne_S : u ≠ S := hvS
              have : u' = u := by simp [u', hu_ne_S]
              exact hvu this.symm
            rcases hq_reads_g with hl | hr
            · have hu_eq : u = q.r := by simp [u, hl]
              have hnr : q.r ≠ v := hu_eq ▸ hu_ne_v
              simp [hl, hnr]
            · have hnl : q.l ≠ g.id := fun eq => hq_dist (eq.trans hr.symm)
              have hu_eq : u = q.l := by simp [u, hnl]
              have hnlv : q.l ≠ v := hu_eq ▸ hu_ne_v
              simp [hr, hnlv]
          have ho2_nat : (if out₂ = v then 1 else 0) = (if out = v then 1 else 0) := by
            by_cases h : out = v
            · simp [h, hout2_iff.mpr h]
            · have h2 : ¬ out₂ = v := fun e => h (hout2_iff.mp e)
              simp [h, h2]
          simp only [hp2', hm', ht2, Ne.symm hvq, ↓reduceIte, ho2_nat]
          omega
        -- Apply `sum_strict_lt_of_pair` on `gs.map id`!
        have hnd_gs_ids : (gs.map AffineFrontExtraction.Gate.id).Nodup := (List.nodup_append.mp hwf.1).2.1
        have hS_mem : S ∈ gs.map AffineFrontExtraction.Gate.id := by
          rw [hsplit_gs, ← hsGate_id]; exact List.mem_map_of_mem (by simp [hsGate_in])
        have hq_mem : q.id ∈ gs.map AffineFrontExtraction.Gate.id := List.mem_map_of_mem hq_in_gs
        by_cases hu'_in : u' ∈ gs.map AffineFrontExtraction.Gate.id
        · -- `u'` is a gate ID (so `u ≠ S`, `u' = u`, distinct from `S, g.id, q.id`)
          have hnew_u : gateUses newGs q.id u' + 1 = gateUses gs out u' + gateUses gs out q.id := by
            have hur : u' ≠ r := hv_ne_r u' hu'_in
            have hu_ne_S : u ≠ S := fun eq => hur (by simp [u', eq])
            have hu'_eq_u : u' = u := by simp [u', hu_ne_S]
            rw [gateUses_eq_gateReads, gateUses_eq_gateReads, gateUses_eq_gateReads,
              hnew_reads_split u', hgs_reads_split u', hgs_reads_split q.id]
            have hp2' : gateReads pre₂' u' = gateReads pre₂ u' := by
              dsimp [pre₂']; rw [gateReads_substGate]; simp [hur, hu'_ne_S]
            have hm' : gateReads mid' u' = gateReads mid u' := by
              dsimp [mid']; rw [gateReads_substGate]; simp [hur, hu'_ne_S]
            have ht1u : gateReads tail₁ u' = gateReads tail u' := by
              dsimp [tail₁]; rw [gateReads_substGate]; simp [hur, hu'_ne_S]
            have ht1q : gateReads tail₁ q.id = gateReads tail q.id := by
              dsimp [tail₁]; rw [gateReads_substGate]
              simp [hv_ne_r q.id hq_mem, Ne.symm hS_ne_q]
            have ht2u : gateReads tail₂ u' = gateReads tail u' + gateReads tail q.id := by
              dsimp [tail₂]; rw [gateReads_substGate]; simp [Ne.symm hu'_ne_q, ht1u, ht1q]
            have hq_u : (if q.l = u' then 1 else 0) + (if q.r = u' then 1 else 0) = 1 := by
              rcases hq_reads_g with hl | hr
              · have h1 : q.r = u' := by rw [hu'_eq_u]; simp [u, hl]
                have h2 : q.l ≠ u' := hl.symm ▸ Ne.symm hu'_ne_g
                simp [h1, h2]
              · have hnl : q.l ≠ g.id := fun eq => hq_dist (eq.trans hr.symm)
                have h1 : q.l = u' := by rw [hu'_eq_u]; simp [u, hnl]
                have h2 : q.r ≠ u' := hr.symm ▸ Ne.symm hu'_ne_g
                simp [h1, h2]
            have ho2_u : (if out₂ = u' then 1 else 0) =
                (if out = u' then 1 else 0) + (if out = q.id then 1 else 0) := by
              dsimp [out₂]; by_cases h1 : out = q.id
              · have h2 : ¬ q.id = u' := Ne.symm hu'_ne_q
                simp [h1, h2]
              · simp [h1]
            simp only [hp2', hm', ht2u, Ne.symm hu'_ne_g, Ne.symm hu'_ne_q, hreads_pm_q.1,
              hreads_pm_q.2.1, hreads_pm_q.2.2.1, hreads_pm_q.2.2.2.1, hreads_pm_q.2.2.2.2.1,
              hreads_pm_q.2.2.2.2.2.1, hreads_pm_q.2.2.2.2.2.2, ↓reduceIte, ho2_u]
            omega
          have hu_tr : 0 < gateUses gs out u' := by
            obtain ⟨ug, hug, hug_id⟩ := List.mem_map.mp hu'_in
            have hmem : gateUses gs out u' ∈ internalUses e := by
              rw [hspec.2.2.2, ← hug_id]; exact List.mem_map_of_mem hug
            exact hlex.1.2.1 _ hmem
          have hq_tr : 0 < gateUses gs out q.id := by
            have hmem : gateUses gs out q.id ∈ internalUses e := by
              rw [hspec.2.2.2]; exact List.mem_map_of_mem hq_in_gs
            exact hlex.1.2.1 _ hmem
          exact sum_strict_lt_of_pair hnd_gs_ids
            (fun v => gateUses newGs q.id v - 1) (fun v => gateUses gs out v - 1)
            S q.id hS_mem hq_mem hS_ne_q (some u')
            (by omega)
            (fun x hx hxS hxq hxu => by
              have h1 := hnew_other x hx hxS hxq (hxu u' rfl)
              omega)
            ⟨hu'_in, hu'_ne_S, hu'_ne_q, by omega⟩
        · -- `u'` is NOT a gate ID
          exact sum_strict_lt_of_pair hnd_gs_ids
            (fun v => gateUses newGs q.id v - 1) (fun v => gateUses gs out v - 1)
            S q.id hS_mem hq_mem hS_ne_q none
            (by omega)
            (fun x hx hxS hxq _ => by
              have hxu : x ≠ u' := fun eq => hu'_in (eq ▸ hx)
              have h1 := hnew_other x hx hxS hxq hxu
              omega)
            (by omega)
      omega
    · have hlt := untrimmed_size_gt_of_lexMin hlex hne_menu (by omega) cNew hcNew_spec.2.1 true
        hcNew_yes hcNew_cov htr_new
      omega

/-- Bundled structure theorem for every menu-constant private mixed XOR gate in a
`LexMin`, `Essential` circuit. -/
theorem const_priv_mixed_xor_structure {w : Nat} {menu cat : List (Assignment w)}
    {e : CutSchedule w} {outSign : Bool}
    (hlex : LexMin menu cat e outSign) (hess : Essential e)
    (h0 : (fun _ => false) ∈ menu) (h1 : (fun _ => true) ∈ menu)
    (hsmall : cat.length.log2 + 2 ≤ w)
    {g : AffineFrontExtraction.Gate}
    (hg : g ∈ constPrivMixedXors w (AffineFrontExtraction.ordered e w Fin.val) (outputID e w Fin.val) menu) :
    let gs := AffineFrontExtraction.ordered e w Fin.val
    let out := outputID e w Fin.val
    ∃ r S : Nat, ∃ q : AffineFrontExtraction.Gate,
      r < w ∧ gateUses gs out r = 1 ∧
      w ≤ S ∧ gateUses gs out S = 1 ∧
      variesID w gs menu S = true ∧
      ((g.l = r ∧ g.r = S) ∨ (g.r = r ∧ g.l = S)) ∧
      (∀ a b, g.op a b = ((a ^^ b) ^^ g.op false false)) ∧
      g.id ≠ out ∧ gateUses gs out g.id = 1 ∧
      q ∈ gs ∧ (q.l = g.id ∨ q.r = g.id) := by
  intro gs out
  have hspec := ordered_spec e hlex.1.1
  obtain ⟨hg_in, hfilt⟩ := List.mem_filter.mp hg
  obtain ⟨hpmx, _⟩ := Bool.and_eq_true_iff.mp hfilt
  obtain ⟨hxor, r, S, hr_lt, hr_u, hS_ge, hside⟩ := privMixedXor_decomp hpmx
  have hS_var : variesID w gs menu S = true :=
    const_priv_mixed_xor_varies_side hlex.1.1 h0 h1 hg hr_lt hside
  have hg_ne_out : g.id ≠ out := priv_mixed_xor_ne_out hlex hsmall hg_in hpmx
  have hg_u1 : gateUses gs out g.id = 1 := const_priv_mixed_xor_unique_use hlex hess h0 hsmall hg
  have hS_u1 : gateUses gs out S = 1 :=
    const_priv_mixed_xor_exclusive_side hlex hess h0 h1 hsmall hg hr_lt hr_u hS_ge hside
  have hreads_g : gateReads gs g.id = 1 := by
    rw [gateUses_eq_gateReads] at hg_u1
    simp only [Ne.symm hg_ne_out, ↓reduceIte, Nat.add_zero] at hg_u1
    exact hg_u1
  obtain ⟨mid, q, tail, hq_split, hq_reads, _, _⟩ :=
    split_unique_reader (fun h hh => (essential_ordered e hess h hh).2.1) hreads_g
  have hq_in : q ∈ gs := by dsimp only [gs]; rw [hq_split]; simp
  exact ⟨r, S, q, hr_lt, hr_u, hS_ge, hS_u1, hS_var, hside, hxor, hg_ne_out, hg_u1, hq_in, hq_reads⟩

/-! ### Section 3: Unused raw inputs, raw-pair XOR, and raw-pair nonlinear bounds -/

/-- Unused raw inputs (`uses e r = 0`) number at most `H`. -/
theorem unused_raw_count_le {w H : Nat} {menu cat : List (Assignment w)}
    {e : CutSchedule w} {outSign : Bool}
    (hlex : LexMin menu cat e outSign)
    (h0 : (fun _ => false) ∈ menu) (h1 : (fun _ => true) ∈ menu)
    (hcap : cat.length.log2 ≤ H) :
    (List.finRange w).countP (fun r : Fin w => uses e r == 0) ≤ H := by
  let gs := AffineFrontExtraction.ordered e w Fin.val
  let out := outputID e w Fin.val
  have hspec := ordered_spec e hlex.1.1
  have hconst_01 : (e.observe (fun _ => false)).2 = (e.observe (fun _ => true)).2 := by
    rw [hlex.1.2.2.1 _ h0, hlex.1.2.2.1 _ h1]
  have hout_ge : w ≤ out := (selector_is_gate e hlex.1.1 hconst_01).1
  let unused := (List.finRange w).filter (fun r : Fin w => uses e r == 0)
  let groups : List (List (Fin w)) := unused.map (fun r => [r])
  have hdisj : groups.Pairwise (fun a b => ∀ i ∈ a, i ∉ b) := by
    have hnd : unused.Nodup := (List.nodup_finRange w).filter _
    exact List.Pairwise.map _ (fun a b hne i hi hm =>
      hne ((List.mem_singleton.mp hi).symm.trans (List.mem_singleton.mp hm))) hnd
  have hacc : ∀ mask : Assignment groups.length,
      (fun i : Fin w => false ^^
        (List.finRange groups.length).any (fun t => mask t && groups[t].contains i)) ∈ cat := by
    intro mask
    let x : Assignment w :=
      fun i => false ^^ (List.finRange groups.length).any (fun t => mask t && groups[t].contains i)
    apply hlex.1.2.2.2 x
    rw [(hspec.2.1 x).1]
    have hout_eq : evalGates w gs x out = evalGates w gs (fun _ => false) out := by
      apply evalGates_invariant_on_flip gs out hspec.1 (fun _ => false) x _ out hout_ge
      intro g hg
      have harg_eq (v : Nat) (hv : g.l = v ∨ g.r = v) :
          (if h : v < w then x ⟨v, h⟩ else evalGates w gs (fun _ => false) v) =
          (if h : v < w then false else evalGates w gs (fun _ => false) v) := by
        split
        next hlt =>
          apply Classical.byContradiction
          intro hne
          have hbit : (List.finRange groups.length).any (fun t => mask t && groups[t].contains ⟨v, hlt⟩) = true := by
            cases hb : (List.finRange groups.length).any (fun t => mask t && groups[t].contains ⟨v, hlt⟩)
            · exfalso; apply hne; dsimp only [x]; rw [hb]; simp
            · rfl
          obtain ⟨t, _, ht⟩ := List.any_eq_true.mp hbit
          have hmem_t : ⟨v, hlt⟩ ∈ groups[t] := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp ht).2
          have ht_lt : t.val < unused.length := by simpa [groups] using t.isLt
          have h1 : groups[t] = [unused[t.val]] := by simp [groups]
          rw [h1] at hmem_t
          have hmem_u : ⟨v, hlt⟩ ∈ unused := (List.mem_singleton.mp hmem_t) ▸ List.getElem_mem ht_lt
          have hu0 : uses e ⟨v, hlt⟩ = 0 := beq_iff_eq.mp (List.mem_filter.mp hmem_u).2
          rw [hspec.2.2.1 ⟨v, hlt⟩, gateUses_eq_gateReads] at hu0
          have hu0' : gateReads gs v + (if out = v then 1 else 0) = 0 := hu0
          have hge1 : 1 ≤ gateReads gs v := by
            obtain ⟨p1, p2, hsp⟩ := split_at_mem hg
            rw [hsp, gateReads_append, gateReads_cons]
            rcases hv with h | h <;> simp [h] <;> omega
          omega
        next => rfl
      rw [harg_eq g.l (Or.inl rfl), harg_eq g.r (Or.inr rfl)]
    rw [hout_eq]
    have ha_acc := hlex.1.2.2.1 (fun _ => false) h0
    rw [(hspec.2.1 (fun _ => false)).1] at ha_acc
    exact ha_acc
  have hlog := flippable_groups_le_log2 (fun _ => false) cat groups
    (fun u hu => by obtain ⟨r, _, rfl⟩ := List.mem_map.mp hu; simp) hdisj hacc
  have hlen : groups.length = (List.finRange w).countP (fun r : Fin w => uses e r == 0) := by
    simp [groups, unused, List.countP_eq_length_filter]
  omega

/-- Predicate: doubly-private raw-pair XOR gate. -/
noncomputable def isDoublyPrivRawXor (w : Nat) (gs : List AffineFrontExtraction.Gate) (out : Nat)
    (g : AffineFrontExtraction.Gate) : Bool :=
  isXorOp g.op && decide (g.l < w) && decide (g.r < w) &&
    decide (gateUses gs out g.l = 1) && decide (gateUses gs out g.r = 1)

/-- Predicate: nonlinear raw-pair gate with at least one private raw operand. -/
noncomputable def isPrivRawPairNonlin (w : Nat) (gs : List AffineFrontExtraction.Gate) (out : Nat)
    (g : AffineFrontExtraction.Gate) : Bool :=
  !isXorOp g.op && decide (g.l < w) && decide (g.r < w) &&
    (decide (gateUses gs out g.l = 1) || decide (gateUses gs out g.r = 1))

/-- Doubly-private raw-pair XOR gates number at most `H`. -/
theorem doubly_private_raw_xor_le {w H : Nat} {menu cat : List (Assignment w)}
    {e : CutSchedule w} {outSign : Bool}
    (hlex : LexMin menu cat e outSign)
    (h0 : (fun _ => false) ∈ menu) (h1 : (fun _ => true) ∈ menu)
    (hcap : cat.length.log2 ≤ H) :
    let gs := AffineFrontExtraction.ordered e w Fin.val
    let out := outputID e w Fin.val
    (gs.filter (isDoublyPrivRawXor w gs out)).length ≤ H := by
  intro gs out
  have hspec := ordered_spec e hlex.1.1
  have hnd_gs : (gs.map AffineFrontExtraction.Gate.id).Nodup := (List.nodup_append.mp hspec.1.1).2.1
  have hconst_01 : (e.observe (fun _ => false)).2 = (e.observe (fun _ => true)).2 := by
    rw [hlex.1.2.2.1 _ h0, hlex.1.2.2.1 _ h1]
  have hout_ge : w ≤ out := (selector_is_gate e hlex.1.1 hconst_01).1
  let dpx := gs.filter (isDoublyPrivRawXor w gs out)
  by_cases hw0 : w = 0
  · subst hw0
    have hemp : dpx = [] := by
      cases h : dpx with
      | nil => rfl
      | cons g _ =>
        have hg : g ∈ dpx := h ▸ .head _
        have hpred := (List.mem_filter.mp hg).2
        simp only [isDoublyPrivRawXor, Bool.and_eq_true, decide_eq_true_eq] at hpred
        omega
    change dpx.length ≤ H
    simp [hemp]
  · have hw_pos : 0 < w := by omega
    let pairOf (g : AffineFrontExtraction.Gate) : List (Fin w) :=
      [if h : g.l < w then ⟨g.l, h⟩ else ⟨0, hw_pos⟩,
       if h : g.r < w then ⟨g.r, h⟩ else ⟨0, hw_pos⟩]
    have hdpx_prop (g : AffineFrontExtraction.Gate) (hg : g ∈ dpx) :
        g ∈ gs ∧ (∀ a b, g.op a b = ((a ^^ b) ^^ g.op false false)) ∧
        g.l < w ∧ g.r < w ∧ gateUses gs out g.l = 1 ∧ gateUses gs out g.r = 1 := by
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hg
      simp only [isDoublyPrivRawXor, Bool.and_eq_true, decide_eq_true_eq] at h2
      exact ⟨h1, of_decide_eq_true h2.1.1.1.1, h2.1.1.1.2, h2.1.1.2, h2.1.2, h2.2⟩
    let groups := dpx.map pairOf
    have hdisj : groups.Pairwise (fun a b => ∀ i ∈ a, i ∉ b) := by
      have hpw_dpx : dpx.Pairwise (· ≠ ·) := by
        have hnd : (dpx.map AffineFrontExtraction.Gate.id).Nodup :=
          hnd_gs.sublist (List.filter_sublist.map _)
        have haux : ∀ (ls : List AffineFrontExtraction.Gate), (ls.map AffineFrontExtraction.Gate.id).Nodup →
            ls.Pairwise (· ≠ ·) := by
          intro ls hnd'
          induction ls with
          | nil => exact .nil
          | cons x xs ih =>
            obtain ⟨hnot, ht⟩ := List.nodup_cons.mp hnd'
            exact List.pairwise_cons.mpr ⟨fun y hy eq => hnot (eq ▸ List.mem_map_of_mem hy), ih ht⟩
        exact haux dpx hnd
      have haux : ∀ (ls : List AffineFrontExtraction.Gate), (∀ g ∈ ls, g ∈ dpx) → ls.Pairwise (· ≠ ·) →
          (ls.map pairOf).Pairwise (fun a b => ∀ i ∈ a, i ∉ b) := by
        intro ls hls hpw
        induction ls with
        | nil => exact .nil
        | cons g₁ ls ih =>
          obtain ⟨hh, ht⟩ := List.pairwise_cons.mp hpw
          apply List.pairwise_cons.mpr
          refine ⟨?_, ih (fun g hg => hls g (.tail _ hg)) ht⟩
          intro b hb i hi1 hi2
          obtain ⟨g₂, hg₂, rfl⟩ := List.mem_map.mp hb
          have hp1 := hdpx_prop g₁ (hls g₁ (.head _))
          have hp2 := hdpx_prop g₂ (hls g₂ (.tail _ hg₂))
          have h1 : pairOf g₁ = [⟨g₁.l, hp1.2.2.1⟩, ⟨g₁.r, hp1.2.2.2.1⟩] := by
            simp [pairOf, hp1.2.2.1, hp1.2.2.2.1]
          have h2 : pairOf g₂ = [⟨g₂.l, hp2.2.2.1⟩, ⟨g₂.r, hp2.2.2.2.1⟩] := by
            simp [pairOf, hp2.2.2.1, hp2.2.2.2.1]
          rw [h1] at hi1; rw [h2] at hi2
          have hi_in1 : g₁.l = i.val ∨ g₁.r = i.val := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi1
            rcases hi1 with rfl | rfl <;> simp
          have hi_in2 : g₂.l = i.val ∨ g₂.r = i.val := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi2
            rcases hi2 with rfl | rfl <;> simp
          have hpriv : gateUses gs out i.val = 1 := by
            rcases hi_in1 with heq | heq
            · exact heq ▸ hp1.2.2.2.2.1
            · exact heq ▸ hp1.2.2.2.2.2
          exact hh g₂ hg₂ (eq_of_shared_private_raw hnd_gs hpriv hp1.1 hp2.1 hi_in1 hi_in2)
      exact haux dpx (fun _ h => h) hpw_dpx
    have hacc : ∀ mask : Assignment groups.length,
        (fun i : Fin w => false ^^
          (List.finRange groups.length).any (fun t => mask t && groups[t].contains i)) ∈ cat := by
      intro mask
      let x : Assignment w :=
        fun i => false ^^ (List.finRange groups.length).any (fun t => mask t && groups[t].contains i)
      apply hlex.1.2.2.2 x
      rw [(hspec.2.1 x).1]
      have hout_eq : evalGates w gs x out = evalGates w gs (fun _ => false) out := by
        apply evalGates_invariant_on_flip gs out hspec.1 (fun _ => false) x _ out hout_ge
        intro g hg
        -- Check whether either operand of `g` flipped
        by_cases hchg : (∃ hl : g.l < w, x ⟨g.l, hl⟩ = true) ∨ (∃ hr : g.r < w, x ⟨g.r, hr⟩ = true)
        · -- Extract the gate `dpx[t]` whose pair contains the flipped raw, so `dpx[t] = g`!
          have hmem_dpx : g ∈ dpx ∧ ∃ t : Fin groups.length, dpx[t.val]'(by simpa [groups] using t.isLt) = g := by
            have from_raw (v : Nat) (hv : v < w) (hx : x ⟨v, hv⟩ = true) (hside : g.l = v ∨ g.r = v) :
                g ∈ dpx ∧ ∃ t : Fin groups.length, dpx[t.val]'(by simpa [groups] using t.isLt) = g := by
              have hbit : (List.finRange groups.length).any (fun t => mask t && groups[t].contains ⟨v, hv⟩) = true := by
                simpa [x] using hx
              obtain ⟨t, _, ht⟩ := List.any_eq_true.mp hbit
              have ht_lt : t.val < dpx.length := by simpa [groups] using t.isLt
              have hmem_t : ⟨v, hv⟩ ∈ pairOf dpx[t.val] := by
                have h1 := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp ht).2
                simpa [groups] using h1
              have hp := hdpx_prop dpx[t.val] (List.getElem_mem ht_lt)
              have hpair : pairOf dpx[t.val] = [⟨dpx[t.val].l, hp.2.2.1⟩, ⟨dpx[t.val].r, hp.2.2.2.1⟩] := by
                simp [pairOf, hp.2.2.1, hp.2.2.2.1]
              rw [hpair] at hmem_t
              have hreads_v : dpx[t.val].l = v ∨ dpx[t.val].r = v := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem_t
                rcases hmem_t with heq | heq
                · exact Or.inl (congrArg Fin.val heq).symm
                · exact Or.inr (congrArg Fin.val heq).symm
              have hpriv_v : gateUses gs out v = 1 := by
                rcases hreads_v with heq | heq
                · exact heq ▸ hp.2.2.2.2.1
                · exact heq ▸ hp.2.2.2.2.2
              have heq_g : dpx[t.val] = g := eq_of_shared_private_raw hnd_gs hpriv_v hp.1 hg hreads_v hside
              exact ⟨heq_g ▸ List.getElem_mem ht_lt, t, heq_g⟩
            rcases hchg with ⟨hl, hx⟩ | ⟨hr, hx⟩
            · exact from_raw g.l hl hx (Or.inl rfl)
            · exact from_raw g.r hr hx (Or.inr rfl)
          obtain ⟨hg_dpx, t, ht_eq⟩ := hmem_dpx
          have hp := hdpx_prop g hg_dpx
          -- Both `g.l` and `g.r` flip by the EXACT SAME bit `mask t`!
          have hbit_eq (v : Fin w) (hv_mem : v ∈ groups[t]) : x v = mask t := by
            have hpw_disj (s : Fin groups.length) (hne : s ≠ t) : v ∉ groups[s] := by
              have haux : ∀ (ls : List (List (Fin w))), ls.Pairwise (fun a b => ∀ i ∈ a, i ∉ b) →
                  ∀ (a b : Nat) (ha : a < ls.length) (hb : b < ls.length), a ≠ b →
                    ∀ i ∈ ls[a], i ∉ ls[b] := by
                intro ls hpw; induction ls with
                | nil => intro _ _ ha; simp at ha
                | cons u us ih =>
                  obtain ⟨hh, ht⟩ := List.pairwise_cons.mp hpw
                  intro a b ha hb hab i hi
                  cases a with
                  | zero => cases b with
                    | zero => exact False.elim (hab rfl)
                    | succ b => exact hh (us[b]'(by simpa using hb)) (List.getElem_mem (by simpa using hb)) i hi
                  | succ a => cases b with
                    | zero => intro hm; exact hh (us[a]'(by simpa using ha)) (List.getElem_mem (by simpa using ha)) i hm hi
                    | succ b => exact ih ht a b (by simpa using ha) (by simpa using hb) (by omega) i hi
              exact haux groups hdisj t.val s.val t.isLt s.isLt (fun e => hne (Fin.ext e.symm)) v hv_mem
            dsimp only [x]; rw [Bool.false_xor]
            apply Bool.eq_iff_iff.mpr
            simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, List.contains_iff_mem]
            constructor
            · rintro ⟨s, hms, hvs⟩
              by_cases hst : s = t
              · exact hst ▸ hms
              · exact False.elim (hpw_disj s hst hvs)
            · intro hmt
              exact ⟨t, hmt, hv_mem⟩
          have ht_lt : t.val < dpx.length := by simpa [groups] using t.isLt
          have hgt : groups[t] = [⟨g.l, hp.2.2.1⟩, ⟨g.r, hp.2.2.2.1⟩] := by
            have h1 : groups[t] = pairOf dpx[t.val] := by simp [groups]
            rw [h1, ht_eq]; simp [pairOf, hp.2.2.1, hp.2.2.2.1]
          have hxl : x ⟨g.l, hp.2.2.1⟩ = mask t := hbit_eq ⟨g.l, hp.2.2.1⟩ (by rw [hgt]; simp)
          have hxr : x ⟨g.r, hp.2.2.2.1⟩ = mask t := hbit_eq ⟨g.r, hp.2.2.2.1⟩ (by rw [hgt]; simp)
          simp only [hp.2.2.1, hp.2.2.2.1, ↓reduceDIte, hxl, hxr]
          rw [hp.2.1 (mask t) (mask t), hp.2.1 false false]
          cases mask t <;> cases g.op false false <;> rfl
        · have hl_eq : (if h : g.l < w then x ⟨g.l, h⟩ else evalGates w gs (fun _ => false) g.l) =
              (if h : g.l < w then false else evalGates w gs (fun _ => false) g.l) := by
            split
            next hl => cases hv : x ⟨g.l, hl⟩; rfl; exact False.elim (hchg (Or.inl ⟨hl, hv⟩))
            next => rfl
          have hr_eq : (if h : g.r < w then x ⟨g.r, h⟩ else evalGates w gs (fun _ => false) g.r) =
              (if h : g.r < w then false else evalGates w gs (fun _ => false) g.r) := by
            split
            next hr => cases hv : x ⟨g.r, hr⟩; rfl; exact False.elim (hchg (Or.inr ⟨hr, hv⟩))
            next => rfl
          rw [hl_eq, hr_eq]
      rw [hout_eq]
      have ha_acc := hlex.1.2.2.1 (fun _ => false) h0
      rw [(hspec.2.1 (fun _ => false)).1] at ha_acc
      exact ha_acc
    have hlog := flippable_groups_le_log2 (fun _ => false) cat groups
      (fun u hu => by obtain ⟨g, _, rfl⟩ := List.mem_map.mp hu; simp [pairOf]) hdisj hacc
    simpa [groups] using Nat.le_trans hlog hcap

/-- Nonlinear raw-pair gates with at least one private raw operand number at most `4 * H`,
under 1-row `≥ 1/4` balance on `bases ⊆ menu`. -/
theorem private_raw_pair_nonlin_le {w H : Nat} {menu cat bases : List (Assignment w)}
    {e : CutSchedule w} {outSign : Bool}
    (hlex : LexMin menu cat e outSign) (hess : Essential e)
    (h0 : (fun _ => false) ∈ menu) (h1 : (fun _ => true) ∈ menu)
    (hbases_sub : ∀ x ∈ bases, x ∈ menu) (hbases_pos : 0 < bases.length)
    (hsingle : ∀ (i : Fin w) (b : Bool), bases.length ≤ 4 * bases.countP (fun x => x i == b))
    (hcap : cat.length.log2 ≤ H) :
    let gs := AffineFrontExtraction.ordered e w Fin.val
    let out := outputID e w Fin.val
    (gs.filter (isPrivRawPairNonlin w gs out)).length ≤ 4 * H := by
  intro gs out
  have hspec := ordered_spec e hlex.1.1
  have hnd_gs : (gs.map AffineFrontExtraction.Gate.id).Nodup := (List.nodup_append.mp hspec.1.1).2.1
  have hconst_01 : (e.observe (fun _ => false)).2 = (e.observe (fun _ => true)).2 := by
    rw [hlex.1.2.2.1 _ h0, hlex.1.2.2.1 _ h1]
  have hout_ge : w ≤ out := (selector_is_gate e hlex.1.1 hconst_01).1
  let bad := gs.filter (isPrivRawPairNonlin w gs out)
  by_cases hw0 : w = 0
  · subst hw0
    have hemp : bad = [] := by
      cases h : bad with
      | nil => rfl
      | cons g _ =>
        have hpred := (List.mem_filter.mp (h ▸ List.Mem.head _)).2
        simp only [isPrivRawPairNonlin, Bool.and_eq_true, decide_eq_true_eq] at hpred
        omega
    change bad.length ≤ 4 * H
    simp [hemp]
  · have hw_pos : 0 < w := by omega
    -- Choose one canonical private raw operand `privOf g` (left if private, else right)
    -- and the complementary disabling operand `otherOf g`!
    let privOf (g : AffineFrontExtraction.Gate) : Fin w :=
      if h : g.l < w ∧ gateUses gs out g.l = 1 then ⟨g.l, h.1⟩
      else if h' : g.r < w then ⟨g.r, h'⟩
      else ⟨0, hw_pos⟩
    -- `disabledAt a g`: flipping `privOf g` leaves `g.op` unchanged when the other operand comes from `a`
    let disabledAt (a : Assignment w) (g : AffineFrontExtraction.Gate) : Bool :=
      decide (∀ b₁ b₂ : Bool,
        if g.l < w ∧ gateUses gs out g.l = 1 then
          if hr : g.r < w then g.op b₁ (a ⟨g.r, hr⟩) = g.op b₂ (a ⟨g.r, hr⟩) else False
        else
          if hl : g.l < w then g.op (a ⟨g.l, hl⟩) b₁ = g.op (a ⟨g.l, hl⟩) b₂ else False)
    -- Step 1: Every `g ∈ bad` is disabled on at least `1/4` of `bases`!
    have hper_g : ∀ g ∈ bad, bases.length ≤ 4 * bases.countP (fun a => disabledAt a g) := by
      intro g hg
      obtain ⟨hg_in, hpred⟩ := List.mem_filter.mp hg
      simp only [isPrivRawPairNonlin, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hpred
      obtain ⟨⟨⟨hnl, hl_lt⟩, hr_lt⟩, hor⟩ := hpred
      have hnl' : isXorOp g.op = false := by cases h : isXorOp g.op <;> simp_all
      obtain ⟨_, _, hop⟩ := essential_ordered e hess g hg_in
      obtain ⟨lS, rS, oS, hform⟩ := essential_nonlinear_form hop hnl'
      by_cases hl_priv : g.l < w ∧ gateUses gs out g.l = 1
      · have hle := hsingle ⟨g.r, hr_lt⟩ rS
        have hmono : bases.countP (fun a => a ⟨g.r, hr_lt⟩ == rS) ≤
            bases.countP (fun a => disabledAt a g) := by
          clear hle hbases_sub hbases_pos hsingle
          induction bases with
          | nil => exact Nat.le_refl 0
          | cons a bs ih =>
            simp only [List.countP_cons]
            by_cases h1 : (a ⟨g.r, hr_lt⟩ == rS) = true
            · have h2 : disabledAt a g = true := by
                have har : a ⟨g.r, hr_lt⟩ = rS := beq_iff_eq.mp h1
                refine decide_eq_true (fun b₁ b₂ => ?_)
                simp only [hl_priv]
                simp only [hr_lt, ↓reduceDIte, hform, har]
                cases rS <;> simp
              simp only [h1, h2, ↓reduceIte]; omega
            · cases disabledAt a g <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] <;> omega
        omega
      · have hle := hsingle ⟨g.l, hl_lt⟩ lS
        have hmono : bases.countP (fun a => a ⟨g.l, hl_lt⟩ == lS) ≤
            bases.countP (fun a => disabledAt a g) := by
          clear hle hbases_sub hbases_pos hsingle
          induction bases with
          | nil => exact Nat.le_refl 0
          | cons a bs ih =>
            simp only [List.countP_cons]
            by_cases h1 : (a ⟨g.l, hl_lt⟩ == lS) = true
            · have h2 : disabledAt a g = true := by
                have hal : a ⟨g.l, hl_lt⟩ = lS := beq_iff_eq.mp h1
                refine decide_eq_true (fun b₁ b₂ => ?_)
                simp only [hl_priv, ↓reduceIte]
                simp only [hl_lt, ↓reduceDIte, hform, hal]
                cases lS <;> simp
              simp only [h1, h2, ↓reduceIte]; omega
            · cases disabledAt a g <;> simp only [h1, Bool.false_eq_true, ↓reduceIte] <;> omega
        omega
    -- Step 2: For any fixed `a ∈ bases`, `(bad.filter (disabledAt a)).length ≤ H`!
    have hper_a : ∀ a ∈ bases, (bad.filter (disabledAt a)).length ≤ H := by
      intro a ha
      let sub := bad.filter (disabledAt a)
      have hsub_nd : (sub.map AffineFrontExtraction.Gate.id).Nodup :=
        hnd_gs.sublist ((List.filter_sublist.trans List.filter_sublist).map _)
      have hpriv_prop (g : AffineFrontExtraction.Gate) (hg : g ∈ sub) :
          g ∈ gs ∧ g.l < w ∧ g.r < w ∧
          ((g.l = (privOf g).val ∧ gateUses gs out g.l = 1) ∨
           (g.r = (privOf g).val ∧ ¬ (g.l < w ∧ gateUses gs out g.l = 1) ∧ gateUses gs out g.r = 1)) ∧
          gateUses gs out (privOf g).val = 1 := by
        obtain ⟨hg_bad, _⟩ := List.mem_filter.mp hg
        obtain ⟨hg_in, hpred⟩ := List.mem_filter.mp hg_bad
        simp only [isPrivRawPairNonlin, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hpred
        obtain ⟨⟨⟨_, hl_lt⟩, hr_lt⟩, hor⟩ := hpred
        by_cases hlp : g.l < w ∧ gateUses gs out g.l = 1
        · refine ⟨hg_in, hl_lt, hr_lt, Or.inl ⟨by simp [privOf, hlp], hlp.2⟩, by simp [privOf, hlp]⟩
        · have hrp : gateUses gs out g.r = 1 := hor.resolve_left (fun h => hlp ⟨hl_lt, h⟩)
          refine ⟨hg_in, hl_lt, hr_lt, Or.inr ⟨by simp [privOf, hlp, hr_lt], hlp, hrp⟩,
            by simp [privOf, hlp, hr_lt, hrp]⟩
      let groups : List (List (Fin w)) := sub.map (fun g => [privOf g])
      have hdisj : groups.Pairwise (fun u v => ∀ i ∈ u, i ∉ v) := by
        have hpw_sub : sub.Pairwise (· ≠ ·) := by
          have haux : ∀ (ls : List AffineFrontExtraction.Gate), (ls.map AffineFrontExtraction.Gate.id).Nodup →
              ls.Pairwise (· ≠ ·) := by
            intro ls hnd'
            induction ls with
            | nil => exact .nil
            | cons x xs ih =>
              obtain ⟨hnot, ht⟩ := List.nodup_cons.mp hnd'
              exact List.pairwise_cons.mpr ⟨fun y hy eq => hnot (eq ▸ List.mem_map_of_mem hy), ih ht⟩
          exact haux sub hsub_nd
        have hpw_raw : ∀ (ls : List AffineFrontExtraction.Gate), (∀ g ∈ ls, g ∈ sub) →
            ls.Pairwise (· ≠ ·) → ls.Pairwise (fun g₁ g₂ => privOf g₁ ≠ privOf g₂) := by
          intro ls hls hpw
          induction ls with
          | nil => exact .nil
          | cons g₁ ls ih =>
            obtain ⟨hh, ht⟩ := List.pairwise_cons.mp hpw
            apply List.pairwise_cons.mpr
            refine ⟨fun g₂ hg₂ heq => ?_, ih (fun g hg => hls g (.tail _ hg)) ht⟩
            have hp1 := hpriv_prop g₁ (hls g₁ (.head _))
            have hp2 := hpriv_prop g₂ (hls g₂ (.tail _ hg₂))
            have hr1 : g₁.l = (privOf g₁).val ∨ g₁.r = (privOf g₁).val :=
              hp1.2.2.2.1.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
            have hr2 : g₂.l = (privOf g₁).val ∨ g₂.r = (privOf g₁).val := by
              rw [heq]; exact hp2.2.2.2.1.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
            exact hh g₂ hg₂ (eq_of_shared_private_raw hnd_gs hp1.2.2.2.2 hp1.1 hp2.1 hr1 hr2)
        exact List.Pairwise.map (fun g => [privOf g])
          (fun g₁ g₂ hne i hi hm => hne ((List.mem_singleton.mp hi).symm.trans (List.mem_singleton.mp hm)))
          (hpw_raw sub (fun _ h => h) hpw_sub)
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
          -- Helper: if raw `v` changed, then `g ∈ sub` AND `v = (privOf g).val`!
          have hchg_is_priv (v : Nat) (hv : v < w) (hne : x ⟨v, hv⟩ ≠ a ⟨v, hv⟩) (hside : g.l = v ∨ g.r = v) :
              g ∈ sub ∧ v = (privOf g).val := by
            have hbit : (List.finRange groups.length).any (fun t => mask t && groups[t].contains ⟨v, hv⟩) = true := by
              cases hb : (List.finRange groups.length).any (fun t => mask t && groups[t].contains ⟨v, hv⟩)
              · exfalso; apply hne; dsimp only [x]; rw [hb]; simp
              · rfl
            obtain ⟨t, _, ht⟩ := List.any_eq_true.mp hbit
            have ht_lt : t.val < sub.length := by simpa [groups] using t.isLt
            have hmem_t : ⟨v, hv⟩ ∈ [privOf sub[t.val]] := by
              have h1 := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp ht).2
              simpa [groups] using h1
            have hv_eq : ⟨v, hv⟩ = privOf sub[t.val] := List.mem_singleton.mp hmem_t
            have hp := hpriv_prop sub[t.val] (List.getElem_mem ht_lt)
            have heq_g : sub[t.val] = g := eq_of_shared_private_raw hnd_gs hp.2.2.2.2 hp.1 hg
              (hp.2.2.2.1.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
              (by rw [← congrArg Fin.val hv_eq]; exact hside)
            exact ⟨heq_g ▸ List.getElem_mem ht_lt, (congrArg Fin.val hv_eq).trans (by rw [heq_g])⟩
          by_cases hgl_chg : ∃ hl : g.l < w, x ⟨g.l, hl⟩ ≠ a ⟨g.l, hl⟩
          · obtain ⟨hl, hne⟩ := hgl_chg
            obtain ⟨hg_sub, hgl_priv⟩ := hchg_is_priv g.l hl hne (Or.inl rfl)
            have hp := hpriv_prop g hg_sub
            have hdist := (essential_ordered e hess g hg).2.1
            -- The OTHER operand `g.r` cannot have changed (since `g.r ≠ g.l = privOf g`)!
            have hgr_unchg : x ⟨g.r, hp.2.2.1⟩ = a ⟨g.r, hp.2.2.1⟩ := by
              apply Classical.byContradiction
              intro hne_r
              have ⟨_, hgr_priv⟩ := hchg_is_priv g.r hp.2.2.1 hne_r (Or.inr rfl)
              exact hdist (hgl_priv.trans hgr_priv.symm)
            have hdis := of_decide_eq_true (List.mem_filter.mp hg_sub).2 (x ⟨g.l, hl⟩) (a ⟨g.l, hl⟩)
            have hlp : g.l < w ∧ gateUses gs out g.l = 1 := ⟨hl, hgl_priv.symm ▸ hp.2.2.2.2⟩
            simp only [hlp] at hdis
            simp only [hp.2.2.1, ↓reduceDIte] at hdis
            simp only [hl, hp.2.2.1, ↓reduceDIte, hgr_unchg]
            exact hdis
          · by_cases hgr_chg : ∃ hr : g.r < w, x ⟨g.r, hr⟩ ≠ a ⟨g.r, hr⟩
            · obtain ⟨hr, hne⟩ := hgr_chg
              obtain ⟨hg_sub, hgr_priv⟩ := hchg_is_priv g.r hr hne (Or.inr rfl)
              have hp := hpriv_prop g hg_sub
              have hdist := (essential_ordered e hess g hg).2.1
              have hgl_unchg : x ⟨g.l, hp.2.1⟩ = a ⟨g.l, hp.2.1⟩ :=
                Classical.byContradiction (fun hne_l => hgl_chg ⟨hp.2.1, hne_l⟩)
              have hdis := of_decide_eq_true (List.mem_filter.mp hg_sub).2 (x ⟨g.r, hr⟩) (a ⟨g.r, hr⟩)
              have hnlp : ¬ (g.l < w ∧ gateUses gs out g.l = 1) := by
                rcases hp.2.2.2.1 with ⟨heq, _⟩ | ⟨_, hnot, _⟩
                · exact False.elim (hdist (heq.trans hgr_priv.symm))
                · exact hnot
              simp only [hnlp, ↓reduceIte] at hdis
              simp only [hp.2.1, ↓reduceDIte] at hdis
              simp only [hp.2.1, hr, ↓reduceDIte, hgl_unchg]
              exact hdis
            · have hl_eq : (if h : g.l < w then x ⟨g.l, h⟩ else evalGates w gs a g.l) =
                  (if h : g.l < w then a ⟨g.l, h⟩ else evalGates w gs a g.l) := by
                split
                next hl => exact Classical.byContradiction (fun h => hgl_chg ⟨hl, h⟩)
                next => rfl
              have hr_eq : (if h : g.r < w then x ⟨g.r, h⟩ else evalGates w gs a g.r) =
                  (if h : g.r < w then a ⟨g.r, h⟩ else evalGates w gs a g.r) := by
                split
                next hr => exact Classical.byContradiction (fun h => hgr_chg ⟨hr, h⟩)
                next => rfl
              rw [hl_eq, hr_eq]
        rw [hout_eq]
        have ha_acc := hlex.1.2.2.1 a (hbases_sub a ha)
        rw [(hspec.2.1 a).1] at ha_acc
        exact ha_acc
      have hlog := flippable_groups_le_log2 a cat groups
        (fun u hu => by obtain ⟨g, _, rfl⟩ := List.mem_map.mp hu; simp) hdisj hacc
      simpa [groups] using Nat.le_trans hlog hcap
    -- Step 3: Double counting `∑_{g ∈ bad} countP_bases(disabled g) = ∑_{a ∈ bases} countP_bad(disabled a)`
    have hswap : ∀ (bs : List (Assignment w)) (gs' : List AffineFrontExtraction.Gate),
        (gs'.map (fun g => bs.countP (fun a => disabledAt a g))).sum =
        (bs.map (fun a => (gs'.filter (disabledAt a)).length)).sum := by
      intro bs gs'
      induction gs' with
      | nil =>
        simp only [List.map_nil, List.sum_nil, List.filter_nil, List.length_nil]
        clear hper_g hper_a
        induction bs with
        | nil => rfl
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Nat.zero_add]; exact ih
      | cons g gs' ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        clear ih hper_g hper_a
        induction bs with
        | nil => simp
        | cons a bs ih2 =>
          rw [List.countP_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.filter_cons]
          cases disabledAt a g <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    have hlow : bad.length * bases.length ≤ 4 * (bad.map (fun g => bases.countP (fun a => disabledAt a g))).sum := by
      have haux : ∀ (ls : List AffineFrontExtraction.Gate), (∀ g ∈ ls, bases.length ≤ 4 * bases.countP (fun a => disabledAt a g)) →
          ls.length * bases.length ≤ 4 * (ls.map (fun g => bases.countP (fun a => disabledAt a g))).sum := by
        intro ls hls
        induction ls with
        | nil => simp
        | cons g ls ih =>
          have h1 := hls g (.head _)
          have h2 := ih (fun x hx => hls x (.tail _ hx))
          simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul, Nat.mul_add]
          omega
      exact haux bad hper_g
    have hhigh : (bases.map (fun a => (bad.filter (disabledAt a)).length)).sum ≤ bases.length * H := by
      have haux : ∀ (bs : List (Assignment w)), (∀ a ∈ bs, (bad.filter (disabledAt a)).length ≤ H) →
          (bs.map (fun a => (bad.filter (disabledAt a)).length)).sum ≤ bs.length * H := by
        intro bs hbs
        induction bs with
        | nil => simp
        | cons a bs ih =>
          have h1 := hbs a (.head _)
          have h2 := ih (fun x hx => hbs x (.tail _ hx))
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
      exact haux bases hper_a
    rw [hswap bases bad] at hlow
    have hcomb : bad.length * bases.length ≤ (4 * H) * bases.length := by
      have := Nat.mul_le_mul_left 4 hhigh
      have eq1 : 4 * (bases.length * H) = (4 * H) * bases.length := by ac_rfl
      omega
    exact Nat.le_of_mul_le_mul_right hcomb hbases_pos

/-- Every raw-pair XOR gate in an `Essential` circuit varies on a menu containing
`0^w` and a 2-row-rich subset `bases ⊆ menu`. -/
theorem raw_pair_xor_varies {w : Nat} {menu bases : List (Assignment w)}
    {e : CutSchedule w} (one : selectors e = 1) (hess : Essential e)
    (h0 : (fun _ => false) ∈ menu)
    (hbases_sub : ∀ x ∈ bases, x ∈ menu)
    (hpair : ∀ (i j : Fin w), i ≠ j → ∃ x ∈ bases, x i = false ∧ x j = true)
    {g : AffineFrontExtraction.Gate}
    (hg : g ∈ AffineFrontExtraction.ordered e w Fin.val)
    (hxor : isXorOp g.op = true) (hl : g.l < w) (hr : g.r < w) :
    variesID w (AffineFrontExtraction.ordered e w Fin.val) menu g.id = true := by
  let gs := AffineFrontExtraction.ordered e w Fin.val
  let out := outputID e w Fin.val
  have hspec := ordered_spec e one
  have hdist : g.l ≠ g.r := (essential_ordered e hess g hg).2.1
  have hne_fin : (⟨g.l, hl⟩ : Fin w) ≠ ⟨g.r, hr⟩ := fun eq => hdist (congrArg Fin.val eq)
  obtain ⟨x, hx_b, hxl, hxr⟩ := hpair ⟨g.l, hl⟩ ⟨g.r, hr⟩ hne_fin
  have hx_m : x ∈ menu := hbases_sub x hx_b
  have hnot_gs (v : Nat) (hv : v < w) : v ∉ gs.map AffineFrontExtraction.Gate.id := by
    have ⟨_, _, hdisj⟩ := List.nodup_append.mp hspec.1.1
    exact fun hm => hdisj v (List.mem_range.mpr hv) v hm rfl
  have heval_raw (y : Assignment w) (v : Nat) (hv : v < w) : evalGates w gs y v = y ⟨v, hv⟩ := by
    unfold evalGates; rw [evalFrom_not_mem gs _ (hnot_gs v hv)]; simp [hv]
  have hsat0 := evalFrom_satisfies gs (List.range w) out hspec.1.1 hspec.1.2
    (fun v => if h : v < w then (fun _ : Fin w => false) ⟨v, h⟩ else false) g hg
  have hsatx := evalFrom_satisfies gs (List.range w) out hspec.1.1 hspec.1.2
    (fun v => if h : v < w then x ⟨v, h⟩ else false) g hg
  change evalGates w gs (fun _ => false) g.id =
    g.op (evalGates w gs (fun _ => false) g.l) (evalGates w gs (fun _ => false) g.r) at hsat0
  change evalGates w gs x g.id =
    g.op (evalGates w gs x g.l) (evalGates w gs x g.r) at hsatx
  rw [heval_raw _ g.l hl, heval_raw _ g.r hr] at hsat0 hsatx
  rw [hxl, hxr] at hsatx
  have hxf := of_decide_eq_true hxor
  have hne : evalGates w gs (fun _ => false) g.id ≠ evalGates w gs x g.id := by
    rw [hsat0, hsatx, hxf false false, hxf false true]
    cases g.op false false <;> decide
  exact decide_eq_true ⟨fun _ => false, h0, x, hx_m, hne⟩

/-! ### Section 4: `PrivateXorProjection.Chart` construction and physical excess bound -/

/-- Predicate: varying private-raw XOR gate (either mixed or raw-pair). -/
noncomputable def isVaryingPrivXor (w : Nat) (gs : List AffineFrontExtraction.Gate) (out : Nat)
    (menu : List (Assignment w)) (g : AffineFrontExtraction.Gate) : Bool :=
  isXorOp g.op && variesID w gs menu g.id &&
    ((decide (g.l < w) && decide (gateUses gs out g.l = 1)) ||
     (decide (g.r < w) && decide (gateUses gs out g.r = 1)))

/-- Construct a `PrivateXorProjection.Chart` contracting every varying private-raw XOR gate
of a `CutSchedule`, preserving `gates`, `selectors`, `observe`, and raw `uses`. -/
private theorem build_varying_priv_xor_chart {w : Nat} (e : CutSchedule w) (one : selectors e = 1)
    (menu : List (Assignment w)) :
    let gs := AffineFrontExtraction.ordered e w Fin.val
    let out := outputID e w Fin.val
    ∃ p : PrivateXorProjection.Chart w w,
      gates p.original = gates e ∧
      selectors p.original = selectors e ∧
      (∀ x, (p.original.observe x).2 = (e.observe x).2) ∧
      (∀ i : Fin w, uses p.original i = uses e i) ∧
      p.Private ∧
      p.varying (fun idx : Fin menu.length => menu[idx]) ∧
      p.pivots.length = (gs.filter (isVaryingPrivXor w gs out menu)).length := by
  intro gs out
  have hspec := ordered_spec e one
  have hrec : ∀ {u : Nat} (c : CutSchedule u) (id : Nat) (name : Fin u → Nat)
      (bank : Fin u → List (Fin w)) (env : Fin menu.length → Assignment u),
      w ≤ id →
      (∀ i : Fin u, (∃ hlt : name i < w, bank i = [⟨name i, hlt⟩]) ∨ (w ≤ name i ∧ bank i = [])) →
      (∀ idx i, env idx i = evalGates w gs menu[idx] (name i)) →
      (∀ g ∈ AffineFrontExtraction.ordered c id name,
        ∀ x : Assignment w, evalGates w gs x g.id = g.op (evalGates w gs x g.l) (evalGates w gs x g.r)) →
      ∃ p : PrivateXorProjection.Chart w u,
        gates p.original = gates c ∧
        selectors p.original = selectors c ∧
        (∀ y : Assignment u, (p.original.observe y).2 = (c.observe y).2) ∧
        (∀ i : Fin u, uses p.original i = uses c i) ∧
        p.bound bank ∧
        (∀ j ∈ p.pivots, uses e j = 1) ∧
        p.varying env ∧
        p.pivots.length = ((AffineFrontExtraction.ordered c id name).filter
          (isVaryingPrivXor w gs out menu)).length := by
    intro u c
    induction c with
    | @outputs u' ls =>
      intro id name bank env _ _ _ _
      exact ⟨.out ls, rfl, rfl, fun _ => rfl, fun _ => rfl, trivial,
        fun _ h => False.elim (List.not_mem_nil h), trivial, rfl⟩
    | @gate u' f l r cut tail ih =>
      intro id name bank env hid hbank henv hsat
      let gHead : AffineFrontExtraction.Gate := ⟨id, f, name l, name r⟩
      let name' : Fin (u' + 1) → Nat := Fin.cases id name
      let bank' : Fin (u' + 1) → List (Fin w) := Fin.cases [] bank
      let env' : Fin menu.length → Assignment (u' + 1) :=
        fun idx => extend (f (env idx l) (env idx r)) (env idx)
      have hbank' : ∀ i : Fin (u' + 1),
          (∃ hlt : name' i < w, bank' i = [⟨name' i, hlt⟩]) ∨ (w ≤ name' i ∧ bank' i = []) :=
        fun i => Fin.cases (Or.inr ⟨hid, rfl⟩) hbank i
      have henv' : ∀ idx i, env' idx i = evalGates w gs menu[idx] (name' i) := by
        intro idx i
        refine Fin.cases ?_ (fun j => henv idx j) i
        simp only [env', name', extend, Fin.cases_zero]
        rw [henv idx l, henv idx r]
        exact (hsat gHead (.head _) menu[idx]).symm
      have hsat' : ∀ g ∈ AffineFrontExtraction.ordered tail (id + 1) name',
          ∀ x : Assignment w, evalGates w gs x g.id = g.op (evalGates w gs x g.l) (evalGates w gs x g.r) :=
        fun g hg => hsat g (.tail _ hg)
      obtain ⟨pt, hgt, hst, hobs, huses, hbd, hpiv_u, hvar, hplen⟩ :=
        ih (id + 1) name' bank' env' (by omega) hbank' henv' hsat'
      -- Decide whether `gHead` is a varying private-raw XOR gate
      by_cases hvpx : isVaryingPrivXor w gs out menu gHead = true
      · have hvpx' := hvpx
        simp only [isVaryingPrivXor, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hvpx'
        obtain ⟨⟨hxor_b, hvar_b⟩, hor⟩ := hvpx'
        have hxor : ∀ a b, f a b = ((a ^^ b) ^^ f false false) := of_decide_eq_true hxor_b
        have hvar_ex : ∃ a b : Fin menu.length,
            f (env a l) (env a r) ≠ f (env b l) (env b r) := by
          obtain ⟨xa, hxa, xb, hxb, hne⟩ := of_decide_eq_true hvar_b
          obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem hxa
          obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hxb
          refine ⟨⟨ia, hia⟩, ⟨ib, hib⟩, ?_⟩
          rw [henv ⟨ia, hia⟩ l, henv ⟨ia, hia⟩ r, henv ⟨ib, hib⟩ l, henv ⟨ib, hib⟩ r]
          have hsa := hsat gHead (.head _) menu[ia]
          have hsb := hsat gHead (.head _) menu[ib]
          dsimp only [gHead] at hsa hsb hne
          change f (evalGates w gs menu[ia] (name l)) (evalGates w gs menu[ia] (name r)) ≠
            f (evalGates w gs menu[ib] (name l)) (evalGates w gs menu[ib] (name r))
          rw [← hsa, ← hsb]
          exact hne
        -- Pick left if `l` is a private raw, otherwise right!
        by_cases hl_priv : name l < w ∧ gateUses gs out (name l) = 1
        · let piv : Fin w := ⟨name l, hl_priv.1⟩
          have hbank_l : bank l = [piv] := by
            rcases hbank l with ⟨hlt, hbl⟩ | ⟨hge, _⟩
            · exact hbl
            · omega
          have hpiv_one : uses e piv = 1 := by rw [hspec.2.2.1 piv]; exact hl_priv.2
          let p : PrivateXorProjection.Chart w u' := .swap piv l r (f false false) cut pt
          have hf_eq : ∀ a b : Bool, (a ^^ (b ^^ f false false)) = f a b := fun a b => by
            rw [hxor a b]; cases a <;> cases b <;> cases f false false <;> rfl
          refine ⟨p, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [p, PrivateXorProjection.Chart.original, gates, hgt]
          · simp [p, PrivateXorProjection.Chart.original, selectors, hst]
          · intro y
            cases cut <;> simp only [p, PrivateXorProjection.Chart.original, CutSchedule.observe, hf_eq] <;>
              exact hobs _
          · intro i; simp [p, PrivateXorProjection.Chart.original, uses, huses i.succ]
          · exact ⟨hbank_l, hbd⟩
          · intro j hj; rcases List.mem_cons.mp hj with rfl | ht; exact hpiv_one; exact hpiv_u j ht
          · refine ⟨?_, ?_⟩
            · obtain ⟨a, b, hne⟩ := hvar_ex
              exact ⟨a, b, by simpa [hf_eq] using hne⟩
            · have heq_env : (fun a => extend (env a l ^^ (env a r ^^ f false false)) (env a)) = env' := by
                funext a; simp [env', hf_eq]
              rw [heq_env]; exact hvar
          · change pt.pivots.length + 1 =
              ((gHead :: AffineFrontExtraction.ordered tail (id + 1) name').filter
                (isVaryingPrivXor w gs out menu)).length
            rw [List.filter_cons, hvpx]
            simp [hplen]
        · have hr_priv : name r < w ∧ gateUses gs out (name r) = 1 := hor.resolve_left hl_priv
          let piv : Fin w := ⟨name r, hr_priv.1⟩
          have hbank_r : bank r = [piv] := by
            rcases hbank r with ⟨hlt, hbr⟩ | ⟨hge, _⟩
            · exact hbr
            · omega
          have hpiv_one : uses e piv = 1 := by rw [hspec.2.2.1 piv]; exact hr_priv.2
          let p : PrivateXorProjection.Chart w u' := .swap piv r l (f false false) cut pt
          have hf_eq_swap : ∀ a b : Bool, (b ^^ (a ^^ f false false)) = f a b := fun a b => by
            rw [hxor a b]; cases a <;> cases b <;> cases f false false <;> rfl
          refine ⟨p, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [p, PrivateXorProjection.Chart.original, gates, hgt]
          · simp [p, PrivateXorProjection.Chart.original, selectors, hst]
          · intro y
            cases cut <;> simp only [p, PrivateXorProjection.Chart.original, CutSchedule.observe, hf_eq_swap] <;>
              exact hobs _
          · intro i
            simp only [p, PrivateXorProjection.Chart.original, uses, huses i.succ]
            omega
          · exact ⟨hbank_r, hbd⟩
          · intro j hj; rcases List.mem_cons.mp hj with rfl | ht; exact hpiv_one; exact hpiv_u j ht
          · refine ⟨?_, ?_⟩
            · obtain ⟨a, b, hne⟩ := hvar_ex
              exact ⟨a, b, by simpa [hf_eq_swap] using hne⟩
            · have heq_env : (fun a => extend (env a r ^^ (env a l ^^ f false false)) (env a)) = env' := by
                funext a; simp [env', hf_eq_swap]
              rw [heq_env]; exact hvar
          · change pt.pivots.length + 1 =
              ((gHead :: AffineFrontExtraction.ordered tail (id + 1) name').filter
                (isVaryingPrivXor w gs out menu)).length
            rw [List.filter_cons, hvpx]
            simp [hplen]
      · -- Not a varying private-raw XOR gate: keep!
        have hvpx_f : isVaryingPrivXor w gs out menu gHead = false := by
          cases h : isVaryingPrivXor w gs out menu gHead <;> simp_all
        let p : PrivateXorProjection.Chart w u' := .keep f l r cut pt
        refine ⟨p, ?_, ?_, ?_, ?_, hbd, hpiv_u, hvar, ?_⟩
        · simp [p, PrivateXorProjection.Chart.original, gates, hgt]
        · simp [p, PrivateXorProjection.Chart.original, selectors, hst]
        · intro y; cases cut <;> exact hobs _
        · intro i; simp [p, PrivateXorProjection.Chart.original, uses, huses i.succ]
        · change pt.pivots.length =
            ((gHead :: AffineFrontExtraction.ordered tail (id + 1) name').filter
              (isVaryingPrivXor w gs out menu)).length
          rw [List.filter_cons, hvpx_f]
          simpa using hplen
  -- Instantiate `hrec` at `e`, `id := w`, `name := Fin.val`, `bank := roots`, `env := fun idx => menu[idx]`
  have hnot_gs (v : Nat) (hv : v < w) : v ∉ gs.map AffineFrontExtraction.Gate.id := by
    have ⟨_, _, hdisj⟩ := List.nodup_append.mp hspec.1.1
    exact fun hm => hdisj v (List.mem_range.mpr hv) v hm rfl
  obtain ⟨p, hgp, hsp, hobsp, husesp, hbdp, hpiv_u, hvarp, hplenp⟩ :=
    hrec e w Fin.val PrivateXorProjection.Chart.roots (fun idx : Fin menu.length => menu[idx])
      (Nat.le_refl w)
      (fun i => Or.inl ⟨i.isLt, rfl⟩)
      (fun idx i => by
        unfold evalGates; rw [evalFrom_not_mem gs _ (hnot_gs i.val i.isLt)]; simp [i.isLt])
      (fun g hg x => evalFrom_satisfies gs (List.range w) out hspec.1.1 hspec.1.2
        (fun v => if h : v < w then x ⟨v, h⟩ else false) g hg)
  have hpriv : p.Private := ⟨hbdp, fun j hj => (husesp j).trans (hpiv_u j hj)⟩
  exact ⟨p, hgp, hsp, hobsp, husesp, hpriv, hvarp, hplenp⟩

/-- Physical excess bound for a `LexMin`, `Essential` circuit on a 2-row-rich menu
containing `0^w`, `1^w`, and a balanced base pool `bases ⊆ menu`:
`excess e + 4 * w ≤ 2 * gates e + T + (menu.length + 11) * H + 1 + err`,
with `err * err ≤ 100 * w * (menu.length * H + 1)`. -/
theorem physical_excess_bound_aligned {w H : Nat} {menu cat bases : List (Assignment w)}
    {e : CutSchedule w} {outSign : Bool}
    (hlex : LexMin menu cat e outSign) (hess : Essential e)
    (h0 : (fun _ => false) ∈ menu) (h1 : (fun _ => true) ∈ menu)
    (hbases_sub : ∀ x ∈ bases, x ∈ menu) (hbases_pos : 0 < bases.length)
    (hsingle : ∀ (i : Fin w) (b : Bool), bases.length ≤ 4 * bases.countP (fun x => x i == b))
    (hpair : ∀ (i j : Fin w), i ≠ j → ∃ x ∈ bases, x i = false ∧ x j = true)
    (hsmall : cat.length.log2 < w) (hcap : cat.length.log2 ≤ H) :
    let gs := AffineFrontExtraction.ordered e w Fin.val
    let out := outputID e w Fin.val
    ∃ err : Nat,
      err * err ≤ 100 * w * (menu.length * H + 1) ∧
      excess e + 4 * w ≤ 2 * gates e + (constPrivMixedXors w gs out menu).length +
        (menu.length + 11) * H + 1 + err := by
  intro gs out
  have hspec := ordered_spec e hlex.1.1
  have hconst_01 : (e.observe (fun _ => false)).2 = (e.observe (fun _ => true)).2 := by
    rw [hlex.1.2.2.1 _ h0, hlex.1.2.2.1 _ h1]
  have hout_ge : w ≤ out := (selector_is_gate e hlex.1.1 hconst_01).1
  -- Step 1: `D_slots + excess e = gates e + 1` from `circuit_census_alignment`
  have halign := circuit_census_alignment e hess hlex.1.2.1 hlex.1.1 hconst_01 (fun _ => false) cat
    (fun y hy => hlex.1.2.2.2 y (by rw [hy]; exact hlex.1.2.2.1 _ h0)) hcap
  have hDK : sumFin w (uses e) + excess e = gates e + 1 := by
    rw [← halign.2.1]; exact halign.2.2.1
  -- Step 2: `2 * w ≤ sumFin w (uses e) + P + 2 * Z` where `P = #{uses = 1}`, `Z = #{uses = 0}`
  let P := (List.finRange w).countP (fun r : Fin w => uses e r == 1)
  let Z := (List.finRange w).countP (fun r : Fin w => uses e r == 0)
  have h2w_le : 2 * w ≤ sumFin w (uses e) + P + 2 * Z := by
    have haux : ∀ {m : Nat} (f : Fin m → Nat),
        2 * m ≤ sumFin m f + (List.finRange m).countP (fun r => f r == 1) +
          2 * (List.finRange m).countP (fun r => f r == 0) := by
      intro m f
      induction m with
      | zero => simp [sumFin]
      | succ m ih =>
        have hfr : List.finRange (m + 1) = (0 : Fin (m + 1)) :: (List.finRange m).map Fin.succ :=
          List.finRange_succ
        rw [hfr, List.countP_cons, List.countP_cons, List.countP_map, List.countP_map, sumFin]
        have ht := ih (fun j => f j.succ)
        change 2 * m ≤ sumFin m (fun j => f j.succ) +
          (List.finRange m).countP (fun r => f r.succ == 1) +
          2 * (List.finRange m).countP (fun r => f r.succ == 0) at ht
        cases h0f : f 0 with
        | zero => simp [Function.comp_def]; omega
        | succ k => cases k with
          | zero => simp [Function.comp_def]; omega
          | succ k' => simp [Function.comp_def]; omega
    exact haux (uses e)
  -- Step 3: `Z ≤ H`
  have hZ_le : Z ≤ H := unused_raw_count_le hlex h0 h1 hcap
  -- Step 4: Express `P` as sum of private raw slots over `g ∈ gs`
  let privSlot (g : AffineFrontExtraction.Gate) : Nat :=
    (if g.l < w ∧ gateUses gs out g.l = 1 then 1 else 0) +
    (if g.r < w ∧ gateUses gs out g.r = 1 then 1 else 0)
  have hP_eq : P = (gs.map privSlot).sum := by
    have hsum_reads (ls : List AffineFrontExtraction.Gate) (p : Nat → Bool) :
        (ls.map (fun g => (if g.l < w ∧ p g.l = true then 1 else 0) +
                          (if g.r < w ∧ p g.r = true then 1 else 0))).sum =
        (((List.finRange w).filter (fun r : Fin w => p r.val)).map (fun r : Fin w => gateReads ls r.val)).sum := by
      induction ls with
      | nil =>
        simp only [List.map_nil, List.sum_nil]
        symm
        have h0s : ∀ (xs : List (Fin w)), (xs.map (fun _ => 0)).sum = 0 := by
          intro xs; induction xs with | nil => rfl | cons _ _ ih => simp [ih]
        simpa [gateReads] using h0s _
      | cons g ls ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        have hstep (xs : List (Fin w)) (hnd : xs.Nodup) (hsub : ∀ r ∈ xs, p r.val = true) :
            (if g.l < w ∧ p g.l = true ∧ ∃ h : g.l < w, ⟨g.l, h⟩ ∈ xs then 1 else 0) +
            (if g.r < w ∧ p g.r = true ∧ ∃ h : g.r < w, ⟨g.r, h⟩ ∈ xs then 1 else 0) +
            (xs.map (fun r : Fin w => gateReads ls r.val)).sum =
            (xs.map (fun r : Fin w => gateReads (g :: ls) r.val)).sum := by
          clear ih
          induction xs with
          | nil => simp
          | cons r xs ih2 =>
            obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
            have ht := ih2 hnd' (fun y hy => hsub y (.tail _ hy))
            rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, gateReads_cons]
            have hpr : p r.val = true := hsub r (.head _)
            have hgl_iff : (g.l < w ∧ p g.l = true ∧ ∃ h : g.l < w, ⟨g.l, h⟩ ∈ r :: xs) ↔
                (g.l = r.val ∨ (g.l < w ∧ p g.l = true ∧ ∃ h : g.l < w, ⟨g.l, h⟩ ∈ xs)) := by
              constructor
              · rintro ⟨hlt, hpl, _, hm⟩
                rcases List.mem_cons.mp hm with heq | hm'
                · exact Or.inl (congrArg Fin.val heq)
                · exact Or.inr ⟨hlt, hpl, hlt, hm'⟩
              · rintro (heq | ⟨hlt, hpl, h, hm'⟩)
                · exact ⟨heq ▸ r.isLt, heq ▸ hpr, heq ▸ r.isLt, by simp [heq]⟩
                · exact ⟨hlt, hpl, h, .tail _ hm'⟩
            have hgr_iff : (g.r < w ∧ p g.r = true ∧ ∃ h : g.r < w, ⟨g.r, h⟩ ∈ r :: xs) ↔
                (g.r = r.val ∨ (g.r < w ∧ p g.r = true ∧ ∃ h : g.r < w, ⟨g.r, h⟩ ∈ xs)) := by
              constructor
              · rintro ⟨hlt, hpr', _, hm⟩
                rcases List.mem_cons.mp hm with heq | hm'
                · exact Or.inl (congrArg Fin.val heq)
                · exact Or.inr ⟨hlt, hpr', hlt, hm'⟩
              · rintro (heq | ⟨hlt, hpr', h, hm'⟩)
                · exact ⟨heq ▸ r.isLt, heq ▸ hpr, heq ▸ r.isLt, by simp [heq]⟩
                · exact ⟨hlt, hpr', h, .tail _ hm'⟩
            have hgl_disj : ¬ (g.l = r.val ∧ ∃ h : g.l < w, ⟨g.l, h⟩ ∈ xs) := by
              rintro ⟨heq, h, hm⟩
              have : (⟨g.l, h⟩ : Fin w) = r := Fin.ext heq
              exact hnot (this ▸ hm)
            have hgr_disj : ¬ (g.r = r.val ∧ ∃ h : g.r < w, ⟨g.r, h⟩ ∈ xs) := by
              rintro ⟨heq, h, hm⟩
              have : (⟨g.r, h⟩ : Fin w) = r := Fin.ext heq
              exact hnot (this ▸ hm)
            have hl_eq : (if g.l < w ∧ p g.l = true ∧ ∃ h : g.l < w, ⟨g.l, h⟩ ∈ r :: xs then 1 else 0) =
                (if g.l = r.val then 1 else 0) +
                (if g.l < w ∧ p g.l = true ∧ ∃ h : g.l < w, ⟨g.l, h⟩ ∈ xs then 1 else 0) := by
              by_cases h1 : g.l = r.val <;>
                by_cases h3 : g.l < w ∧ p g.l = true ∧ ∃ h : g.l < w, ⟨g.l, h⟩ ∈ xs
              · exact False.elim (hgl_disj ⟨h1, h3.2.2⟩)
              · have hm : g.l < w ∧ p g.l = true ∧ ∃ h : g.l < w, ⟨g.l, h⟩ ∈ r :: xs := hgl_iff.mpr (.inl h1)
                rw [ite_eq_left_iff.mpr (fun h => False.elim (h hm)),
                    ite_eq_left_iff.mpr (fun h => False.elim (h h1)),
                    ite_eq_right_iff.mpr (fun h => False.elim (h3 h))]
              · have hm : g.l < w ∧ p g.l = true ∧ ∃ h : g.l < w, ⟨g.l, h⟩ ∈ r :: xs := hgl_iff.mpr (.inr h3)
                rw [ite_eq_left_iff.mpr (fun h => False.elim (h hm)),
                    ite_eq_right_iff.mpr (fun h => False.elim (h1 h)),
                    ite_eq_left_iff.mpr (fun h => False.elim (h h3))]
              · have hnm : ¬ (g.l < w ∧ p g.l = true ∧ ∃ h : g.l < w, ⟨g.l, h⟩ ∈ r :: xs) :=
                  fun h => (hgl_iff.mp h).elim h1 h3
                rw [ite_eq_right_iff.mpr (fun h => False.elim (hnm h)),
                    ite_eq_right_iff.mpr (fun h => False.elim (h1 h)),
                    ite_eq_right_iff.mpr (fun h => False.elim (h3 h))]
            have hr_eq : (if g.r < w ∧ p g.r = true ∧ ∃ h : g.r < w, ⟨g.r, h⟩ ∈ r :: xs then 1 else 0) =
                (if g.r = r.val then 1 else 0) +
                (if g.r < w ∧ p g.r = true ∧ ∃ h : g.r < w, ⟨g.r, h⟩ ∈ xs then 1 else 0) := by
              by_cases h2 : g.r = r.val <;>
                by_cases h4 : g.r < w ∧ p g.r = true ∧ ∃ h : g.r < w, ⟨g.r, h⟩ ∈ xs
              · exact False.elim (hgr_disj ⟨h2, h4.2.2⟩)
              · have hm : g.r < w ∧ p g.r = true ∧ ∃ h : g.r < w, ⟨g.r, h⟩ ∈ r :: xs := hgr_iff.mpr (.inl h2)
                rw [ite_eq_left_iff.mpr (fun h => False.elim (h hm)),
                    ite_eq_left_iff.mpr (fun h => False.elim (h h2)),
                    ite_eq_right_iff.mpr (fun h => False.elim (h4 h))]
              · have hm : g.r < w ∧ p g.r = true ∧ ∃ h : g.r < w, ⟨g.r, h⟩ ∈ r :: xs := hgr_iff.mpr (.inr h4)
                rw [ite_eq_left_iff.mpr (fun h => False.elim (h hm)),
                    ite_eq_right_iff.mpr (fun h => False.elim (h2 h)),
                    ite_eq_left_iff.mpr (fun h => False.elim (h h4))]
              · have hnm : ¬ (g.r < w ∧ p g.r = true ∧ ∃ h : g.r < w, ⟨g.r, h⟩ ∈ r :: xs) :=
                  fun h => (hgr_iff.mp h).elim h2 h4
                rw [ite_eq_right_iff.mpr (fun h => False.elim (hnm h)),
                    ite_eq_right_iff.mpr (fun h => False.elim (h2 h)),
                    ite_eq_right_iff.mpr (fun h => False.elim (h4 h))]
            rw [hl_eq, hr_eq]
            omega
        have hxs_nd : ((List.finRange w).filter (fun r : Fin w => p r.val)).Nodup :=
          (List.nodup_finRange w).filter _
        have hs := hstep ((List.finRange w).filter (fun r : Fin w => p r.val)) hxs_nd
          (fun r hr => (List.mem_filter.mp hr).2)
        have hcond_eq (v : Nat) :
            (v < w ∧ p v = true ∧ ∃ h : v < w, ⟨v, h⟩ ∈ (List.finRange w).filter (fun r : Fin w => p r.val)) ↔
            (v < w ∧ p v = true) :=
          ⟨fun h => ⟨h.1, h.2.1⟩, fun ⟨hlt, hpv⟩ => ⟨hlt, hpv, hlt, List.mem_filter.mpr ⟨List.mem_finRange _, hpv⟩⟩⟩
        simp only [hcond_eq] at hs
        exact hs
    have hsr := hsum_reads gs (fun v => decide (gateUses gs out v = 1))
    have hfilt_eq : (List.finRange w).filter (fun r : Fin w => decide (gateUses gs out r.val = 1)) =
        (List.finRange w).filter (fun r : Fin w => uses e r == 1) := by
      apply List.filter_congr
      intro r _
      apply Bool.eq_iff_iff.mpr
      rw [hspec.2.2.1 r]
      simp only [decide_eq_true_eq, beq_iff_eq]
      exact Iff.rfl
    rw [hfilt_eq] at hsr
    have hone : ∀ r ∈ (List.finRange w).filter (fun r : Fin w => uses e r == 1), gateReads gs r.val = 1 := by
      intro r hr
      have hu1 : uses e r = 1 := beq_iff_eq.mp (List.mem_filter.mp hr).2
      rw [hspec.2.2.1 r, gateUses_eq_gateReads] at hu1
      have hne : out ≠ r.val := by have := r.isLt; omega
      have hne' : outputID e w Fin.val ≠ r.val := hne
      simp only [hne', ↓reduceIte, Nat.add_zero] at hu1
      exact hu1
    have hsum1 : (((List.finRange w).filter (fun r : Fin w => uses e r == 1)).map
        (fun r : Fin w => gateReads gs r.val)).sum = P := by
      rw [List.map_congr_left (f := fun r : Fin w => gateReads gs r.val) (g := fun _ => 1) hone]
      simp only [List.map_const', List.sum_replicate_nat, Nat.mul_one, P, List.countP_eq_length_filter]
    rw [hsum1] at hsr
    simpa [privSlot, decide_eq_true_eq] using hsr.symm
  -- Step 5: Pointwise bound on `privSlot g` over `g ∈ gs`
  have hP_bound : P ≤
      (gs.filter (isVaryingPrivXor w gs out menu)).length +
      (constPrivMixedXors w gs out menu).length +
      (gs.filter (isPrivMixedNonlin w gs out)).length +
      (gs.filter (isDoublyPrivRawXor w gs out)).length +
      2 * (gs.filter (isPrivRawPairNonlin w gs out)).length := by
    rw [hP_eq]
    have hpt : ∀ g ∈ gs,
        privSlot g ≤
          (if isVaryingPrivXor w gs out menu g then 1 else 0) +
          (if isPrivMixedXor w gs out g && !variesID w gs menu g.id then 1 else 0) +
          (if isPrivMixedNonlin w gs out g then 1 else 0) +
          (if isDoublyPrivRawXor w gs out g then 1 else 0) +
          2 * (if isPrivRawPairNonlin w gs out g then 1 else 0) := by
      intro g hg
      dsimp only [privSlot]
      by_cases hll : g.l < w <;> by_cases hrr : g.r < w <;>
        by_cases hlp : gateUses gs out g.l = 1 <;> by_cases hrp : gateUses gs out g.r = 1 <;>
        by_cases hxor : isXorOp g.op = true
      -- Raw-pair XOR: always varies on `menu`!
      · have hvar : variesID w gs menu g.id = true := raw_pair_xor_varies hlex.1.1 hess h0 hbases_sub hpair hg hxor hll hrr
        have h1 : isVaryingPrivXor w gs out menu g = true := by simp [isVaryingPrivXor, hxor, hvar, hll, hlp]
        have h2 : isDoublyPrivRawXor w gs out g = true := by simp [isDoublyPrivRawXor, hxor, hll, hrr, hlp, hrp]
        simp [hll, hrr, hlp, hrp, h1, h2]; omega
      · have hnl : isXorOp g.op = false := by cases h : isXorOp g.op <;> simp_all
        have h1 : isPrivRawPairNonlin w gs out g = true := by simp [isPrivRawPairNonlin, hnl, hll, hrr, hlp]
        simp [hll, hrr, hlp, hrp, h1]
      · have hvar : variesID w gs menu g.id = true := raw_pair_xor_varies hlex.1.1 hess h0 hbases_sub hpair hg hxor hll hrr
        have h1 : isVaryingPrivXor w gs out menu g = true := by simp [isVaryingPrivXor, hxor, hvar, hll, hlp]
        simp [hll, hrr, hlp, hrp, h1]; omega
      · have hnl : isXorOp g.op = false := by cases h : isXorOp g.op <;> simp_all
        have h1 : isPrivRawPairNonlin w gs out g = true := by simp [isPrivRawPairNonlin, hnl, hll, hrr, hlp]
        simp [hll, hrr, hlp, hrp, h1]
      · have hvar : variesID w gs menu g.id = true := raw_pair_xor_varies hlex.1.1 hess h0 hbases_sub hpair hg hxor hll hrr
        have h1 : isVaryingPrivXor w gs out menu g = true := by simp [isVaryingPrivXor, hxor, hvar, hrr, hrp]
        simp [hll, hrr, hlp, hrp, h1]; omega
      · have hnl : isXorOp g.op = false := by cases h : isXorOp g.op <;> simp_all
        have h1 : isPrivRawPairNonlin w gs out g = true := by simp [isPrivRawPairNonlin, hnl, hll, hrr, hrp]
        simp [hll, hrr, hlp, hrp, h1]
      · simp [hll, hrr, hlp, hrp]
      · simp [hll, hrr, hlp, hrp]
      -- Mixed: `g.l < w`, `w ≤ g.r`
      all_goals try (
        have hge : w ≤ g.r := by omega
        by_cases hvar : variesID w gs menu g.id = true
        · have h1 : isVaryingPrivXor w gs out menu g = true := by simp [isVaryingPrivXor, hxor, hvar, hll, hlp]
          simp [hll, hrr, hlp, hrp, h1]; omega
        · have hvf : variesID w gs menu g.id = false := by cases h : variesID w gs menu g.id <;> simp_all
          have h1 : isPrivMixedXor w gs out g = true := by simp [isPrivMixedXor, hxor, hll, hlp, hge]
          simp [hll, hrr, hlp, hrp, h1, hvf]; omega)
      all_goals try (
        have hge : w ≤ g.r := by omega
        have hnl : isXorOp g.op = false := by cases h : isXorOp g.op <;> simp_all
        have h1 : isPrivMixedNonlin w gs out g = true := by simp [isPrivMixedNonlin, hnl, hll, hlp, hge]
        simp [hll, hrr, hlp, hrp, h1]; omega)
      -- Mixed: `w ≤ g.l`, `g.r < w`
      all_goals try (
        have hge : w ≤ g.l := by omega
        by_cases hvar : variesID w gs menu g.id = true
        · have h1 : isVaryingPrivXor w gs out menu g = true := by simp [isVaryingPrivXor, hxor, hvar, hrr, hrp]
          simp [hll, hrr, hlp, hrp, h1]; omega
        · have hvf : variesID w gs menu g.id = false := by cases h : variesID w gs menu g.id <;> simp_all
          have h1 : isPrivMixedXor w gs out g = true := by simp [isPrivMixedXor, hxor, hrr, hrp, hge]
          simp [hll, hrr, hlp, hrp, h1, hvf]; omega)
      all_goals try (
        have hge : w ≤ g.l := by omega
        have hnl : isXorOp g.op = false := by cases h : isXorOp g.op <;> simp_all
        have h1 : isPrivMixedNonlin w gs out g = true := by simp [isPrivMixedNonlin, hnl, hrr, hrp, hge]
        simp [hll, hrr, hlp, hrp, h1]; omega)
      all_goals (simp [hll, hrr, hlp, hrp]; try omega)
    have hsum_le : ∀ (ls : List AffineFrontExtraction.Gate),
        (∀ g ∈ ls, privSlot g ≤
          (if isVaryingPrivXor w gs out menu g then 1 else 0) +
          (if isPrivMixedXor w gs out g && !variesID w gs menu g.id then 1 else 0) +
          (if isPrivMixedNonlin w gs out g then 1 else 0) +
          (if isDoublyPrivRawXor w gs out g then 1 else 0) +
          2 * (if isPrivRawPairNonlin w gs out g then 1 else 0)) →
        (ls.map privSlot).sum ≤
          (ls.filter (isVaryingPrivXor w gs out menu)).length +
          (ls.filter (fun g => isPrivMixedXor w gs out g && !variesID w gs menu g.id)).length +
          (ls.filter (isPrivMixedNonlin w gs out)).length +
          (ls.filter (isDoublyPrivRawXor w gs out)).length +
          2 * (ls.filter (isPrivRawPairNonlin w gs out)).length := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons g ls ih =>
        have h1 := hls g (.head _)
        have h2 := ih (fun x hx => hls x (.tail _ hx))
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases ha : isVaryingPrivXor w gs out menu g <;>
          cases hb : (isPrivMixedXor w gs out g && !variesID w gs menu g.id) <;>
          cases hc : isPrivMixedNonlin w gs out g <;>
          cases hd : isDoublyPrivRawXor w gs out g <;>
          cases he : isPrivRawPairNonlin w gs out g <;>
          simp only [ha, hb, hc, hd, he, Bool.false_eq_true, ↓reduceIte, List.length_cons] at h1 ⊢ <;> omega
    exact hsum_le gs hpt
  -- Step 6: Apply the individual bounds and `PrivateXorProjection.Chart.deleted_gate_bound`!
  have hpmn_le : (gs.filter (isPrivMixedNonlin w gs out)).length ≤ menu.length * H :=
    private_mixed_nonlinear_count_le hlex hess h0 h1 hsmall hcap
  have hdpx_le : (gs.filter (isDoublyPrivRawXor w gs out)).length ≤ H :=
    doubly_private_raw_xor_le hlex h0 h1 hcap
  have hprn_le : (gs.filter (isPrivRawPairNonlin w gs out)).length ≤ 4 * H :=
    private_raw_pair_nonlin_le hlex hess h0 h1 hbases_sub hbases_pos hsingle hcap
  obtain ⟨p, hgp, hsp, hobsp, _, hprivp, hvarp, hplenp⟩ := build_varying_priv_xor_chart e hlex.1.1 menu
  have hplenp' : p.pivots.length = (gs.filter (isVaryingPrivXor w gs out menu)).length := hplenp
  have hmenu_pos : 0 < menu.length := List.length_pos_of_mem h0
  have hraws : ∀ j : Fin w, ∃ a b : Fin menu.length, menu[a] j ≠ menu[b] j := by
    obtain ⟨i0, hi0, h0eq⟩ := List.getElem_of_mem h0
    obtain ⟨i1, hi1, h1eq⟩ := List.getElem_of_mem h1
    intro j
    refine ⟨⟨i0, hi0⟩, ⟨i1, hi1⟩, ?_⟩
    change menu[i0] j ≠ menu[i1] j
    rw [h0eq, h1eq]; intro h; cases h
  have hdef := PrivateXorProjection.Chart.deleted_gate_bound p hprivp (hsp.trans hlex.1.1)
    (fun bs => bs = [outSign]) (fun idx : Fin menu.length => menu[idx]) hmenu_pos hraws hvarp
    (fun a => by rw [hobsp]; exact hlex.1.2.2.1 _ (List.getElem_mem a.isLt))
    cat (fun x hx => hlex.1.2.2.2 x (by rw [← hobsp]; exact hx)) hcap
  have hmul_dist : (menu.length + 11) * H = menu.length * H + 11 * H := Nat.add_mul menu.length 11 H
  refine ⟨2 * w + p.pivots.length - gates p.original, hdef, ?_⟩
  omega

end PnpResearch.PrivateXorRewriteC

