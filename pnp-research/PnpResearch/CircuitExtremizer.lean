import PnpResearch.GateListIR
import PnpResearch.IsolationEntropy
import PnpResearch.SameRawPorts
import PnpResearch.RawReaderCensus
import PnpResearch.PrivateXorSelection

/-! Lexicographic circuit extremizer `(gates, varyingCount, excess)` over
admissible trimmed single-output circuits, plus exact alignment of gate,
raw-slot, mixed-reader, and suffix counts between `AffineFrontExtraction`,
`SameRawPorts`, `RawReaderCensus`, and `SameRawNormalization`. -/

namespace PnpResearch.CircuitExtremizer

open GroupForest PinMatchingAudit SameRawNormalization NormalizeBinaryDAG
open GateListIR
open scoped Classical

/-- A trimmed single-output `CutSchedule w` accepting `menu` with output bit
`outSign` and accepting only inputs covered by `cat`. -/
def Admissible {w : Nat} (menu cat : List (Assignment w)) (d : CutSchedule w) (outSign : Bool) : Prop :=
  selectors d = 1 ∧
  Trimmed d ∧
  (∀ x ∈ menu, (d.observe x).2 = [outSign]) ∧
  (∀ x, (d.observe x).2 = [outSign] → x ∈ cat)

/-- Whether gate index `i` (in chronological `values` order) varies across `menu`. -/
noncomputable def variesAt {w : Nat} (menu : List (Assignment w)) (d : CutSchedule w) (i : Nat) : Bool :=
  decide (∃ a ∈ menu, ∃ b ∈ menu,
    (values d a).getD i false ≠ (values d b).getD i false)

/-- Number of gates of `d` whose output bit is non-constant on `menu`. -/
noncomputable def varyingCount {w : Nat} (menu : List (Assignment w)) (d : CutSchedule w) : Nat :=
  ((List.range (gates d)).filter (fun i => variesAt menu d i)).length

theorem varyingCount_eq_of_values_eq {w : Nat} (menu : List (Assignment w))
    {d e : CutSchedule w} (hsz : gates e = gates d) (hval : ∀ x, values e x = values d x) :
    varyingCount menu e = varyingCount menu d := by
  simp only [varyingCount, hsz, variesAt]
  congr 1
  apply List.filter_congr
  intro i _
  simp only [hval]

/-- Lexicographic minimality in `(gates, varyingCount menu, excess)` over all
admissible trimmed single-output circuits for `(menu, cat)`. -/
def LexMin {w : Nat} (menu cat : List (Assignment w)) (d : CutSchedule w) (outSign : Bool) : Prop :=
  Admissible menu cat d outSign ∧
  (∀ e os, Admissible menu cat e os → gates d ≤ gates e) ∧
  (∀ e os, Admissible menu cat e os → gates e = gates d → varyingCount menu d ≤ varyingCount menu e) ∧
  (∀ e os, Admissible menu cat e os → gates e = gates d → varyingCount menu e = varyingCount menu d →
    excess d ≤ excess e)

/-- If every `x : Assignment w` belongs to `cat`, then `w ≤ cat.length.log2`. -/
theorem width_le_log2_of_full {w : Nat} (cat : List (Assignment w)) (hfull : ∀ x : Assignment w, x ∈ cat) :
    w ≤ cat.length.log2 := by
  let all := (List.finRange (2 ^ w)).map (indexAssignment w)
  have hnd : all.Nodup := by
    apply List.Pairwise.map _ _ (List.nodup_finRange _)
    intro a b hne heq
    apply hne
    have := congrArg assignmentIndex heq
    simpa [assignmentIndex_indexAssignment] using this
  have hle : 2 ^ w ≤ cat.length := by
    have h1 := hnd.length_le_of_subset (fun x _ => hfull x)
    simpa [all] using h1
  exact (Nat.le_log2 (by have := Nat.two_pow_pos w; omega)).mpr hle

private theorem observe_len_eq_selectors {w : Nat} (d : CutSchedule w) (x : Assignment w) :
    (d.observe x).2.length = selectors d := by
  induction d with
  | outputs => simp [CutSchedule.observe, selectors]
  | gate _ _ _ cut _ ih => cases cut <;> exact ih _

private theorem gates_core_eq_size {w : Nat} (net : Net w) : gates net.core = net.size := by
  induction net with
  | outputs => rfl
  | gate _ _ _ _ _ ih => exact congrArg (· + 1) ih

/-- Turn any trimmed `Net w` accepting `menu` into an admissible `Net.core`
schedule when `cat.length.log2 < w` and `menu` is nonempty. -/
private theorem admissible_of_net {w : Nat} (menu cat : List (Assignment w))
    (hne : menu ≠ []) (hsmall : cat.length.log2 < w)
    (net : Net w) (htr : net.Trimmed) (accept : List Bool → Prop)
    (hlen : ∀ x, (net.eval x).length = 1)
    (hyes : ∀ x ∈ menu, accept (net.eval x))
    (hcov : ∀ x, accept (net.eval x) → x ∈ cat) :
    ∃ outSign : Bool, Admissible menu cat net.core outSign := by
  obtain ⟨x0, hx0⟩ := List.exists_mem_of_ne_nil menu hne
  have hsel_le : selectors net.core ≤ 1 := by
    have h1 := net.selector_bound x0
    rw [hlen x0] at h1
    exact h1
  have hsel1 : selectors net.core = 1 := by
    apply Classical.byContradiction
    intro hne1
    have hsel0 : selectors net.core = 0 := by omega
    have hempty : ∀ x, (net.core.observe x).2 = [] := fun x =>
      List.length_eq_zero_iff.mp ((observe_len_eq_selectors net.core x).trans hsel0)
    have hconst : ∀ x, net.eval x = net.eval x0 := fun x => by
      rw [← net.core_eval x, ← net.core_eval x0, hempty x, hempty x0]
    have hfull : ∀ x, x ∈ cat := fun x => hcov x (hconst x ▸ hyes x0 hx0)
    have hle := width_le_log2_of_full cat hfull
    omega
  have hbit (x : Assignment w) : ∃ b : Bool, (net.core.observe x).2 = [b] :=
    List.length_eq_one_iff.mp ((observe_len_eq_selectors net.core x).trans hsel1)
  obtain ⟨b0, hb0⟩ := hbit x0
  have hb0_acc : accept (net.decode [b0]) := by
    have h := hyes x0 hx0
    rw [← net.core_eval x0, hb0] at h
    exact h
  have hnot_other : ¬ accept (net.decode [!b0]) := by
    intro hother
    have hfull : ∀ x, x ∈ cat := by
      intro x
      obtain ⟨bx, hbx⟩ := hbit x
      apply hcov x
      rw [← net.core_eval x, hbx]
      by_cases eq : bx = b0
      · exact eq ▸ hb0_acc
      · have : bx = !b0 := by cases bx <;> cases b0 <;> simp_all
        exact this ▸ hother
    have hle := width_le_log2_of_full cat hfull
    omega
  refine ⟨b0, hsel1, net.core_trimmed htr, ?_, ?_⟩
  · intro x hx
    obtain ⟨bx, hbx⟩ := hbit x
    have hacc : accept (net.decode [bx]) := by
      have h := hyes x hx
      rw [← net.core_eval x, hbx] at h
      exact h
    have heq : bx = b0 := by
      cases bx <;> cases b0 <;> simp_all
    rw [hbx, heq]
  · intro x hobs
    apply hcov x
    rw [← net.core_eval x, hobs]
    exact hb0_acc

/-- Any single-output `Net w` accepting `menu` and contained in `cat` has size
at least `gates d` when `d` is `LexMin`. -/
theorem net_size_ge_of_lexMin {w : Nat} {menu cat : List (Assignment w)}
    {d : CutSchedule w} {outSign : Bool}
    (hlex : LexMin menu cat d outSign) (hne : menu ≠ []) (hsmall : cat.length.log2 < w)
    (net : Net w) (accept : List Bool → Prop)
    (hlen : ∀ x, (net.eval x).length = 1)
    (hyes : ∀ x ∈ menu, accept (net.eval x))
    (hcov : ∀ x, accept (net.eval x) → x ∈ cat) :
    gates d ≤ net.size := by
  obtain ⟨net', htr, hsz, heq⟩ := NormalizeBinaryDAG.trim net
  obtain ⟨os', hadm⟩ := admissible_of_net menu cat hne hsmall net' htr accept
    (fun x => by rw [heq x]; exact hlen x)
    (fun x hx => by rw [heq x]; exact hyes x hx)
    (fun x hx => hcov x (heq x ▸ hx))
  have hmin := hlex.2.1 net'.core os' hadm
  rw [gates_core_eq_size] at hmin
  omega

/-- Any `LexMin` circuit is `SignedMinimum` for its own Boolean function. -/
theorem signedMinimum_of_lexMin {w : Nat} {menu cat : List (Assignment w)}
    {d : CutSchedule w} {outSign : Bool}
    (hlex : LexMin menu cat d outSign) (hne : menu ≠ []) (hsmall : cat.length.log2 < w) :
    SignedMinimum d := by
  intro net heq
  exact net_size_ge_of_lexMin hlex hne hsmall net (fun bs => bs = [outSign])
    (fun x => by rw [heq x, observe_len_eq_selectors, hlex.1.1])
    (fun x hx => by rw [heq x]; exact hlex.1.2.2.1 x hx)
    (fun x hx => hlex.1.2.2.2 x (heq x ▸ hx))

private def renameSched {w v : Nat} (d : CutSchedule w) (wire : Fin w → Fin v) : CutSchedule v :=
  match d with
  | .outputs outs => .outputs (outs.map wire)
  | .gate op i j cut rest =>
      .gate op (wire i) (wire j) cut (renameSched rest (Fin.cases 0 (fun i => (wire i).succ)))

private theorem renameSched_spec {w v : Nat} (d : CutSchedule w) (wire : Fin w → Fin v) :
    gates (renameSched d wire) = gates d ∧
      ∀ x, ((renameSched d wire).observe x).2 = (d.observe (fun i => x (wire i))).2 := by
  induction d generalizing v with
  | outputs => exact ⟨rfl, fun _ => by simp [renameSched, CutSchedule.observe, List.map_map, Function.comp_def]⟩
  | gate f i j cut rest ih =>
    obtain ⟨sz, ok⟩ := ih (Fin.cases (0 : Fin (v + 1)) (fun i => (wire i).succ))
    refine ⟨congrArg (· + 1) sz, fun x => ?_⟩
    let a := f (x (wire i)) (x (wire j))
    have h := ok (extend a x)
    have hf : (fun k => extend a x (Fin.cases (0 : Fin (v + 1)) (fun j => (wire j).succ) k)) =
        extend a (fun j => x (wire j)) := funext (fun k => Fin.cases rfl (fun _ => rfl) k)
    rw [hf] at h
    cases cut <;> exact h

private theorem prune_dead_gate {w : Nat} (d : CutSchedule w) (hdead : 0 ∈ internalUses d) :
    ∃ e : CutSchedule w, gates e < gates d ∧ ∀ x, (e.observe x).2 = (d.observe x).2 := by
  induction d with
  | outputs => contradiction
  | gate f i j cut rest ih =>
    rcases List.mem_cons.mp hdead with h0 | htail
    · let wire : Fin (_ + 1) → Fin _ := Fin.cases i id
      obtain ⟨sz, ok⟩ := renameSched_spec rest wire
      refine ⟨renameSched rest wire, by simp only [gates]; omega, fun x => ?_⟩
      have h := AnchorProjection.agreement_on_reads rest (fun k => x (wire k))
        (extend (f (x i) (x j)) x)
        (fun k => Fin.cases (fun pos => False.elim (by omega)) (fun _ _ => rfl) k)
      cases cut <;> exact (ok x).trans h
    · obtain ⟨sm, hlt, ok⟩ := ih htail
      refine ⟨.gate f i j cut sm, Nat.succ_lt_succ hlt, fun x => ?_⟩
      cases cut <;> exact ok _

/-- Any untrimmed single-output candidate for `(menu, cat)` has size strictly
greater than a `LexMin` circuit. -/
theorem untrimmed_size_gt_of_lexMin {w : Nat} {menu cat : List (Assignment w)}
    {d : CutSchedule w} {outSign : Bool}
    (hlex : LexMin menu cat d outSign) (hne : menu ≠ []) (hsmall : cat.length.log2 < w)
    (c : CutSchedule w) (hsel : selectors c = 1) (os : Bool)
    (hyes : ∀ x ∈ menu, (c.observe x).2 = [os])
    (hcov : ∀ x, (c.observe x).2 = [os] → x ∈ cat)
    (huntr : ¬ Trimmed c) :
    gates d < gates c := by
  have hdead : 0 ∈ internalUses c := by
    apply Classical.byContradiction
    intro hnot
    apply huntr
    intro k hk
    by_cases hk0 : k = 0
    · exact False.elim (hnot (hk0 ▸ hk))
    · omega
  obtain ⟨c', hlt, heq⟩ := prune_dead_gate c hdead
  obtain ⟨net, _, hsz, hnev⟩ := NormalizeBinaryDAG.normalized_trimmed c'
  have hge := net_size_ge_of_lexMin hlex hne hsmall net (fun bs => bs = [os])
    (fun x => by rw [hnev x, heq x, observe_len_eq_selectors, hsel])
    (fun x hx => by rw [hnev x, heq x]; exact hyes x hx)
    (fun x hx => hcov x ((hnev x ▸ hx).symm.trans (heq x) |>.symm))
  omega

/-- Construct the lexicographic extremizer `(gates, varyingCount, excess)` in
normal form, with `Essential`, `SignedMinimum`, `Trimmed`, and `PinBound`
holding simultaneously for every empirical mask family. -/
theorem exists_lex_extremizer {w : Nat} (d₀ : CutSchedule w) (one : selectors d₀ = 1)
    (accept : List Bool → Prop) (menu cat : List (Assignment w))
    (hne : menu ≠ []) (hsmall : cat.length.log2 < w)
    (hyes : ∀ x ∈ menu, accept (d₀.observe x).2)
    (hcov : ∀ x, accept (d₀.observe x).2 → x ∈ cat) :
    ∃ (e : CutSchedule w) (outSign : Bool),
      LexMin menu cat e outSign ∧
      Essential e ∧
      SignedMinimum e ∧
      gates e ≤ gates d₀ ∧
      ∀ trials pinLow bothPin fireLow bothFire,
        PhysicalPinCredit.Frequencies w trials pinLow bothPin fireLow bothFire →
        SameRawPorts.PinBound e trials pinLow bothPin fireLow bothFire := by
  obtain ⟨net0, htr0, hsz0, heq0⟩ := NormalizeBinaryDAG.normalized_trimmed d₀
  obtain ⟨os0, hadm0⟩ := admissible_of_net menu cat hne hsmall net0 htr0 accept
    (fun x => by rw [heq0 x, observe_len_eq_selectors, one])
    (fun x hx => by rw [heq0 x]; exact hyes x hx)
    (fun x hx => hcov x (heq0 x ▸ hx))
  have hex_size : ∃ s, ∃ c os, Admissible menu cat c os ∧ gates c = s :=
    ⟨gates net0.core, net0.core, os0, hadm0, rfl⟩
  let sMin := IsolationEntropy.natMin hex_size
  have hsMin_spec : ∃ c os, Admissible menu cat c os ∧ gates c = sMin := IsolationEntropy.natMin_spec hex_size
  have hsMin_le : ∀ c os, Admissible menu cat c os → sMin ≤ gates c := fun c os h =>
    IsolationEntropy.natMin_le hex_size ⟨c, os, h, rfl⟩
  have hsMin_d0 : sMin ≤ gates d₀ := by
    have h1 := hsMin_le net0.core os0 hadm0
    rw [gates_core_eq_size] at h1
    omega
  have hex_var : ∃ v, ∃ c os, Admissible menu cat c os ∧ gates c = sMin ∧ varyingCount menu c = v := by
    obtain ⟨c, os, h1, h2⟩ := hsMin_spec
    exact ⟨varyingCount menu c, c, os, h1, h2, rfl⟩
  let vMin := IsolationEntropy.natMin hex_var
  have hvMin_spec : ∃ c os, Admissible menu cat c os ∧ gates c = sMin ∧ varyingCount menu c = vMin :=
    IsolationEntropy.natMin_spec hex_var
  have hvMin_le : ∀ c os, Admissible menu cat c os → gates c = sMin → vMin ≤ varyingCount menu c :=
    fun c os h1 h2 => IsolationEntropy.natMin_le hex_var ⟨c, os, h1, h2, rfl⟩
  have hex_exc : ∃ k, ∃ c os, Admissible menu cat c os ∧ gates c = sMin ∧
      varyingCount menu c = vMin ∧ excess c = k := by
    obtain ⟨c, os, h1, h2, h3⟩ := hvMin_spec
    exact ⟨excess c, c, os, h1, h2, h3, rfl⟩
  let kMin := IsolationEntropy.natMin hex_exc
  obtain ⟨d1, outSign, hadm1, hsz1, hvar1, hexc1⟩ := IsolationEntropy.natMin_spec hex_exc
  have hkMin_le : ∀ c os, Admissible menu cat c os → gates c = sMin →
      varyingCount menu c = vMin → kMin ≤ excess c :=
    fun c os h1 h2 h3 => IsolationEntropy.natMin_le hex_exc ⟨c, os, h1, h2, h3, rfl⟩
  have hlex1 : LexMin menu cat d1 outSign :=
    ⟨hadm1, fun e os he => hsz1.symm ▸ hsMin_le e os he,
      fun e os he hsz => hvar1.symm ▸ hvMin_le e os he (hsz.trans hsz1),
      fun e os he hsz hv => hexc1.symm ▸ hkMin_le e os he (hsz.trans hsz1) (hv.trans hvar1)⟩
  have hsm1 : SignedMinimum d1 := signedMinimum_of_lexMin hlex1 hne hsmall
  obtain ⟨e, hess, hsme, htre, hsze, hexce, hsame, hpin⟩ :=
    SameRawPorts.normalize_pin_bound d1 hsm1 hadm1.2.1 hadm1.1
  have hsele : selectors e = 1 := by
    let x0 : Assignment w := fun _ => false
    rw [← observe_len_eq_selectors e x0, (hsame x0).1, observe_len_eq_selectors, hadm1.1]
  have hadme : Admissible menu cat e outSign :=
    ⟨hsele, htre,
      fun x hx => by rw [(hsame x).1]; exact hadm1.2.2.1 x hx,
      fun x hx => hadm1.2.2.2 x ((hsame x).1 ▸ hx)⟩
  have hvare : varyingCount menu e = vMin :=
    (varyingCount_eq_of_values_eq menu hsze (fun x => (hsame x).2)).trans hvar1
  have hlexe : LexMin menu cat e outSign :=
    ⟨hadme,
      fun c os hc => by rw [hsze, hsz1]; exact hsMin_le c os hc,
      fun c os hc hsz => by rw [hvare]; exact hvMin_le c os hc (hsz.trans (hsze.trans hsz1)),
      fun c os hc hsz hv => by
        have hle1 : kMin ≤ excess c := hkMin_le c os hc (hsz.trans (hsze.trans hsz1)) (hv.trans hvare)
        omega⟩
  exact ⟨e, outSign, hlexe, hess, hsme, by omega, hpin⟩

/-! ### Section 2: Exact alignment of gate, slot, mixed-reader, and suffix counts -/

/-- If `d` assigns the same output to `0^w` and `1^w`, its unique selector
must be a computed gate (`≥ w`), never a raw input wire. -/
theorem selector_is_gate {w : Nat} (d : CutSchedule w) (one : selectors d = 1)
    (hconst : (d.observe (fun _ => false)).2 = (d.observe (fun _ => true)).2) :
    w ≤ outputID d w Fin.val ∧
      ∀ p ∈ SameRawPorts.selectorsAt d (fun i => .raw i.val), ∀ x, p ≠ .raw x := by
  have hspec := ordered_spec d one
  have hout_ge : w ≤ outputID d w Fin.val := by
    apply Classical.byContradiction
    intro hlt
    have hlt' : outputID d w Fin.val < w := by omega
    have h0 := (hspec.2.1 (fun _ => false)).1
    have h1 := (hspec.2.1 (fun _ => true)).1
    have hnot : outputID d w Fin.val ∉ (AffineFrontExtraction.ordered d w Fin.val).map
        AffineFrontExtraction.Gate.id := by
      have ⟨_, _, hdisj⟩ := List.nodup_append.mp hspec.1.1
      exact fun hm => hdisj _ (List.mem_range.mpr hlt') _ hm rfl
    have hv0 : evalGates w (AffineFrontExtraction.ordered d w Fin.val) (fun _ => false)
        (outputID d w Fin.val) = false := by
      unfold evalGates
      rw [evalFrom_not_mem _ _ hnot]
      simp [hlt']
    have hv1 : evalGates w (AffineFrontExtraction.ordered d w Fin.val) (fun _ => true)
        (outputID d w Fin.val) = true := by
      unfold evalGates
      rw [evalFrom_not_mem _ _ hnot]
      simp [hlt']
    rw [hv0] at h0
    rw [hv1] at h1
    rw [h0, h1] at hconst
    cases hconst
  refine ⟨hout_ge, ?_⟩
  -- Relate `selectorsAt` and `outputNames` by simultaneous induction
  have hrel : ∀ {u : Nat} (c : CutSchedule u) (id : Nat) (name : Fin u → Nat)
      (env : Fin u → PhysicalPinSavings.Port),
      (∀ i, (name i < w ↔ ∃ x, env i = .raw x)) →
      (w ≤ id) →
      ∀ p ∈ SameRawPorts.selectorsAt c env, (∃ x, p = .raw x) →
        ∃ q ∈ AnchorFailure.outputNames c id name, q < w := by
    intro u c
    induction c with
    | outputs ls =>
      intro id name env halign _ p hp ⟨x, hx⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      exact ⟨name i, List.mem_map.mpr ⟨i, hi, rfl⟩, (halign i).mpr ⟨x, hx⟩⟩
    | gate _ _ _ _ tail ih =>
      intro id name env halign hwid p hp hraw
      apply ih (id + 1) (Fin.cases (motive := fun _ => Nat) id name)
        (Fin.cases (motive := fun _ => PhysicalPinSavings.Port) (.gate (gates tail + 1)) env)
        _ (by omega) p hp hraw
      intro i
      refine Fin.cases ?_ (fun j => halign j) i
      constructor
      · intro h; simp only [Fin.cases_zero] at h; omega
      · rintro ⟨x, hx⟩; cases hx
  intro p hp x hpx
  obtain ⟨q, hq, hqlt⟩ := hrel d w Fin.val (fun i => .raw i.val)
    (fun i => ⟨fun _ => ⟨i.val, rfl⟩, fun _ => i.isLt⟩) (Nat.le_refl w) p hp ⟨x, hpx⟩
  have hsingle : AnchorFailure.outputNames d w Fin.val = [outputID d w Fin.val] := by
    have haux : ∀ {u : Nat} (c : CutSchedule u) (id : Nat) (name : Fin u → Nat),
        selectors c = 1 → AnchorFailure.outputNames c id name = [outputID c id name] := by
      intro u c
      induction c with
      | outputs ls =>
        intro id name h1
        obtain ⟨o, rfl⟩ := List.length_eq_one_iff.mp h1
        rfl
      | gate _ _ _ _ _ ih => intro id name h1; exact ih _ _ h1
    exact haux d w Fin.val one
  rw [hsingle, List.mem_singleton] at hq
  omega

/-- Simultaneous alignment between `PhysicalPinSavings.trace` and
`AffineFrontExtraction.ordered`, plus `rawInputs` and `sumFin uses`. -/
theorem circuit_census_alignment {w H : Nat} (e : CutSchedule w)
    (hess : Essential e) (htr : Trimmed e) (one : selectors e = 1)
    (hconst : (e.observe (fun _ => false)).2 = (e.observe (fun _ => true)).2)
    (anchor : Assignment w) (cat : List (Assignment w))
    (covers : ∀ y, (e.observe y).2 = (e.observe anchor).2 → y ∈ cat)
    (cap : cat.length.log2 ≤ H) :
    let s := gates e
    let gs := PhysicalPinSavings.gateIDs e
    let F := ((AffineFrontExtraction.ordered e w Fin.val).filterMap (fun g => g.pick w)).length
    let u := gates (AffineFrontExtraction.suffix e)
    let D_slots := PhysicalPinCredit.total gs (fun g => (SameRawPorts.rawInputs e g).length)
    let G := gs.countP (fun g => PhysicalPinSavings.nonlinearAt e g && !(SameRawPorts.rawInputs e g).isEmpty)
    let Q := gs.countP (fun g => PhysicalPinSavings.nonlinearAt e g && ((SameRawPorts.rawInputs e g).length == 2))
    let R := gs.countP (fun g => (SameRawPorts.rawInputs e g).length == 2)
    let J := (PhysicalPinSavings.trace e (fun i => .raw i.val)).countP RawReaderCensus.mixed
    let K := excess e
    w ≤ outputID e w Fin.val ∧
    D_slots = sumFin w (GroupForest.uses e) ∧
    D_slots + K = s + 1 ∧
    R = F + Q ∧
    D_slots = 2 * F + 2 * Q + J ∧
    u + F = s ∧
    2 * u + 1 = s + K + J + 2 * Q ∧
    2 * w + J ≤ s + K + 2 * G + 2 * H + 1 := by
  have ⟨hout_ge, hsel_noraw⟩ := selector_is_gate e one hconst
  let ns := PhysicalPinSavings.trace e (fun i => .raw i.val)
  let gs := PhysicalPinSavings.gateIDs e
  have hnd_ns : (ns.map PhysicalPinSavings.Node.id).Nodup := PhysicalPinSavings.ids_distinct e
  -- Helper: `rawInputs e v.id = v.raw` and `nonlinearAt e v.id = RawReaderCensus.nonlinear v` for `v ∈ ns`
  have hfind_v (v : PhysicalPinSavings.Node) (hv : v ∈ ns) :
      ns.find? (fun u => u.id == v.id) = some v := by
    have haux : ∀ (ls : List PhysicalPinSavings.Node), (ls.map PhysicalPinSavings.Node.id).Nodup →
        ∀ u ∈ ls, ls.find? (fun a => a.id == u.id) = some u := by
      intro ls hnd u hu
      induction ls with
      | nil => contradiction
      | cons a ls ih =>
        obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hnd
        rcases List.mem_cons.mp hu with rfl | hmem
        · simp
        · have hne : a.id ≠ u.id := fun eq => hnot (List.mem_map.mpr ⟨u, hmem, eq.symm⟩)
          simp [hne, ih htail hmem]
    exact haux ns hnd_ns v hv
  have hraw_v (v : PhysicalPinSavings.Node) (hv : v ∈ ns) :
      SameRawPorts.rawInputs e v.id = v.raw := by
    change ((ns.find? (fun u => u.id == v.id)).map PhysicalPinSavings.Node.raw).getD [] = v.raw
    rw [hfind_v v hv]
    rfl
  have hnl_v (v : PhysicalPinSavings.Node) (hv : v ∈ ns) :
      PhysicalPinSavings.nonlinearAt e v.id = RawReaderCensus.nonlinear v := by
    apply Bool.eq_iff_iff.mpr
    simp only [PhysicalPinSavings.nonlinearAt, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨u, hu, heq, hnl⟩
      have h1 := hfind_v u hu
      have h2 := hfind_v v hv
      rw [heq] at h1
      have huv : u = v := Option.some.inj (h1.symm.trans h2)
      exact huv ▸ hnl
    · intro hnl
      exact ⟨v, hv, rfl, hnl⟩
  -- Rewrite all `gs` sums/countPs as `ns` sums/countPs
  have hD_eq : PhysicalPinCredit.total gs (fun g => (SameRawPorts.rawInputs e g).length) =
      (ns.map RawReaderCensus.slots).sum := by
    change ((ns.map PhysicalPinSavings.Node.id).map (fun g => (SameRawPorts.rawInputs e g).length)).sum = _
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro v hv
    simp only [Function.comp_def, hraw_v v hv, RawReaderCensus.slots]
    cases v with
    | mk _ _ l r => cases l <;> cases r <;> rfl
  have hG_eq : gs.countP (fun g => PhysicalPinSavings.nonlinearAt e g && !(SameRawPorts.rawInputs e g).isEmpty) =
      ns.countP RawReaderCensus.nonlinearReader := by
    change (ns.map PhysicalPinSavings.Node.id).countP _ = _
    rw [List.countP_map]
    apply List.countP_congr
    intro v hv
    simp only [Function.comp_def, hnl_v v hv, hraw_v v hv, RawReaderCensus.nonlinearReader]
    cases v with
    | mk i op l r => cases l <;> cases r <;> exact Iff.rfl
  have hQ_eq : gs.countP (fun g => PhysicalPinSavings.nonlinearAt e g && ((SameRawPorts.rawInputs e g).length == 2)) =
      ns.countP (fun v => RawReaderCensus.nonlinear v && (RawReaderCensus.slots v == 2)) := by
    change (ns.map PhysicalPinSavings.Node.id).countP _ = _
    rw [List.countP_map]
    apply List.countP_congr
    intro v hv
    simp only [Function.comp_def, hnl_v v hv, hraw_v v hv]
    cases v with
    | mk i op l r => cases l <;> cases r <;> exact Iff.rfl
  have hR_eq : gs.countP (fun g => (SameRawPorts.rawInputs e g).length == 2) =
      ns.countP (fun v => RawReaderCensus.slots v == 2) := by
    change (ns.map PhysicalPinSavings.Node.id).countP _ = _
    rw [List.countP_map]
    apply List.countP_congr
    intro v hv
    simp only [Function.comp_def, hraw_v v hv]
    cases v with
    | mk i op l r =>
      cases l <;> cases r <;> rfl
  -- Align `F` (from `ordered`) with `ns.countP (fun v => !nonlinear v && slots v == 2)`
  have hF_eq : ((AffineFrontExtraction.ordered e w Fin.val).filterMap (fun g => g.pick w)).length =
      ns.countP (fun v => !RawReaderCensus.nonlinear v && (RawReaderCensus.slots v == 2)) := by
    have haux : ∀ {u : Nat} (c : CutSchedule u) (id : Nat) (name : Fin u → Nat)
        (env : Fin u → PhysicalPinSavings.Port),
        Essential c →
        (∀ i, name i < w ↔ ∃ x, env i = .raw x) →
        w ≤ id →
        ((AffineFrontExtraction.ordered c id name).filterMap (fun g => g.pick w)).length =
          (PhysicalPinSavings.trace c env).countP
            (fun v => !RawReaderCensus.nonlinear v && (RawReaderCensus.slots v == 2)) := by
      intro u c
      induction c with
      | outputs => intro _ _ _ _ _ _; rfl
      | gate f l r cut tail ih =>
        intro id name env hess' halign hwid
        have htail := ih (id + 1) (Fin.cases (motive := fun _ => Nat) id name)
          (Fin.cases (motive := fun _ => PhysicalPinSavings.Port) (.gate (gates tail + 1)) env)
          hess'.2.2
          (fun i => Fin.cases ⟨fun h => by simp only [Fin.cases_zero] at h; omega, fun ⟨_, hx⟩ => by cases hx⟩ halign i)
          (by omega)
        obtain ⟨op, hop⟩ := hess'.2.1
        have hxor_iff : (f false true = !f false false ∧ f true false = !f false false ∧
              f true true = f false false) ↔
            (f false false ^^ f false true ^^ f true false ^^ f true true) = false := by
          have hf_eq : f = op.eval := funext fun a => funext fun b => (hop a b).symm
          rw [hf_eq]
          cases op with
          | xorGate s => cases s <;> decide
          | andGate ls rs os => cases ls <;> cases rs <;> cases os <;> decide
        simp only [AffineFrontExtraction.ordered, PhysicalPinSavings.trace, List.filterMap_cons,
          List.countP_cons]
        have hl_iff := halign l
        have hr_iff := halign r
        cases hel : env l with
        | raw xl =>
          cases her : env r with
          | raw xr =>
            have hll : name l < w := hl_iff.mpr ⟨xl, hel⟩
            have hrr : name r < w := hr_iff.mpr ⟨xr, her⟩
            have hsl2 : RawReaderCensus.slots ⟨gates tail + 1, f, .raw xl, .raw xr⟩ = 2 := rfl
            by_cases hxor : f false true = !f false false ∧ f true false = !f false false ∧
                f true true = f false false
            · have hpick : (AffineFrontExtraction.Gate.mk id f (name l) (name r)).pick w =
                  some (.pair id ⟨name l, hll⟩ ⟨name r, hrr⟩ (f false false)) := by
                simp [AffineFrontExtraction.Gate.pick, hll, hrr, hxor]
              have hnl : RawReaderCensus.nonlinear ⟨gates tail + 1, f, .raw xl, .raw xr⟩ = false := hxor_iff.mp hxor
              rw [hpick, hsl2, hnl, ← htail]
              simp
            · have hpick : (AffineFrontExtraction.Gate.mk id f (name l) (name r)).pick w = none := by
                simp [AffineFrontExtraction.Gate.pick, hll, hrr, hxor]
              have hnl : RawReaderCensus.nonlinear ⟨gates tail + 1, f, .raw xl, .raw xr⟩ = true := by
                cases h : RawReaderCensus.nonlinear ⟨gates tail + 1, f, .raw xl, .raw xr⟩
                · exact False.elim (hxor (hxor_iff.mpr h))
                · rfl
              rw [hpick, hsl2, hnl, ← htail]
              simp
          | gate gr =>
            have hrr : ¬ name r < w := fun h => by obtain ⟨_, hx⟩ := hr_iff.mp h; rw [her] at hx; cases hx
            have hpick : (AffineFrontExtraction.Gate.mk id f (name l) (name r)).pick w = none := by
              unfold AffineFrontExtraction.Gate.pick
              by_cases hll : name l < w
              · simp [hll, hrr]
              · simp [hll]
            have hsl1 : RawReaderCensus.slots ⟨gates tail + 1, f, .raw xl, .gate gr⟩ = 1 := rfl
            rw [hpick, hsl1, ← htail]
            simp
        | gate gl =>
          cases her : env r with
          | raw xr =>
            have hll : ¬ name l < w := fun h => by obtain ⟨_, hx⟩ := hl_iff.mp h; rw [hel] at hx; cases hx
            have hpick : (AffineFrontExtraction.Gate.mk id f (name l) (name r)).pick w = none := by
              simp [AffineFrontExtraction.Gate.pick, hll]
            have hsl1 : RawReaderCensus.slots ⟨gates tail + 1, f, .gate gl, .raw xr⟩ = 1 := rfl
            rw [hpick, hsl1, ← htail]
            simp
          | gate gr =>
            have hll : ¬ name l < w := fun h => by obtain ⟨_, hx⟩ := hl_iff.mp h; rw [hel] at hx; cases hx
            have hpick : (AffineFrontExtraction.Gate.mk id f (name l) (name r)).pick w = none := by
              simp [AffineFrontExtraction.Gate.pick, hll]
            have hsl0 : RawReaderCensus.slots ⟨gates tail + 1, f, .gate gl, .gate gr⟩ = 0 := rfl
            rw [hpick, hsl0, ← htail]
            simp
    exact haux e w Fin.val (fun i => .raw i.val) hess
      (fun i => ⟨fun _ => ⟨i.val, rfl⟩, fun _ => i.isLt⟩) (Nat.le_refl w)
  -- Check `R = F + Q` and `D_slots = 2*R + J` directly on `ns`
  have hRQ_and_D : ns.countP (fun v => RawReaderCensus.slots v == 2) =
        ns.countP (fun v => !RawReaderCensus.nonlinear v && (RawReaderCensus.slots v == 2)) +
        ns.countP (fun v => RawReaderCensus.nonlinear v && (RawReaderCensus.slots v == 2)) ∧
      (ns.map RawReaderCensus.slots).sum =
        2 * ns.countP (fun v => RawReaderCensus.slots v == 2) +
        ns.countP RawReaderCensus.mixed := by
    induction ns with
    | nil => simp
    | cons v vs ih =>
      obtain ⟨h1, h2⟩ := ih
      cases v with
      | mk i op l r =>
        cases l with
        | raw xl =>
          cases r with
          | raw xr =>
            have hs : RawReaderCensus.slots ⟨i, op, .raw xl, .raw xr⟩ = 2 := rfl
            have hm : RawReaderCensus.mixed ⟨i, op, .raw xl, .raw xr⟩ = false := rfl
            cases hnl : RawReaderCensus.nonlinear ⟨i, op, .raw xl, .raw xr⟩ <;>
              simp [hs, hm, hnl] <;> omega
          | gate gr =>
            have hs : RawReaderCensus.slots ⟨i, op, .raw xl, .gate gr⟩ = 1 := rfl
            have hm : RawReaderCensus.mixed ⟨i, op, .raw xl, .gate gr⟩ = true := rfl
            cases hnl : RawReaderCensus.nonlinear ⟨i, op, .raw xl, .gate gr⟩ <;>
              simp [hs, hm, hnl] <;> omega
        | gate gl =>
          cases r with
          | raw xr =>
            have hs : RawReaderCensus.slots ⟨i, op, .gate gl, .raw xr⟩ = 1 := rfl
            have hm : RawReaderCensus.mixed ⟨i, op, .gate gl, .raw xr⟩ = true := rfl
            cases hnl : RawReaderCensus.nonlinear ⟨i, op, .gate gl, .raw xr⟩ <;>
              simp [hs, hm, hnl] <;> omega
          | gate gr =>
            have hs : RawReaderCensus.slots ⟨i, op, .gate gl, .gate gr⟩ = 0 := rfl
            have hm : RawReaderCensus.mixed ⟨i, op, .gate gl, .gate gr⟩ = false := rfl
            cases hnl : RawReaderCensus.nonlinear ⟨i, op, .gate gl, .gate gr⟩ <;>
              simp [hs, hm, hnl] <;> omega
  -- Check `D_slots = sumFin w (uses e)` when selector is not a raw
  have hD_sumFin : (ns.map RawReaderCensus.slots).sum = sumFin w (GroupForest.uses e) := by
    have haux : ∀ {u : Nat} (c : CutSchedule u) (env : Fin u → PhysicalPinSavings.Port),
        (∀ p ∈ SameRawPorts.selectorsAt c env, ∀ x, p ≠ .raw x) →
        ((PhysicalPinSavings.trace c env).map RawReaderCensus.slots).sum =
          sumFin u (fun i => match env i with | .raw _ => GroupForest.uses c i | .gate _ => 0) := by
      intro u c
      induction c with
      | @outputs u' ls =>
        intro env hnoraw
        simp only [PhysicalPinSavings.trace, List.map_nil, List.sum_nil]
        symm
        have hzero : ∀ i : Fin u',
            (match env i with | .raw _ => GroupForest.uses (.outputs ls) i | .gate _ => 0) = 0 := by
          intro i
          cases hi : env i with
          | gate _ => rfl
          | raw x =>
            change ls.count i = 0
            apply List.count_eq_zero.mpr
            intro hmem
            have hp : PhysicalPinSavings.Port.raw x ∈ SameRawPorts.selectorsAt (.outputs ls) env := by
              rw [← hi]
              exact List.mem_map.mpr ⟨i, hmem, rfl⟩
            exact hnoraw _ hp x rfl
        have hsum0 : ∀ {m : Nat} (f : Fin m → Nat), (∀ i, f i = 0) → sumFin m f = 0 := by
          intro m f hf
          induction m with
          | zero => rfl
          | succ m ih => simp [sumFin, hf 0, ih (fun j => f j.succ) (fun j => hf j.succ)]
        exact hsum0 _ hzero
      | @gate u' f l r cut tail ih =>
        intro env hnoraw
        have htail := ih (Fin.cases (motive := fun _ => PhysicalPinSavings.Port) (.gate (gates tail + 1)) env) hnoraw
        simp only [PhysicalPinSavings.trace, List.map_cons, List.sum_cons, htail]
        simp only [sumFin, Fin.cases_zero, Fin.cases_succ, Nat.zero_add]
        have hpt : (fun i : Fin u' => match env i with
              | .raw _ => GroupForest.uses (.gate f l r cut tail) i | .gate _ => 0) =
            (fun i : Fin u' =>
              ((if l = i then (match env i with | .raw _ => 1 | .gate _ => 0) else 0) +
               (if r = i then (match env i with | .raw _ => 1 | .gate _ => 0) else 0)) +
              (match env i with | .raw _ => GroupForest.uses tail i.succ | .gate _ => 0)) := by
          funext i
          cases env i <;> simp [GroupForest.uses]
        have hadd : ∀ {m : Nat} (a b : Fin m → Nat), sumFin m (fun i => a i + b i) = sumFin m a + sumFin m b := by
          intro m a b
          induction m with
          | zero => rfl
          | succ m ih2 => simp only [sumFin, ih2]; omega
        rw [hpt, hadd, hadd, GroupForest.sum_indicator, GroupForest.sum_indicator]
        have hslots : RawReaderCensus.slots ⟨gates tail + 1, f, env l, env r⟩ =
            (match env l with | .raw _ => 1 | .gate _ => 0) +
            (match env r with | .raw _ => 1 | .gate _ => 0) := by
          cases env l <;> cases env r <;> rfl
        rw [hslots]
    exact haux e (fun i => .raw i.val) hsel_noraw
  have hraw_exc := SameRawNormalization.raw_excess_identity e htr
  rw [one] at hraw_exc
  have hextr := (AffineFrontExtraction.extraction e).1
  have hmix : 2 * w + (ns.map RawReaderCensus.slots).sum + ns.countP RawReaderCensus.mixed ≤
      2 * ns.length + 2 * ns.countP RawReaderCensus.nonlinearReader + 2 * (selectors e + cat.length.log2) :=
    RawReaderCensus.mixed_reader_bound e anchor cat covers
  have hns_len : ns.length = gates e := by
    have h1 := congrArg List.length (PhysicalPinSavings.trace_ids e (fun i => .raw i.val))
    simpa [ns] using h1
  rw [hns_len, one] at hmix
  have hJ_eq : (PhysicalPinSavings.trace e (fun i => .raw i.val)).countP RawReaderCensus.mixed =
      ns.countP RawReaderCensus.mixed := rfl
  dsimp only
  rw [hD_eq, hG_eq, hQ_eq, hR_eq, hF_eq, hJ_eq]
  refine ⟨hout_ge, hD_sumFin, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · exact hF_eq ▸ hextr
  · have := hF_eq ▸ hextr; omega
  · omega

end PnpResearch.CircuitExtremizer
