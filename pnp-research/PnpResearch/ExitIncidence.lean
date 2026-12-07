import PnpResearch.GroupForestAudit

namespace PnpResearch.ExitIncidence

open PrivateProjection GroupForest

/-- The degree of each computed ID is its actual remaining operand and
selector multiplicity at the instant of creation. -/
def calibrated (d : CutSchedule w) (id : Nat) (degree : Nat → Nat) : Prop :=
  match d with
  | .outputs _ => True
  | .gate _ _ _ _ tail => degree id = uses tail 0 ∧ calibrated tail (id+1) degree

private theorem extend_degrees (d : CutSchedule w) (id : Nat) (seed : Nat → Nat) :
    ∃ deg, (∀ i, i < id → deg i = seed i) ∧ calibrated d id deg := by
  induction d generalizing id seed with
  | outputs _ => exact ⟨seed,fun _ _ => rfl,True.intro⟩
  | gate _ _ _ _ tail ih =>
    obtain ⟨deg,h,cal⟩ := ih (id+1) (fun i => if i=id then uses tail 0 else seed i)
    exact ⟨deg,fun i hi => by rw [h i (by omega)]; simp [show i ≠ id by omega],
      by exact ⟨by rw [h id (by omega)]; simp,cal⟩⟩

theorem actual_degrees (d : CutSchedule w) :
    ∃ deg, (∀ i : Fin w, deg i.val = uses d i) ∧ calibrated d w deg := by
  obtain ⟨deg,h,cal⟩ := extend_degrees d w (fun i => if b : i < w then uses d ⟨i,b⟩ else 0)
  exact ⟨deg,fun i => by rw [h _ i.isLt]; simp [i.isLt],cal⟩

def positive (deg : Nat → Nat) : Group Nat → Prop
  | .raw i => 0 < deg i
  | .port _ => True
  | .gate i _ l r => 0 < deg i ∧ positive deg l ∧ positive deg r

private theorem compile_pos (d : CutSchedule w) (id : Nat) (env : Fin w → Group Nat)
    (deg : Nat → Nat) (cal : calibrated d id deg)
    (trim : ∀ k ∈ internalUses d, 0 < k) (inputs : ∀ i, positive deg (env i)) :
    ∀ t ∈ compile d id env, positive deg t := by
  induction d generalizing id with
  | outputs outs =>
    intro t ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht; exact inputs i
  | gate op l r c tail ih =>
    have live : 0 < uses tail 0 := trim _ (.head _)
    have keep : positive deg (.gate id op (env l) (env r)) :=
      ⟨cal.1 ▸ live,inputs l,inputs r⟩
    have cont (t : Group Nat) (ht : positive deg t) := ih (id+1) (Fin.cases t env) cal.2
      (fun k hk => trim k (.tail _ hk)) (fun i => Fin.cases ht inputs i)
    simp only [compile]; split
    · exact cont _ keep
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact keep
      · exact cont (.port id) True.intro t ht

private theorem raws_mem {f : Fin w → α} {a : α} (h : a ∈ raws w f) : ∃ i, f i = a := by
  induction w with
  | zero => simp [raws] at h
  | succ w ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact ⟨0,rfl⟩
    · obtain ⟨i,hi⟩ := ih ht; exact ⟨i.succ,hi⟩

private theorem raw_groups {d : CutSchedule w} {g : Group Nat}
    (mem : g ∈ (raws w (fun i => if 1 < uses d i then [Group.raw i.val] else [])).flatten) :
    ∃ i : Fin w, 1 < uses d i ∧ g = .raw i.val := by
  obtain ⟨ls,hl,hg⟩ := List.mem_flatten.mp mem
  obtain ⟨i,rfl⟩ := raws_mem hl
  split at hg
  next h => exact ⟨i,h,by simpa using hg⟩
  next => simp at hg

private theorem forest_pos {d : CutSchedule w} {deg : Nat → Nat}
    (rows : ∀ i : Fin w, deg i.val = uses d i) (cal : calibrated d w deg)
    (trim : ∀ k ∈ internalUses d, 0 < k) : ∀ t ∈ forest d, positive deg t := by
  intro t ht
  rcases List.mem_append.mp ht with raw | computed
  · obtain ⟨i,multi,rfl⟩ := raw_groups raw
    change 0 < deg _
    rw [rows]; omega
  · apply compile_pos d w _ deg cal trim _ t computed
    intro i
    simp only [inputTrees]; split
    next h => change 0 < deg _; rw [rows,h]; decide
    next => exact True.intro

private theorem cut_pos {ι : Type} (as : ι → Nat → Bool) (t : Group Nat)
    (deg : Nat → Nat) (ok : positive deg t) :
    positive deg (Group.cut as t).openTree ∧ ∀ s ∈ (Group.cut as t).closed, positive deg s := by
  induction t with
  | raw i => exact ⟨ok,by simp [Group.cut]⟩
  | port i => exact ⟨ok,by simp [Group.cut]⟩
  | gate i op l r hl hr =>
    obtain ⟨pl,cl⟩ := hl ok.2.1
    obtain ⟨pr,cr⟩ := hr ok.2.2
    have old : ∀ s ∈ (Group.cut as l).closed ++ (Group.cut as r).closed, positive deg s :=
      fun s h => (List.mem_append.mp h).elim (cl s) (cr s)
    unfold Group.cut; dsimp only; split
    · exact ⟨⟨ok.1,pl,pr⟩,old⟩
    · refine ⟨True.intro,?_⟩
      intro s hs
      simp only [List.mem_cons] at hs
      rcases hs with rfl | rfl | rfl | h
      · exact ⟨ok.1,True.intro,True.intro⟩
      · exact pl
      · exact pr
      · exact old _ h

private def weak (deg : Nat → Nat) (t : Group Nat) := decide (deg t.wire < 2)

private theorem weak_in_compiled (d : CutSchedule w) (id : Nat) (e : Fin w → Group Nat)
    (deg : Nat → Nat) (cal : calibrated d id deg) (trim : ∀ k ∈ internalUses d, 0 < k) :
    (compile d id e).countP (weak deg) ≤ selectors d := by
  induction d generalizing id with
  | outputs outs => simpa [compile, selectors] using
      List.countP_le_length (p := weak deg) (l := outs.map e)
  | gate op l r cut tail ih =>
    have cont (t : Group Nat) := ih (id+1) (Fin.cases t e) cal.2 (fun k hk => trim k (.tail _ hk))
    simp only [compile,selectors]; split
    · exact cont _
    · next h =>
        have live := trim (uses tail 0) (.head _)
        have big : 2 ≤ deg id := by rw [cal.1]; omega
        have hn : weak deg (.gate id op (e l) (e r)) = false := by simp [weak,Group.wire,show ¬ deg id < 2 by omega]
        simpa [hn] using cont (.port id)

private theorem weak_in_forest {d : CutSchedule w} {deg : Nat → Nat}
    (rows : ∀ i : Fin w, deg i.val = uses d i) (cal : calibrated d w deg)
    (trim : ∀ k ∈ internalUses d, 0 < k) : (forest d).countP (weak deg) ≤ selectors d := by
  have no : ((raws w (fun i => if 1 < uses d i then [Group.raw i.val] else [])).flatten).countP
      (weak deg) = 0 := by
    apply List.countP_eq_zero.mpr
    intro t ht he
    obtain ⟨i,h,rfl⟩ := raw_groups ht
    simp [weak,Group.wire,rows] at he
    omega
  simpa [forest,List.countP_append,no] using weak_in_compiled d w (inputTrees d) deg cal trim

private theorem root_live {t : Group Nat} (h : 0 < t.width) (ok : positive deg t) : 0 < deg t.wire := by
  cases t with
  | raw => exact ok
  | port => simp [Group.width] at h
  | gate => exact ok.1

/-- Degree here includes the final selector. A gate with two or more rows
always owns its exit. Charge at most one missing slot for any new cut. -/
private theorem refined_deficit {ι : Type} (as : ι → Nat → Bool) (deg : Nat → Nat)
    (mark : Group Nat → Bool) (onlyMulti : ∀ t, mark t = true → 2 ≤ t.width)
    (t : Group Nat) (ok : positive deg t) :
    let kept := (refined as t).filter mark
    2*kept.length ≤ (kept.map (fun u => deg u.wire)).sum + (weak deg t).toNat +
      3*(Group.cut as t).failures := by
  have pos := cut_pos as t deg ok
  have cnt := (Group.cut_count as t).1
  have localBound (ls : List (Group Nat)) (all : ∀ y ∈ ls, positive deg y) :
      2*(ls.filter mark).length ≤ ((ls.filter mark).map (fun u => deg u.wire)).sum + ls.length := by
    induction ls with
    | nil => simp
    | cons x xs ih =>
      have ht := ih (fun y hy => all y (.tail _ hy))
      cases flag : mark x with
      | false => simp [flag]; omega
      | true =>
        have h := root_live (by have := onlyMulti x flag; omega) (all x (.head _))
        simp [flag]; omega
  have tail := localBound _ pos.2
  simp only [refined,List.filter_cons]
  cases flag : mark (Group.cut as t).openTree with
  | false => simp; omega
  | true =>
    have h := root_live (by have := onlyMulti _ flag; omega) pos.1
    rw [Group.cut_open_wire] at h
    simp [Group.cut_open_wire]
    by_cases small : deg t.wire < 2 <;> simp [weak,small] <;> omega

/-- On an arbitrary normalized DAG, the selected exit degree sum meets the
two-per-exit target up to three cuts per failure and one final selector.
The degree still includes the selector's port. -/
theorem forest_exit_credit {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w)
    (output : selectors d = 1) (trim : ∀ k ∈ internalUses d, 0 < k)
    (deg : Nat → Nat) (rows : ∀ i : Fin w, deg i.val = uses d i)
    (cal : calibrated d w deg) (mark : Group Nat → Bool)
    (onlyMulti : ∀ t, mark t = true → 2 ≤ t.width) :
    let roots := ((many d).flatMap (refined as)).filter mark
    2*roots.length ≤ (roots.map (fun t => deg t.wire)).sum + 3*((many d).map
      (fun t => (Group.cut as t).failures)).sum + 1 := by
  have bulk (ts : List (Group Nat)) (valid : ∀ t ∈ ts, positive deg t) :
      let rs := (ts.flatMap (refined as)).filter mark
      2*rs.length ≤ (rs.map (fun t => deg t.wire)).sum + 3*(ts.map
        (fun t => (Group.cut as t).failures)).sum + ts.countP (weak deg) := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have a := refined_deficit as deg mark onlyMulti t (valid t (.head _))
      have b := ih (fun y hy => valid y (.tail _ hy))
      simp only [List.flatMap_cons,List.filter_append,List.map_append,List.sum_append_nat,
        List.length_append,List.map_cons,List.sum_cons,List.countP_cons] at *
      cases h : weak deg t <;> simp [h] at * <;> omega
  have h := bulk (many d) (fun t ht => forest_pos rows cal trim t (List.mem_filter.mp ht).1)
  have charge := weak_in_forest rows cal trim
  have sub : (many d).countP (weak deg) ≤ (forest d).countP (weak deg) :=
    List.Sublist.countP_le (List.filter_sublist ..)
  omega

private theorem cut_weight {ι : Type} (as : ι → Nat → Bool) (t : Group Nat) (r g : Nat → Nat) :
    ((refined as t).map (weight r g)).sum = weight r g t := by
  induction t with
  | raw => simp [refined,Group.cut,weight]
  | port => simp [refined,Group.cut,weight]
  | gate id op l u il iu =>
    simp only [refined,List.map_cons,List.sum_cons] at *
    unfold Group.cut
    dsimp only; split <;> simp only [weight,List.map_cons,List.sum_cons,List.map_append,
      List.sum_append_nat] <;> omega

private theorem refined_weight {ι : Type} (as : ι → Nat → Bool) (ts : List (Group Nat))
    (r g : Nat → Nat) :
    ((ts.flatMap (refined as)).map (weight r g)).sum = (ts.map (weight r g)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp [cut_weight,ih]

private theorem sum_sub {xs ys : List α} (sub : xs.Sublist ys) (cost : α → Nat) :
    (xs.map cost).sum ≤ (ys.map cost).sum := by
  induction sub with
  | slnil => simp
  | cons _ _ ih => simp; omega
  | cons_cons _ _ ih => simp; omega

private def gateHit (i : Nat) := weight (fun _ => 0) (fun j => if i=j then 1 else 0)

private theorem gated_once (d : CutSchedule w) (id i : Nat) :
    gateWeight (fun j => if i=j then 1 else 0) d id ≤ (if id ≤ i then 1 else 0) := by
  induction d generalizing id with
  | outputs => simp [gateWeight]
  | gate _ _ _ _ s ih =>
    have tail := ih (id+1)
    simp only [gateWeight]
    split <;> split <;> split at tail <;> omega

private theorem root_count (xs : List (Group Nat)) (i : Nat) (multi : ∀ t ∈ xs, 2 ≤ t.width) :
    (xs.map Group.wire).count i ≤ (xs.map (gateHit i)).sum := by
  induction xs with
  | nil => simp
  | cons t ts ih =>
    have tail := ih (fun t h => multi t (.tail _ h))
    have mm := multi t (.head _)
    cases t with
    | raw => simp [Group.width] at mm
    | port => simp [Group.width] at mm
    | gate id op l r =>
      by_cases e : i=id <;> simp [Group.wire,gateHit,weight,e,Ne.symm] at * <;> omega

/-- Multiraw exits in the refined forest are distinct physical gates.
Even if a cut introduced several zero-width ports with the same name,
none can enter this count. -/
theorem selected_exits_distinct {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w)
    (mark : Group Nat → Bool) (onlyMulti : ∀ t, mark t = true → 2 ≤ t.width) :
    ((((many d).flatMap (refined as)).filter mark).map Group.wire).Nodup := by
  apply List.nodup_iff_count.mpr
  intro i
  let all := (many d).flatMap (refined as)
  let rs := all.filter mark
  have charge := root_count rs i (fun t ht => onlyMulti t (List.mem_filter.mp ht).2)
  have first := sum_sub (List.filter_sublist (p := mark) (l := all)) (gateHit i)
  have second := sum_sub (List.filter_sublist (p := fun t => decide (2 ≤ t.width)) (l := forest d)) (gateHit i)
  have cuts : (all.map (gateHit i)).sum = ((many d).map (gateHit i)).sum := refined_weight ..
  have gate := forest_conserves d (fun _ => 0) (fun j => if i=j then 1 else 0)
  have original : ((forest d).map (gateHit i)).sum ≤ 1 := by
    rw [show ((forest d).map (gateHit i)).sum = _ from gate]
    have trivial (n) : sumFin n (fun _ => 0) = 0 := by induction n <;> simp_all [sumFin]
    have hz : sumFin w (fun t => if 0 < uses d t then 0 else 0) = 0 := by simpa using trivial w
    rw [hz,Nat.add_zero]
    have := gated_once d w i
    split at this <;> omega
  change (rs.map Group.wire).count i ≤ 1
  change (rs.map (gateHit i)).sum ≤ (all.map (gateHit i)).sum at first
  change ((many d).map (gateHit i)).sum ≤ _ at second
  omega

private theorem drop_one_selector (ids : List Nat) (deg : Nat → Nat) (out : Nat) :
    (ids.map deg).sum ≤ (ids.map (fun i => deg i - (if i=out then 1 else 0))).sum + ids.count out := by
  induction ids with
  | nil => simp
  | cons i ids ih =>
    by_cases e : i=out <;> simp [e] at * <;> omega

/-- The paper's original outgoing-operand inequality. Removing the
single selector at its actual name costs at most one further slot.
The statement even permits subtracting that slot at an arbitrary ID. -/
theorem outgoing_operand_bound {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w)
    (single : selectors d = 1) (trim : ∀ k ∈ internalUses d, 0 < k)
    (deg : Nat → Nat) (rows : ∀ i : Fin w, deg i.val = uses d i) (cal : calibrated d w deg)
    (mark : Group Nat → Bool) (onlyMulti : ∀ t, mark t = true → 2 ≤ t.width) (outputID : Nat) :
    let ids := (((many d).flatMap (refined as)).filter mark).map Group.wire
    2*ids.length ≤ (ids.map (fun i => deg i - (if i=outputID then 1 else 0))).sum +
      3*((many d).map (fun t => (Group.cut as t).failures)).sum + 2 := by
  let rs := ((many d).flatMap (refined as)).filter mark
  have distinct := selected_exits_distinct as d mark onlyMulti
  have count := List.nodup_iff_count.mp distinct outputID
  have first := forest_exit_credit as d single trim deg rows cal mark onlyMulti
  have drop := drop_one_selector (rs.map Group.wire) deg outputID
  simp only [List.map_map,Function.comp_def,List.length_map] at *
  dsimp only [rs] at drop
  omega

end PnpResearch.ExitIncidence
