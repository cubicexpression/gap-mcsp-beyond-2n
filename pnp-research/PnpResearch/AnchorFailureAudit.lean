import PnpResearch.GroupForestAudit

namespace PnpResearch.AnchorFailure

open PrivateProjection GroupForest

/-- In a multiraw group the open remainder and the original failed groups
partition the owned raw leaves. Other groups are left whole. -/
noncomputable def parts {ι : Type} (as : ι → Nat → Bool) (t : Group Nat) : List (Group Nat) :=
  if 2 ≤ t.width then (Group.cut as t).openTree :: (Group.cut as t).bad else [t]

def rows (ts : List (Group Nat)) : List Nat := ts.flatMap Group.rawNames

private theorem count_rows (ts : List (Group Nat)) (m : Nat → Bool) :
    (rows ts).countP m = (ts.map (fun t => t.rawNames.countP m)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [rows,List.countP_append] at ih ⊢; omega

private theorem parts_rows {ι : Type} (as : ι → Nat → Bool) (t : Group Nat) (m : Nat → Bool) :
    (rows (parts as t)).countP m = t.rawNames.countP m := by
  rw [count_rows]
  unfold parts
  split
  · simpa only [List.map_cons,List.sum_cons] using (Group.failed_occurrences as t m).2.2
  · simp

private theorem all_parts_rows {ι : Type} (as : ι → Nat → Bool) (ts : List (Group Nat))
    (m : Nat → Bool) : (rows (ts.flatMap (parts as))).countP m = (rows ts).countP m := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [rows,List.flatMap_cons,List.flatMap_append,List.countP_append] at ih ⊢
    rw [← ih]
    exact congrArg (· + _) (parts_rows as t m)

theorem zero_weights (i : Nat) (t : Group Nat) :
    weight (fun j => if j = i then 1 else 0) (fun _ => 0) t =
      t.rawNames.countP (fun j => j == i) := by
  induction t with
  | raw j => by_cases h : j=i <;> simp [h,weight,Group.rawNames]
  | port => rfl
  | gate a op l r hl hr => simp [weight,Group.rawNames,hl,hr,List.countP_append]

theorem bounded_sum {w : Nat} (p : Fin w → Nat) (name : Fin w → Nat)
    (inject : Function.Injective name) (i : Nat) :
    sumFin w (fun j => if 0 < p j then (if name j = i then 1 else 0) else 0) ≤
      if ∃ j, name j = i then 1 else 0 := by
  classical
  induction w with
  | zero => simp [sumFin]
  | succ w ih =>
    let f (j : Fin w) := name j.succ
    have h := ih (fun j => p j.succ) f (fun _ _ eq => Fin.succ_inj.mp (inject eq))
    by_cases hit : name 0 = i
    · have absent : ¬∃ j, f j = i := by
        rintro ⟨j,eq⟩
        exact Fin.succ_ne_zero j (inject (eq.trans hit.symm))
      have yes : ∃ j, name j = i := ⟨0,hit⟩
      simp only [absent,ite_false] at h
      simp only [sumFin,hit,yes,ite_true]
      unfold f at h
      split <;> omega
    · by_cases yes : ∃ j, f j = i
      · have full : ∃ j, name j = i := by obtain ⟨j,hj⟩ := yes; exact ⟨j.succ,hj⟩
        simpa [sumFin,hit,yes,full,f] using h
      · have full : ¬ ∃ j, name j = i := by
          rintro ⟨j,hj⟩
          exact Fin.cases hit (fun j e => yes ⟨j,e⟩) j hj
        simpa [sumFin,hit,yes,full,f] using h

/-- Every raw label in all parts is the ID of a live initial wire and
occurs only once in the entire forest. -/
theorem physical_rows {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w) (i : Nat) :
    (rows ((forest d).flatMap (parts as))).count i ≤ if i < w then 1 else 0 := by
  unfold List.count
  rw [all_parts_rows as (forest d) (fun j => j == i),count_rows]
  have h := forest_conserves d (fun j => if j = i then 1 else 0) (fun _ => 0)
  simp only [zero_gate_weight,Nat.zero_add,funext (zero_weights i)] at h
  rw [h]
  have b := bounded_sum (uses d) Fin.val (fun _ _ h => Fin.ext h) i
  by_cases low : i < w
  · simpa [low,show ∃ j : Fin w, j.val = i from ⟨⟨i,low⟩,rfl⟩] using b
  · have none : ¬∃ j : Fin w, j.val = i := by rintro ⟨j,rfl⟩; exact low j.isLt
    simpa [low,none] using b

private theorem cuts_consistent {ι : Type} (as : ι → Nat → Bool) (t : Group Nat) (x : Nat → Bool)
    (ok : consistent x t) : consistent x (Group.cut as t).openTree ∧
      ∀ b ∈ (Group.cut as t).bad, consistent x b := by
  induction t with
  | raw | port => exact ⟨True.intro,by simp [Group.cut]⟩
  | gate i op l r hl hr =>
    obtain ⟨lo,lb⟩ := hl ok.2.1
    obtain ⟨ro,rb⟩ := hr ok.2.2
    have atRoot : consistent x (.gate i op (Group.cut as l).openTree (Group.cut as r).openTree) := by
      exact ⟨by simpa only [Group.cut_open_wire] using ok.1,lo,ro⟩
    simp only [Group.cut]
    split
    · exact ⟨atRoot,fun b hb => (List.mem_append.mp hb).elim (lb _) (rb _)⟩
    · refine ⟨True.intro,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · exact atRoot
      · exact (List.mem_append.mp h).elim (lb _) (rb _)

private theorem raw_of_mem (p : Fin w → α) {a : α} (h : a ∈ raws w p) : ∃ i, p i = a := by
  induction w with
  | zero => contradiction
  | succ w ih =>
    rcases List.mem_cons.mp h with e | tail
    · exact ⟨0,e.symm⟩
    · obtain ⟨i,rfl⟩ := ih (fun i => p i.succ) tail
      exact ⟨i.succ,rfl⟩

private theorem mem_raw (p : Fin w → α) (i : Fin w) : p i ∈ raws w p := by
  induction w with
  | zero => exact i.elim0
  | succ w ih => exact Fin.cases (.head _) (fun i => .tail _ (ih (fun j => p j.succ) i)) i

theorem forest_consistent (d : CutSchedule w) (x : Nat → Bool) (eqs : equations d w Fin.val x) :
    ∀ t ∈ forest d, consistent x t := by
  intro t ht
  rcases List.mem_append.mp ht with raw | compiled
  · obtain ⟨block,hm,hi⟩ := List.mem_flatten.mp raw
    obtain ⟨i,rfl⟩ := raw_of_mem _ hm
    split at hi
    · obtain rfl := List.mem_singleton.mp hi
      trivial
    · contradiction
  · have wire : (fun i => (inputTrees d i).wire) = Fin.val := by
      funext i; unfold inputTrees; split <;> rfl
    exact compile_consistent d w (inputTrees d) x (wire ▸ eqs)
      (fun i => by unfold inputTrees; split <;> trivial) t compiled

private theorem part_consistent {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w) (x : Nat → Bool)
    (eqs : equations d w Fin.val x) : ∀ t ∈ (forest d).flatMap (parts as), consistent x t := by
  intro t h
  obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp h
  have hu := forest_consistent d x eqs u hu
  unfold parts at h
  split at h
  · rcases List.mem_cons.mp h with rfl | hb
    · exact (cuts_consistent as u x hu).1
    · exact (cuts_consistent as u x hu).2 t hb
  · exact (List.mem_singleton.mp h) ▸ hu

def outputNames (d : CutSchedule w) (id : Nat) (name : Fin w → Nat) : List Nat :=
  match d with
  | .outputs outs => outs.map name
  | .gate _ _ _ _ rest => outputNames rest (id+1) (Fin.cases id name)

private theorem compile_replay (d : CutSchedule w) (id : Nat) (env : Fin w → Group Nat)
    (x z : Nat → Bool) (ok : ∀ t ∈ compile d id env, t.eval x (t.anchor z) = x t.wire) :
    (d.observe (fun i => (env i).eval x ((env i).anchor z))).2 =
      (outputNames d id (fun i => (env i).wire)).map x := by
  induction d generalizing id with
  | outputs outs =>
    simp only [CutSchedule.observe,outputNames,List.map_map]
    apply List.map_congr_left
    intro i hi
    exact ok (env i) (List.mem_map.mpr ⟨i,hi,rfl⟩)
  | @gate w op l r cut rest ih =>
    let t := Group.gate id op (env l) (env r)
    let held := fun i => (env i).eval x ((env i).anchor z)
    let head := op (held l) (held r)
    have val : t.eval x (t.anchor z) = head := rfl
    have cont (a : Group Nat) (name : a.wire = id) (value : a.eval x (a.anchor z) = head)
        (next : ∀ u ∈ compile rest (id+1) (Fin.cases a env), u.eval x (u.anchor z) = x u.wire) :
        (rest.observe (extend head held)).2 =
          (outputNames rest (id+1) (Fin.cases id (fun i => (env i).wire))).map x := by
      have e := ih (id+1) (Fin.cases a env) next
      have ev : (fun i : Fin (w+1) => (Fin.cases (motive := fun _ => Group Nat) a env i).eval x
          ((Fin.cases (motive := fun _ => Group Nat) a env i).anchor z)) = extend head held := by
        funext i; exact Fin.cases value (fun _ => rfl) i
      have names : (fun i : Fin (w+1) => (Fin.cases (motive := fun _ => Group Nat) a env i).wire) =
          Fin.cases id (fun i => (env i).wire) := by
        funext i; exact Fin.cases name (fun _ => rfl) i
      rwa [ev,names] at e
    have finish : (rest.observe (extend head held)).2 =
        (outputNames rest (id+1) (Fin.cases id (fun i => (env i).wire))).map x := by
      simp only [compile] at ok
      split at ok
      · exact cont t rfl val ok
      · have h := ok t (.head _)
        exact cont (.port id) rfl h.symm (fun u hu => ok u (.tail _ hu))
    cases cut <;> exact finish

private theorem ignore_unused (d : CutSchedule w) (a b : Assignment w)
    (agree : ∀ i, 0 < uses d i → a i = b i) : (d.observe a).2 = (d.observe b).2 := by
  induction d with
  | outputs outs =>
    apply List.map_congr_left
    intro i h
    exact agree i (List.count_pos_iff.mpr h)
  | gate op l r cut rest ih =>
    have left : a l = b l := agree l (by simp [uses]; omega)
    have right : a r = b r := agree r (by simp [uses]; split <;> omega)
    have tail := ih (extend (op (a l) (a r)) a) (extend (op (b l) (b r)) b)
      (fun i => Fin.cases (fun _ => by simp [extend,left,right]) (fun j h => agree j (by
        change 0 < (if _ then 1 else 0)+(if _ then 1 else 0)+uses rest j.succ; omega)) i)
    cases cut <;> exact tail

/-- Replay the original physical schedule with changed raw values. Checking
the named exits of its emitted groups suffices for its actual output vector. -/
theorem forest_replay (d : CutSchedule w) (x z : Nat → Bool)
    (ok : ∀ t ∈ forest d, t.eval x (t.anchor z) = x t.wire) :
    (d.observe (fun i => z i.val)).2 = (outputNames d w Fin.val).map x := by
  have part := compile_replay d w (inputTrees d) x z (fun t ht => ok t (List.mem_append_right _ ht))
  have wire : (fun i => (inputTrees d i).wire) = Fin.val := by funext i; unfold inputTrees; split <;> rfl
  rw [wire] at part
  apply Eq.trans (ignore_unused _ _ _ ?_) part
  intro i used
  by_cases ne : uses d i = 1
  · have eq : inputTrees d i = .raw i.val := by simp [inputTrees,ne]
    exact (congrArg (fun t : Group Nat => t.eval x (t.anchor z)) eq).symm
  · have eq : inputTrees d i = .port i.val := by simp [inputTrees,ne]

    have high : 1 < uses d i := by omega
    have member : Group.raw i.val ∈ forest d := by
      refine List.mem_append_left _ (List.mem_flatten.mpr ⟨[.raw i.val],?_,.head _⟩)
      simpa [high] using mem_raw (fun j : Fin w => if 1 < uses d j then [Group.raw j.val] else []) i
    exact (ok _ member).trans (congrArg (fun t : Group Nat => t.eval x (t.anchor z)) eq).symm

private theorem parts_replay {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w) (x z : Nat → Bool)
    (keep : ∀ t ∈ (forest d).flatMap (parts as), t.eval x (t.anchor z) = t.eval x (t.anchor x))
    (eqs : equations d w Fin.val x) :
    (d.observe (fun i => z i.val)).2 = (d.observe (fun i => x i.val)).2 := by
  have each := part_consistent as d x eqs
  have same (v) (hv : v ∈ (forest d).flatMap (parts as)) :
      v.eval x (v.anchor z) = x v.wire := (keep v hv).trans (local_anchor x v (each v hv))
  rw [forest_replay d x z ?_,forest_replay d x x (fun v hv => local_anchor x v (forest_consistent d x eqs v hv))]
  intro t ht
  by_cases multi : 2 ≤ t.width
  · have contains (v) (h : v ∈ (Group.cut as t).openTree :: (Group.cut as t).bad) :
        v ∈ (forest d).flatMap (parts as) := List.mem_flatMap.mpr ⟨t,ht,by simpa [parts,multi] using h⟩
    have glued := Group.cut_reconstruct as t x z (fun v hv => same v (contains v (.tail _ hv)))
    exact glued.trans ((same _ (contains _ (.head _))).trans (congrArg x (Group.cut_open_wire as t)))
  · exact same t (List.mem_flatMap.mpr ⟨t,ht,by simp [parts,multi]⟩)

noncomputable def fails (x : Nat → Bool) (t : Group Nat) : Bool := by
  classical
  exact decide (¬SingletonFiberAt (t.eval x) (t.anchor x))

private def valid (ts : List (Group Nat)) (x z : Nat → Bool) : Prop :=
  (∀ i, i ∉ rows ts → z i = x i) ∧
    ∀ t ∈ ts, t.eval x (t.anchor z) = t.eval x (t.anchor x)

private def toggle (mask z : Nat → Bool) : Nat → Bool := fun i => z i ^^ mask i

private theorem toggle_injective (mask : Nat → Bool) : Function.Injective (toggle mask) := by
  intro a b same
  funext i
  have h := congrFun same i
  change (a i ^^ mask i) = (b i ^^ mask i) at h
  exact Bool.xor_left_inj.mp h

/-- Construct distinct raw assignments on the actual disjoint pieces.
A failure at this anchor doubles the list by a simultaneous XOR patch on
exactly its own rows; other pieces keep their anchored exits. -/
theorem independent_assignments (ts : List (Group Nat)) (x : Nat → Bool) (owned : (rows ts).Nodup) :
    ∃ zs : List (Nat → Bool), zs.Nodup ∧ zs.length = 2^(ts.countP (fails x)) ∧
       ∀ z ∈ zs, valid ts x z := by
  classical
  induction ts with
  | nil => exact ⟨[x],by simp,by simp,fun z h => by
      obtain rfl := List.mem_singleton.mp h; exact ⟨fun _ _ => rfl,by simp⟩⟩
  | cons t ts ih =>
    change (t.rawNames ++ rows ts).Nodup at owned
    obtain ⟨ut,us,disjoint⟩ := List.pairwise_append.mp owned
    obtain ⟨zs,uz,len,good⟩ := ih us
    have separate (i) (hi : i ∈ t.rawNames) : i ∉ rows ts := fun h => disjoint _ hi _ h rfl
    have atHead (z) (hz : z ∈ zs) : t.anchor z = t.anchor x :=
      t.anchor_congr z x (fun i hi => (good z hz).1 i (separate i hi))
    have keep (z) (hz : z ∈ zs) : valid (t::ts) x z := by
      refine ⟨fun i h => (good z hz).1 i (fun hi => h (List.mem_append_right _ hi)),?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · rw [atHead z hz]
      · exact (good z hz).2 u hu
    by_cases single : SingletonFiberAt (t.eval x) (t.anchor x)
    · have hf : fails x t = false := by simp [fails,single]
      exact ⟨zs,uz,by simpa [hf] using len,keep⟩
    · have hf : fails x t = true := by simp [fails,single]
      obtain ⟨a,equal,different⟩ : ∃ a, t.eval x a = t.eval x (t.anchor x) ∧ a ≠ t.anchor x := by
        obtain ⟨a,h⟩ := Classical.not_forall.mp single
        exact ⟨a,(Classical.not_imp.mp h).1,(Classical.not_imp.mp h).2⟩
      obtain ⟨y,ay⟩ := Group.realize_raws t ut a
      let mask := fun i => if i ∈ t.rawNames then x i ^^ y i else false
      let bump := toggle mask
      have on (z) (hz : z ∈ zs) : t.anchor (bump z) = a := by
        apply Eq.trans (t.anchor_congr _ y ?_) ay
        intro i hi
        have v := (good z hz).1 i (separate i hi)
        simp [bump,toggle,mask,hi,v]
      have off (z : Nat → Bool) (i : Nat) (hi : i ∉ t.rawNames) : bump z i = z i := by
        simp [bump,toggle,mask,hi]
      have validBump (z) (hz : z ∈ zs) : valid (t::ts) x (bump z) := by
        refine ⟨fun i h => (off z i (fun hi => h (List.mem_append_left _ hi))).trans ((keep z hz).1 i h),?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · rw [on z hz]; exact equal
        · have preserve : u.anchor (bump z) = u.anchor z := u.anchor_congr _ _ (fun i hi =>
            off z i (fun h => separate i h (List.mem_flatMap.mpr ⟨u,hu,hi⟩)))
          rw [preserve]
          exact (good z hz).2 u hu
      refine ⟨zs ++ zs.map bump,?_,by simp [hf,len,Nat.pow_succ]; omega,?_⟩
      · apply List.pairwise_append.mpr
        refine ⟨uz,List.pairwise_map.mpr (uz.imp (fun ne eq => ne (toggle_injective mask eq))),?_⟩
        intro b hb c hc eq
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
        exact different ((on z hz).symm.trans ((congrArg t.anchor eq).symm.trans (atHead b hb)))
      · intro z hz
        rcases List.mem_append.mp hz with orig | changed
        · exact keep z orig
        · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp changed
          exact validBump a ha

/-- The number of nonsingleton parts at a fixed anchor is charged to the
complete finite catalog of its output fiber, evaluated on this given circuit. -/
theorem per_anchor {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w) (x : Nat → Bool)
    (eqs : equations d w Fin.val x) (catalog : List (Assignment w))
    (covers : ∀ a : Assignment w, (d.observe a).2 = (d.observe (fun i => x i.val)).2 → a ∈ catalog) :
    2^(((forest d).flatMap (parts as)).countP (fails x)) ≤ catalog.length := by
  let ts := (forest d).flatMap (parts as)
  have owned : (rows ts).Nodup := List.nodup_iff_count.mpr (fun i => by
    have h := physical_rows as d i
    change (rows ts).count i ≤ _ at h
    split at h <;> omega)
  obtain ⟨zs,distinct,sz,validZ⟩ := independent_assignments ts x owned
  let clip (z : Nat → Bool) : Assignment w := fun i => z i.val
  have diff {a b} (ha : a ∈ zs) (hb : b ∈ zs) (e : clip a = clip b) : a = b := by
    funext i
    by_cases low : i < w
    · exact congrFun e ⟨i,low⟩
    · have outside : i ∉ rows ts := by
        have zero := physical_rows as d i
        simp [low] at zero
        exact List.count_eq_zero.mp zero
      exact ((validZ a ha).1 i outside).trans ((validZ b hb).1 i outside).symm
  have nd : (zs.map clip).Nodup := List.pairwise_map.mpr
    (distinct.imp_of_mem (fun ha hb ne e => ne (diff ha hb e)))
  have subset : zs.map clip ⊆ catalog := by
    intro a h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    exact covers _ (parts_replay as d x z (validZ z hz).2 eqs)
  simpa only [List.length_map,sz] using nd.length_le_of_subset subset

noncomputable def failedList {ι : Type} (as : ι → Nat → Bool) (d : CutSchedule w) :=
  (many d).flatMap (fun t => (Group.cut as t).bad)

private theorem fail_length {ι : Type} (as : ι → Nat → Bool) (ts : List (Group Nat)) :
    (ts.flatMap (fun t => (Group.cut as t).bad)).length =
      (ts.map (fun t => (Group.cut as t).failures)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,ih]
    rw [(Group.failed_occurrences as t (fun _ => false)).1]

private theorem bad_le_parts {ι : Type} (as : ι → Nat → Bool) (ts : List (Group Nat))
    (flag : Group Nat → Bool) :
    ((ts.filter (fun t => 2 ≤ t.width)).flatMap (fun t => (Group.cut as t).bad)).countP flag ≤
      (ts.flatMap (parts as)).countP flag := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    by_cases multi : 2 ≤ t.width <;>
      simp [multi,parts,List.countP_append,List.countP_cons] <;> split <;> omega

private theorem sum_add {w} (f g : Fin w → Nat) :
    sumFin w (fun i => f i+g i) = sumFin w f + sumFin w g := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [sumFin,ih (fun i => f i.succ) (fun i => g i.succ)]; omega

private theorem sum_bounded {w cap} (f : Fin w → Nat) (each : ∀ i, f i ≤ cap) :
    sumFin w f ≤ w*cap := by
  induction w with
  | zero => simp [sumFin]
  | succ w ih =>
    have q := ih (fun i => f i.succ) (fun i => each i.succ)
    simp only [sumFin,Nat.succ_mul]
    have h := each 0
    omega

private theorem sum_witness {w} (p : Fin w → Bool) (a : Fin w) (hit : p a = true) :
    1 ≤ sumFin w (fun i => if p i then 1 else 0) := by
  induction w with
  | zero => exact a.elim0
  | succ w ih =>
    cases a using Fin.cases with
    | zero => simp [sumFin,hit]
    | succ a =>
      have q := ih (fun i => p i.succ) a hit
      simp only [sumFin]
      omega

private theorem cover_sum (ts : List α) (p : Fin L → α → Bool)
    (cover : ∀ t ∈ ts, ∃ i, p i t = true) : ts.length ≤ sumFin L (fun i => ts.countP (p i)) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨j,hj⟩ := cover t (.head _)
    have h := sum_witness (fun i => p i t) j hj
    have q := ih (fun a ha => cover a (.tail _ ha))
    simp only [List.length_cons,List.countP_cons]
    rw [sum_add]
    omega

/-- Every failed group is charged to at least one listed anchor. The
actual failed count K of the physical circuit satisfies K ≤ L log₂|A|
when the finite list A covers each listed anchor's actual output fiber. -/
theorem catalog_failure_bound (as : Fin L → Nat → Bool) (d : CutSchedule w)
    (eqs : ∀ i, equations d w Fin.val (as i)) (catalog : List (Assignment w))
    (covers : ∀ i (v : Assignment w), (d.observe v).2 = (d.observe (fun j => as i j.val)).2 → v ∈ catalog) :
    ((many d).map (fun t => (Group.cut as t).failures)).sum ≤ L*catalog.length.log2 := by
  let bad := failedList as d
  have cover (t) (ht : t ∈ bad) : ∃ i, fails (as i) t = true := by
    obtain ⟨u,_,mem⟩ := List.mem_flatMap.mp ht
    have ng := (Group.failed_occurrences as u (fun _ => false)).2.1 t mem
    obtain ⟨i,hi⟩ := Classical.not_forall.mp ng
    exact ⟨i,by simpa [fails] using hi⟩
  have each (i : Fin L) : bad.countP (fails (as i)) ≤ catalog.length.log2 := by
    have power := per_anchor as d (as i) (eqs i) catalog (covers i)
    have pos := Nat.two_pow_pos (((forest d).flatMap (parts as)).countP (fails (as i)))
    have h := (Nat.le_log2 (by omega)).mpr power
    exact Nat.le_trans (bad_le_parts as (forest d) (fails (as i))) h
  rw [← fail_length as (many d)]
  exact Nat.le_trans (cover_sum bad (fun i => fails (as i)) cover)
    (sum_bounded (fun i => bad.countP (fails (as i))) each)

/-- Starting with just actual primary anchors, construct gate traces and
bound failures of the resulting computed cuts in terms of the supplied
acceptance predicate on the real output vector. -/
theorem physical_failure_bound (d : CutSchedule w) (prim : Fin L → Assignment w)
    (accepts : List Bool → Prop) (accepted : ∀ i, accepts (d.observe (prim i)).2)
    (catalog : List (Assignment w)) (covers : ∀ v : Assignment w, accepts (d.observe v).2 → v ∈ catalog) :
    ∃ as : Fin L → Nat → Bool, (∀ i j, as i j.val = prim i j) ∧
      (∀ i, equations d w Fin.val (as i)) ∧
      ((many d).map (fun t => (Group.cut as t).failures)).sum ≤ L*catalog.length.log2 := by
  classical
  have trace (i : Fin L) : ∃ x, (∀ j : Fin w, x j.val = prim i j) ∧ equations d w Fin.val x := by
    let seed (j : Nat) := if h : j < w then prim i ⟨j,h⟩ else false
    obtain ⟨v,old,eqs⟩ := actual_values d w Fin.val (fun j => j.isLt) seed
    exact ⟨v,fun j => (old j.val j.isLt).trans (by simp [seed,j.isLt]),eqs⟩
  let as := fun i => Classical.choose (trace i)
  have raws i := (Classical.choose_spec (trace i)).1
  have eqs i := (Classical.choose_spec (trace i)).2
  refine ⟨as,raws,eqs,catalog_failure_bound as d eqs catalog ?_⟩
  intro i v same
  apply covers
  have e : (fun j : Fin w => as i j.val) = prim i := funext (raws i)
  rw [same,e]
  exact accepted i

/-- The selected-width inequality on the original trimmed DAG after paying
the failures directly from the accepting catalog. There is no external
assumption on the number of unsuccessful pieces. -/
theorem physical_selected_width (d : CutSchedule w) (one : selectors d = 1)
    (trim : ∀ k ∈ internalUses d, 0 < k) (prim : Fin L → Assignment w)
    (accepts : List Bool → Prop) (accepted : ∀ i, accepts (d.observe (prim i)).2)
    (catalog : List (Assignment w)) (covers : ∀ v : Assignment w, accepts (d.observe v).2 → v ∈ catalog) :
    ∃ as : Fin L → Nat → Bool, (∀ i j, as i j.val = prim i j) ∧
      (∀ i, equations d w Fin.val (as i)) ∧
      2*sumFin w (fun i => if 0 < uses d i then 1 else 0) ≤ (internalUses d).length + 2 +
        Group.selectedWidth ((many d).flatMap (refined as)) + 4*(L*catalog.length.log2) := by
  obtain ⟨as,raw,eqs,paid⟩ := physical_failure_bound d prim accepts accepted catalog covers
  have structural := selected_after_cuts as d one trim
  exact ⟨as,raw,eqs,by omega⟩

end PnpResearch.AnchorFailure
