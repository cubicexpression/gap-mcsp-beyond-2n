import PnpResearch.RestrictionMoments
import PnpResearch.RestrictionSampling
import PnpResearch.ResidualFormula
import PnpResearch.FormulaBlockDecomposition
import PnpResearch.RestrictionShrinkageBounds

namespace PnpResearch.RestrictionBlockShrinkage

open RestrictionMoments

/-- Greedy coloring of intersecting row supports. Each new block forbids
at most ℓt colors by listing the blocks at each of its at most ℓ rows. -/
theorem color_blocks [DecidableEq ι] (blocks : List ι) (rows : ι → List (Fin w)) (ℓ t : Nat)
    (distinct : blocks.Nodup) (small : ∀ i ∈ blocks, (rows i).length ≤ ℓ)
    (frequency : ∀ z, blocks.countP (fun i => decide (z ∈ rows i)) ≤ t) :
    ∃ color : ι → Fin (ℓ*t+1), ∀ i ∈ blocks, ∀ j ∈ blocks, i ≠ j →
      color i = color j → ∀ z ∈ rows i, z ∉ rows j := by
  induction blocks with
  | nil => exact ⟨fun _ => 0,by simp⟩
  | cons i rest ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
    have smallTail := fun j hj => small j (List.mem_cons_of_mem i hj)
    have freqTail (z : Fin w) : rest.countP (fun j => decide (z ∈ rows j)) ≤ t := by
      have full := frequency z
      rw [List.countP_cons] at full
      omega
    obtain ⟨old,proper⟩ := ih nd smallTail freqTail
    let atRow (z : Fin w) := rest.filter (fun j => decide (z ∈ rows j))
    let forbidden := ((rows i).flatMap atRow).map old
    have count (zs : List (Fin w)) : (zs.flatMap atRow).length ≤ zs.length*t := by
      induction zs with
      | nil => simp
      | cons z zs ih =>
        have atMost : (atRow z).length ≤ t := by
          simpa only [atRow,← List.countP_eq_length_filter] using freqTail z
        simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
        omega
    have limit : forbidden.length ≤ ℓ*t := by
      simpa only [forbidden,List.length_map] using
        Nat.le_trans (count (rows i)) (Nat.mul_le_mul_right _ (small i (by simp)))
    obtain ⟨newColor, available⟩ : ∃ c : Fin (ℓ*t+1), c ∉ forbidden := by
      apply Classical.byContradiction
      intro none
      have allColors : List.finRange (ℓ*t+1) ⊆ forbidden :=
        fun c _ => Classical.byContradiction fun no => none ⟨c,no⟩
      have clash := (List.nodup_finRange _).length_le_of_subset allColors
      simp only [List.length_finRange] at clash
      omega
    have safe (j) (hj : j ∈ rest) (eq : newColor = old j) (z) (hz : z ∈ rows i) :
        z ∉ rows j := by
      intro hzj
      apply available
      rw [eq]
      apply List.mem_map_of_mem
      exact List.mem_flatMap.mpr ⟨z,hz,List.mem_filter.mpr ⟨hj, by simp [hzj]⟩⟩
    refine ⟨fun j => if j=i then newColor else old j, ?_⟩
    intro j mj k mk ne eq z hz
    by_cases ji : j = i
    · subst j
      have hk : k ≠ i := Ne.symm ne
      exact safe k ((List.mem_cons.mp mk).resolve_left hk) (by simpa [hk] using eq) z hz
    · have jr := (List.mem_cons.mp mj).resolve_left ji
      by_cases ki : k = i
      · subst k
        exact fun hk => safe j jr (by simpa [ji] using eq.symm) z hk hz
      · have kr := (List.mem_cons.mp mk).resolve_left ki
        exact proper j jr k kr ne (by simpa [ji,ki] using eq) z hz

private theorem sum_classes (colors : List β) (group : β → List ι) (v : ι → Nat) :
    (colors.map (fun c => ((group c).map v).sum)).sum = ((colors.flatMap group).map v).sum := by
  induction colors with
  | nil => rfl
  | cons c cs ih => simp [ih]

private theorem sum_estimates (cs : List β) (stat weight : β → Nat) (s charge : Nat)
    (bound : ∀ c ∈ cs, stat c ≤ weight c*s+charge) :
    (cs.map stat).sum ≤ (cs.map weight).sum*s + cs.length*charge := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have head := bound c (by simp)
    have tail := ih fun d hd => bound d (List.mem_cons_of_mem _ hd)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.succ_mul]
    omega

private theorem count_mono (worlds : List σ) (p q : σ → Bool) (h : ∀ s, p s = true → q s = true) :
    worlds.countP p ≤ worlds.countP q := by
  induction worlds with
  | nil => exact Nat.le_refl _
  | cons s ss ih =>
    have now := h s
    cases hp : p s <;> cases hq : q s <;> simp [hp,hq] at now ⊢ <;> omega

/-- The bounded-read upper-tail bound after coloring. The failure cost
uses only nonempty colors (at most the number of blocks). The additive
size loss is paid once per color (at most ℓt+1), not once per block. -/
theorem bounded_read_tail [DecidableEq α] [DecidableEq ι] {k : Nat}
    {worlds : List (Fin w → α)} {allowed : Fin w → Prop} (law : IndependentRows k worlds allowed)
    (blocks : List ι) (rows : ι → List (Fin w)) (value : (Fin w → α) → ι → Nat)
    (r ℓ t B a : Nat) (nd : blocks.Nodup) (budget : r*ℓ ≤ k)
    (small : ∀ i ∈ blocks, (rows i).length ≤ ℓ) (unique : ∀ i ∈ blocks, (rows i).Nodup)
    (frequency : ∀ z, blocks.countP (fun i => decide (z ∈ rows i)) ≤ t)
    (inside : ∀ i ∈ blocks, ∀ z ∈ rows i, allowed z)
    (loc : ∀ i ∈ blocks, DependsOn (rows i) (fun s => value s i))
    (bounded : ∀ s ∈ worlds, ∀ i ∈ blocks, value s i ≤ B)
    (mean : ∀ i ∈ blocks, (worlds.map (fun s => value s i)).sum ≤ worlds.length*a) :
    worlds.countP (fun s => decide (
      2*(blocks.length*a)+(ℓ*t+1)*(2+r*B) < (blocks.map (value s)).sum)) * 2^r ≤
        blocks.length * worlds.length := by
  obtain ⟨color,proper⟩ := color_blocks blocks rows ℓ t nd small frequency
  let palette := List.finRange (ℓ*t+1)
  let used := palette.filter (fun c => decide (c ∈ blocks.map color))
  let group (c : Fin (ℓ*t+1)) := blocks.filter (fun i => decide (color i=c))
  have usedSpec (c) : c ∈ used ↔ c ∈ blocks.map color := by simp [used,palette]
  have groupSpec (c i) : i ∈ group c ↔ i ∈ blocks ∧ color i = c := by simp [group]
  have usedNd : used.Nodup := (List.nodup_finRange _).filter _
  have grouped : (used.flatMap group).Perm blocks := by
    apply (List.perm_ext_iff_of_nodup _ nd).mpr
    · intro i
      constructor
      · intro h
        obtain ⟨c,_,hi⟩ := List.mem_flatMap.mp h
        exact ((groupSpec c i).mp hi).1
      · intro h
        exact List.mem_flatMap.mpr ⟨color i,(usedSpec _).mpr (List.mem_map_of_mem h),
          (groupSpec _ i).mpr ⟨h,rfl⟩⟩
    · apply List.pairwise_flatMap.mpr
      constructor
      · exact fun c _ => nd.filter _
      · apply usedNd.imp
        intro c d ne i hi j hj eq
        have ci := ((groupSpec c i).mp hi).2
        have dj := ((groupSpec d j).mp hj).2
        exact ne (ci.symm.trans ((congrArg color eq).trans dj))
  have lengths : (used.map (fun c => (group c).length)).sum = blocks.length := by
    simpa only [List.length_flatMap, Function.comp_def] using grouped.length_eq
  let bad (c : Fin (ℓ*t+1)) (s : Fin w → α) :=
    decide (2*((group c).length*a+1)+r*B ≤ ((group c).map (value s)).sum)
  have failure (c) (_ : c ∈ used) : worlds.countP (bad c) * 2^r ≤ worlds.length := by
    have sub : group c ⊆ blocks := fun i hi => ((groupSpec c i).mp hi).1
    apply disjoint_block_tail law (group c) rows value r ℓ B a (nd.filter _) budget
      (fun i hi => small i (sub hi)) (fun i hi => unique i (sub hi))
    · intro i hi j hj ne
      exact proper i (sub hi) j (sub hj) ne
        (((groupSpec c i).mp hi).2.trans ((groupSpec c j).mp hj).2.symm)
    · exact fun i hi => inside i (sub hi)
    · exact fun i hi => loc i (sub hi)
    · exact fun s hs i hi => bounded s hs i (sub hi)
    · exact fun i hi => mean i (sub hi)
  have sumBound (s : Fin w → α) (good : ∀ c ∈ used, bad c s = false) :
      (blocks.map (value s)).sum ≤ 2*(blocks.length*a)+(ℓ*t+1)*(2+r*B) := by
    have cap (c) (hc : c ∈ used) :
        ((group c).map (value s)).sum ≤ (group c).length*(a*2)+(2+r*B) := by
      have h := good c hc
      simp only [bad,decide_eq_false_iff_not] at h
      rw [←Nat.mul_assoc]
      omega
    have sum := sum_estimates used (fun c => ((group c).map (value s)).sum)
      (fun c => (group c).length) (a*2) (2+r*B) cap
    rw [sum_classes,(grouped.map (value s)).sum_nat,lengths,←Nat.mul_assoc] at sum
    have usedBound : used.length ≤ ℓ*t+1 := by
      simpa only [palette,List.length_finRange] using (List.length_filter_le (fun c => decide (c ∈ blocks.map color)) palette)
    have price := Nat.mul_le_mul_right (2+r*B) usedBound
    omega
  have aggregate := scaled_union_le worlds used bad (2^r) worlds.length failure
  let large (s : Fin w → α) := decide (2*(blocks.length*a)+(ℓ*t+1)*(2+r*B) < (blocks.map (value s)).sum)
  have out := count_mono worlds large (fun s => used.any (fun c => bad c s)) (by
    intro s huge
    apply Classical.byContradiction
    intro no
    have missed : used.any (fun c => bad c s) = false := by
      cases e : used.any (fun c => bad c s) <;> simp_all
    have good (c) (hc : c ∈ used) : bad c s = false := by
      cases ev : bad c s with
      | false => rfl
      | true =>
        have hit : used.any (fun j => bad j s) = true := List.any_eq_true.mpr ⟨c,hc,ev⟩
        simp [missed] at hit
    exact (Nat.not_lt_of_ge (sumBound s good)) (of_decide_eq_true huge))
  have distinctColors : used.length ≤ blocks.length := by
    simpa using usedNd.length_le_of_subset (fun c hc => (usedSpec c).mp hc)
  exact Nat.le_trans (Nat.mul_le_mul_right _ out)
    (Nat.le_trans aggregate (Nat.mul_le_mul_right _ distinctColors))

open RestrictionConditioning RestrictionIteration DyadicRestriction

private def denominator (h : Nat) (a : List (Fin w × Option Bool)) : Nat :=
  (2^h)^a.length * 2^(a.countP (fun p => p.2.isSome))

private def weight (h : Nat) (a : List (Fin w × Option Bool)) : Nat :=
  (2^h-1)^(a.countP (fun p => p.2.isSome))

private theorem denominator_pos (h : Nat) (a : List (Fin w × Option Bool)) :
    0 < denominator h a := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.two_pow_pos _)

private theorem exact_local_mass {support : List (Fin w)} {rs : List (RowRestriction w)}
    (law : DyadicLawOn h k support rs) (pins : List (Fin w × Option Bool))
    (nd : (pins.map Prod.fst).Nodup) (len : pins.length ≤ k) (sub : pins.map Prod.fst ⊆ support) :
    mass rs pins * denominator h pins = rs.length * weight h pins := by
  simpa only [denominator,weight,←Nat.mul_assoc] using law pins nd len sub

theorem independent_on {support : List (Fin w)} {rs : List (RowRestriction w)}
    (law : DyadicLawOn h k support rs) : IndependentRows k rs (fun i => i ∈ support) := by
  intro a b nd len sub
  obtain ⟨na,nb,_⟩ := List.nodup_append.mp (by simpa only [List.map_append] using nd)
  have joint := exact_local_mass law (a++b) nd len sub
  have first := exact_local_mass law a na (by simp at len; omega)
    (fun z hz => sub z (by simp [hz]))
  have last := exact_local_mass law b nb (by simp at len; omega)
    (fun z hz => sub z (by simp [hz]))
  have den : denominator h (a++b) = denominator h a * denominator h b := by
    simp only [denominator,List.length_append,List.countP_append,Nat.pow_add]; ac_rfl
  have weights : weight h (a++b) = weight h a * weight h b := by simp [weight,Nat.pow_add]
  apply Nat.eq_of_mul_eq_mul_right (denominator_pos h (a++b))
  calc
    _ = (mass rs (a++b)*denominator h (a++b))*rs.length := by ac_rfl
    _ = (rs.length*weight h a)*(rs.length*weight h b) := by rw [joint,weights]; ac_rfl
    _ = _ := by rw [←first,←last,den]; ac_rfl

/-- Expected residual cost under the true independent restriction, on
formulas of at most the inverse square of the survival probability. -/
def SmallBlockMean : Prop :=
  ∃ a : Nat, ∀ w h : Nat, 0 < w → 0 < h → ∀ f : Formula w, f.leaves ≤ (2^h)^2 →
    ((fullReference w h).map (fun r => f.residualCost r)).sum ≤ (fullReference w h).length*a

private def rows (f : Formula w) := (List.finRange w).filter (fun i => decide (i ∈ f.readRows))

private theorem mem_rows (f : Formula w) (z : Fin w) : z ∈ rows f ↔ z ∈ f.readRows := by
  simp [rows]

private theorem unique (f : Formula w) : (rows f).Nodup := (List.nodup_finRange _).filter _

private theorem small (f : Formula w) : (rows f).length ≤ f.leaves :=
  Nat.le_trans ((unique f).length_le_of_subset fun z hz => (mem_rows f z).mp hz) f.readRows_length_le

private theorem local_cost (f : Formula w) : DependsOn (rows f) f.residualCost :=
  fun x y eq => f.residualCost_local x y fun z hz => List.map_eq_map_iff.mp eq z ((mem_rows _ _).mpr hz)

private theorem transfer_mean {support : List (Fin w)} {rs : List (RowRestriction w)}
    (law : DyadicLawOn h k support rs) (f : Formula w) (sub : rows f ⊆ support)
    (budget : (rows f).length ≤ k)
    (mean : ((fullReference w h).map f.residualCost).sum ≤ (fullReference w h).length*a) :
    (rs.map f.residualCost).sum ≤ rs.length*a := by
  apply local_mean_le_on (fullReference_pos w h) (rows f) f.residualCost (local_cost f) mean
  intro pins eq
  have len : pins.length = (rows f).length := by simpa using congrArg List.length eq
  have lmax : (rows f).length ≤ w := by
    simpa only [rows,List.length_finRange] using (List.length_filter_le (fun i => decide (i ∈ f.readRows)) (List.finRange w))
  have sa := exact_local_mass law pins (by simpa [eq] using unique f) (len ▸ budget) (eq ▸ sub)
  have re : mass (fullReference w h) pins * denominator h pins = (fullReference w h).length*weight h pins := by
    simpa only [denominator,weight,←Nat.mul_assoc] using
      fullReference_law w h pins (by rw [eq]; exact unique f) (len ▸ lmax)
  apply Nat.eq_of_mul_eq_mul_right (denominator_pos h pins)
  rw [Nat.mul_right_comm (mass rs pins), Nat.mul_right_comm (mass (fullReference w h) pins), sa, re]
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

private theorem all_parts (ls : List α) : (List.finRange ls.length).map ls.get = ls := by
  apply List.ext_getElem <;> simp

private theorem frequency_le (ls : List (Formula w)) (z : Fin w) :
    ls.countP (fun g => decide (z ∈ rows g)) ≤ (ls.map (fun g => g.readRows.count z)).sum := by
  induction ls with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    simp only [List.countP_cons,List.map_cons,List.sum_cons,mem_rows]
    simp only [mem_rows] at ih
    by_cases hz : z ∈ g.readRows
    · have := List.count_pos_iff.mpr hz
      simp [hz]; omega
    · simp [hz]; omega

private theorem cost_in_sum {ls : List α} (v : α → Nat) {j : α} (mem : j ∈ ls) :
    v j ≤ (ls.map v).sum := by
  induction ls with
  | nil => simp at mem
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | ht
    · omega
    · exact Nat.le_trans (ih ht) (Nat.le_add_left _ _)

private theorem constant_cost (f : Formula w) (noReads : ∀ i, f.readRows.count i ≤ 0)
    (r : RowRestriction w) : f.residualCost r ≤ 1 := by
  let fixed : RowRestriction w := fun _ => some false
  rw [f.residualCost_local r fixed (fun i hi => by
    have := List.count_pos_iff.mpr hi
    have := noReads i
    omega)]
  exact f.residualCost_min fixed (.constant (f.eval (fun _ => false))) (fun _ => rfl)

/-- The true-random expected cost of one small formula suffices for the
bounded-read shrinkage tail under a support-local, limited-independence
dyadic restriction. This includes arbitrary multiplicities in the sample. -/
theorem bounded_read_of_small_block_mean (single : SmallBlockMean) : BoundedReadFormulaShrinkage := by
  classical
  obtain ⟨a,mean⟩ := single
  let C := 128+36*a
  refine ⟨C,by dsimp [C]; omega,?_⟩
  intro w h e L s t wp hp ep room logBudget f fcap readCap rs law
  let b := (2^h)^2
  let k := C*b*L
  let bound := C*(s+t*((2^h)^6*L))
  change rs.countP (residualFails b bound f)*2^e ≤ rs.length
  by_cases tzero : t = 0
  · subst t
    have enough : b ≤ bound := by
      dsimp [bound,C]
      simp only [Nat.zero_mul,Nat.add_zero]
      exact Nat.le_trans room (Nat.le_mul_of_pos_left s (by omega))
    have no (r : RowRestriction w) : residualFails b bound f r = false := by
      simp only [residualFails,decide_eq_false_iff_not,Classical.not_not]
      apply (f.smallResidual_iff r b bound).mpr
      exact Nat.le_trans (by simpa using Nat.mul_le_mul_right b (constant_cost f readCap r)) enough
    have none : rs.countP (residualFails b bound f) = 0 :=
      List.countP_eq_zero.mpr (fun r _ => by simp [no r])
    simp [none]
  have two : 2 ≤ 2^h := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ h by omega)
  have four : 4 ≤ b := by
    simpa only [b,Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using Nat.mul_le_mul two two
  obtain ⟨T,semantics,sizes,blockBound,counts⟩ := FormulaBlocks.exists_decomposition f fcap four room
  let blocks := List.finRange T.blocks.length
  let part := T.blocks.get
  have represented : blocks.map part = T.blocks := all_parts T.blocks
  have mem (j : Fin T.blocks.length) : part j ∈ T.blocks := List.get_mem _ _
  have tally (r : RowRestriction w) : (blocks.map (fun j => (part j).residualCost r)).sum =
      (T.blocks.map (fun g => g.residualCost r)).sum := by
    simpa only [List.map_map,Function.comp_def] using
      congrArg (fun ls : List (Formula w) => (ls.map (fun g => g.residualCost r)).sum) represented
  have freq (z : Fin w) : blocks.countP (fun j => decide (z ∈ rows (part j))) ≤ 2*t := by
    have eq : blocks.countP (fun j => decide (z ∈ rows (part j))) =
        T.blocks.countP (fun f => decide (z ∈ rows f)) := by
      simpa only [List.countP_map,Function.comp_def] using
        congrArg (fun ls : List (Formula w) => ls.countP (fun f => decide (z ∈ rows f))) represented
    exact eq ▸ Nat.le_trans (frequency_le _ _) (Nat.le_trans (counts z) (Nat.mul_le_mul_left 2 (readCap z)))
  have sub (j : Fin T.blocks.length) : rows (part j) ⊆ f.readRows := by
    intro z hz
    have h₁ := List.count_pos_iff.mpr ((mem_rows (part j) z).mp hz)
    have h₂ := cost_in_sum (fun g : Formula w => g.readRows.count z) (mem j)
    have h₃ := counts z
    apply List.count_pos_iff.mp
    omega
  obtain ⟨budget,charge,prob⟩ := restriction_shrinkage_bounds h e L s T.blocks.length t a hp ep
    room logBudget (by simpa only [Nat.mul_comm] using blockBound) (by omega)
  have lp : 0 < L := by
    apply Classical.byContradiction
    intro no
    have zero : L=0 := by omega
    have lower := Nat.le_mul_of_pos_right s (Nat.two_pow_pos e)
    simp [zero] at logBudget
    change b ≤ s at room
    omega
  have minBudget : b ≤ k := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0<8*L)) budget
  let cost (r : RowRestriction w) (j : Fin T.blocks.length) := (part j).residualCost r
  let threshold := 2*(T.blocks.length*a)+(b*(2*t)+1)*(2+8*L*b)
  have tail := bounded_read_tail (independent_on law) blocks (fun j => rows (part j)) cost (8*L)
    b (2*t) b a (List.nodup_finRange _) budget
    (fun j _ => Nat.le_trans (small _) (sizes _ (mem j))) (fun j _ => unique (part j)) freq
    (fun j _ => sub j) (fun j _ => local_cost (part j))
    (fun r _ j _ => Nat.le_trans ((part j).residualCost_le r) (sizes _ (mem j)))
    (fun j _ => transfer_mean law (part j) (sub j)
      (Nat.le_trans (small _) (Nat.le_trans (sizes _ (mem j)) minBudget))
      (mean w h wp hp (part j) (sizes _ (mem j))))
  simp only [blocks,List.length_finRange] at tail
  have compare := count_mono rs (residualFails b bound f)
    (fun r => decide (threshold < (blocks.map (cost r)).sum)) (by
      intro r bad
      apply decide_eq_true
      apply Nat.lt_of_not_ge
      intro low
      have no : ¬ SmallResidual r f b bound := by simpa only [residualFails,decide_eq_true_eq] using bad
      apply no
      let replace (g : Formula w) := g.optimalResidual r
      refine ⟨T.subst replace,?_,?_⟩
      · rw [T.leaves_subst]
        simp only [replace,Formula.optimalResidual_spec]
        rw [←tally r]
        exact Nat.le_trans (Nat.mul_le_mul_right _ low) charge
      · intro x
        exact (T.eval_subst replace x (fillRound r x)
          (fun g _ => (g.optimalResidual_spec r).2 x)).trans (semantics _))
  have rTail := Nat.le_trans (Nat.mul_le_mul_right (2^(8*L)) compare) tail
  apply Nat.le_of_mul_le_mul_right (c:=2^(8*L)) _ (Nat.two_pow_pos _)
  calc
    _ = ((rs.countP (residualFails b bound f))*2^(8*L))*2^e := by ac_rfl
    _ ≤ (T.blocks.length*rs.length)*2^e := Nat.mul_le_mul_right _ rTail
    _ = (T.blocks.length*2^e)*rs.length := by ac_rfl
    _ ≤ 2^(8*L)*rs.length := Nat.mul_le_mul_right _ prob
    _ = _ := Nat.mul_comm _ _

end PnpResearch.RestrictionBlockShrinkage
