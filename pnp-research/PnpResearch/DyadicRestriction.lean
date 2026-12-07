import PnpResearch.SamplerCircuits
import PnpResearch.FormulaShrinkage

namespace PnpResearch.DyadicRestriction

open RestrictionIteration RestrictionConditioning

def star {w : Nat} (masks : List (Assignment w)) (i : Fin w) : Bool :=
  masks.all fun mask => mask i

def row {w : Nat} (masks : List (Assignment w)) (value : Assignment w) : RowRestriction w :=
  fun i => if star masks i then none else some (value i)

/-- A row remains live if all h masks are true on it. An independent table
supplies its fair value otherwise. Histories and values have product weights. -/
def rounds {w : Nat} (bits : List (Assignment w)) (h : Nat) : List (RowRestriction w) :=
  (histories bits h).flatMap (fun masks => bits.map (row masks))

theorem length_rounds {w : Nat} (bits : List (Assignment w)) (h : Nat) :
    (rounds bits h).length = bits.length^h * bits.length := by
  simp [rounds, List.length_flatMap, List.map_const', List.sum_replicate_nat, length_histories]

theorem rounds_pos {w : Nat} {bits : List (Assignment w)} (pos : 0 < bits.length) (h : Nat) :
    0 < (rounds bits h).length := by
  rw [length_rounds]
  exact Nat.mul_pos (Nat.pow_pos pos) pos

private theorem star_spec {w : Nat} (masks : List (Assignment w)) (x : Assignment w) (i : Fin w) :
    ((row masks x) i).isNone = star masks i := by
  unfold row; cases star masks i <;> rfl

private theorem one_spec {w : Nat} (masks : List (Assignment w)) (x : Assignment w) (i : Fin w) :
    ((row masks x) i).getD false = (!(star masks i) && x i) := by
  unfold row; cases star masks i <;> simp

theorem regular {w k : Nat} {bits : List (Assignment w)} (fair : KwiseUnbiased k bits)
    (hk : 0 < k) (h : Nat) (i : Fin w) :
    (rounds bits h).countP (fun r => (r i).isNone) * 2^h = (rounds bits h).length := by
  have first := fair [(i,true)] (by simp) (by simp; omega)
  have single : matchesPins [(i,true)] = fun x => x i := by
    funext x
    cases e : x i <;> simp [matchesPins, e]
  rw [single] at first
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.pow_one] at first
  have step (masks : List (Assignment w)) :
      (bits.map (row masks)).countP (fun r => (r i).isNone) =
        if star masks i then bits.length else 0 := by
    simp only [List.countP_map, Function.comp_def, star_spec]
    cases star masks i <;> simp
  rw [length_rounds]
  simp only [rounds, List.countP_flatMap, Function.comp_def]
  rw [List.map_congr_left (fun h _ => step h), weighted_count]
  change ((histories bits h).countP (fun a => a.all (fun b => b i)) * bits.length) * 2^h = _
  rw [count_surviving_histories, Nat.mul_right_comm, ← Nat.mul_pow, first]

theorem mask_cost {n u : Nat} (masks : List (Assignment (2^n)))
    (cheap : ∀ b ∈ masks, HasCircuitSize (decodeTruthTable b) u) :
    HasCircuitSize (decodeTruthTable (star masks)) (1+masks.length*(u+1)) := by
  induction masks with
  | nil => exact ⟨Circuit.constant true, by simp [Circuit.constant, Circuit.size], fun _ => rfl⟩
  | cons b bs ih =>
    obtain ⟨c,hc,ce⟩ := cheap b (by simp)
    obtain ⟨d,hd,de⟩ := ih (fun x hx => cheap x (by simp [hx]))
    refine ⟨c.andCircuit d, ?_, fun a => ?_⟩
    · rw [Circuit.size_andCircuit, List.length_cons, Nat.succ_mul]; omega
    · simp [Circuit.eval_andCircuit, ce, de, decodeTruthTable, star]

theorem round_cost {n u : Nat} {bits : List (Assignment (2^n))}
    (cheap : ∀ b ∈ bits, HasCircuitSize (decodeTruthTable b) u)
    (h : Nat) (r : RowRestriction (2^n)) (member : r ∈ rounds bits h) :
    HasCircuitSize (decodeTruthTable (fun i => (r i).isNone)) (1+h*(u+1)) ∧
    HasCircuitSize (decodeTruthTable (fun i => (r i).getD false)) ((1+h*(u+1))+u+2) := by
  obtain ⟨masks,hm,hit⟩ := List.mem_flatMap.mp member
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hit
  have cost := mask_cost masks (fun b hb => cheap b (history_subset hm hb))
  rw [history_length hm] at cost
  refine ⟨by simpa only [star_spec] using cost, ?_⟩
  obtain ⟨c,hc,ce⟩ := cost
  obtain ⟨d,hd,de⟩ := cheap v hv
  refine ⟨c.negate.andCircuit d, ?_, fun a => ?_⟩
  · rw [Circuit.size_andCircuit,Circuit.size_negate]; omega
  · simp [Circuit.eval_andCircuit,Circuit.eval_negate,ce,de,decodeTruthTable,one_spec]

def passes {w : Nat} (yes no : List (Fin w)) (x : Assignment w) : Bool :=
  yes.all x && no.all (fun i => !(x i))

private theorem split_passes {w : Nat} (sample : List σ) (get : σ → Assignment w)
    (yes no : List (Fin w)) (i : Fin w) :
    sample.countP (fun a => passes yes no (get a)) =
      sample.countP (fun a => passes (i::yes) no (get a)) +
      sample.countP (fun a => passes yes (i::no) (get a)) := by
  induction sample with
  | nil => rfl
  | cons a tail ih =>
    cases x : get a i <;> cases y : yes.all (get a) <;>
      cases z : no.all (fun j => !(get a j)) <;> simp [passes,x,y,z] at ih ⊢ <;> omega

/-- All-ones cylinder moments determine mixed Bernoulli cylinders. Move
one specified zero to the ones side, and subtract that disjoint event. -/
theorem mixed_mask_count {w k den : Nat} (pos : 0 < den)
    (sample : List σ) (get : σ → Assignment w)
    (moments : ∀ xs : List (Fin w), xs.Nodup → xs.length ≤ k →
      sample.countP (fun a => xs.all (get a)) * den^xs.length = sample.length)
    (yes no : List (Fin w)) (nd : (yes ++ no).Nodup) (len : yes.length + no.length ≤ k) :
    sample.countP (fun a => passes yes no (get a)) * den^(yes.length+no.length) =
      sample.length*(den-1)^no.length := by
  induction no generalizing yes with
  | nil => simpa [passes] using moments yes (by simpa using nd) (by simpa using len)
  | cons i no ih =>
    have shifted : (i::(yes++no)).Nodup := List.perm_middle.nodup_iff.mp nd
    have prior := ih yes (List.nodup_cons.mp shifted).2 (by simp at len; omega)
    have extra := ih (i::yes) shifted (by simp_all; omega)
    let any := sample.countP (fun a => passes yes no (get a))
    let hit := sample.countP (fun a => passes (i::yes) no (get a))
    let miss := sample.countP (fun a => passes yes (i::no) (get a))
    let d := yes.length+no.length
    let W := sample.length*(den-1)^no.length
    change any*den^d=W at prior
    have one : hit*den^(d+1)=W := by
      simpa only [hit, d, W, List.length_cons, Nat.succ_add] using extra
    have partition : any = hit+miss := split_passes ..
    change miss*den^(yes.length+(no.length+1)) = sample.length*(den-1)^(no.length+1)
    rw [← Nat.add_assoc, Nat.pow_succ (den-1), ← Nat.mul_assoc]
    change miss*den^(d+1)=W*(den-1)
    have cap : W*den = W*(den-1)+W := by
      rw [← Nat.mul_succ]
      exact congrArg (W * ·) (by omega)
    have sum : (hit+miss)*den^(d+1) = W*den := by
      rw [← partition, Nat.pow_succ, ← Nat.mul_assoc, prior]
    rw [Nat.add_mul, one, cap] at sum
    omega

theorem mask_moments {w k : Nat} {bits : List (Assignment w)}
    (fair : KwiseUnbiased k bits) (h : Nat) (xs : List (Fin w)) (nd : xs.Nodup)
    (len : xs.length ≤ k) :
    (histories bits h).countP (fun masks => xs.all (star masks)) * (2^h)^xs.length =
      (histories bits h).length := by
  let pins := xs.map fun i => (i,true)
  have hf := fair pins (by simpa [pins,List.map_map,Function.comp_def] using nd)
    (by simpa [pins] using len)
  have allTrue : ∀ (ys : List (Fin w)) (x : Assignment w),
      matchesPins (ys.map (fun j => (j,true))) x = ys.all x := by
    intro ys x
    simp [matchesPins, Function.comp_def]
  have single : bits.countP (fun x => xs.all x) * 2^xs.length = bits.length := by
    simpa only [pins, List.length_map, show matchesPins (xs.map (fun j => (j,true))) =
      (fun x => xs.all x) from funext (allTrue xs)] using hf
  have swap (ms : List (Assignment w)) : xs.all (star ms) = ms.all (fun b => xs.all b) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, star]
    exact ⟨fun hit b hb i hi => hit i hi b hb, fun hit i hi b hb => hit b hb i hi⟩
  rw [show (fun masks => xs.all (star masks)) = (fun masks => masks.all (fun b => xs.all b))
    from funext swap, count_surviving_histories, length_histories]
  rw [← Nat.pow_mul, Nat.mul_comm h xs.length, Nat.pow_mul, ← Nat.mul_pow, single]

private def starPins {w : Nat} (pins : List (Fin w × Option Bool)) : List (Fin w) :=
  pins.filterMap fun (i,b) => if b.isNone then some i else none

private def valuePins {w : Nat} (pins : List (Fin w × Option Bool)) : List (Fin w × Bool) :=
  pins.filterMap fun (i,b) => b.map (fun v => (i,v))

private theorem pin_order {w : Nat} (pins : List (Fin w × Option Bool)) :
    (starPins pins ++ (valuePins pins).map Prod.fst).Perm (pins.map Prod.fst) := by
  induction pins with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨i,b⟩ := p
    cases b with
    | none => exact ih.cons i
    | some b => exact List.perm_middle.trans (ih.cons i)

private theorem fixed_count {w : Nat} (pins : List (Fin w × Option Bool)) :
    (valuePins pins).length = pins.countP (fun p => p.2.isSome) := by
  induction pins with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨i,b⟩ := p
    cases b <;> simp [valuePins] at ih ⊢ <;> omega

private theorem matches_row {w : Nat} (pins : List (Fin w × Option Bool))
    (ms : List (Assignment w)) (x : Assignment w) :
    rowMatches pins (row ms x) =
      (passes (starPins pins) ((valuePins pins).map Prod.fst) (star ms) && matchesPins (valuePins pins) x) := by
  induction pins with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨i,b⟩ := p
    change (decide (row ms x i = b) && rowMatches tail (row ms x)) = _
    rw [ih]
    cases b with
    | none =>
      change (decide (row ms x i = none) && _) =
        (passes (i::starPins tail) ((valuePins tail).map Prod.fst) (star ms) && matchesPins (valuePins tail) x)
      cases hs : star ms i <;> simp [row,hs,passes,Bool.and_assoc]
    | some b =>
      change (decide (row ms x i = some b) && _) =
        (passes (starPins tail) (i::((valuePins tail).map Prod.fst)) (star ms) && matchesPins ((i,b)::valuePins tail) x)
      cases hs : star ms i <;> cases v : x i <;> cases b <;>
        simp [row,hs,v,passes,matchesPins,Bool.and_assoc]

/-- Every distinct k-row pinning has the exact dyadic product probability.
A star contributes 1/2^h, and each specified fixed bit contributes
(2^h−1)/(2*2^h). -/
theorem cylinder_law {w k : Nat} {bits : List (Assignment w)} (fair : KwiseUnbiased k bits)
    (h : Nat) : DyadicCylinderLaw h k (rounds bits h) := by
  intro pins nd len
  let yes := starPins pins
  let vals := valuePins pins
  let no := vals.map Prod.fst
  let pop := histories bits h
  let live := fun (ms : List (Assignment w)) => passes yes no (star ms)
  let hit := bits.countP (matchesPins vals)
  have perm := pin_order pins
  have both : (yes++no).Nodup := perm.nodup_iff.mpr nd
  have lengths : yes.length + no.length = pins.length := by
    simpa only [yes,no,vals,List.length_append,List.length_map] using perm.length_eq
  have valLen : no.length = vals.length := List.length_map _
  have fixed : pins.countP (fun p => p.2.isSome) = vals.length := (fixed_count pins).symm
  have maskCount := mixed_mask_count (Nat.two_pow_pos h) pop star (mask_moments fair h)
    yes no both (by omega)
  change pop.countP live * (2^h)^(yes.length+no.length) = pop.length*(2^h-1)^no.length at maskCount
  rw [lengths,valLen] at maskCount
  have bitCount : hit * 2^vals.length = bits.length :=
    fair vals (List.nodup_append.mp both).2.1 (by omega)
  have inner (ms : List (Assignment w)) :
      (bits.map (row ms)).countP (rowMatches pins) = if live ms then hit else 0 := by
    simp only [List.countP_map, Function.comp_def, matches_row]
    change bits.countP (fun x => live ms && matchesPins vals x) = _
    cases e : live ms <;> simp [hit]
  have massEq : mass (rounds bits h) pins = (pop.countP live)*hit := by
    simp only [mass,rounds,List.countP_flatMap,Function.comp_def]
    rw [List.map_congr_left (fun ms _ => inner ms), weighted_count]
  dsimp only
  rw [massEq,fixed]
  calc
    _ = ((pop.countP live)*(2^h)^pins.length)*(hit*2^vals.length) := by ac_rfl
    _ = _ := by rw [maskCount,bitCount,length_rounds]; simp only [pop,length_histories]; ac_rfl

private def denominator {w : Nat} (h : Nat) (pins : List (Fin w × Option Bool)) : Nat :=
  (2^h)^pins.length * 2^(pins.countP (fun p => p.2.isSome))

private def weight {w : Nat} (h : Nat) (pins : List (Fin w × Option Bool)) : Nat :=
  (2^h-1)^(pins.countP (fun p => p.2.isSome))

private theorem denom_pos {w : Nat} (h : Nat) (pins : List (Fin w × Option Bool)) :
    0 < denominator h pins := Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos _)) (Nat.two_pow_pos _)

private theorem exact_mass {w k h : Nat} {rs : List (RowRestriction w)}
    (law : DyadicCylinderLaw h k rs) (pins : List (Fin w × Option Bool))
    (nd : (pins.map Prod.fst).Nodup) (len : pins.length ≤ k) :
    mass rs pins * denominator h pins = rs.length * weight h pins := by
  simpa only [denominator,weight,← Nat.mul_assoc] using law pins nd len

/-- The full dyadic cylinder law identifies all k-row marginals, even when
the sample and reference populations have different multiplicities. -/
theorem matches_reference {w k h : Nat} {sample ref : List (RowRestriction w)}
    (law : DyadicCylinderLaw h k sample) (reference : DyadicCylinderLaw h k ref) :
    MatchesReference k sample ref := by
  intro pins nd len
  apply Nat.eq_of_mul_eq_mul_right (denom_pos h pins)
  rw [Nat.mul_right_comm (mass sample pins), Nat.mul_right_comm (mass ref pins),
    exact_mass law pins nd len, exact_mass reference pins nd len]
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- Distinct ternary row observations have exactly the product probability.
This is the factorization needed when conditioning a simplification proof
on previously inspected row symbols. -/
theorem cylinder_factor {w k h : Nat} {rs : List (RowRestriction w)}
    (law : DyadicCylinderLaw h k rs) (prior fresh : List (Fin w × Option Bool))
    (nd : ((prior ++ fresh).map Prod.fst).Nodup) (len : prior.length + fresh.length ≤ k) :
    mass rs (prior ++ fresh) * rs.length = mass rs prior * mass rs fresh := by
  obtain ⟨hp,hf,_⟩ := List.nodup_append.mp (by simpa only [List.map_append] using nd)
  have joint := exact_mass law _ nd (by simpa using len)
  have first := exact_mass law prior hp (by omega)
  have next := exact_mass law fresh hf (by omega)
  have den : denominator h (prior ++ fresh) = denominator h prior * denominator h fresh := by
    simp only [denominator,List.length_append,List.countP_append,Nat.pow_add]; ac_rfl
  have weights : weight h (prior ++ fresh) = weight h prior * weight h fresh := by
    simp [weight,Nat.pow_add]
  apply Nat.eq_of_mul_eq_mul_right (denom_pos h (prior ++ fresh))
  calc
    _ = (mass rs (prior ++ fresh) * denominator h (prior ++ fresh)) * rs.length := by ac_rfl
    _ = (rs.length * weight h prior) * (rs.length * weight h fresh) := by rw [joint,weights]; ac_rfl
    _ = _ := by rw [← first,← next,den]; ac_rfl

private theorem nodup_rows_filter {w : Nat} (pins : List (Fin w × Bool))
    (p : Fin w × Bool → Bool) (nd : (pins.map Prod.fst).Nodup) :
    ((pins.filter p).map Prod.fst).Nodup :=
  (((List.filter_sublist (p := p) (l := pins)).map Prod.fst).nodup nd)

private theorem masked_pins {w : Nat} (pins : List (Fin w × Bool))
    (ms : List (Assignment w)) (b x : Assignment w) :
    matchesPins pins (fillRound (row ms b) x) =
      (matchesPins (pins.filter (fun p => star ms p.1)) x &&
       matchesPins (pins.filter (fun p => !(star ms p.1))) b) := by
  induction pins with
  | nil => rfl
  | cons p tail ih =>
    obtain ⟨i,v⟩ := p
    change (((fillRound (row ms b) x i) == v) && matchesPins tail _) = _
    rw [ih]
    cases e : star ms i <;>
      simp [fillRound,row,e,matchesPins,Bool.and_assoc,Bool.and_left_comm]

/-- Completing a generated round with an independently chosen k-wise fair
table leaves k-wise fair bits. Conditional on the masks, distinct row pins
split between the independent fixed-value table and the incoming filler. -/
theorem filled_kwise {w k : Nat} {bits fillers : List (Assignment w)}
    (fair : KwiseUnbiased k bits) (fresh : KwiseUnbiased k fillers) (h : Nat) :
    KwiseUnbiased k ((rounds bits h).flatMap (fun r => fillers.map (fillRound r))) := by
  intro pins nd len
  let hit := fun r => (fillers.map (fillRound r)).countP (matchesPins pins)
  have onMasks (ms : List (Assignment w)) :
      ((bits.map (row ms)).map hit).sum * 2^pins.length = bits.length*fillers.length := by
    let test := fun p : Fin w × Bool => star ms p.1
    let keep := pins.filter test
    let fixed := pins.filter (fun p => !(test p))
    have a := fresh keep (nodup_rows_filter pins _ nd) (Nat.le_trans (List.length_filter_le ..) len)
    have b := fair fixed (nodup_rows_filter pins _ nd) (Nat.le_trans (List.length_filter_le ..) len)
    have split : keep.length + fixed.length = pins.length := by
      simp only [keep,fixed,← List.countP_eq_length_filter]
      simpa using (List.length_eq_countP_add_countP (l := pins) test).symm
    have flow (v) : hit (row ms v) =
        if matchesPins fixed v then fillers.countP (matchesPins keep) else 0 := by
      simp only [hit,List.countP_map,Function.comp_def,masked_pins]
      change fillers.countP (fun x => matchesPins keep x && matchesPins fixed v) = _
      cases e : matchesPins fixed v <;> simp
    simp only [List.map_map, Function.comp_def]
    rw [List.map_congr_left (fun b _ => flow b), weighted_count,
      ←split, Nat.pow_add]
    calc
      _ = (bits.countP (matchesPins fixed)*2^fixed.length) *
          (fillers.countP (matchesPins keep)*2^keep.length) := by ac_rfl
      _ = _ := by rw [a,b]
  simp only [List.countP_flatMap,Function.comp_def]
  change (((rounds bits h).map hit).sum) * _ = _
  have outer (hs : List (List (Assignment w))) :
      ((hs.flatMap (fun ms => bits.map (row ms))).map hit).sum * 2^pins.length =
      hs.length*(bits.length*fillers.length) := by
    induction hs with
    | nil => simp
    | cons ms tail ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append_nat, Nat.add_mul,
        List.length_cons, Nat.succ_mul, onMasks, ih]
      omega
  rw [show ((rounds bits h).map hit).sum * 2^pins.length = _ from outer (histories bits h)]
  simp [rounds,List.length_flatMap,List.map_const',List.sum_replicate_nat, Nat.mul_assoc]

/-- Completing any dyadic k-row law with an independent fair k-row filler
preserves the fair k-row law. Transfer each fixed-filler local test to the
explicit mask generator and sum over fillers, retaining multiplicities. -/
theorem filled_kwise_of_law {w k h : Nat} {rs : List (RowRestriction w)}
    {fillers : List (Assignment w)} (law : DyadicCylinderLaw h k rs)
    (fresh : KwiseUnbiased k fillers) :
    KwiseUnbiased k (rs.flatMap fun r => fillers.map (fillRound r)) := by
  let ref := rounds (uniformFillings w) h
  have pos : 0 < ref.length := rounds_pos (by simp [uniformFillings, Nat.two_pow_pos]) h
  have fair := uniformFillings_kwise w k
  have same := matches_reference law (cylinder_law fair h)
  intro pins nd len
  let test := fun (r : RowRestriction w) (x : Assignment w) => matchesPins pins (fillRound r x)
  have localCount (x : Assignment w) :
      rs.countP (fun r => test r x)*ref.length = ref.countP (fun r => test r x)*rs.length := by
    apply count_test_of_matchesReference same (fun _ => none) (pins.map Prod.fst)
      nd (by simpa using len) (fun r => test r x)
    intro a b ha
    apply Bool.eq_iff_iff.mpr
    simp only [test,matchesPins,List.all_eq_true,beq_iff_eq]
    constructor <;> intro ok p hp
    · simpa only [fillRound, ← ha p.1 (List.mem_map_of_mem hp)] using ok p hp
    · simpa only [fillRound, ha p.1 (List.mem_map_of_mem hp)] using ok p hp
  have combined (xs : List (Assignment w)) :
      (xs.map (fun x => rs.countP (fun r => test r x))).sum*ref.length =
      (xs.map (fun x => ref.countP (fun r => test r x))).sum*rs.length := by
    induction xs <;> simp [Nat.add_mul, *]
  have transfer (ss : List (RowRestriction w)) :
      (ss.flatMap fun r => fillers.map (fillRound r)).countP (matchesPins pins) =
      (fillers.map (fun x => ss.countP (fun r => test r x))).sum := by
    simp only [List.countP_flatMap,List.countP_map,Function.comp_def]
    exact swap_counts ss fillers test
  have out := filled_kwise fair fresh h pins nd len
  change (ref.flatMap fun r => fillers.map (fillRound r)).countP (matchesPins pins)*2^pins.length = _ at out
  rw [transfer] at out ⊢
  simp only [List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat] at out ⊢
  apply Nat.eq_of_mul_eq_mul_right pos
  calc
    _ = ((fillers.map (fun x => rs.countP (fun r => test r x))).sum*ref.length)*2^pins.length := by ac_rfl
    _ = ((fillers.map (fun x => ref.countP (fun r => test r x))).sum*2^pins.length)*rs.length := by
      rw [combined]; ac_rfl
    _ = _ := by rw [out]; ac_rfl

end PnpResearch.DyadicRestriction
