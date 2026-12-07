import PnpResearch.SamplerCircuits

namespace PnpResearch.ConjunctionSampler

private def literals (n : Nat) : List (Fin n × Bool) :=
  (List.finRange n).flatMap (fun i => [(i,false),(i,true)])

private theorem literals_mem {n : Nat} (p : Fin n × Bool) : p ∈ literals n := by
  obtain ⟨i,b⟩ := p
  apply List.mem_flatMap.mpr
  exact ⟨i,List.mem_finRange _,by cases b <;> simp⟩

/-- All choices of up to d signed address literals. Repeated entries in
the list receive independent coefficient bits. -/
def terms (n : Nat) : Nat → List (List (Fin n × Bool))
  | 0 => [[]]
  | d+1 => terms n d ++ (literals n).flatMap (fun p => (terms n d).map (p :: ·))

theorem mem_terms {n d : Nat} (t : List (Fin n × Bool)) : t ∈ terms n d ↔ t.length ≤ d := by
  induction d generalizing t with
  | zero => cases t <;> simp [terms]
  | succ d ih =>
    constructor
    · intro mem
      rcases List.mem_append.mp mem with shorter | hm
      · exact Nat.le_succ_of_le ((ih t).mp shorter)
      · obtain ⟨_,_,hs⟩ := List.mem_flatMap.mp hm
        obtain ⟨rest,hr,rfl⟩ := List.mem_map.mp hs
        exact Nat.succ_le_succ ((ih rest).mp hr)
    · intro len
      cases t with
      | nil => exact List.mem_append_left _ ((ih []).mpr (Nat.zero_le _))
      | cons p rest =>
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,literals_mem p,
          List.mem_map.mpr ⟨rest,(ih rest).mpr (Nat.le_of_succ_le_succ len),rfl⟩⟩)

theorem length_terms (n d : Nat) : (terms n d).length = (2*n+1)^d := by
  have count : (literals n).length = 2*n := by
    simp [literals, List.length_flatMap, List.map_const', List.sum_replicate_nat, Nat.mul_comm]
  induction d with
  | zero => simp [terms]
  | succ d ih =>
    simp [terms, List.length_flatMap, List.map_const', List.sum_replicate_nat, ih, count,
      Nat.pow_succ, Nat.add_mul, Nat.mul_comm, Nat.add_comm]

private def bucket {n : Nat} (xs : List (Fin (2^n))) (j : Fin n) (b : Bool) :=
  xs.filter (fun i => indexAssignment n i j == b)

private theorem small_bucket {n : Nat} (xs : List (Fin (2^n))) (hd : xs.Nodup)
    (large : 2 ≤ xs.length) :
    ∃ j b, 0 < (bucket xs j b).length ∧ 2*(bucket xs j b).length ≤ xs.length := by
  cases xs with
  | nil => simp at large
  | cons x tail =>
    cases tail with
    | nil => simp at large
    | cons y rest =>
      let xs := x::y::rest
      have ne : x ≠ y := fun e => (List.nodup_cons.mp hd).1 (by simp [e])
      have diff : ∃ j, indexAssignment n x j ≠ indexAssignment n y j := by
        apply Classical.byContradiction
        intro hh
        apply ne
        have eq : indexAssignment n x = indexAssignment n y := funext fun j =>
          Classical.byContradiction (fun h => hh ⟨j,h⟩)
        simpa [assignmentIndex_indexAssignment] using congrArg assignmentIndex eq
      obtain ⟨j, mismatch⟩ := diff
      have nonempty (b : Bool) : 0 < (bucket xs j b).length := by
        apply List.length_pos_iff_exists_mem.mpr
        by_cases ex : indexAssignment n x j = b
        · exact ⟨x, List.mem_filter.mpr ⟨by simp [xs], by simp [ex]⟩⟩
        · have ey : indexAssignment n y j = b := by
            cases b <;> cases h : indexAssignment n x j <;>
              cases h' : indexAssignment n y j <;> simp_all
          exact ⟨y, List.mem_filter.mpr ⟨by simp [xs], by simp [ey]⟩⟩
      have split (zs : List (Fin (2^n))) :
          (bucket zs j false).length + (bucket zs j true).length = zs.length := by
        induction zs with
        | nil => rfl
        | cons z zs ih =>
          cases e : indexAssignment n z j <;> simp [bucket,e] at ih ⊢ <;> omega
      have total := split xs
      change ∃ j b, 0 < (bucket xs j b).length ∧ 2*(bucket xs j b).length ≤ xs.length
      by_cases hf : 2*(bucket xs j false).length ≤ xs.length
      · exact ⟨j,false,nonempty false,hf⟩
      · exact ⟨j,true,nonempty true,by omega⟩

/-- Repeatedly keep a smaller nonempty half on a separating coordinate.
Some row of a set of at most 2^d addresses is isolated by d literals. -/
theorem exists_isolating_term {n d : Nat} (xs : List (Fin (2^n))) (hd : xs.Nodup)
    (hne : xs ≠ []) (hlen : xs.length ≤ 2^d) :
    ∃ i ∈ xs, ∃ t ∈ terms n d, ∀ u ∈ xs,
      matchesPins t (indexAssignment n u) = decide (u = i) := by
  induction d generalizing xs with
  | zero =>
    match xs with
    | [i] => exact ⟨i,by simp,[],by simp [terms],by simp +contextual [matchesPins]⟩
    | [] => contradiction
    | _::_::_ => simp at hlen
  | succ d ih =>
    by_cases short : xs.length ≤ 2^d
    · obtain ⟨i,hi,t,ht,h⟩ := ih xs hd hne short
      exact ⟨i,hi,t,List.mem_append_left _ ht,h⟩
    · have powPos := Nat.two_pow_pos d
      obtain ⟨j,b,hpos,hsize⟩ := small_bucket xs hd (by omega)
      have bound : (bucket xs j b).length ≤ 2^d := by
        rw [Nat.pow_succ] at hlen
        omega
      obtain ⟨i,hi,t,ht,h⟩ := ih (bucket xs j b) (hd.filter _) (by
        intro nil; simp [nil] at hpos) bound
      refine ⟨i,(List.mem_filter.mp hi).1,(j,b)::t,(mem_terms _).mpr
        (Nat.succ_le_succ ((mem_terms _).mp ht)),?_⟩
      intro u hu
      by_cases same : indexAssignment n u j = b
      · have member : u ∈ bucket xs j b := List.mem_filter.mpr ⟨hu,by simp [same]⟩
        change ((indexAssignment n u j == b) && matchesPins t (indexAssignment n u)) = _
        simp [same,h u member]
      · have ne : u ≠ i := fun e => same (e ▸ (beq_iff_eq.mp (List.mem_filter.mp hi).2))
        simp [matchesPins,same,ne]

/-- Enumerate the XORs produced by all independent choices of coefficient
bits on the supplied feature columns. -/
def xorFamily {w : Nat} : List (Assignment w) → List (Assignment w)
  | [] => [fun _ => false]
  | c :: cs => xorFamily cs ++ (xorFamily cs).map (fun x i => x i ^^ c i)

def columns (n d : Nat) : List (Assignment (2^n)) :=
  (terms n d).map fun t => encodeTruthTable (matchesPins t)

def sampler (n d : Nat) : List (Assignment (2^n)) := xorFamily (columns n d)

theorem sampler_length_pos (n d : Nat) : 0 < (sampler n d).length := by
  have pos {w : Nat} (cs : List (Assignment w)) : 0 < (xorFamily cs).length := by
    induction cs with
    | nil => exact Nat.zero_lt_succ _
    | cons c cs ih => simp only [xorFamily, List.length_append, List.length_map]; omega
  exact pos _

private def shift {w : Nat} (c x : Assignment w) : Assignment w := fun i => x i ^^ c i

private theorem xorFamily_perm {w : Nat} (cs : List (Assignment w)) (c : Assignment w)
    (h : c ∈ cs) : ((xorFamily cs).map (shift c)).Perm (xorFamily cs) := by
  induction cs with
  | nil => simp at h
  | cons a cs ih =>
    change ((xorFamily cs ++ (xorFamily cs).map (shift a)).map (shift c)).Perm
      (xorFamily cs ++ (xorFamily cs).map (shift a))
    rw [List.map_append, List.map_map]
    rcases List.mem_cons.mp h with eq | hm
    · subst a
      have twice : shift c ∘ shift c = id := by
        funext x i
        simp [shift]
      rw [twice, List.map_id]
      exact List.perm_append_comm
    · have swap : shift c ∘ shift a = shift a ∘ shift c := by
        funext x i
        simp only [shift, Function.comp_def]
        cases x i <;> cases a i <;> cases c i <;> rfl
      rw [swap, ← List.map_map]
      exact (ih hm).append ((ih hm).map (shift a))

private theorem pins_perm {w : Nat} {ps qs : List (Fin w × Bool)} (hp : ps.Perm qs) :
    matchesPins ps = matchesPins qs := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [matchesPins, List.all_eq_true]
  exact ⟨fun h p mem => h p (hp.mem_iff.mpr mem), fun h p mem => h p (hp.mem_iff.mp mem)⟩

private theorem half_count {w : Nat} (cs : List (Assignment w)) (c : Assignment w) (hc : c ∈ cs)
    (p : Fin w × Bool) (ps : List (Fin w × Bool)) (head : c p.1 = true)
    (silent : ∀ q ∈ ps, c q.1 = false) :
    (xorFamily cs).countP (matchesPins (p::ps)) * 2 = (xorFamily cs).countP (matchesPins ps) := by
  let alt := (p.1, !p.2)
  have invariant (x : Assignment w) : matchesPins ps (shift c x) = matchesPins ps x := by
    apply Bool.eq_iff_iff.mpr
    simp only [matchesPins, List.all_eq_true]
    exact ⟨fun h q hm => by simpa [shift,silent q hm] using h q hm,
      fun h q hm => by simpa [shift,silent q hm] using h q hm⟩
  have complement : matchesPins (p::ps) ∘ shift c = matchesPins (alt::ps) := by
    funext x
    change (((x p.1 ^^ c p.1) == p.2) && matchesPins ps (shift c x)) =
      ((x p.1 == !p.2) && matchesPins ps x)
    rw [invariant,head]
    cases x p.1 <;> cases p.2 <;> simp
  have same := (xorFamily_perm cs c hc).countP_eq (matchesPins (p::ps))
  rw [List.countP_map, complement] at same
  have split := List.countP_eq_countP_filter_add (xorFamily cs) (matchesPins ps)
    (fun x => x p.1 == p.2)
  rw [List.countP_filter, List.countP_filter] at split
  have plus : (fun x : Assignment w => matchesPins ps x && (x p.1 == p.2)) = matchesPins (p::ps) := by
    funext x
    exact Bool.and_comm ..
  have minus : (fun x : Assignment w => matchesPins ps x && !(x p.1 == p.2)) = matchesPins (alt::ps) := by
    funext x
    change _ = ((x p.1 == !p.2) && matchesPins ps x)
    cases x p.1 <;> cases p.2 <;> simp
  rw [plus,minus,same] at split
  omega

/-- Independent random coefficients yield exactly fair joint outputs on
any set of at most 2^d distinct rows. The pivot row can depend on the set. -/
theorem sampler_kwise (n d : Nat) : KwiseUnbiased (2^d) (sampler n d) := by
  suffices aux : ∀ fuel (ps : List (Fin (2^n) × Bool)), ps.length ≤ fuel →
      (ps.map Prod.fst).Nodup → ps.length ≤ 2^d →
      (sampler n d).countP (matchesPins ps) * 2^ps.length = (sampler n d).length by
    exact fun ps nd hl => aux ps.length ps (Nat.le_refl _) nd hl
  intro fuel
  induction fuel with
  | zero =>
    intro ps len _ _
    have eq := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    simp [eq,matchesPins]
  | succ fuel ih =>
    intro ps len nd bound
    by_cases empty : ps = []
    · simp [empty,matchesPins]
    have nonempty : ps.map Prod.fst ≠ [] := by simpa using empty
    obtain ⟨i,hi,t,ht,iso⟩ := exists_isolating_term (ps.map Prod.fst) nd nonempty (by simpa)
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    let rest := ps.erase p
    have perm : ps.Perm (p::rest) := List.perm_cons_erase hp
    have newNd := (perm.map Prod.fst).nodup_iff.mp nd
    obtain ⟨fresh, restNd⟩ := List.nodup_cons.mp newNd
    have size : ps.length = rest.length+1 := perm.length_eq
    have earlier := ih rest (by omega) restNd (by omega)
    let c := encodeTruthTable (matchesPins t)
    have inCols : c ∈ columns n d := List.mem_map_of_mem ht
    have half := half_count (columns n d) c inCols p rest
      (by simpa [c,encodeTruthTable] using iso p.1 (List.mem_map_of_mem hp)) (by
        intro q hq
        have present := perm.mem_iff.mpr (List.mem_cons_of_mem p hq)
        have ne : q.1 ≠ p.1 := by
          intro eq
          have m : q.1 ∈ rest.map Prod.fst := List.mem_map_of_mem hq
          exact fresh (eq ▸ m)
        simpa [c,encodeTruthTable,ne] using iso q.1 (List.mem_map_of_mem present))
    change (sampler n d).countP (matchesPins (p::rest))*2 =
      (sampler n d).countP (matchesPins rest) at half
    rw [pins_perm perm,size,Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm, half, earlier]

/-- Budget for a single hardwired choice of all feature coefficients. -/
theorem sampler_hasCircuitSize {n d : Nat} {y : Assignment (2^n)} (h : y ∈ sampler n d) :
    HasCircuitSize (decodeTruthTable y) (1 + (2*n+1)^d*(2*d+5)) := by
  have build (cs : List (Assignment (2^n)))
      (cheap : ∀ c ∈ cs, HasCircuitSize (decodeTruthTable c) (2*d+1)) :
      ∀ z ∈ xorFamily cs, HasCircuitSize (decodeTruthTable z) (1 + cs.length*(2*d+5)) := by
    induction cs with
    | nil =>
      intro z hz
      have eq : z = fun _ => false := by simpa [xorFamily] using hz
      exact ⟨Circuit.constant false, by simp [Circuit.constant,Circuit.size], fun _ => by simp [eq,decodeTruthTable,Circuit.eval_constant]⟩
    | cons c cs ih =>
      intro z hz
      have tail := ih (fun q hq => cheap q (List.mem_cons_of_mem _ hq))
      have term := cheap c (by simp)
      rw [List.length_cons,Nat.succ_mul]
      rcases List.mem_append.mp hz with old | shifted
      · exact hasCircuitSize_mono (by omega) (tail z old)
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp shifted
        exact hasCircuitSize_mono (by omega) (hasCircuitSize_xor (tail x hx) term)
  have cheap (c) (hc : c ∈ columns n d) : HasCircuitSize (decodeTruthTable c) (2*d+1) := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
    rw [decode_encode_truthTable]
    have len := (mem_terms _).mp ht
    exact hasCircuitSize_mono (by omega) (matchesPins_hasCircuitSize t)
  simpa [columns,length_terms] using build (columns n d) cheap y h

end PnpResearch.ConjunctionSampler
