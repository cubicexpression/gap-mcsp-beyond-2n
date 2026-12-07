import PnpResearch.HereditarySampler

/-! Simultaneous empirical approximation of finite populations by actual
lists of samples, counting their multiplicities. -/

namespace PnpResearch.EmpiricalThinning
open RestrictionIteration

private def isum (xs : List α) (f : α → Int) := (xs.map f).sum

private theorem isum_add (xs : List α) (f g : α → Int) :
    isum xs (fun x => f x+g x)=isum xs f+isum xs g := by
  induction xs with
  | nil => simp [isum]
  | cons x xs ih => simp only [isum,List.map_cons,List.sum_cons] at *; omega

private theorem isum_mul (xs : List α) (c : Int) (f : α → Int) :
    isum xs (fun x => c*f x)=c*isum xs f := by
  induction xs with
  | nil => simp [isum]
  | cons x xs ih => simp only [isum,List.map_cons,List.sum_cons] at *; grind

private theorem isum_const (xs : List α) (c : Int) : isum xs (fun _=>c)=(xs.length:Int)*c := by
  induction xs with
  | nil => simp [isum]
  | cons _ xs ih => simp only [isum,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add] at *; grind

private theorem isum_le (xs : List α) (f g : α → Int) (h : ∀ x∈xs, f x≤g x) :
    isum xs f≤isum xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih => exact Int.add_le_add (h x (.head _)) (ih (fun y hy => h y (.tail _ hy)))

private theorem isum_blocks (xs : List α) (ys : α → List β) (f : β → Int) :
    isum (xs.flatMap ys) f = isum xs (fun x => isum (ys x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [isum,List.flatMap_cons,List.map_append,List.sum_append_int,List.map_cons,List.sum_cons] at *
    rw [ih]

private def atom (pop : List α) (f : α → Bool) (x : α) : Int :=
  (if f x then (pop.length:Int) else 0) - (pop.countP f:Int)

/-- Numerator of the signed difference between two empirical frequencies. -/
def discrepancy (pop : List α) (f : α → Bool) (xs : List α) : Int :=
  (pop.length:Int)*(xs.countP f:Int) - (xs.length:Int)*(pop.countP f:Int)

private theorem centered (pop : List α) (f : α → Bool) (xs : List α) :
    isum xs (atom pop f)=discrepancy pop f xs := by
  induction xs with
  | nil => simp [isum,discrepancy]
  | cons x xs ih =>
    simp only [isum,List.map_cons,List.sum_cons] at *
    cases h : f x <;> simp [atom,discrepancy,h] at * <;> grind

private theorem sq_mono {a b : Int} (hz : 0≤a) (h : a≤b) : a^2≤b^2 := by
  simpa [Int.pow_succ] using Int.mul_self_le_mul_self hz h

private theorem sq_sandwich {a b : Int} (low : -b≤a) (high : a≤b) : a^2≤b^2 := by
  by_cases pos : 0≤a
  · exact sq_mono pos high
  · have hh := sq_mono (a := -a) (b := b) (by omega) (by omega)
    simpa [Int.pow_succ,Int.neg_mul,Int.mul_neg] using hh

private theorem second_moment (pop : List α) (f : α → Bool) (m : Nat) :
    isum (histories pop m) (fun xs => discrepancy pop f xs ^ 2) ≤
      ((histories pop m).length:Int)*(m:Int)*(pop.length:Int)^2 := by
  let v := atom pop f
  have zero : isum pop v=0 := by simp [v,centered,discrepancy]
  have bound : isum pop (fun x=>v x^2) ≤ (pop.length:Int)*(pop.length:Int)^2 := by
    rw [← isum_const]
    apply isum_le
    intro x _
    have ct := List.countP_le_length (p:=f) (l:=pop)
    have pos : (0:Int)≤pop.countP f := by omega
    have cap : (pop.countP f:Int)≤pop.length := by omega
    apply sq_sandwich <;> cases h : f x <;> simp [v,atom,h] <;> omega
  induction m with
  | zero => simp [histories,isum,discrepancy]
  | succ m ih =>
    let ds := histories pop m
    have inner (xs : List α) :
        isum (pop.map (fun x=>x::xs)) (fun ys => discrepancy pop f ys ^ 2) =
          isum pop (fun x=>v x^2) + (pop.length:Int)*discrepancy pop f xs^2 := by
      have add (x : α) : discrepancy pop f (x::xs) = v x+discrepancy pop f xs := by
        rw [← centered,← centered]; rfl
      have eqn : (fun x => discrepancy pop f (x::xs)^2) =
          fun x => v x^2+(2*discrepancy pop f xs)*v x+discrepancy pop f xs^2 := by
        funext x; rw [add]; grind
      change ((pop.map (fun x=>x::xs)).map _).sum=_
      simp only [List.map_map,Function.comp_def]
      change isum pop (fun x=>discrepancy pop f (x::xs)^2)=_
      rw [eqn,isum_add,isum_add,isum_mul,zero,isum_const]
      grind
    have step : isum (histories pop (m+1)) (fun xs=>discrepancy pop f xs^2)=
        (ds.length:Int)*isum pop (fun x=>v x^2) +
          (pop.length:Int)*isum ds (fun xs=>discrepancy pop f xs^2) := by
      rw [histories,isum_blocks]
      simp only [inner,isum_add,isum_const,isum_mul,ds]
    have size : (histories pop (m+1)).length=ds.length*pop.length := by
      simp only [ds,length_histories,Nat.pow_succ]
    rw [step,size,Int.natCast_mul,Int.natCast_add]
    have h₁ := Int.mul_le_mul_of_nonneg_left bound (Int.natCast_nonneg ds.length)
    have h₂ := Int.mul_le_mul_of_nonneg_left ih (Int.natCast_nonneg pop.length)
    change (pop.length:Int)*isum ds _ ≤ (pop.length:Int)*((ds.length:Int)*(m:Int)*(pop.length:Int)^2) at h₂
    exact Int.le_trans (Int.add_le_add h₁ h₂) (by grind)

def badBlock (pop : List α) (f : α → Bool) (m B : Nat) (xs : List α) : Bool :=
  decide (((m:Int)*pop.length < (B:Int)*discrepancy pop f xs) ∨
    ((m:Int)*pop.length < -((B:Int)*discrepancy pop f xs)))

private theorem weighted_hits (xs : List α) (f : α → Bool) (c : Int) :
    isum xs (fun x=>if f x then c else 0)=(xs.countP f:Int)*c := by
  induction xs with
  | nil => simp [isum]
  | cons x xs ih =>
    cases h : f x <;> simp [isum,h] at * <;> grind

/-- A block of m independent draws misses tolerance 1/B with probability
at most B²/m. Both one-sided failures are included in the same count. -/
theorem bad_block_bound (pop : List α) (pos : 0<pop.length) (f : α → Bool)
    (m B : Nat) (hm : 0<m) :
    (histories pop m).countP (badBlock pop f m B)*m ≤ (histories pop m).length*B^2 := by
  let hs := histories pop m
  let T : Int := (m:Int)*(pop.length:Int)
  have pay (xs : List α) : (if badBlock pop f m B xs then T^2 else 0) ≤
      (B:Int)^2*discrepancy pop f xs^2 := by
    by_cases h : badBlock pop f m B xs=true
    · simp only [h,ite_true]
      have hz : 0≤T := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      change decide (T < _ ∨ T < _) = true at h
      rcases of_decide_eq_true h with h | h
      · have v := sq_mono hz (Int.le_of_lt h)
        simpa [Int.pow_succ,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm,Int.neg_mul,Int.mul_neg] using v
      · have v := sq_mono hz (Int.le_of_lt h)
        simpa [Int.pow_succ,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm,Int.neg_mul,Int.mul_neg] using v
    · simp only [h,Bool.false_eq_true,ite_false]
      exact Int.mul_nonneg (Int.sq_nonneg _) (Int.sq_nonneg _)
  have low := isum_le hs _ _ (fun xs _ => pay xs)
  rw [weighted_hits,isum_mul] at low
  have high := Int.mul_le_mul_of_nonneg_left (second_moment pop f m)
    (Int.sq_nonneg (B:Int))
  have e := Int.le_trans low high
  have factor : 0 < (m:Int)*(pop.length:Int)^2 := by
    exact Int.mul_pos (by omega) (Int.pow_pos (by omega))
  have cancel : ((hs.countP (badBlock pop f m B)*m:Int)) * ((m:Int)*(pop.length:Int)^2) ≤
      ((hs.length:Int)*(B:Int)^2)*((m:Int)*(pop.length:Int)^2) := by
    change (hs.countP _ : Int)*T^2 ≤ (B:Int)^2*((hs.length:Int)*(m:Int)*(pop.length:Int)^2) at e
    dsimp [T] at e
    simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using e
  have bound : (hs.countP (badBlock pop f m B)*m:Int) ≤ (hs.length:Int)*(B:Int)^2 := by
    apply Int.le_of_not_gt
    intro h
    exact (Int.not_lt_of_ge cancel) (Int.mul_lt_mul_of_pos_right h factor)
  exact Int.ofNat_le.mp (by simpa only [Int.natCast_mul,Int.natCast_pow] using bound)

private def total (xs : List α) (f : α → Nat) := (xs.map f).sum

private theorem total_add (xs : List α) (f g : α → Nat) :
    total xs (fun x=>f x+g x)=total xs f+total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total,List.map_cons,List.sum_cons] at *; omega

private theorem total_mul (xs : List α) (c : Nat) (f : α → Nat) :
    total xs (fun x=>c*f x)=c*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at *; omega

private theorem total_mono (xs : List α) (f g : α → Nat) (h : ∀ x∈xs,f x≤g x) :
    total xs f≤total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x (.head _)) (ih (fun i hi=>h i (.tail _ hi)))

private theorem total_swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x=>total ys (f x))=total ys (fun y=>total xs (fun x=>f x y)) := by
  induction xs with
  | nil => simp [total,List.map_const',List.sum_replicate_nat]
  | cons x xs ih =>
    change total ys (f x) + total xs (fun z=>total ys (f z)) = total ys (fun y=>f x y + total xs (fun i=>f i y))
    rw [total_add,ih]

private theorem select_weight (xs : List α) (pos : 0<xs.length) (w : α → Nat) (cap : Nat)
    (h : total xs w ≤ xs.length*cap) : ∃ x∈xs, w x≤cap := by
  apply Classical.byContradiction
  intro fail
  have all := total_mono xs (fun _=>cap+1) w (fun x hx => by
    have ne : ¬ w x ≤cap := fun h => fail ⟨x,hx,h⟩
    omega)
  simp only [total,List.map_const',List.sum_replicate_nat,Nat.mul_add,Nat.mul_one] at all
  unfold total at h
  omega

private theorem step_penalty (xs : List α) (evt : α→Bool) (Q : Nat) :
    total xs (fun x=>if evt x then Q else 1) ≤ xs.length + xs.countP evt*Q := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    cases hx : evt x <;> simp [total,hx,Nat.add_mul] at * <;> omega

/-- Choose actual blocks greedily. Multiplying a test's weight by Q on a
bad block costs a factor at most two on average, simultaneously for all
weights even when chosen from the previous blocks. -/
private theorem choose_blocks (pool : List α) (pos : 0<pool.length) (tests : List β)
    (evt : β → α → Bool) (Q : Nat) (rare : ∀ f∈tests,pool.countP (evt f)*Q ≤ pool.length)
    (t : Nat) :
    ∃ xs : List α, xs ⊆ pool ∧ xs.length=t ∧
      total tests (fun f=>Q^(xs.countP (evt f))) ≤ 2^t*tests.length := by
  induction t with
  | zero =>
    refine ⟨[],by simp,rfl,?_⟩
    simp [total,List.map_const',List.sum_replicate_nat]
  | succ t ih =>
    obtain ⟨xs,sub,len,small⟩ := ih
    let w := fun f=>Q^(xs.countP (evt f))
    let pay := fun x=>total tests (fun f=>w f*(if evt f x then Q else 1))
    have avg : total pool pay ≤ pool.length*(2*total tests w) := by
      unfold pay
      rw [total_swap]
      have bound (f : β) (hf : f∈tests) :
          total pool (fun x=>w f*(if evt f x then Q else 1)) ≤ (pool.length*2)*w f := by
        rw [total_mul]
        have term := Nat.le_trans (step_penalty pool (evt f) Q)
          (Nat.add_le_add_left (rare f hf) pool.length)
        exact Nat.le_trans (Nat.mul_le_mul_left _ term) (by grind)
      have all := total_mono _ _ _ bound
      rw [total_mul] at all
      simpa only [Nat.mul_assoc] using all
    obtain ⟨x,hx,hp⟩ := select_weight pool pos pay _ avg
    refine ⟨x::xs,List.cons_subset.mpr ⟨hx,sub⟩,by simp [len],?_⟩
    have eqn (f : β) : Q^((x::xs).countP (evt f)) = w f*(if evt f x then Q else 1) := by
      cases h : evt f x <;> simp [w,h,Nat.pow_succ]
    simp only [eqn]
    change pay x ≤ _
    exact Nat.le_trans hp (Nat.le_trans (Nat.mul_le_mul_left 2 small) (by
      rw [Nat.pow_succ]; exact Nat.le_of_eq (by ac_rfl)))

private theorem one_weight (xs : List α) (w : α→Nat) (f : α) (hf : f∈xs) : w f≤total xs w := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    cases hf with
    | head => exact Nat.le_add_right _ _
    | tail _ hy => exact Nat.le_trans (ih hy) (Nat.le_add_left _ _)

private theorem choose_sparse (B C n : Nat) (hn : 0<n) (tests : List β)
    (testBound : tests.length≤2^(C*n)) (pool : List α) (pos : 0<pool.length)
    (evt : β→α→Bool) (rare : ∀ f∈tests,pool.countP (evt f)*2^(B+C+1) ≤ pool.length) :
    ∃ xs, xs⊆pool ∧ xs.length=B*n ∧ ∀ f∈tests,xs.countP (evt f)<n := by
  let Q := 2^(B+C+1)
  obtain ⟨xs,sub,len,small⟩ := choose_blocks pool pos tests evt Q rare (B*n)
  refine ⟨xs,sub,len,?_⟩
  intro f hf
  have bound := Nat.le_trans (one_weight tests _ f hf) small
  apply Nat.lt_of_not_ge
  intro many
  have big : Q^n ≤ Q^(xs.countP (evt f)) := Nat.pow_le_pow_right (Nat.two_pow_pos _) many
  have cap := Nat.le_trans big (Nat.le_trans bound (Nat.mul_le_mul_left _ testBound))
  dsimp [Q] at cap
  rw [← Nat.pow_mul,← Nat.pow_add] at cap
  have impossible := (Nat.pow_le_pow_iff_right (a:=2) (by decide)).mp cap
  simp only [Nat.add_mul,Nat.one_mul] at impossible
  omega

private theorem length_flat_blocks (xs : List (List α)) (m : Nat) (same : ∀ b∈xs,b.length=m) :
    xs.flatten.length=xs.length*m := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    have hb := same b (.head _)
    have ht := ih (fun y hy => same y (.tail _ hy))
    simp [hb,ht,Nat.succ_mul,Nat.add_comm]

private theorem sum_discrepancy (pop : List α) (f : α→Bool) (xs : List (List α)) :
    isum xs (fun b=>discrepancy pop f b)=discrepancy pop f xs.flatten := by
  induction xs with
  | nil => simp [isum,discrepancy]
  | cons b xs ih =>
    change discrepancy pop f b + isum xs _ = _
    rw [ih]
    simp only [discrepancy,List.flatten_cons,List.length_append,List.countP_append,
      Int.natCast_add,Int.add_mul,Int.mul_add]
    omega

private theorem joined_accuracy (pop : List α) (f : α→Bool) (m d n : Nat)
    (xs : List (List α)) (size : xs.length=2*d*n) (equalSize : ∀ b∈xs,b.length=m)
    (few : xs.countP (badBlock pop f m (2*d))≤n) (sign : Int) (hs : sign=1 ∨ sign= -1) :
    sign*(d:Int)*discrepancy pop f xs.flatten ≤ (xs.flatten.length:Int)*pop.length := by
  let B := 2*d
  let T : Int := (m:Int)*pop.length
  have one (b : List α) (hb : b∈xs) :
      (sign*(B:Int))*discrepancy pop f b ≤ T+(if badBlock pop f m B b then (B:Int)*T else 0) := by
    have high : discrepancy pop f b≤T := by
      have count := List.countP_le_length (p:=f) (l:=b)
      have le : (b.countP f:Int)≤(m:Int) := by rw [← equalSize b hb]; omega
      have hi := Int.mul_le_mul_of_nonneg_left le (Int.natCast_nonneg pop.length)
      have non := Int.mul_nonneg (Int.natCast_nonneg b.length) (Int.natCast_nonneg (pop.countP f))
      dsimp [T,discrepancy]; rw [Int.mul_comm (m:Int)]; omega
    have low : -T≤discrepancy pop f b := by
      have count := List.countP_le_length (p:=f) (l:=pop)
      have le : (pop.countP f:Int)≤(pop.length:Int) := by omega
      have hi := Int.mul_le_mul_of_nonneg_left le (Int.natCast_nonneg m)
      have non := Int.mul_nonneg (Int.natCast_nonneg pop.length) (Int.natCast_nonneg (b.countP f))
      dsimp [T,discrepancy]; rw [equalSize b hb]; omega
    have nonT : 0≤T := Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    by_cases fail : badBlock pop f m B b=true
    · simp only [fail,ite_true]
      rcases hs with rfl|rfl
      · have h := Int.mul_le_mul_of_nonneg_left high (Int.natCast_nonneg B)
        simp only [Int.one_mul]; omega
      · have h := Int.mul_le_mul_of_nonneg_left low (Int.natCast_nonneg B)
        simp only [Int.neg_mul,Int.one_mul,Int.mul_neg] at *; omega
    · have h : ¬(T<(B:Int)*discrepancy pop f b ∨ T< -((B:Int)*discrepancy pop f b)) :=
        fun v => fail (decide_eq_true v)
      rcases hs with rfl|rfl <;> simp [fail,Int.neg_mul] <;> omega
  have acc := isum_le xs _ _ one
  rw [isum_mul,sum_discrepancy,isum_add,isum_const,weighted_hits] at acc
  have le : (xs.countP (badBlock pop f m B):Int) ≤ (n:Int) := by exact_mod_cast few
  have factor : 0≤(B:Int)*T := Int.mul_nonneg (Int.natCast_nonneg _)
    (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
  have cost := Int.mul_le_mul_of_nonneg_right le factor
  have tot := Int.le_trans acc (Int.add_le_add_left cost _)
  have len := length_flat_blocks xs m equalSize
  rw [len,size,Int.natCast_mul,Int.natCast_mul,Int.natCast_mul]
  simp only [B,size,Int.natCast_mul,T] at tot ⊢
  grind

/-- Cross-multiplied additive error, with no rounding or division. For
positive lengths the two inequalities say the empirical frequencies of f
differ by at most numerator/denom. -/
def Close (numerator denom : Nat) (pop xs : List α) (f : α→Bool) : Prop :=
  let bound : Int := (numerator:Int)*xs.length*pop.length
  (denom:Int)*discrepancy pop f xs≤bound ∧ -((denom:Int)*discrepancy pop f xs)≤bound

/-- No independence of the different tests is required. For any family of
at most 2^(Cn) tests, m=2^(2d+C+1)(2d)² is a sufficient block size.
For n≥2dm the empirical list uses exactly 2dmn draws, at most n². -/
theorem thin (pop : List α) (pos : 0<pop.length) (tests : List (α→Bool))
    (C d n : Nat) (hd : 0<d) (ntests : tests.length≤2^(C*n))
    (large : (2^(2*d+C+1)*(2*d)^2)*(2*d) ≤ n) :
    ∃ xs : List α, xs⊆pop ∧ 0<xs.length ∧ xs.length≤n^2 ∧
      ∀ f∈tests,Close 1 d pop xs f := by
  let B := 2*d
  let Q := 2^(B+C+1)
  let m := Q*B^2
  let pool := histories pop m
  have bp : 0<B := Nat.mul_pos (by decide) hd
  have mp : 0<m := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos bp)
  have lim : m*B ≤ n := large
  have npos := Nat.lt_of_lt_of_le (Nat.mul_pos mp bp) lim
  have plen : 0<pool.length := by rw [show pool=histories pop m from rfl,length_histories]; exact Nat.pow_pos pos
  have rare (f : α→Bool) (_ : f∈tests) : pool.countP (badBlock pop f m B)*Q ≤ pool.length := by
    have bound := bad_block_bound pop pos f m B mp
    change pool.countP _ * (Q*B^2) ≤ pool.length*B^2 at bound
    rw [← Nat.mul_assoc] at bound
    exact Nat.le_of_mul_le_mul_right bound (Nat.pow_pos bp)
  obtain ⟨parts,sub,sizes,few⟩ := choose_sparse B C n npos tests ntests pool plen
    (fun f=>badBlock pop f m B) rare
  have allSize (b) (hb : b∈parts) : b.length=m := history_length (sub hb)
  have len := (length_flat_blocks parts m allSize).trans (congrArg (· * m) sizes)
  have reord : B*n*m = m*B*n := by ac_rfl
  refine ⟨parts.flatten,?_,len ▸ Nat.mul_pos (Nat.mul_pos bp npos) mp,?_,?_⟩
  · intro x hx
    obtain ⟨b,hb,hx⟩ := List.mem_flatten.mp hx
    exact history_subset (sub hb) hx
  · rw [len,reord,Nat.pow_two]
    exact Nat.mul_le_mul_right n lim
  · intro f hf
    have up := joined_accuracy pop f m d n parts sizes allSize (Nat.le_of_lt (few f hf)) 1 (.inl rfl)
    have down := joined_accuracy pop f m d n parts sizes allSize (Nat.le_of_lt (few f hf)) (-1) (.inr rfl)
    simpa only [Close,Int.one_mul,Int.neg_mul,Int.natCast_one] using And.intro up down

def threshold (C d : Nat) := (2^(2*d+C+1)*(2*d)^2)*(2*d)

/-- General fixed positive rational tolerance a/b. The explicit sufficient
cutoff uses the possibly stricter target 1/b. -/
theorem eventual_thinning (C a b : Nat) (ha : 0<a) (hb : 0<b) :
    ∃ cutoff, ∀ n≥cutoff, ∀ (pop : List α), 0<pop.length →
      ∀ tests : List (α→Bool), tests.length≤2^(C*n) →
      ∃ xs : List α, xs ⊆ pop ∧ 0<xs.length ∧ xs.length≤n^2 ∧
        ∀ f∈tests, Close a b pop xs f := by
  refine ⟨threshold C b,?_⟩
  intro n hn pop hp fs hf
  obtain ⟨xs,sub,pos,len,good⟩ := thin pop hp fs C b n hb hf hn
  refine ⟨xs,sub,pos,len,?_⟩
  intro f h
  have h₁ := good f h
  have cap := Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right
    (show (1:Int)≤(a:Int) by omega) (Int.natCast_nonneg xs.length)) (Int.natCast_nonneg pop.length)
  exact ⟨Int.le_trans h₁.1 cap,Int.le_trans h₁.2 cap⟩

/-- An explicit width-dependent inverse tolerance. It only increases on
widths that can pay the next finite block budget. -/
def precision (C : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => let old := precision C n
           if threshold C (old+1)≤n+1 then old+1 else old

theorem precision_fits (C n : Nat) : threshold C (precision C n)≤n := by
  induction n with
  | zero => simp [precision,threshold]
  | succ n ih =>
    simp only [precision]
    split <;> omega

/-- The tolerances 1/precision(C,n) converge to zero in the elementary
sense that every requested positive inverse tolerance is attained forever. -/
theorem precision_grows (C b : Nat) : ∃ cutoff, ∀ n≥cutoff, b ≤ precision C n := by
  induction b with
  | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
  | succ b ih =>
    obtain ⟨cut,all⟩ := ih
    refine ⟨max (cut+1) (threshold C (b+1)),?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      have old := all n (by omega)
      by_cases eqn : precision C n=b
      · simp only [precision,eqn,ite_eq_left (show threshold C (b+1)≤n+1 by omega)]
        exact Nat.le_refl _
      · simp only [precision]; split <;> omega

/-- Lists of words of length at most m over a given alphabet. Shorter
words may occur repeatedly, which is harmless in the list of tests. -/
private def words (abc : List α) : Nat → List (List α)
  | 0 => [[]]
  | m+1 => let old := words abc m
           old ++ (old.flatMap fun s => abc.map (· :: s))

private theorem words_length (abc : List α) (m : Nat) : (words abc m).length=(abc.length+1)^m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [words,List.length_append,List.length_flatMap,List.length_map,List.map_const',
      List.sum_replicate_nat,ih,Nat.pow_succ,Nat.mul_add,Nat.mul_one]
    omega

private theorem word_mem (abc : List α) (m : Nat) {w : List α} (sub : w⊆abc) (len : w.length≤m) :
    w∈words abc m := by
  induction m generalizing w with
  | zero => have : w=[] := List.eq_nil_of_length_eq_zero (by omega); simp [this,words]
  | succ m ih =>
    by_cases short : w.length≤m
    · exact List.mem_append_left _ (ih sub short)
    · cases w with
      | nil => simp at short
      | cons x xs =>
        exact List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨xs,ih (fun a h => sub (.tail _ h)) (by simpa using len),List.mem_map.mpr ⟨x,sub (.head _),rfl⟩⟩)

private def pairs (xs : List α) (ys : List β) := xs.flatMap (fun x=>ys.map (x,·))

private theorem len_pairs (xs : List α) (ys : List β) : (pairs xs ys).length=xs.length*ys.length := by
  simp [pairs,List.length_flatMap,List.map_const',List.sum_replicate_nat]

private theorem in_pairs {xs : List α} {ys : List β} {x : α} {y : β}
    (hx : x∈xs) (hy : y∈ys) : (x,y)∈pairs xs ys :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

/-- Two actual empirical lists for all base cylinders on at most sixteen
rows and all named free/fixed mask cylinders on at most sixteen rows. Their
frequencies approximate the respective exact full populations, at a common
inverse tolerance tending to infinity. Both samples consist of priced seeds. -/
theorem hereditary_libraries (n h : Nat) (hn : 0<n) (d : Nat) (hd : 0<d)
    (budget : threshold 96 d ≤ n) :
    ∃ (bases : List (Assignment (2^n))) (masks : List (RowRestriction (2^n))),
      bases ⊆ HereditarySampler.bits n ∧ masks ⊆ HereditarySampler.masks (HereditarySampler.bits n) h ∧
      0<bases.length ∧ bases.length≤n^2 ∧ 0<masks.length ∧ masks.length≤n^2 ∧
      (∀ (pins : List (Fin (2^n)×Bool)), pins.length≤16 →
        Close 1 d (HereditarySampler.bits n) bases (matchesPins pins)) ∧
      ∀ (free : List (Fin (2^n))) (fixed : List (Fin (2^n)×Bool)), free.length+fixed.length≤16 →
        Close 1 d (HereditarySampler.masks (HereditarySampler.bits n) h) masks
          (HereditarySampler.inCylinder free fixed) := by
  let rows := List.finRange (2^n)
  let vals := pairs rows [false,true]
  let rowWords := words rows 16
  let bitWords := words vals 16
  let fs := bitWords.map matchesPins
  let gs := (pairs rowWords bitWords).map fun z=>HereditarySampler.inCylinder z.1 z.2
  have maxadd : 2^n*2+1≤2^(3*n) := by
    have pos := Nat.two_pow_pos n
    have exp : n+2≤3*n := by omega
    have pow := Nat.pow_le_pow_right (by decide : 0<2) exp
    rw [Nat.pow_add] at pow
    omega
  have extremes : rowWords.length≤2^(48*n) ∧ bitWords.length≤2^(48*n) := by
    have A : (rows.length+1)^16 ≤ (2^(3*n))^16 := Nat.pow_le_pow_left
      (by simp only [rows,List.length_finRange]; omega) 16
    have B : (vals.length+1)^16 ≤ (2^(3*n))^16 := Nat.pow_le_pow_left
      (by simpa [vals,len_pairs,rows] using maxadd) 16
    simp only [rowWords,bitWords,words_length]
    rw [←Nat.pow_mul] at A B
    have eqn : 3*n*16=48*n := by omega
    simpa only [eqn] using And.intro A B
  have S : fs.length≤2^(96*n) := by
    simp only [fs,List.length_map]
    exact Nat.le_trans extremes.2 (Nat.pow_le_pow_right (by decide) (by omega))
  have G : gs.length≤2^(96*n) := by
    simp only [gs,List.length_map,len_pairs]
    have cap := Nat.mul_le_mul extremes.1 extremes.2
    rw [←Nat.pow_add] at cap
    simpa only [show 48*n+48*n=96*n by omega] using cap
  have pos := HereditarySampler.nonempty n h
  obtain ⟨bs,bsIn,pb,lb,gB⟩ := thin _ pos.1 fs 96 d n hd S budget
  obtain ⟨ms,msIn,pm,lm,gM⟩ := thin _ pos.2 gs 96 d n hd G budget
  have inVals (pin : Fin (2^n)×Bool) : pin∈vals := by
    apply in_pairs (List.mem_finRange _)
    cases pin.2 <;> simp
  refine ⟨bs,ms,bsIn,msIn,pb,lb,pm,lm,?_,?_⟩
  · intro pins len
    exact gB _ (List.mem_map.mpr ⟨pins,word_mem vals 16 (fun _ _=>inVals _) len,rfl⟩)
  · intro free fixed len
    apply gM
    apply List.mem_map.mpr
    exact ⟨(free,fixed),in_pairs (word_mem rows 16 (fun i _=>List.mem_finRange i) (by omega))
      (word_mem vals 16 (fun _ _=>inVals _) (by omega)),rfl⟩

end PnpResearch.EmpiricalThinning
