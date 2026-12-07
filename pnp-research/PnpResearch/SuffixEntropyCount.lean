import PnpResearch.EmpiricalEntropy

namespace PnpResearch.SuffixEntropyCount

/-- Integer code weights in common units, including the singleton case.
A line-only point uses 128/1408 = 1/11, and a plane point 11/1408. -/
inductive Kind where | singleton | line | plane deriving DecidableEq

def units : Kind → Nat
  | .singleton => 1408
  | .line => 128
  | .plane => 11

def price : Kind → Nat
  | .singleton => 1
  | .line => 11
  | .plane => 128

def dim : Kind → Nat
  | .singleton => 0
  | .line => 1
  | .plane => 2

theorem class_capacity (xs ys : List SixBitFiber.Point) (nd : (xs++ys).Nodup)
    (low : ∀ x∈xs, SixBitFiber.NoPlaneAt (xs++ys) x) :
    128*xs.length+11*ys.length ≤ 1408 := SixBitFiber.kraft_bound nd low

private theorem bill (xs : List (Nat × Kind)) (D : Nat) (cap : ∀ z ∈ xs, z.1 ≤ D) :
    (xs.map (fun z => z.1 * units z.2)).sum ≤ D*(xs.map (fun z => units z.2)).sum := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    have h := Nat.mul_le_mul_right (units z.2) (cap z (.head _))
    have tail := ih (fun a ha => cap a (.tail _ ha))
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    omega

def events (rs : List (List (Nat × Kind))) : List Kind :=
  rs.flatten.flatMap fun (f,k) => List.replicate f k

private theorem event_units (xs : List (Nat × Kind)) :
    ((xs.flatMap fun (f,k) => List.replicate f k).map units).sum =
      (xs.map fun z => z.1*units z.2).sum := by
  induction xs with
  | nil => rfl
  | cons z xs ih => simp [List.flatMap_cons,ih,List.sum_replicate_nat]

/-- At most D occurrences of any record/value pair suffice; an upper
bound on each raw primary pattern frequency implies this automatically. -/
theorem sample_units (rs : List (List (Nat × Kind))) (D : Nat)
    (record : ∀ r ∈ rs, (r.map (fun z => units z.2)).sum ≤ 1408)
    (freq : ∀ r ∈ rs, ∀ z ∈ r, z.1 ≤ D) :
    ((events rs).map units).sum ≤ D*rs.length*1408 := by
  simp only [events,event_units]
  induction rs with
  | nil => simp
  | cons r rs ih =>
    have first := Nat.le_trans (bill r D (freq r (.head _))) (Nat.mul_le_mul_left D (record r (.head _)))
    have tail := ih (fun s hs => record s (.tail _ hs)) (fun s hs => freq s (.tail _ hs))
    simp only [List.flatten_cons,List.map_append,List.sum_append,List.length_cons,Nat.mul_add,Nat.mul_one,
      Nat.add_mul]
    omega

private theorem scaled_sum (xs : List Kind) (a : Rat) :
    (xs.map (fun k => a*(units k : Rat))).sum = a*((xs.map units).sum : Nat) := by
  induction xs with
  | nil => simp
  | cons k xs ih => simp only [List.map_cons,List.sum_cons,Rat.natCast_add,ih]; grind

private theorem pay_product (xs : List Kind) (a : Rat) :
    (xs.map (fun k => a*(units k : Rat))).prod * ((xs.map price).prod : Nat) = (a*1408)^xs.length := by
  induction xs with
  | nil => simp
  | cons k xs ih =>
    simp only [List.map_cons,List.prod_cons,Rat.natCast_mul,List.length_cons,Rat.pow_succ]
    cases k <;> simp [units,price] at * <;> grind

private theorem price_bound (xs : List Kind) :
    (xs.map price).prod*(xs.map price).prod ≤ 2^(7*(xs.map dim).sum) := by
  induction xs with
  | nil => decide
  | cons k xs ih =>
    have localCost : price k * price k ≤ 2^(7*dim k) := by cases k <;> decide
    simp only [List.map_cons,List.prod_cons,List.sum_cons,Nat.mul_add,Nat.pow_add]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.mul_le_mul localCost ih)

/-- Log-free finite entropy estimate. For a piece with K records and
primary pattern frequency at most D in T observations, the loss from
recording costs K, and each affine direction costs at most 7/2 bits.
No independence between records and raw primary patterns is used. -/
theorem sample_rate (rs : List (List (Nat × Kind))) (D : Nat)
    (record : ∀ r ∈ rs, (r.map (fun z => units z.2)).sum ≤ 1408)
    (freq : ∀ r ∈ rs, ∀ z ∈ r, z.1 ≤ D) :
    let xs := events rs
    let T := xs.length
    T^(2*T) ≤ (D*rs.length)^(2*T)*2^(7*(xs.map dim).sum) := by
  let xs := events rs
  let T := xs.length
  let K := D*rs.length
  change T^(2*T) ≤ K^(2*T)*2^(7*(xs.map dim).sum)
  by_cases empty : T=0
  · simp [empty]; have := Nat.two_pow_pos (7*(xs.map dim).sum); omega
  have positive : 0<K := by
    have nonempty : xs ≠ [] := fun h => empty (by simp [T,h])
    obtain ⟨x,xs',eq⟩ := List.exists_cons_of_ne_nil nonempty
    have h := sample_units rs D record freq
    change (xs.map units).sum ≤ K*1408 at h
    rw [eq,List.map_cons,List.sum_cons] at h
    have pos : 0<units x := by cases x <;> decide
    by_cases z : K=0
    · simp [z] at h; omega
    · omega
  let a : Rat := (T:Rat)/((K:Rat)*1408)
  have kpos : 0<(K:Rat) := Rat.natCast_pos.mpr positive
  have dpos : 0<(K:Rat)*1408 := Rat.mul_pos kpos (by decide)
  have cancel := Rat.div_mul_cancel (a:=(T:Rat)) (Rat.ne_of_gt dpos)
  have apos : 0≤a := by
    apply Rat.le_of_lt
    rw [show a=(T:Rat)*(((K:Rat)*1408)⁻¹) from Rat.div_def _ _]
    exact Rat.mul_pos (Rat.natCast_pos.mpr (by omega)) (Rat.inv_pos.mpr dpos)
  have capacity := Rat.natCast_le_natCast.mpr (sample_units rs D record freq)
  change (((xs.map units).sum : Nat) : Rat) ≤ ((K*1408 : Nat) : Rat) at capacity
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at capacity
  have mean : (xs.map (fun k => a*(units k : Rat))).sum ≤ (T:Rat) := by
    rw [scaled_sum]
    exact cancel ▸ Rat.mul_le_mul_of_nonneg_left capacity apos
  have product := EmpiricalEntropy.product_le_one (xs.map (fun k => a*(units k : Rat)))
    (fun v hv => by obtain ⟨k,_,rfl⟩ := List.mem_map.mp hv; exact Rat.mul_nonneg apos Rat.natCast_nonneg)
    (by simpa only [List.length_map] using mean)
  have paid := Rat.mul_le_mul_of_nonneg_right product
    (Rat.natCast_nonneg (a := (xs.map price).prod))
  rw [pay_product,Rat.one_mul] at paid
  have kpow : 0≤(K:Rat)^T := by exact Rat.le_of_lt (Rat.pow_pos kpos)
  have lifted := Rat.mul_le_mul_of_nonneg_right paid kpow
  have rate : a*1408*(K:Rat) = T := by dsimp [a]; grind
  have together (i : Nat) : (a*1408)^i*(K:Rat)^i = (a*1408*(K:Rat))^i := by
    induction i with
    | zero => simp
    | succ i ih => simp only [Rat.pow_succ]; grind
  change (a*1408)^T*(K:Rat)^T ≤ _ at lifted
  rw [together,rate] at lifted
  have base : T^T ≤ (xs.map price).prod*K^T := Rat.natCast_le_natCast.mp
    (by simpa only [Rat.natCast_mul,Rat.natCast_pow] using lifted)
  have sq := Nat.mul_le_mul base base
  calc
    T^(2*T) = T^T*T^T := by rw [Nat.two_mul,Nat.pow_add]
    _ ≤ _ := sq
    _ = K^(2*T)*((xs.map price).prod*(xs.map price).prod) := by rw [Nat.two_mul,Nat.pow_add]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (price_bound _)

/-- A local histogram lists possible records and their value frequencies.
The frequency bound D may vary by piece. -/
structure Histogram where
  width : Nat
  bits : Nat
  D : Nat
  rows : List (List (Nat × Kind))

def Histogram.cost (h : Histogram) := ((events h.rows).map dim).sum

def Histogram.Valid (T : Nat) (h : Histogram) :=
  (events h.rows).length = T ∧ h.rows.length ≤ 2^h.bits ∧
  (∀ r∈h.rows, (r.map (fun z => units z.2)).sum ≤ 1408) ∧
  (∀ r∈h.rows, ∀ z∈r, z.1 ≤ h.D)

private theorem local_rate (h : Histogram) (valid : h.Valid T) :
    T^(2*T) ≤ h.D^(2*T)*2^(2*T*h.bits+7*h.cost) := by
  obtain ⟨size,cap,weight,freq⟩ := valid
  have rate := sample_rate h.rows h.D weight freq
  change (events h.rows).length^(2*(events h.rows).length) ≤
    (h.D*h.rows.length)^(2*(events h.rows).length)*2^(7*h.cost) at rate
  rw [size] at rate
  have bound := Nat.mul_le_mul_right (2^(7*h.cost))
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left h.D cap) (2*T))
  apply Nat.le_trans rate
  calc
    _ ≤ _ := bound
    _ = _ := by rw [Nat.mul_pow,← Nat.pow_mul 2 h.bits, Nat.mul_comm h.bits, Nat.pow_add, Nat.mul_assoc]

private theorem all_rates (ps : List Histogram) (ok : ∀ h∈ps, h.Valid T) :
    (T^ps.length)^(2*T) ≤ (ps.map Histogram.D).prod^(2*T)*
      2^(2*T*(ps.map Histogram.bits).sum + 7*(ps.map Histogram.cost).sum) := by
  induction ps with
  | nil => simp
  | cons h ps ih =>
    have both := Nat.mul_le_mul (local_rate h (ok h (.head _))) (ih (fun p hp => ok p (.tail _ hp)))
    simp only [List.length_cons,List.map_cons,List.prod_cons,List.sum_cons,Nat.mul_add,
      Nat.pow_succ T,Nat.mul_pow,Nat.pow_add] at *
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans both (Nat.le_of_eq (by ac_rfl)))

/-- Aggregate the local six-bit counts. 'bias' bounds the total loss of
primary min-entropy under the common empirical law. 'geometry' bounds
the sum of the chosen local dimensions over the same T anchors.
The result contains no real logarithms or asymptotic error symbols. -/
theorem finite_suffix_budget (ps : List Histogram) (T err H e : Nat) (nonempty : 0<T)
    (ok : ∀ h∈ps, h.Valid T)
    (bias : (ps.map Histogram.D).prod * 2^(ps.map Histogram.width).sum ≤ T^ps.length * 2^err)
    (geometry : (ps.map Histogram.cost).sum ≤ T*(H+e)) :
    2*(ps.map Histogram.width).sum ≤ 2*((ps.map Histogram.bits).sum+err)+7*(H+e) := by
  let R := (ps.map Histogram.width).sum
  let B := (ps.map Histogram.bits).sum
  let S := (ps.map Histogram.cost).sum
  let P := (ps.map Histogram.D).prod
  let U := T^ps.length
  change P*2^R ≤ U*2^err at bias
  have total : U^(2*T) ≤ P^(2*T)*2^(2*T*B+7*S) := all_rates ps ok
  have joint : U^(2*T)*2^(R*(2*T)) ≤ U^(2*T)*2^(err*(2*T)+(2*T*B+7*S)) := calc
    _ ≤ (P^(2*T)*2^(2*T*B+7*S)) * 2^(R*(2*T)) := Nat.mul_le_mul_right _ total
    _ = (P*2^R)^(2*T)*2^(2*T*B+7*S) := by rw [Nat.mul_pow,← Nat.pow_mul]; ac_rfl
    _ ≤ (U*2^err)^(2*T)*2^(2*T*B+7*S) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bias _)
    _ = _ := by rw [Nat.mul_pow,← Nat.pow_mul 2 err, Nat.pow_add 2 (err*(2*T)),Nat.mul_assoc]
  have tpos : 0<U^(2*T) := Nat.pow_pos (Nat.pow_pos nonempty)
  have exps := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (Nat.le_of_mul_le_mul_left joint tpos)
  have lim : R*(2*T) ≤ err*(2*T)+(2*T*B+7*(T*(H+e))) :=
    Nat.le_trans exps (Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ geometry) _) _)
  have scale : T*(2*R) ≤ T*(2*(B+err)+7*(H+e)) := calc
    _ = R*(2*T) := by ac_rfl
    _ ≤ _ := lim
    _ = _ := by simp only [Nat.mul_add]; ac_rfl
  exact Nat.le_of_mul_le_mul_left scale nonempty

private theorem limit_power (B i : Nat) (h : i≤B) :
    (B+1)^i*(B-i) ≤ B^(i+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have step : (B+1)*(B-(i+1)) ≤ B*(B-i) := by
      rw [Nat.add_mul,Nat.one_mul,show B-i = (B-(i+1))+1 by omega,Nat.mul_add,Nat.mul_one]
      omega
    calc
      _ = (B+1)^i*((B+1)*(B-(i+1))) := by rw [Nat.pow_succ (B+1) i,Nat.mul_assoc]
      _ ≤ (B+1)^i*(B*(B-i)) := Nat.mul_le_mul_left _ step
      _ = ((B+1)^i*(B-i))*B := by ac_rfl
      _ ≤ B^(i+1)*B := Nat.mul_le_mul_right _ (ih (by omega))
      _ = _ := (Nat.pow_succ ..).symm

private theorem block_power (j n : Nat) (pos : 0<j) :
    (2*j+1)^n ≤ (2*j)^n * 2^(n/j+1) := by
  let B := 2*j
  have bound (i : Nat) (le : i≤j) : (B+1)^i ≤ 2*B^i := by
    have hp := limit_power B i (by dsimp [B]; omega)
    have step : (B+1)^i*j ≤ B^(i+1) := Nat.le_trans
      (Nat.mul_le_mul_left _ (by dsimp [B]; omega)) hp
    rw [Nat.pow_succ] at step
    apply Nat.le_of_mul_le_mul_right (c := j)
    · exact Nat.le_trans step (Nat.le_of_eq (by dsimp [B]; ac_rfl))
    · exact pos
  have q := Nat.mod_add_div n j
  have rem := bound (n%j) (Nat.le_of_lt (Nat.mod_lt n pos))
  have blocks := Nat.pow_le_pow_left (bound j (Nat.le_refl _)) (n/j)
  calc
    _ = (B+1)^(n%j)*((B+1)^j)^(n/j) := by rw [← Nat.pow_mul,← Nat.pow_add,q]
    _ ≤ (2*B^(n%j))*(2*B^j)^(n/j) := Nat.mul_le_mul rem blocks
    _ = (B^(n%j)*((B^j)^(n/j)))*(2^(n/j)*2) := by rw [Nat.mul_pow 2 (B^j)]; ac_rfl
    _ = _ := by rw [← Nat.pow_mul,← Nat.pow_add,q,Nat.pow_succ]

/-- A small common multiplicative frequency excess costs at most one
extra bit per j pieces, plus one for the final partial group. -/
theorem empirical_bias (ps : List Histogram) (T j : Nat) (pos : 0<j)
    (localBound : ∀ h∈ps, h.D*2^h.width*(2*j) ≤ T*(2*j+1)) :
    (ps.map Histogram.D).prod * 2^(ps.map Histogram.width).sum ≤
      T^ps.length * 2^(ps.length/j+1) := by
  let B := 2*j
  have totals (hs : List Histogram) (ok : ∀ h∈hs, h.D*2^h.width*B ≤ T*(B+1)) :
      (hs.map Histogram.D).prod * 2^(hs.map Histogram.width).sum * B^hs.length ≤ (T*(B+1))^hs.length := by
    induction hs with
    | nil => simp
    | cons h hs ih =>
      have both := Nat.mul_le_mul (ok h (.head _)) (ih (fun p hp => ok p (.tail _ hp)))
      simp only [List.map_cons,List.prod_cons,List.sum_cons,Nat.pow_add,List.length_cons,Nat.pow_succ]
      exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans both (Nat.le_of_eq (by ac_rfl)))
  have copy := totals ps localBound
  rw [Nat.mul_pow T (B+1)] at copy
  have repeated := Nat.mul_le_mul_left (T^ps.length) (block_power j ps.length pos)
  have h := Nat.le_trans copy repeated
  apply Nat.le_of_mul_le_mul_right (c := B^ps.length)
  · exact Nat.le_trans h (Nat.le_of_eq (by dsimp [B]; ac_rfl))
  · exact Nat.pow_pos (by dsimp [B]; omega)

/-- Translate the physical record bill to the numerical premise of the
coefficient-53 argument. All errors are finite: H bounds the acceptance
logarithm and err bounds the empirical primary min-entropy loss. -/
theorem gate_inequality {M s u k r e W B H err F P J Q K : Nat}
    (entropy : 2*r ≤ 2*(B+err)+7*(H+e))
    (records : B ≤ 2*W+e+1) (live : k ≤ u+1) (crossings : W ≤ u+1-k+r/4)
    (labels : k=r+e) (front : k=F+P) (gates : s=u+F)
    (ports : 2*F+2*Q+J+K=s+1) (readers : P≤J+2*Q) (rank : M≤r+H) :
    5*r ≤ 4*u+5*e+7*H+6+2*err ∧
    2*M+K ≤ 9*(s-2*M)+9*J+18*Q+34*H+4*err+13 := by omega

end PnpResearch.SuffixEntropyCount
