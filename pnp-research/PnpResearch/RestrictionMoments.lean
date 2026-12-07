import PnpResearch.RestrictionConditioning
import PnpResearch.RestrictionTail

namespace PnpResearch.RestrictionMoments

open RestrictionConditioning

/-- Reading an ordered list of coordinates is an equality test on the
corresponding row cylinder when the supplied pattern has the right length. -/
private theorem match_values [DecidableEq α] (rows : List (Fin w)) (v : List α)
    (len : v.length = rows.length) (x : Fin w → α) :
    rowMatches (rows.zip v) x = decide (rows.map x = v) := by
  induction rows generalizing v with
  | nil =>
    have := List.length_eq_zero_iff.mp len
    simp [this,rowMatches]
  | cons r rs ih =>
    cases v with
    | nil => simp at len
    | cons a vs =>
      have tail := ih vs (by simpa using len)
      change (decide (x r = a) && rowMatches (rs.zip vs) x) = _
      rw [tail]
      simp

private def copies (c : Nat) (xs : List β) := (List.replicate c xs).flatten

private theorem count_copies [BEq β] [LawfulBEq β] [DecidableEq β] (c : Nat) (xs : List β) (a : β) :
    (copies c xs).count a = c*xs.count a := by
  induction c with
  | zero => simp [copies]
  | succ c ih => simpa only [copies,List.replicate_succ,List.flatten_cons,List.count_append,
      Nat.succ_mul,Nat.add_comm] using congrArg (xs.count a + ·) ih

private theorem sum_copies (c : Nat) (xs : List β) (f : β → Nat) :
    ((copies c xs).map f).sum = c*(xs.map f).sum := by
  induction c with
  | zero => simp [copies]
  | succ c ih => simpa only [copies,List.replicate_succ,List.flatten_cons,List.map_append,
      List.sum_append_nat,Nat.succ_mul,Nat.add_comm] using congrArg ((xs.map f).sum + ·) ih

/-- Equal counts for every view imply equal sums of every numerical
statistic on that view, with arbitrary integer multiplicity scales. -/
private theorem weighted_views [BEq β] [LawfulBEq β] [DecidableEq β] (xs ys : List β) (A B : Nat)
    (equal : ∀ v, xs.count v * A = ys.count v * B) (pay : β → Nat) :
    (xs.map pay).sum * A = (ys.map pay).sum * B := by
  have perm : (copies A xs).Perm (copies B ys) := by
    apply List.perm_iff_count.mpr
    intro v
    simpa only [count_copies,Nat.mul_comm] using equal v
  have sums := (perm.map pay).sum_nat
  simpa only [sum_copies,Nat.mul_comm] using sums

private theorem view_count [BEq β] [LawfulBEq β] [DecidableEq β] (xs : List σ) (key : σ → β) (v : β) :
    (xs.map key).count v = xs.countP (fun s => decide (key s = v)) := by
  simp only [List.count_eq_countP,List.countP_map,Function.comp_def]
  congr 1
  funext x
  by_cases e : key x = v <;> simp [e]

/-- A finite restriction sample that matches the reference on k coordinates
has exactly the reference mean for every statistic of those coordinates. -/
theorem local_mean_eq_on [DecidableEq α] {sample ref : List (Fin w → α)}
    (rows : List (Fin w)) (pay : List α → Nat)
    (agree : ∀ pins : List (Fin w × α), pins.map Prod.fst = rows →
      mass sample pins * ref.length = mass ref pins * sample.length) :
    (sample.map (fun x => pay (rows.map x))).sum * ref.length =
    (ref.map (fun x => pay (rows.map x))).sum * sample.length := by
  let key (x : Fin w → α) := rows.map x
  have equal (v : List α) :
      (sample.map key).count v * ref.length = (ref.map key).count v * sample.length := by
    by_cases size : v.length = rows.length
    · have eq := agree (rows.zip v) (List.map_fst_zip (by omega))
      simpa only [mass,show rowMatches (rows.zip v) = _ from funext (match_values rows v size),
        view_count, key] using eq
    · have mismatch (x : Fin w → α) : decide (key x = v) = false := by
        simp only [decide_eq_false_iff_not]
        intro eq
        exact size (by simpa [key] using (congrArg List.length eq).symm)
      simp [view_count,mismatch]
  simpa only [List.map_map,Function.comp_def,key] using weighted_views _ _ _ _ equal pay

theorem local_mean_eq [DecidableEq α] {sample ref : List (Fin w → α)} {k : Nat}
    (agree : MatchesReference k sample ref) (rows : List (Fin w)) (nd : rows.Nodup)
    (len : rows.length ≤ k) (pay : List α → Nat) :
    (sample.map (fun x => pay (rows.map x))).sum * ref.length =
    (ref.map (fun x => pay (rows.map x))).sum * sample.length := by
  apply local_mean_eq_on rows pay
  intro pins eq
  apply agree pins (eq ▸ nd)
  simpa only [← eq,List.length_map] using len

private def pairs (xs : List β) (ys : List γ) := xs.flatMap fun x => ys.map (x, ·)

private theorem count_pairs [BEq β] [LawfulBEq β] [DecidableEq β] [BEq γ] [LawfulBEq γ] [DecidableEq γ] (xs : List β) (ys : List γ) (x : β) (y : γ) :
    (pairs xs ys).count (x,y) = xs.count x * ys.count y := by
  induction xs with
  | nil => simp [pairs]
  | cons a xs ih =>
    have first : (ys.map (a, ·)).count (x,y) = if a=x then ys.count y else 0 := by
      by_cases eq : a=x
      · subst a
        rw [view_count,List.count_eq_countP,ite_eq_left rfl]
        congr 1
        funext t
        by_cases e : t=y <;> simp [e]
      · simp [view_count,eq]
    change ((ys.map (a, ·)) ++ pairs xs ys).count (x,y) = _
    rw [List.count_append, first, ih]
    by_cases e : a=x <;> simp [e,Nat.succ_mul,Nat.add_comm]

private theorem sum_pairs (xs : List β) (ys : List γ) (f : β → Nat) (g : γ → Nat) :
    ((pairs xs ys).map (fun v => f v.1 * g v.2)).sum = (xs.map f).sum * (ys.map g).sum := by
  have times (c : Nat) (vs : List γ) : (vs.map (fun v => c*g v)).sum = c*(vs.map g).sum := by
    induction vs with
    | nil => simp
    | cons z zs ih => simp [ih,Nat.mul_add]
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    change (((ys.map (x, ·)) ++ pairs xs ys).map _).sum = _
    simp only [List.map_append,List.sum_append_nat,List.map_map,Function.comp_def,ih,
      times,List.map_cons,List.sum_cons,Nat.add_mul]

/-- A joint sample with factored view counts has factored weighted means.
The two views may take different values or use different alphabets. -/
private theorem independent_views {β γ : Type _} [BEq β] [LawfulBEq β] [DecidableEq β] [BEq γ] [LawfulBEq γ] [DecidableEq γ] (xs : List σ)
    (left : σ → β) (right : σ → γ)
    (factor : ∀ (v : β) (u : γ), xs.countP (fun s => decide (left s = v ∧ right s = u)) * xs.length =
      xs.countP (fun s => decide (left s = v)) * xs.countP (fun s => decide (right s = u)))
    (f : β → Nat) (g : γ → Nat) :
    (xs.map (fun s => f (left s) * g (right s))).sum * xs.length =
      (xs.map (fun s => f (left s))).sum * (xs.map (fun s => g (right s))).sum := by
  let joint (s : σ) := (left s,right s)
  have heq (p : β × γ) : (xs.map joint).count p * xs.length =
      (pairs (xs.map left) (xs.map right)).count p * 1 := by
    obtain ⟨a,b⟩ := p
    simpa only [view_count,count_pairs,Nat.mul_one,joint,Prod.mk.injEq] using factor a b
  have he := weighted_views _ _ _ _ heq (fun p => f p.1*g p.2)
  simpa only [List.map_map,Function.comp_def,joint,sum_pairs,Nat.mul_one] using he

/-- Product probabilities on disjoint row cylinders within the independence budget. -/
def IndependentRows [DecidableEq α] (k : Nat) (sample : List (Fin w → α))
    (allowed : Fin w → Prop) : Prop :=
  ∀ a b : List (Fin w × α), ((a++b).map Prod.fst).Nodup → (a++b).length ≤ k →
    (∀ z ∈ (a++b).map Prod.fst, allowed z) →
    mass sample (a++b) * sample.length = mass sample a * mass sample b

/-- The product law can be supplied directly as integer atom weights with
a common denominator, including a three-symbol restriction alphabet. -/
theorem independentRows_of_weights [DecidableEq α] {k : Nat} {sample : List (Fin w → α)}
    (allowed : Fin w → Prop) (weight : α → Nat) (den : Nat) (positive : 0 < den)
    (law : ∀ a : List (Fin w × α), (a.map Prod.fst).Nodup → a.length ≤ k →
      (∀ z ∈ a.map Prod.fst, allowed z) → mass sample a * den^a.length = sample.length * (a.map (fun p => weight p.2)).prod) :
    IndependentRows k sample allowed := by
  intro a b nd len inside
  obtain ⟨na,nb,_⟩ := List.nodup_append.mp (by simpa only [List.map_append] using nd)
  have ha := law a na (by simp at len; omega) (fun z hz => inside z (by simp [hz]))
  have hb := law b nb (by simp at len; omega) (fun z hz => inside z (by simp [hz]))
  have hab := law (a++b) nd len inside
  simp only [List.length_append,Nat.pow_add,List.map_append,List.prod_append_nat] at hab
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.pow_pos positive) (Nat.pow_pos positive) :
    0 < den^a.length*den^b.length)
  calc
    _ = (mass sample (a++b) * (den^a.length*den^b.length)) * sample.length := by ac_rfl
    _ = (mass sample a * den^a.length) * (mass sample b * den^b.length) := by
      rw [hab,ha,hb]; ac_rfl
    _ = _ := by ac_rfl

/-- Express locality without making a computational assumption on the block statistic. -/
def DependsOn (rows : List (Fin w)) (value : (Fin w → α) → Nat) : Prop :=
  ∀ x y, rows.map x = rows.map y → value x = value y

private theorem payoff {rows : List (Fin w)} {value : (Fin w → α) → Nat}
    (loc : DependsOn rows value) : ∃ pay : List α → Nat, ∀ x, pay (rows.map x) = value x := by
  classical
  let pay (v : List α) := if h : ∃ x : Fin w → α, rows.map x = v then value (Classical.choose h) else 0
  refine ⟨pay, fun x => ?_⟩
  let h : ∃ y : Fin w → α, rows.map y = rows.map x := ⟨x,rfl⟩
  simp only [pay,dite_eq_left h]
  exact loc _ _ (Classical.choose_spec h)

/-- Transfer a local mean when the external product law was established
only on the coordinates actually used by this block. -/
theorem local_mean_le_on [DecidableEq α] {sample ref : List (Fin w → α)} {a : Nat}
    (positive : 0 < ref.length) (rows : List (Fin w)) (f : (Fin w → α) → Nat)
    (loc : DependsOn rows f) (mean : (ref.map f).sum ≤ ref.length*a)
    (same : ∀ pins : List (Fin w × α), pins.map Prod.fst = rows →
      mass sample pins * ref.length = mass ref pins * sample.length) :
    (sample.map f).sum ≤ sample.length*a := by
  obtain ⟨pay,hp⟩ := payoff loc
  have eq := local_mean_eq_on rows pay same
  simp only [hp] at eq
  apply Nat.le_of_mul_le_mul_right (c:=ref.length) _ positive
  rw [eq]
  exact Nat.le_trans (Nat.mul_le_mul_right sample.length mean) (Nat.le_of_eq (by ac_rfl))

/-- The one-block expected-size estimate can be proved under the fully
independent restriction law, then transferred to the actual finite sampler. -/
theorem local_mean_le_of_reference [DecidableEq α] {sample ref : List (Fin w → α)} {k a : Nat}
    (same : MatchesReference k sample ref) (positive : 0 < ref.length)
    (rows : List (Fin w)) (nd : rows.Nodup) (len : rows.length ≤ k)
    (f : (Fin w → α) → Nat) (loc : DependsOn rows f)
    (mean : (ref.map f).sum ≤ ref.length*a) : (sample.map f).sum ≤ sample.length*a := by
  obtain ⟨pay,hp⟩ := payoff loc
  have eq := local_mean_eq same rows nd len pay
  simp only [hp] at eq
  apply Nat.le_of_mul_le_mul_right (c:=ref.length) _ positive
  rw [eq]
  exact Nat.le_trans (Nat.mul_le_mul_right sample.length mean) (Nat.le_of_eq (by ac_rfl))

/-- Two nonnegative integer block statistics factor when their joint
support is distinct, within budget, and the row cylinders factor. -/
theorem disjoint_product_mean [DecidableEq α] {k : Nat} {worlds : List (Fin w → α)}
    {allowed : Fin w → Prop} (law : IndependentRows k worlds allowed) (a b : List (Fin w)) (nd : (a++b).Nodup)
    (len : (a++b).length ≤ k) (inside : ∀ z ∈ a++b, allowed z)
    (f g : (Fin w → α) → Nat) (fl : DependsOn a f) (gl : DependsOn b g) :
    (worlds.map (fun s => f s * g s)).sum * worlds.length =
      (worlds.map f).sum * (worlds.map g).sum := by
  obtain ⟨payF,pf⟩ := payoff fl
  obtain ⟨payG,pg⟩ := payoff gl
  have split (v u : List α) :
      worlds.countP (fun s => decide (a.map s = v ∧ b.map s = u)) * worlds.length =
      worlds.countP (fun s => decide (a.map s = v)) * worlds.countP (fun s => decide (b.map s = u)) := by
    by_cases A : v.length = a.length
    · by_cases B : u.length = b.length
      · let pa := a.zip v
        let pb := b.zip u
        have ra : pa.map Prod.fst = a := List.map_fst_zip (by omega)
        have rb : pb.map Prod.fst = b := List.map_fst_zip (by omega)
        have fact := law pa pb (by simpa [List.map_append,ra,rb] using nd) (by
          simpa [pa,pb,List.length_zip,A,B] using len) (by simpa [List.map_append,ra,rb] using inside)
        have joint : rowMatches (pa++pb) = (fun s => decide (a.map s = v ∧ b.map s = u)) := by
          funext s
          change (pa++pb).all _ = _
          rw [List.all_append]
          change (rowMatches pa s && rowMatches pb s) = _
          rw [match_values a v A,match_values b u B]
          simp
        simpa only [mass,joint,show rowMatches pa = _ from funext (match_values a v A),
            show rowMatches pb = _ from funext (match_values b u B)] using fact
      · have no (s : Fin w → α) : b.map s ≠ u := fun h => B (by simpa using (congrArg List.length h).symm)
        simp [no]
    · have no (s : Fin w → α) : a.map s ≠ v := fun h => A (by simpa using (congrArg List.length h).symm)
      simp [no]
  have join := independent_views worlds (fun s => a.map s) (fun s => b.map s) split payF payG
  simpa only [pf,pg] using join

private theorem product_dependsOn (rows : ι → List (Fin w)) (value : (Fin w → α) → ι → Nat)
    (u : List ι) (loc : ∀ i ∈ u, DependsOn (rows i) (fun s => value s i)) :
    DependsOn (u.flatMap rows) (fun s => (u.map (value s)).prod) := by
  induction u with
  | nil => intro x y _; rfl
  | cons i u ih =>
    intro x y e
    simp only [List.flatMap_cons,List.map_append] at e
    have sides := List.append_inj e (by simp)
    have head := loc i (by simp) x y sides.1
    have tail := ih (fun a ha => loc a (List.mem_cons_of_mem _ ha)) x y sides.2
    simp only [List.map_cons,List.prod_cons,head,tail]

/-- The joint moment hypothesis of the tail theorem follows from ordinary
one-block mean bounds and disjoint supports totaling at most k row symbols. -/
theorem product_moment_le [DecidableEq α] {k : Nat} {worlds : List (Fin w → α)}
    {allowed : Fin w → Prop} (law : IndependentRows k worlds allowed) (rows : ι → List (Fin w)) (value : (Fin w → α) → ι → Nat)
    (a : Nat) (u : List ι) (distinct : (u.flatMap rows).Nodup) (budget : (u.flatMap rows).length ≤ k)
    (inside : ∀ i ∈ u, ∀ z ∈ rows i, allowed z)
    (loc : ∀ i ∈ u, DependsOn (rows i) (fun s => value s i))
    (mean : ∀ i ∈ u, (worlds.map (fun s => value s i)).sum ≤ worlds.length*a) :
    (worlds.map (fun s => (u.map (value s)).prod)).sum ≤ worlds.length*a^u.length := by
  by_cases empty : worlds = []
  · simp [empty]
  have pos : 0 < worlds.length := List.length_pos_iff.mpr empty
  induction u with
  | nil => simp [List.map_const',List.sum_replicate_nat]
  | cons i u ih =>
    obtain ⟨_,nd,_⟩ := List.nodup_append.mp distinct
    have tailLoc := fun j hj => loc j (List.mem_cons_of_mem i hj)
    have tail := ih nd (by simp only [List.flatMap_cons,List.length_append] at budget; omega)
      (fun j hj => inside j (List.mem_cons_of_mem _ hj)) tailLoc
      (fun j hj => mean j (List.mem_cons_of_mem _ hj))
    have head := mean i (by simp)
    have eq := disjoint_product_mean law (rows i) (u.flatMap rows) distinct budget (fun z hz => by
      obtain ⟨j,hj,hit⟩ := List.mem_flatMap.mp (show z ∈ (i::u).flatMap rows from hz)
      exact inside j hj z hit)
      (fun s => value s i) (fun s => (u.map (value s)).prod) (loc i (by simp))
      (product_dependsOn rows value u tailLoc)
    apply Nat.le_of_mul_le_mul_right (c:=worlds.length) _ pos
    simp only [List.map_cons,List.prod_cons,List.length_cons,Nat.pow_succ,eq]
    calc
      _ ≤ (worlds.length*a)*(worlds.length*a^u.length) := Nat.mul_le_mul head tail
      _ = _ := by ac_rfl

/-- Bounded-read color classes have pairwise disjoint blocks, of at most
ℓ rows each. Independence on rℓ rows suffices to apply the upper tail
using only the individual expected-size and pointwise-size bounds. -/
theorem disjoint_block_tail [DecidableEq α] [DecidableEq ι] {k : Nat}
    {worlds : List (Fin w → α)} {allowed : Fin w → Prop} (law : IndependentRows k worlds allowed) (blocks : List ι)
    (rows : ι → List (Fin w)) (value : (Fin w → α) → ι → Nat)
    (r ℓ B a : Nat) (nd : blocks.Nodup) (budget : r*ℓ ≤ k)
    (small : ∀ i ∈ blocks, (rows i).length ≤ ℓ)
    (unique : ∀ i ∈ blocks, (rows i).Nodup)
    (disjoint : ∀ i ∈ blocks, ∀ j ∈ blocks, i ≠ j → ∀ z ∈ rows i, z ∉ rows j)
    (inside : ∀ i ∈ blocks, ∀ z ∈ rows i, allowed z)
    (loc : ∀ i ∈ blocks, DependsOn (rows i) (fun s => value s i))
    (bounded : ∀ s ∈ worlds, ∀ i ∈ blocks, value s i ≤ B)
    (mean : ∀ i ∈ blocks, (worlds.map (fun s => value s i)).sum ≤ worlds.length*a) :
    worlds.countP (fun s => decide (2*(blocks.length*a+1)+r*B ≤ (blocks.map (value s)).sum)) *
      2^r ≤ worlds.length := by
  apply RestrictionTail.block_sum_tail worlds blocks value r B a nd bounded
  intro u du included length
  have supports (xs : List ι) (dx : xs.Nodup) (sub : xs ⊆ blocks) :
      (xs.flatMap rows).Nodup ∧ (xs.flatMap rows).length ≤ xs.length*ℓ := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      have hi := sub List.mem_cons_self
      obtain ⟨absent,tail⟩ := List.nodup_cons.mp dx
      have subTail : xs ⊆ blocks := fun _ hj => sub (List.mem_cons_of_mem i hj)
      obtain ⟨dt,lt⟩ := ih tail subTail
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      refine ⟨List.nodup_append.mpr ⟨unique i hi, dt, ?_⟩, by have := small i hi; omega⟩
      intro z hz y hy eq
      obtain ⟨j,hj,hv⟩ := List.mem_flatMap.mp hy
      exact disjoint i hi j (subTail hj) (fun id => absent (id ▸ hj)) z hz (eq ▸ hv)
  have ⟨valid,cost⟩ := supports u du included
  rw [length] at cost
  simpa [length] using product_moment_le law rows value a u valid (Nat.le_trans cost budget)
    (fun i hi => inside i (included hi)) (fun i hi => loc i (included hi)) (fun i hi => mean i (included hi))

end PnpResearch.RestrictionMoments
