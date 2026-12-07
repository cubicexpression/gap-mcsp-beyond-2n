import PnpResearch.AffineCardinality
import PnpResearch.PrivateProjectionAudit
import PnpResearch.SixBitFiberAudit

/-! Product of local affine choices on disjoint primary labels of a full-binary
suffix. The crossing record is taken on the actual operand ports and selector.
After pullback to the product, repeated or dependent redundant equations cost
only their rank. -/

namespace PnpResearch.SixPrimaryAffineSuffix

open PrivateProjection

/-- Equality with the anchor on every crossing port incident to p, and on the
selector if p owns it. A witness is evaluated on the actual physical DAG. -/
def incident (d : OwnedDAG ρ k) (owner : Fin k → ρ) (p : ρ)
    (x a : Assignment k) : Prop :=
  match d with
  | .output i => owner i = p → x i = a i
  | .gate g op l r tail =>
    (owner l ≠ g → (owner l = p ∨ g = p) → x l = a l) ∧
    (owner r ≠ g → (owner r = p ∨ g = p) → x r = a r) ∧
    incident tail (Fin.cases g owner) p
      (extend (op (x l) (x r)) x) (extend (op (a l) (a r)) a)

/-- The projection of a piece's own record fiber onto its owned labels.
Fixing redundant labels can further shrink this relation. A sample producing
the given record always witnesses its own local value. -/
def inLocalFiber (d : OwnedDAG ρ k) (owner : Fin k → ρ) (p : ρ)
    (anchor vertex : Assignment k) : Prop :=
  ∃ w, incident d owner p w anchor ∧ ∀ i, owner i = p → w i = vertex i

private theorem mixed_eval (d : OwnedDAG ρ k) (owner : Fin k → ρ)
    (a : Assignment k) (w : ρ → Assignment k)
    (ok : ∀ p, incident d owner p (w p) a) :
    d.eval (fun i => w (owner i) i) = d.eval a := by
  induction d with
  | output i => exact ok (owner i) rfl
  | gate g op l r tail ih =>
    let next := fun p => extend (op (w p l) (w p r)) (w p)
    have left : w (owner l) l = w g l := by
      by_cases h : owner l = g
      · rw [h]
      · exact ((ok (owner l)).1 h (.inl rfl)).trans ((ok g).1 h (.inr rfl)).symm
    have right : w (owner r) r = w g r := by
      by_cases h : owner r = g
      · rw [h]
      · exact ((ok (owner r)).2.1 h (.inl rfl)).trans ((ok g).2.1 h (.inr rfl)).symm
    have same : (fun i => next (Fin.cases g owner i) i) =
        extend (op (w (owner l) l) (w (owner r) r)) (fun i => w (owner i) i) := by
      funext i
      exact Fin.cases (by simp [next,extend,left,right]) (fun _ => rfl) i
    have step :=  ih (Fin.cases g owner) (extend (op (a l) (a r)) a) next
      (fun p => (ok p).2.2)
    change tail.eval _ = _
    rwa [same] at step

theorem eval_of_local_fibers (d : OwnedDAG ρ k) (owner : Fin k → ρ)
    (a x : Assignment k) (localChoices : ∀ p, inLocalFiber d owner p a x) :
    d.eval x = d.eval a := by
  let w := fun p => Classical.choose (localChoices p)
  have spec := fun p => Classical.choose_spec (localChoices p)
  have same : (fun i => w (owner i) i) = x := funext fun i => (spec (owner i)).2 i rfl
  simpa only [same] using mixed_eval d owner a w (fun p => (spec p).1)

/-- Coefficient cube in the physical suffix input labels. Axis columns
are differences from the accepted anchor; each local axis vanishes off
its own primary labels in a product of disjoint local flats. -/
def chart (a : Assignment k) (dir : Fin q → Assignment k) (u : Assignment q) : Assignment k :=
  affineTranscript dir (List.finRange q) a u

/-- The primary words of a piece of width at most six can be padded to a
six-bit word. The line and plane below are actual charts for the same
coefficient evaluator used by the global count. -/
def word (x : SixBitFiber.Point) : Assignment 6 := fun j => x.getLsbD j.val

private theorem word_injective : Function.Injective word := by
  intro a b eqn
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact congrFun eqn ⟨i,hi⟩

theorem line_at (S : List SixBitFiber.Point) {x a : SixBitFiber.Point}
    (hx : x∈S) (ha : a∈S) (diff : x ≠ a) :
    ∃ dir : Fin 1 → Assignment 6, Function.Injective (chart (word x) dir) ∧
      ∀ u, ∃ z∈S, chart (word x) dir u = word z := by
  let dir : Fin 1 → Assignment 6 := fun _ => word (x ^^^ a)
  have form (u : Assignment 1) : chart (word x) dir u = word (if u 0 then a else x) := by
    funext j
    have rs : List.finRange 1 = [0] := rfl
    cases h : u 0 <;> simp [chart,affineTranscript,rs,dir,columnSum,word,h]
  refine ⟨dir, ?_, fun u => ⟨if u 0 then a else x,by cases u 0 <;> simp [hx,ha],form u⟩⟩
  intro u v eqn
  rw [form u,form v] at eqn
  have same := word_injective eqn
  funext j
  have hj : j=0 := Fin.ext (by omega)
  subst j
  cases hu : u 0 <;> cases hv : v 0 <;> simp_all

theorem plane_at (S : List SixBitFiber.Point) {x : SixBitFiber.Point}
    (hx : x∈S) (plane : ¬ SixBitFiber.NoPlaneAt S x) :
    ∃ dir : Fin 2 → Assignment 6, Function.Injective (chart (word x) dir) ∧
      ∀ u, ∃ z∈S, chart (word x) dir u = word z := by
  classical
  obtain ⟨a,ha,b,hb,xa,xb,ab,fourth⟩ :
      ∃ a∈S, ∃ b∈S, x≠a ∧ x≠b ∧ a≠b ∧ x ^^^ a ^^^ b ∈ S := by
    unfold SixBitFiber.NoPlaneAt at plane
    grind
  let dir : Fin 2 → Assignment 6 := fun j => if j=0 then word (x ^^^ a) else word (x ^^^ b)
  let pt (s t : Bool) := if s then (if t then x ^^^ a ^^^ b else a) else (if t then b else x)
  have form (u : Assignment 2) : chart (word x) dir u = word (pt (u 0) (u 1)) := by
    funext j
    have rs : List.finRange 2 = [0,1] := rfl
    cases h : u 0 <;> cases h' : u 1 <;>
      simp [chart,affineTranscript,rs,dir,columnSum,word,h,h',pt] <;>
      exact (by decide : ∀ X A B : Bool, (A != (X ^^ B)) = (X != (A != B))) _ _ _
  have dist : x ^^^ a ^^^ b ≠ x ∧ x ^^^ a ^^^ b ≠ a ∧ x ^^^ a ^^^ b ≠ b := by
    have cancel₀ : ∀ X A B : Bool, ((X ^^ A) ^^ B) = X → A=B := by decide
    have cancel₁ : ∀ X A B : Bool, ((X ^^ A) ^^ B) = A → X=B := by decide
    have cancel₂ : ∀ X A B : Bool, ((X ^^ A) ^^ B) = B → X=A := by decide
    refine ⟨fun h => ab ?_,fun h => xb ?_,fun h => xa ?_⟩ <;>
      apply BitVec.eq_of_getLsbD_eq <;> intro i _ <;>
      have hi := congrArg (fun z : SixBitFiber.Point => z.getLsbD i) h <;>
      simp only [BitVec.getLsbD_xor] at hi
    · exact cancel₀ _ _ _ hi
    · exact cancel₁ _ _ _ hi
    · exact cancel₂ _ _ _ hi
  refine ⟨dir, ?_, fun u => ⟨pt (u 0) (u 1), by cases u 0 <;> cases u 1 <;> simp [pt,hx,ha,hb,fourth],form u⟩⟩
  intro u v eqn
  rw [form u,form v] at eqn
  have same := word_injective eqn
  have unique (s t s₂ t₂ : Bool) (eqn : pt s t = pt s₂ t₂) : s=s₂ ∧ t=t₂ := by
    cases s <;> cases t <;> cases s₂ <;> cases t₂ <;> simp only [pt,ite_true,ite_false,Bool.false_eq_true] at eqn ⊢ <;> grind
  have pair := unique _ _ _ _ same
  funext j
  have hj : j=0 ∨ j=1 := by
    apply Classical.byContradiction
    intro hn
    have hj := j.isLt
    have hn₁ : j.val ≠ 0 := fun h => hn (.inl (Fin.ext h))
    have hn₂ : j.val ≠ 1 := fun h => hn (.inr (Fin.ext h))
    omega
  rcases hj with rfl | rfl
  · exact pair.1
  · exact pair.2

private theorem sum_zero (c : Fin k → Assignment e) (rs : List (Fin k)) :
    columnSum c rs (fun _ => false) = (fun _ => false) := by
  induction rs with
  | nil => rfl
  | cons i rs ih => funext j; simp [columnSum,ih]

private theorem sum_scaled (c : Fin k → Assignment e) (rs : List (Fin k))
    (b : Bool) (v : Assignment k) :
    columnSum c rs (fun i => b && v i) = fun j => b && columnSum c rs v j := by
  cases b <;> simp [sum_zero]

/-- Pull back actual linear equations on the physical labels to the
individual directions of the product flat. -/
theorem sum_composition (c : Fin k → Assignment e) (rs : List (Fin k))
    (dir : Fin q → Assignment k) (axes : List (Fin q)) (u : Assignment q) :
    columnSum c rs (columnSum dir axes u) =
      columnSum (fun j => columnSum c rs (dir j)) axes u := by
  induction axes with
  | nil => exact sum_zero c rs
  | cons i axes ih =>
    change columnSum c rs (fun j => (u i && dir i j) ^^ columnSum dir axes u j) = _
    rw [columnSum_xor, sum_scaled, ih]
    rfl

def pullback (c : Fin k → Assignment e) (dir : Fin q → Assignment k) :
    Fin q → Assignment e := fun j => columnSum c (List.finRange k) (dir j)

theorem chart_syndrome (c : Fin k → Assignment e) (a : Assignment k)
    (dir : Fin q → Assignment k) (u : Assignment q) :
    columnSum c (List.finRange k) (chart a dir u) =
      fun j => columnSum c (List.finRange k) a j ^^
        columnSum (pullback c dir) (List.finRange q) u j := by
  unfold chart affineTranscript
  rw [columnSum_xor, sum_composition]
  rfl

/-- If two coefficient vectors agree on p's axes, p sees the same local
vertex. Other pieces' columns have zero on p's labels. -/
theorem chart_locality (a : Assignment k) (dir : Fin q → Assignment k)
    (owner : Fin k → ρ) (axis : Fin q → ρ)
    (support : ∀ j i, axis j ≠ owner i → dir j i = false)
    (u v : Assignment q) (p : ρ) (agree : ∀ j, axis j = p → u j = v j)
    (i : Fin k) (hi : owner i = p) : chart a dir u i = chart a dir v i := by
  suffices h : ∀ rs : List (Fin q), columnSum dir rs u i = columnSum dir rs v i by
    simp only [chart,affineTranscript,h]
  intro rs
  induction rs with
  | nil => rfl
  | cons j rs ih =>
    by_cases inside : axis j = p
    · simp [columnSum,agree j inside,ih]
    · simp [columnSum,support j i (by simpa only [hi] using inside),ih]

/-- Physical agreement of the entire product follows from checking just
the axes of each piece against its own record. -/
theorem eval_chart (d : OwnedDAG ρ k) (owner : Fin k → ρ) (axis : Fin q → ρ)
    (a : Assignment k) (dir : Fin q → Assignment k)
    (support : ∀ j i, axis j ≠ owner i → dir j i = false)
    (local_fiber : ∀ p (u : Assignment q), (∀ j, axis j ≠ p → u j = false) →
      inLocalFiber d owner p a (chart a dir u)) (u : Assignment q) :
    d.eval (chart a dir u) = d.eval a := by
  classical
  apply eval_of_local_fibers d owner
  intro p
  let v : Assignment q := fun j => if axis j = p then u j else false
  obtain ⟨w,ok,eqn⟩ := local_fiber p v (fun j hj => by simp [v,hj])
  exact ⟨w,ok,fun i hi => (eqn i hi).trans
    (chart_locality a dir owner axis support v u p (fun j hj => by simp [v,hj]) i hi)⟩

private theorem chart_injective (owner : Fin k → ρ) (axis : Fin q → ρ)
    (a : Assignment k) (dir : Fin q → Assignment k)
    (local_independent : ∀ p (u v : Assignment q),
      (∀ i, owner i = p → chart a dir u i = chart a dir v i) →
      ∀ j, axis j = p → u j = v j) : Function.Injective (chart a dir) := by
  intro u v same
  funext j
  exact local_independent (axis j) u v (fun i _ => congrFun same i) j rfl

/-- Count distinct *actual* accepted raw inputs. The local hypotheses give
one linear chart per piece: the axes supported in that piece parametrise
distinct owned vectors, all in its own physical record fiber. The front
interface requires its range to contain the affine solution fiber through
the anchor. Arbitrary raw preimage multiplicities are permitted. -/
theorem accepted_product (d : OwnedDAG ρ k) (owner : Fin k → ρ) (axis : Fin q → ρ)
    (a : Assignment k) (dir : Fin q → Assignment k) (c : Fin k → Assignment e)
    (front : Assignment m → Assignment k) (accepted : List (Assignment m))
    (anchor_yes : d.eval a = true)
    (support : ∀ j i, axis j ≠ owner i → dir j i = false)
    (local_fiber : ∀ p (u : Assignment q), (∀ j, axis j ≠ p → u j = false) →
      inLocalFiber d owner p a (chart a dir u))
    (local_independent : ∀ p (u v : Assignment q),
      (∀ i, owner i = p → chart a dir u i = chart a dir v i) →
      ∀ j, axis j = p → u j = v j)
    (realize : ∀ x, columnSum c (List.finRange k) x = columnSum c (List.finRange k) a →
      ∃ raw, front raw = x)
    (covered : ∀ raw, d.eval (front raw) = true → raw ∈ accepted) :
    2 ^ (q - columnRank (pullback c dir) (List.finRange q)) ≤ accepted.length := by
  classical
  let z : Assignment q := fun _ => false
  let pc := pullback c dir
  let rs := List.finRange q
  obtain ⟨us, hn, len, all⟩ := affine_fiber_cardinality pc rs
    (List.nodup_finRange _) (fun _ => false) z z
  have inj := chart_injective owner axis a dir local_independent
  have sur : (us.map (chart a dir)) ⊆ accepted.map front := by
    intro x hx
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp hx
    have zero : columnSum pc rs u = fun _ => false := by
      have s := ((all u).mp mu).2
      funext j
      simpa only [affineTranscript,z,sum_zero,Bool.false_xor] using congrFun s j
    have syn : columnSum c (List.finRange k) (chart a dir u) =
        columnSum c (List.finRange k) a := by
      rw [chart_syndrome]; change (fun j => _ ^^ columnSum pc rs u j) = _
      rw [zero]; simp
    obtain ⟨raw,hr⟩ := realize _ syn
    apply List.mem_map.mpr
    refine ⟨raw, covered raw ?_, hr⟩
    rw [hr, eval_chart d owner axis a dir support local_fiber,anchor_yes]
  have uniq : (us.map (chart a dir)).Nodup := List.Pairwise.map _ (fun u v h e => h (inj e)) hn
  have le := uniq.length_le_of_subset sur
  simpa [len,pc,rs] using le

theorem dimension_le_of_capacity {q e H : Nat} (c : Fin q → Assignment e)
    (count : 2^(q-columnRank c (List.finRange q)) ≤ 2^H) : q ≤ H+e := by
  have rk := columnRank_le_outputs c (List.finRange q) (List.nodup_finRange _)
  have ex := (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp count
  omega

private theorem sum_mapped (c : Fin k → Assignment e) (f : Fin m → Fin k)
    (rs : List (Fin m)) (z : Assignment k) :
    columnSum c (rs.map f) z = columnSum (fun i => c (f i)) rs (fun i => z (f i)) := by
  induction rs with
  | nil => rfl
  | cons i rs ih =>
    funext j
    simp only [List.map_cons,columnSum,ih]

/-- Intersect the product of disjoint local flats with the *actual* affine
front end, without constructing parity-check equations for its image.
One k-equation system on (product coefficients, raw inputs) has a known
solution. Each accepted raw input can appear at most once in this fiber
because each product vertex has unique coefficients. -/
theorem actual_affine_front (d : OwnedDAG ρ k) (owner : Fin k → ρ) (axis : Fin q → ρ)
    (offset : Assignment k) (rawCol : Fin m → Assignment k) (base : Assignment m)
    (dir : Fin q → Assignment k) (accepted : List (Assignment m))
    (anchor_yes : d.eval (chart offset rawCol base) = true)
    (support : ∀ j i, axis j ≠ owner i → dir j i = false)
    (local_fiber : ∀ p (u : Assignment q), (∀ j, axis j ≠ p → u j = false) →
      inLocalFiber d owner p (chart offset rawCol base) (chart (chart offset rawCol base) dir u))
    (local_independent : ∀ p (u v : Assignment q),
      (∀ i, owner i = p → chart (chart offset rawCol base) dir u i =
        chart (chart offset rawCol base) dir v i) → ∀ j, axis j = p → u j = v j)
    (covered : ∀ raw, d.eval (chart offset rawCol raw) = true → raw ∈ accepted) :
    2^(q+m-k) ≤ accepted.length := by
  let a := chart offset rawCol base
  let L : Fin q → Fin (q+m) := Fin.castAdd m
  let R : Fin m → Fin (q+m) := Fin.natAdd q
  let cols : Fin (q+m) → Assignment k := Fin.addCases dir rawCol
  let rs := (List.finRange q).map L ++ (List.finRange m).map R
  let z : Assignment (q+m) := Fin.addCases (fun _ => false) base
  have lengths : rs.length=q+m := by simp [rs]
  have distinct : rs.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.Pairwise.map _ (fun i j ne eq => ne (Fin.ext (congrArg (fun z : Fin (q+m) => z.val) eq)))
        (List.nodup_finRange _), ?_, ?_⟩
    · apply List.Pairwise.map _ _ (List.nodup_finRange _)
      intro i j ne eq
      have v := congrArg Fin.val eq
      apply ne; apply Fin.ext
      change q+i.val=q+j.val at v
      omega
    · intro i hi j hj eq
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp hi
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hj
      have v := congrArg Fin.val eq
      change l.val = q + r.val at v
      omega
  have split (x : Assignment (q+m)) : columnSum cols rs x =
      fun j => columnSum dir (List.finRange q) (fun i => x (L i)) j ^^
        columnSum rawCol (List.finRange m) (fun i => x (R i)) j := by
    simp [rs,columnSum_append,sum_mapped,cols,L,R]
  obtain ⟨vs,nd,len,spec⟩ := affine_fiber_cardinality cols rs distinct (fun _ => false) z z
  let raw := fun (x : Assignment (q+m)) i => x (R i)
  let coeff := fun (x : Assignment (q+m)) i => x (L i)
  have consistent (v) (hv : v∈vs) : chart a dir (coeff v) = chart offset rawCol (raw v) := by
    have eqn := ((spec v).mp hv).2
    funext j
    have hj := congrFun eqn j
    simp only [affineTranscript,split,z,L,R,Fin.addCases_left,Fin.addCases_right,sum_zero,
      Bool.false_xor] at hj
    change ((offset j ^^ columnSum rawCol (List.finRange m) base j) ^^
      columnSum dir (List.finRange q) (coeff v) j) = (offset j ^^ columnSum rawCol (List.finRange m) (raw v) j)
    change (columnSum dir (List.finRange q) (coeff v) j ^^
      columnSum rawCol (List.finRange m) (raw v) j) = columnSum rawCol (List.finRange m) base j at hj
    rw [← hj]
    generalize columnSum dir (List.finRange q) (coeff v) j = b
    generalize columnSum rawCol (List.finRange m) (raw v) j = c
    cases offset j <;> cases b <;> cases c <;> rfl
  have inject := chart_injective owner axis a dir local_independent
  have unique : (vs.map raw).Nodup := by
    apply List.pairwise_map.mpr
    apply nd.imp_of_mem
    intro v w hv hw ne same
    have coefEq : coeff v = coeff w := inject
      ((consistent v hv).trans ((congrArg (chart offset rawCol) same).trans (consistent w hw).symm))
    apply ne
    funext i
    exact Fin.addCases (congrFun coefEq) (congrFun same) i
  have sub : vs.map raw ⊆ accepted := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    apply covered
    rw [← consistent v hv,eval_chart d owner axis a dir support local_fiber]
    exact anchor_yes
  have le := unique.length_le_of_subset sub
  have rk := columnRank_le_outputs cols rs distinct
  have power : 2^(q+m-k) ≤ 2^(q+m-columnRank cols rs) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.le_trans power (by simpa only [List.length_map,len,lengths] using le)

/-- With r independent primary labels and e additional physical labels, the
preceding actual-input count gives the manuscript's q ≤ H+e. -/
theorem dimension_of_actual_front {q m k r H : Nat} (hr : r ≤ m) (hk : r ≤ k)
    (capacity : 2^(q+m-k) ≤ 2^H) : q ≤ H+(k-r) := by
  have ex := (Nat.pow_le_pow_iff_right (a:=2) (by decide)).mp capacity
  omega

end PnpResearch.SixPrimaryAffineSuffix
