import PnpResearch.RestrictionBound

/-! A read-once tree of formula blocks. A partially processed tree has at
most one open context. Committing a context replaces its hole by zero and
one, so each literal inside that context appears at most twice in blocks. -/

namespace PnpResearch.FormulaBlocks

private def op (isAnd x y : Bool) : Bool := if isAnd then x && y else x || y

private def joinF {w : Nat} (isAnd : Bool) (f g : Formula w) : Formula w :=
  if isAnd then .conj f g else .disj f g

private theorem join_eval (b : Bool) (f g : Formula w) (x : Assignment w) :
    (joinF b f g).eval x = op b (f.eval x) (g.eval x) := by cases b <;> rfl

private theorem join_size (b : Bool) (f g : Formula w) :
    (joinF b f g).leaves = f.leaves+g.leaves := by cases b <;> rfl

private def occ (f : Formula w) (i : Fin w) : Nat := f.readRows.count i

private theorem join_occ (b : Bool) (f g : Formula w) (i : Fin w) :
    occ (joinF b f g) i = occ f i + occ g i := by
  cases b <;> simp [occ,joinF,Formula.readRows]

private theorem op_comm (b x y : Bool) : op b x y = op b y x := by
  cases b <;> simp [op,Bool.and_comm,Bool.or_comm]

/-- Each leaf is a distinct occurrence of a block in a read-once outer tree.
The same source variable may occur at multiple leaves of the original formula. -/
inductive BlockTree (w : Nat) where
  | block : Formula w → BlockTree w
  | node : Bool → BlockTree w → BlockTree w → BlockTree w

namespace BlockTree

def blocks : BlockTree w → List (Formula w)
  | .block f => [f]
  | .node _ l r => l.blocks ++ r.blocks

def subst (replace : Formula w → Formula w) : BlockTree w → Formula w
  | .block f => replace f
  | .node b l r => joinF b (l.subst replace) (r.subst replace)

def total (cost : Formula w → Nat) : BlockTree w → Nat
  | .block f => cost f
  | .node _ l r => l.total cost + r.total cost

theorem total_eq_sum (T : BlockTree w) (cost : Formula w → Nat) :
    T.total cost = (T.blocks.map cost).sum := by
  induction T <;> simp [blocks,total, *]

theorem leaves_subst (T : BlockTree w) (replace : Formula w → Formula w) :
    (T.subst replace).leaves = (T.blocks.map fun f => (replace f).leaves).sum := by
  induction T <;> simp [blocks,subst,join_size, *]

theorem eval_subst (T : BlockTree w) (replace : Formula w → Formula w) (x y : Assignment w)
    (same : ∀ f ∈ T.blocks, (replace f).eval x = f.eval y) :
    (T.subst replace).eval x = (T.subst id).eval y := by
  induction T with
  | block f => exact same f (by simp [blocks])
  | node b l r ih₁ ih₂ =>
    simp only [subst,join_eval]
    rw [ih₁ (fun f hf => same f (List.mem_append_left _ hf)),
      ih₂ (fun f hf => same f (List.mem_append_right _ hf))]

end BlockTree

private inductive Context (w : Nat) where
  | hole
  | attach : Bool → Context w → Formula w → Context w

namespace Context

private def plug : Context w → Formula w → Formula w
  | .hole, f => f
  | .attach b C g, f => joinF b (C.plug f) g

private def mass : Context w → Nat
  | .hole => 0
  | .attach _ C g => C.mass + g.leaves

private def uses (i : Fin w) : Context w → Nat
  | .hole => 0
  | .attach _ C g => C.uses i + occ g i

private theorem size_plug (C : Context w) (f : Formula w) :
    (C.plug f).leaves = C.mass + f.leaves := by
  induction C <;> simp [plug,mass,join_size, *] <;> omega

private theorem occ_plug (C : Context w) (f : Formula w) (i : Fin w) :
    occ (C.plug f) i = C.uses i + occ f i := by
  induction C <;> simp [plug,uses,join_occ, *] <;> omega

private theorem sandwich (C : Context w) (f : Formula w) (x : Assignment w) :
    (C.plug f).eval x =
      ((C.plug (.constant false)).eval x || ((C.plug (.constant true)).eval x && f.eval x)) := by
  induction C with
  | hole => simp [plug,Formula.eval]
  | attach b C g ih =>
    simp only [plug,join_eval,ih]
    cases b <;> cases (C.plug (.constant false)).eval x <;>
      cases (C.plug (.constant true)).eval x <;> cases f.eval x <;> cases g.eval x <;> rfl

end Context

private inductive Partial (w : Nat) where
  | raw : Formula w → Partial w
  | openCore : Context w → BlockTree w → Partial w

namespace Partial

private def pending : Partial w → Nat
  | .raw f => f.leaves
  | .openCore C _ => C.mass

private def charge (B : Nat) : Partial w → Nat
  | .raw f => 5*f.leaves
  | .openCore C t => B*(t.blocks.length+4)+5*C.mass

private def uses (i : Fin w) : Partial w → Nat
  | .raw f => 2*occ f i
  | .openCore C t => t.total (fun f => occ f i) + 2*C.uses i

private def eval (x : Assignment w) : Partial w → Bool
  | .raw f => f.eval x
  | .openCore C t => (C.plug (t.subst id)).eval x

private def finish : Partial w → BlockTree w
  | .raw f => .block f
  | .openCore C t =>
    .node false (.block (C.plug (.constant false))) (.node true (.block (C.plug (.constant true))) t)

private theorem finish_eval (p : Partial w) (x : Assignment w) :
    (p.finish.subst id).eval x = p.eval x := by
  cases p with
  | raw => rfl
  | openCore C t => exact (C.sandwich _ _).symm

private theorem finish_uses (p : Partial w) (i : Fin w) :
    p.finish.total (fun f => occ f i) ≤ p.uses i := by
  cases p <;> simp only [finish,BlockTree.total,Context.occ_plug,uses] <;> simp [occ,Formula.readRows] <;> omega

private def sealed (t : BlockTree w) : Partial w := .openCore .hole t

private def inBudget (B : Nat) (p : Partial w) : Prop :=
  ∀ f ∈ p.finish.blocks, f.leaves ≤ 2*B

private theorem sealed_budget {B : Nat} (hp : 0 < B) (t : BlockTree w)
    (good : ∀ f ∈ t.blocks, f.leaves ≤ 2*B) : (sealed t).inBudget B := by
  intro f hf
  simp [sealed,finish,BlockTree.blocks,Context.plug] at hf
  rcases hf with rfl | rfl | mem
  · change 1 ≤ 2*B; omega
  · change 1 ≤ 2*B; omega
  · exact good _ mem

/-- Once a pending piece reaches B leaves, its mass pays for a finalized block
or two cofactors. Four credits per open core cover mergers of two cores. -/
private theorem flush {B : Nat} (hp : 0 < B) (p : Partial w) (good : p.inBudget B) :
    ∃ q : Partial w, q.pending < B ∧ q.inBudget B ∧ q.charge B ≤ p.charge B ∧
      (∀ i, q.uses i ≤ p.uses i) ∧ ∀ x, q.eval x = p.eval x := by
  by_cases small : p.pending < B
  · exact ⟨p, small, good, Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => rfl⟩
  refine ⟨sealed p.finish, hp, sealed_budget hp _ good, ?_, ?_, p.finish_eval⟩
  · cases p with
    | raw f =>
      simp only [pending] at small
      change B*5+5*0 ≤ 5*f.leaves
      omega
    | openCore C t =>
      change ¬ C.mass < B at small
      change B*((Partial.finish (.openCore C t)).blocks.length+4)+5*0 ≤
        B*(t.blocks.length+4)+5*C.mass
      simp only [finish,BlockTree.blocks,List.singleton_append,List.length_cons,Nat.mul_add]
      omega
  · intro i
    simpa only [sealed,uses,Context.uses,Nat.mul_zero,Nat.add_zero] using p.finish_uses i

private def combine (b : Bool) : Partial w → Partial w → Partial w
  | .raw f, .raw g => .raw (joinF b f g)
  | .raw f, .openCore D r => .openCore (.attach b D f) r
  | .openCore C l, .raw g => .openCore (.attach b C g) l
  | .openCore C l, .openCore D r => sealed (.node b (finish (.openCore C l)) (finish (.openCore D r)))

private theorem combine_eval (b : Bool) (p q : Partial w) (x : Assignment w) :
    (combine b p q).eval x = op b (p.eval x) (q.eval x) := by
  cases p <;> cases q <;> simp only [combine,eval,Context.plug,sealed,BlockTree.subst,join_eval,
    finish_eval] <;> first | apply op_comm | rfl

private theorem combine_charge (b : Bool) (p q : Partial w) (B : Nat) :
    (combine b p q).charge B ≤ p.charge B + q.charge B := by
  cases p <;> cases q <;> simp [combine,charge,Context.mass,join_size,sealed,finish,
    BlockTree.blocks,Nat.mul_add] <;> omega

private theorem combine_uses (b : Bool) (p q : Partial w) (i : Fin w) :
    (combine b p q).uses i ≤ p.uses i + q.uses i := by
  cases p <;> cases q <;> simp only [combine,uses,join_occ,Context.uses,sealed,
    BlockTree.total,Nat.mul_zero,Nat.add_zero,Nat.mul_add] <;> try omega
  next C l D r =>
    have hl := finish_uses (openCore C l) i
    have hr := finish_uses (openCore D r) i
    simp only [uses] at hl hr
    omega

private theorem open_budget (B : Nat) (C : Context w) (t : BlockTree w) :
    (openCore C t).inBudget B ↔ C.mass+1 ≤ 2*B ∧ ∀ f ∈ t.blocks, f.leaves ≤ 2*B := by
  simp [inBudget,finish,BlockTree.blocks,Context.size_plug,Formula.leaves]

private theorem combine_budget {B : Nat} (hp : 0 < B) (b : Bool) (p q : Partial w)
    (pSmall : p.pending < B) (qSmall : q.pending < B)
    (left : p.inBudget B) (right : q.inBudget B) : (combine b p q).inBudget B := by
  cases p with
  | raw f =>
    cases q with
    | raw g =>
      simp only [pending] at pSmall qSmall
      simp [combine,inBudget,finish,BlockTree.blocks,join_size]; omega
    | openCore D r =>
      apply (open_budget ..).mpr
      exact ⟨by change D.mass+f.leaves+1 ≤ 2*B; simp only [pending] at pSmall qSmall; omega,
        ((open_budget ..).mp right).2⟩
  | openCore C l =>
    cases q with
    | raw g =>
      apply (open_budget ..).mpr
      exact ⟨by change C.mass+g.leaves+1 ≤ 2*B; simp only [pending] at pSmall qSmall; omega,
        ((open_budget ..).mp left).2⟩
    | openCore D r =>
      apply sealed_budget hp
      intro f hit
      rcases List.mem_append.mp hit with mem | mem
      · exact left f mem
      · exact right f mem

private def Spec (B : Nat) (f : Formula w) (p : Partial w) : Prop :=
  p.pending < B ∧ p.inBudget B ∧ p.charge B ≤ 5*f.leaves ∧
    (∀ i, p.uses i ≤ 2*occ f i) ∧ ∀ x, p.eval x = f.eval x

private theorem leaf_spec {B : Nat} (large : 1 < B) (f : Formula w) (leaf : f.leaves = 1) :
    Spec B f (.raw f) := by
  exact ⟨by simpa [pending,leaf] using large, by simp [inBudget,finish,BlockTree.blocks,leaf]; omega,
    Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => rfl⟩

private theorem merge_spec {B : Nat} (positive : 0 < B) (b : Bool) {f g : Formula w}
    (lc : ∃ p, Spec B f p) (rc : ∃ q, Spec B g q) : ∃ z, Spec B (joinF b f g) z := by
  obtain ⟨p,ps,pb,pc,pu,pe⟩ := lc
  obtain ⟨q,qs,qb,qc,qu,qe⟩ := rc
  obtain ⟨z,zs,zb,zc,zu,ze⟩ := flush positive (combine b p q) (combine_budget positive b p q ps qs pb qb)
  refine ⟨z,zs,zb,?_,?_,?_⟩
  · have cost := combine_charge b p q B
    rw [join_size,Nat.mul_add]
    omega
  · intro i
    have bound := Nat.le_trans (zu i) (combine_uses b p q i)
    rw [join_occ,Nat.mul_add]
    exact Nat.le_trans bound (Nat.add_le_add (pu i) (qu i))
  · intro x
    rw [ze,combine_eval,pe,qe,join_eval]

private theorem exists_spec {B : Nat} (large : 1 < B) (f : Formula w) : ∃ p, Spec B f p := by
  induction f with
  | literal i b => exact ⟨_,leaf_spec large _ rfl⟩
  | constant b => exact ⟨_,leaf_spec large _ rfl⟩
  | conj f g l r => exact merge_spec (by omega) true l r
  | disj f g l r => exact merge_spec (by omega) false l r

private theorem final_charge (B : Nat) (p : Partial w) :
    B*p.finish.blocks.length ≤ p.charge B+B := by
  cases p <;> simp [finish,BlockTree.blocks,charge,Nat.mul_add] <;> omega

end Partial

/-- A finite form of the small-block decomposition (Tal, Claim 6.2;
Hatami–Hoza–Tal–Tell, Lemma 5.3). The read-once outer tree represents
the original formula, uses at most 18s/ℓ blocks of at most ℓ leaves, and
duplicates each original variable occurrence at most twice in aggregate. -/
theorem exists_decomposition {w s ℓ : Nat} (f : Formula w) (cap : f.leaves ≤ s)
    (floor : 4 ≤ ℓ) (room : ℓ ≤ s) :
    ∃ T : BlockTree w, (∀ x, (T.subst id).eval x = f.eval x) ∧
      (∀ g ∈ T.blocks, g.leaves ≤ ℓ) ∧ ℓ*T.blocks.length ≤ 18*s ∧
      ∀ i, (T.blocks.map (fun g => g.readRows.count i)).sum ≤ 2*(f.readRows.count i) := by
  let B := ℓ/2
  have large : 1 < B := by dsimp [B]; omega
  obtain ⟨p,_,bounds,cost,uses,faithful⟩ := Partial.exists_spec large f
  refine ⟨p.finish, fun x => (p.finish_eval x).trans (faithful x), ?_, ?_, ?_⟩
  · intro g hg
    have hb := bounds g hg
    dsimp [B] at hb
    omega
  · have hb := Partial.final_charge B p
    have bcap : B ≤ s := by dsimp [B]; omega
    have eps : ℓ ≤ 3*B := by dsimp [B]; omega
    calc
      ℓ*p.finish.blocks.length ≤ (3*B)*p.finish.blocks.length := Nat.mul_le_mul_right _ eps
      _ = 3*(B*p.finish.blocks.length) := Nat.mul_assoc ..
      _ ≤ 18*s := by omega
  · intro i
    change (p.finish.blocks.map (fun f => occ f i)).sum ≤ 2*occ f i
    rw [← BlockTree.total_eq_sum]
    exact Nat.le_trans (p.finish_uses i) (uses i)

end PnpResearch.FormulaBlocks
