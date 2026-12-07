import PnpResearch.Circuits

namespace PnpResearch

/-- A topological schedule with `w` available wires, `p` fresh private
inputs still to consume, and `g` remaining gates. Each private raw bit is
available only at its consuming gate. The output of that gate, like every
other gate output, is available at all later steps. -/
inductive PrivateSchedule : Nat → Nat → Nat → Type where
  | output {w : Nat} (wire : Fin w) : PrivateSchedule w 0 0
  | ordinary {w p g : Nat} (op : Bool → Bool → Bool) (left right : Fin w)
      (rest : PrivateSchedule (w + 1) p g) : PrivateSchedule w p (g + 1)
  | privateGate {w p g : Nat} (op : Bool → Bool → Bool) (other : Fin w)
      (rest : PrivateSchedule (w + 1) p g) : PrivateSchedule w (p + 1) (g + 1)

namespace PrivateSchedule

private def record {g : Nat} (head : Bool) (tail : Assignment g × Bool) :
    Assignment (g + 1) × Bool := (extend head tail.1, tail.2)

/-- Physical execution returns every gate value in chronological order and
the selected output. The initial wires may include all nonprivate raw rows. -/
def run {w p g : Nat} (s : PrivateSchedule w p g) (x : Assignment w)
    (raw : Assignment p) : Assignment g × Bool :=
  match s with
  | .output i => (Fin.elim0, x i)
  | .ordinary op i j rest =>
    let b := op (x i) (x j)
    record b (rest.run (extend b x) raw)
  | .privateGate op i rest =>
    let b := op (raw 0) (x i)
    record b (rest.run (extend b x) (fun j => raw j.succ))

/-- A proposed gate trace must satisfy each ordinary equation. At a private
step the requested value must be attainable at the actual other operand.
Ordinary outputs may differ from an anchor as long as these equations hold. -/
def Feasible {w p g : Nat} (s : PrivateSchedule w p g) (x : Assignment w)
    (trace : Assignment g) (answer : Bool) : Prop :=
  match s with
  | .output i => x i = answer
  | .ordinary op i j rest =>
    op (x i) (x j) = trace 0 ∧
      rest.Feasible (extend (trace 0) x) (fun k => trace k.succ) answer
  | .privateGate op i rest =>
    (∃ b, op b (x i) = trace 0) ∧
      rest.Feasible (extend (trace 0) x) (fun k => trace k.succ) answer

private theorem record_eq_iff {g : Nat} (b : Bool) (tail : Assignment g × Bool)
    (trace : Assignment (g + 1)) (answer : Bool) :
    record b tail = (trace, answer) ↔
      b = trace 0 ∧ tail = (fun i => trace i.succ, answer) := by
  constructor
  · intro h
    have ht := congrArg Prod.fst h
    have ha : tail.2 = answer := congrArg (fun z : Assignment (g + 1) × Bool => z.2) h
    exact ⟨congrFun ht 0, Prod.ext (funext fun i => congrFun ht i.succ) ha⟩
  · rintro ⟨h, ht⟩
    rw [h, ht]
    refine Prod.ext ?_ rfl
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem feasible_iff_realized {w p g : Nat} (s : PrivateSchedule w p g) (x : Assignment w)
    (trace : Assignment g) (answer : Bool) :
    s.Feasible x trace answer ↔ ∃ raw, s.run x raw = (trace, answer) := by
  induction s with
  | output i =>
    constructor
    · intro h
      exact ⟨Fin.elim0, Prod.ext (funext fun i => Fin.elim0 i) h⟩
    · rintro ⟨_, h⟩
      exact congrArg Prod.snd h
  | ordinary op i j rest ih =>
    simp only [Feasible, run, record_eq_iff]
    constructor
    · rintro ⟨h, feasible⟩
      obtain ⟨raw, hr⟩ := (ih _ _).mp feasible
      exact ⟨raw, h, h ▸ hr⟩
    · rintro ⟨raw, h, hr⟩
      exact ⟨h, (ih _ _).mpr ⟨raw, h ▸ hr⟩⟩
  | privateGate op i rest ih =>
    simp only [Feasible, run, record_eq_iff]
    constructor
    · rintro ⟨⟨b, h⟩, feasible⟩
      obtain ⟨raw, hr⟩ := (ih _ _).mp feasible
      exact ⟨extend b raw, h, h ▸ hr⟩
    · rintro ⟨raw, h, hr⟩
      exact ⟨⟨raw 0, h⟩, (ih _ _).mpr ⟨fun k => raw k.succ, h ▸ hr⟩⟩

/-- Including the initial wires in each physical input lets different
nonprivate raw assignments vary too. Each feasible virtual record has a
physical witness, and witnesses selected for different records are distinct. -/
theorem exists_injective_realization {w p g : Nat} (s : PrivateSchedule w p g) :
    ∃ witness : { y : Assignment w × Assignment g × Bool // s.Feasible y.1 y.2.1 y.2.2 } →
        Assignment w × Assignment p,
      (∀ y, ((witness y).1, s.run (witness y).1 (witness y).2) = y.val) ∧
      Function.Injective witness := by
  let witness := fun (y : { y : Assignment w × Assignment g × Bool //
      s.Feasible y.1 y.2.1 y.2.2 }) =>
    (y.val.1, Classical.choose ((s.feasible_iff_realized _ _ _).mp y.property))
  have recover (y) : ((witness y).1, s.run (witness y).1 (witness y).2) = y.val :=
    Prod.ext rfl (Classical.choose_spec ((s.feasible_iff_realized _ _ _).mp y.property))
  refine ⟨witness, recover, ?_⟩
  intro y z h
  apply Subtype.ext
  rw [← recover y, ← recover z, h]

end PrivateSchedule

/-- The anchor is the only input producing its observed value. -/
def SingletonFiberAt (f : α → β) (anchor : α) : Prop :=
  ∀ x, f x = f anchor → x = anchor

private theorem attains_both_of_singleton {f : α → Bool} {a other : α}
    (unique : SingletonFiberAt f a) (different : other ≠ a) (bit : Bool) :
    ∃ x, f x = bit := by
  by_cases h : f a = bit
  · exact ⟨a, h⟩
  · have distinct : f other ≠ f a := fun eq => different (unique _ eq)
    refine ⟨other, ?_⟩
    cases h₁ : f other <;> cases h₂ : f a <;> cases bit <;> simp_all

/-- At a branch joining disjoint nonempty sets of private bits, a singleton
fiber forces each child and the operand pair of the binary gate individually. -/
theorem singleton_fiber_at_merge (left : α → Bool) (right : β → Bool)
    (op : Bool → Bool → Bool) (a otherA : α) (b otherB : β)
    (ha : otherA ≠ a) (hb : otherB ≠ b) :
    SingletonFiberAt (fun p : α × β => op (left p.1) (right p.2)) (a, b) ↔
      SingletonFiberAt left a ∧ SingletonFiberAt right b ∧
      SingletonFiberAt (fun p : Bool × Bool => op p.1 p.2) (left a, right b) := by
  constructor
  · intro root
    have hl : SingletonFiberAt left a := fun x eq =>
      congrArg Prod.fst (root (x,b) (congrArg (fun u => op u (right b)) eq))
    have hr : SingletonFiberAt right b := fun y eq =>
      congrArg Prod.snd (root (a,y) (congrArg (op (left a)) eq))
    refine ⟨hl, hr, ?_⟩
    rintro ⟨u,v⟩ eq
    obtain ⟨x,rfl⟩ := attains_both_of_singleton hl ha u
    obtain ⟨y,rfl⟩ := attains_both_of_singleton hr hb v
    exact congrArg (fun p : α × β => (left p.1, right p.2)) (root (x,y) eq)
  · rintro ⟨hl,hr,gate⟩ ⟨x,y⟩ eq
    have pair := gate (left x, right y) eq
    exact Prod.ext (hl x (congrArg Prod.fst pair)) (hr y (congrArg Prod.snd pair))

/-- Combine the three private-tree counts, retaining each additive error
explicitly. The structural counts are the hypotheses of this lemma. -/
theorem private_tree_gate_count {width gates leaves pieces e₁ e₂ e₃ : Nat}
    (cuts : 7*width + 2*leaves ≤ 4*gates + e₁)
    (groups : 2*width + pieces ≤ gates + leaves + e₂)
    (projection : 11*width + leaves ≤ 6*gates + 18*pieces + e₃) :
    213*width ≤ 116*gates + 17*e₁ + 36*e₂ + 2*e₃ := by
  omega

/-- Combine the private-tree and rare-input deletions. Outgoing ports are
counted with multiplicity. A surviving reader can account for two ports.
Doubling keeps the half-port charge and every finite error integral. -/
theorem sparse_exit_gate_count
    {raws pieces designated branches leafGates promoted leafPorts finalGates readers ports
      before after leafLoss finalLoss missingPorts omittedPorts deletionLoss : Nat}
    (branchCount : raws ≤ branches + pieces)
    (leafCount : raws + leafPorts ≤ leafGates + leafLoss)
    (finalCount : pieces ≤ finalGates + designated + finalLoss)
    (outgoing : 2*designated ≤ ports + missingPorts)
    (incoming : ports ≤ 2*readers + promoted + leafPorts + omittedPorts)
    (deletions : after + branches + leafGates + promoted + finalGates + readers
      ≤ before + deletionLoss) :
    2*after + 4*raws + promoted + leafPorts ≤
      2*before + 2*leafLoss + 2*finalLoss + missingPorts + omittedPorts + 2*deletionLoss := by
  omega

end PnpResearch
