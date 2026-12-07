import PnpResearch.TwoAnchorGap

namespace PnpResearch.SignedExactMCSP

open PhysicalPinReduction (Literal)

/-- The full binary basis with free constants and signed raw, intermediate
and output sources. This is the convention in Wittcop's Section 2. -/
inductive Program : Nat → Type where
  | output (lit : Literal w) : Program w
  | gate (f : Bool → Bool → Bool) (left right : Literal w) (rest : Program (w+1)) : Program w

def Program.size : Program w → Nat
  | .output _ => 0
  | .gate _ _ _ rest => rest.size+1

def Program.eval : Program w → Assignment w → Bool
  | .output lit, x => lit.value x
  | .gate f l r rest, x => rest.eval (extend (f (l.value x) (r.value x)) x)

def Fits (f : BoolFunction n) (t : Nat) := ∃ c : Program n, c.size ≤ t ∧ c.eval = f

private def wire (fallback : Fin n) : Literal n → Fin n
  | .fixed _ => fallback
  | .wire i _ => i

private def unary : Literal n → Bool → Bool
  | .fixed b => fun _ => b
  | .wire _ sign => fun v => v ^^ sign

private theorem lit_eq (i : Fin n) (l : Literal n) (x : Assignment n) :
    unary l (x (wire i l)) = l.value x := by cases l <;> rfl

/-- Keep the exact gate count by absorbing operand signs into each truth
table. A free unary decoder implements the signed or constant selector. -/
theorem compile (p : Program w) (i : Fin w) :
    ∃ d : CutSchedule w, ∃ out : Bool → Bool, GroupForest.selectors d = 1 ∧
      PinMatchingAudit.gates d = p.size ∧ ∀ x, out ((d.observe x).2.headD false) = p.eval x := by
  induction p with
  | output l => exact ⟨.outputs [wire i l],unary l,rfl,rfl,lit_eq i l⟩
  | gate op l r rest ih =>
    obtain ⟨d,post,one,sz,eq⟩ := ih 0
    refine ⟨.gate (fun a b => op (unary l a) (unary r b)) (wire i l) (wire i r) false d,
      post,one,congrArg (·+1) sz,fun x => ?_⟩
    simpa [CutSchedule.observe,Program.eval,lit_eq] using eq (extend (op (l.value x) (r.value x)) x)

private theorem pay_output (d : CutSchedule w) (one : GroupForest.selectors d = 1) (post : Bool → Bool) :
    ∃ c : CutSchedule w, PinMatchingAudit.gates c = PinMatchingAudit.gates d + 1 ∧
      ∀ x, (c.observe x).2 = [post ((d.observe x).2.headD false)] := by
  induction d with
  | outputs ls =>
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp one
    exact ⟨.gate (fun v _ => post v) i i false (.outputs [0]),rfl,fun _ => rfl⟩
  | gate f l r cut rest ih =>
    obtain ⟨c,sz,eq⟩ := ih one
    exact ⟨.gate f l r cut c,congrArg (·+1) sz,fun x => by cases cut <;> exact eq _⟩

theorem inner_cover {f : BoolFunction n} (h : Fits f t) (positive : 0<n) :
    BinaryBasisCatalog.Fits f (t+1) := by
  obtain ⟨p,sz,rfl⟩ := h
  obtain ⟨d,out,one,cost,eval⟩ := compile p ⟨0,positive⟩
  obtain ⟨c,count,yes⟩ := pay_output d one out
  exact ⟨c,by omega,fun x => (yes x).trans (congrArg List.singleton (eval x))⟩

/-- A finite estimate on exact MCSP with free signed sources on both
levels. The extra gate in the counting catalog pays an inner output sign.
The outer circuit is charged exactly once for each of its physical gates. -/
theorem exact_bound (n t : Nat) (positive : 0<n) (p : Program (2^n))
    (correct : ∀ x, p.eval x = true ↔ Fits (decodeTruthTable x) t) :
    let D := 2*(2^n)-p.size
    D*D ≤ 100*(2^n)*((circuitCountBound n (t+1)).log2+1) := by
  obtain ⟨d,out,one,sz,eq⟩ := compile p ⟨0,Nat.two_pow_pos _⟩
  let accept (bs : List Bool) := out (bs.headD false) = true
  let bit (i : Fin 2) := decide (i=1)
  let base (i : Fin 2) := encodeTruthTable (fun _ : Assignment n => bit i)
  let cat := (BinaryBasisCatalog.catalog n (t+1)).map encodeTruthTable
  have anchors i : accept (d.observe (base i)).2 := by
    change out _ = true
    rw [eq,correct,show decodeTruthTable (base i) = (fun _ => bit i) from decode_encode_truthTable _]
    exact ⟨.output (.fixed (bit i)),Nat.zero_le _,rfl⟩
  have cover x (yes : accept (d.observe x).2) : x ∈ cat :=
    List.mem_map.mpr ⟨decodeTruthTable x,BinaryBasisCatalog.covers
      (inner_cover ((correct x).mp ((eq x).symm.trans yes)) positive),encode_decode_truthTable _⟩
  have limit := BinaryBasisCatalog.size_bound n (t+1)
  have logCap : cat.length.log2 ≤ (circuitCountBound n (t+1)).log2 := by
    rw [show cat.length = (BinaryBasisCatalog.catalog n (t+1)).length from List.length_map _]
    by_cases zero : (BinaryBasisCatalog.catalog n (t+1)).length = 0
    · simp [zero]
    · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le zero) limit)
  simpa only [sz] using AnchorProjection.two_anchor_finite d one accept base (fun _ => rfl) anchors cat cover logCap

/-- Explicit leading coefficient two at the middle threshold t=n. -/
theorem exact_n_eventually (q : Nat) :
    ∃ cutoff, ∀ n ≥ cutoff, ∀ p : Program (2^n),
      (∀ x, p.eval x = true ↔ Fits (decodeTruthTable x) n) → (2*(2^n)-p.size)*q ≤ 2^n := by
  obtain ⟨cut,estimate⟩ := AnchorProjection.eventual_deficit 2 q (by decide)
  refine ⟨max cut 16,fun n hn p solves => ?_⟩
  have large : 16≤n := Nat.le_trans (Nat.le_max_right _ _) hn
  have simple := eight_blocks (n/2) (by omega)
  have enough : n+1 ≤ 2^(n-n/2) := Nat.le_trans (by omega : n+1 ≤ 2^(n/2))
    (Nat.pow_le_pow_right (by decide) (by omega))
  exact estimate n (Nat.le_trans (Nat.le_max_left _ _) hn) (n+1) enough _ (exact_bound n n (by omega) p solves)

end PnpResearch.SignedExactMCSP
