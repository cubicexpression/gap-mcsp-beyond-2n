import PnpResearch.Circuits

namespace PnpResearch

/-- A topological full-binary-basis circuit with an explicit set of cut
gates and any number of final selectors. A cut gate may have any fan-out.
Choosing the shared gates makes the regions between cuts principal pieces. -/
inductive CutSchedule : Nat → Type where
  | outputs {n : Nat} (wires : List (Fin n)) : CutSchedule n
  | gate {n : Nat} (op : Bool → Bool → Bool) (left right : Fin n) (cut : Bool)
      (rest : CutSchedule (n + 1)) : CutSchedule n

namespace CutSchedule

/-- Actual cut-gate bits and then final selected bits, in the two lists. -/
def observe {n : Nat} (D : CutSchedule n) (x : Assignment n) : List Bool × List Bool :=
  match D with
  | .outputs wires => ([], wires.map x)
  | .gate op l r cut rest =>
    let b := op (x l) (x r)
    let tail := rest.observe (extend b x)
    if cut then (b :: tail.1, tail.2) else tail

/-- At a cut, both environments continue with the *actual* cut value.
The predictor therefore uses baseline raw bits and the actual earlier cuts. -/
def innovations {n : Nat} (D : CutSchedule n) (x baseline : Assignment n) : List Bool :=
  match D with
  | .outputs wires => wires.map fun i => x i ^^ baseline i
  | .gate op l r cut rest =>
    let b := op (x l) (x r)
    let p := op (baseline l) (baseline r)
    if cut then (b ^^ p) :: rest.innovations (extend b x) (extend b baseline)
    else rest.innovations (extend b x) (extend p baseline)

private def decodeOutputs {n : Nat} (pred : Assignment n) :
    List (Fin n) → List Bool → Option (List Bool)
  | [], [] => some []
  | i :: is, e :: es => (decodeOutputs pred is es).map (List.cons (e ^^ pred i))
  | _, _ => none

/-- Recover both lists from the baseline and the correction bits alone.
Wrong-length words are rejected. -/
def decode {n : Nat} (D : CutSchedule n) (baseline : Assignment n) (word : List Bool) :
    Option (List Bool × List Bool) :=
  match D with
  | .outputs wires => (decodeOutputs baseline wires word).map fun out => ([], out)
  | .gate op l r cut rest =>
    let p := op (baseline l) (baseline r)
    if cut then
      match word with
      | [] => none
      | e :: es =>
        let b := e ^^ p
        (rest.decode (extend b baseline) es).map fun tail => (b :: tail.1, tail.2)
    else rest.decode (extend p baseline) word

private theorem decodeOutputs_map {n : Nat} (baseline x : Assignment n) (wires : List (Fin n)) :
    decodeOutputs baseline wires (wires.map fun i => x i ^^ baseline i) = some (wires.map x) := by
  induction wires with
  | nil => rfl
  | cons i is ih => simp [decodeOutputs, ih]

theorem decode_innovations {n : Nat} (D : CutSchedule n) (x baseline : Assignment n) :
    D.decode baseline (D.innovations x baseline) = some (D.observe x) := by
  induction D with
  | outputs wires => simp [decode, innovations, observe, decodeOutputs_map]
  | gate op l r cut rest ih =>
    cases cut <;> simp [decode, innovations, observe, ih]

/-- Any family distinguished by the final output vector is distinguished by
the correction word with one fixed baseline. -/
theorem innovations_injective {n : Nat} (D : CutSchedule n) (baseline : Assignment n)
    {ι : Type} (family : ι → Assignment n)
    (distinguishes : Function.Injective fun a => (D.observe (family a)).2) :
    Function.Injective fun a => D.innovations (family a) baseline := by
  intro a b h
  have obs := congrArg (D.decode baseline) h
  rw [D.decode_innovations, D.decode_innovations] at obs
  exact distinguishes (congrArg Prod.snd (Option.some.inj obs))

/-- Mark a root exactly when an edited raw has a syntactic occurrence in
its piece. A cut makes its wire a history input to all later pieces. -/
def editMask {n : Nat} (D : CutSchedule n) (edited : Assignment n) : List Bool :=
  match D with
  | .outputs wires => wires.map edited
  | .gate _ l r cut rest =>
    let hit := edited l || edited r
    if cut then hit :: rest.editMask (extend false edited)
    else rest.editMask (extend hit edited)

private theorem extend_agreement {n : Nat} {x baseline edited : Assignment n}
    (agree : ∀ i, edited i = false → x i = baseline i) {hit value pred : Bool}
    (head : hit = false → value = pred) :
    ∀ i, extend hit edited i = false → extend value x i = extend pred baseline i :=
  Fin.cases head (fun i => agree i)

private theorem output_mask {n : Nat} (wires : List (Fin n)) (x baseline edited : Assignment n)
    (agree : ∀ i, edited i = false → x i = baseline i) :
    ∀ j : Nat, (wires.map fun i => x i ^^ baseline i)[j]? = some true →
      (wires.map edited)[j]? = some true := by
  induction wires with
  | nil => simp
  | cons i is ih =>
    intro j
    cases j with
    | zero =>
      cases h : edited i
      · simp [h, agree i h]
      · simp [h]
    | succ j => simpa using ih j

theorem innovation_requires_edit {n : Nat} (D : CutSchedule n) (x baseline edited : Assignment n)
    (agree : ∀ i, edited i = false → x i = baseline i) (j : Nat) :
    (D.innovations x baseline)[j]? = some true → (D.editMask edited)[j]? = some true := by
  induction D generalizing j with
  | outputs wires => exact output_mask wires x baseline edited agree j
  | gate op l r cut rest ih =>
    have gateAgree (h : (edited l || edited r) = false) :
        op (x l) (x r) = op (baseline l) (baseline r) := by
      obtain ⟨hl, hr⟩ := Bool.or_eq_false_iff.mp h
      rw [agree l hl, agree r hr]
    cases cut with
    | false => exact ih _ _ _ (extend_agreement agree gateAgree) j
    | true =>
      cases j with
      | zero =>
        cases h : edited l || edited r
        · simp [innovations, editMask, h, gateAgree h]
        · simp [innovations, editMask, h]
      | succ j =>
        simpa only [innovations, editMask, ite_true, List.getElem?_cons_succ] using
          ih _ _ _ (extend_agreement agree (fun _ => rfl)) j

/-- Number of cut-gate bits plus final selectors, counting repeated selectors. -/
def rootCount {n : Nat} (D : CutSchedule n) : Nat :=
  match D with
  | .outputs wires => wires.length
  | .gate _ _ _ cut rest => if cut then rest.rootCount + 1 else rest.rootCount

theorem innovations_length {n : Nat} (D : CutSchedule n) (x baseline : Assignment n) :
    (D.innovations x baseline).length = D.rootCount := by
  induction D with
  | outputs wires => simp [innovations, rootCount]
  | gate op l r cut rest ih => cases cut <;> simp [innovations, rootCount, ih]

private theorem weight_le_of_support (bits mask : List Bool)
    (h : ∀ j : Nat, bits[j]? = some true → mask[j]? = some true) :
    bits.count true ≤ mask.count true := by
  induction bits generalizing mask with
  | nil => simp
  | cons b bs ih =>
    have tail := ih mask.tail (fun j => by simpa using h (j+1))
    have head := h 0
    cases mask with
    | nil => cases b <;> simp_all
    | cons m ms => cases b <;> cases m <;> simp_all <;> omega

/-- The innovation word fits in the Hamming ball of radius equal to the
number of cut roots directly touched by the edited inputs. -/
theorem innovation_weight_le {n : Nat} (D : CutSchedule n) (x baseline edited : Assignment n)
    (agree : ∀ i, edited i = false → x i = baseline i) :
    (D.innovations x baseline).count true ≤ (D.editMask edited).count true :=
  weight_le_of_support _ _ (D.innovation_requires_edit x baseline edited agree)

end CutSchedule
end PnpResearch
