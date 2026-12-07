import PnpResearch.GroupForestAudit
import PnpResearch.PinMatchingAudit
import PnpResearch.CircuitCount

namespace PnpResearch.BinaryBasisCatalog

/-- The inner evaluator can also use all sixteen binary truth tables.
One selected output and each stored gate are counted as in the outer DAG.
Constant gates may ignore their parent values whenever the width is positive. -/
def Fits (f : BoolFunction n) (t : Nat) : Prop :=
  ∃ d : CutSchedule n, PinMatchingAudit.gates d ≤ t ∧ ∀ x, (d.observe x).2 = [f x]

private def pairs (xs : List α) (ys : List β) (f : α → β → γ) := xs.flatMap fun x => ys.map (f x)

private theorem pairs_len (xs : List α) (ys : List β) (f : α → β → γ) :
    (pairs xs ys f).length = xs.length*ys.length := by
  induction xs <;> simp_all [pairs,Nat.add_mul,Nat.add_comm]

private theorem pair_mem (xs : List α) (ys : List β) (f : α → β → γ) (a : α) (ha : a ∈ xs) (b : β) (hb : b ∈ ys) :
    f a b ∈ pairs xs ys f := List.mem_flatMap_of_mem ha (List.mem_map_of_mem hb)

private def bits := [false,true]

private def tables := pairs bits bits (fun a b => fun x : Bool => if x then b else a)
private def basis := pairs tables tables (fun a b => fun x : Bool => if x then b else a)

private theorem table_mem (f : Bool → Bool) : f ∈ tables := by
  have bit (v : Bool) : v ∈ bits := by cases v <;> decide
  have h := pair_mem bits bits (fun a b => fun x : Bool => if x then b else a) (f false) (bit _) (f true) (bit _)
  exact (show (fun x => if x then f true else f false) = f from funext (fun x => by cases x <;> rfl)) ▸ h

private theorem basis_mem (f : Bool → Bool → Bool) : f ∈ basis := by
  have h := pair_mem tables tables (fun a b => fun x : Bool => if x then b else a)
    (f false) (table_mem _) (f true) (table_mem _)
  exact (show (fun x => if x then f true else f false) = f from funext (fun x => by cases x <;> rfl)) ▸ h

private def wires (n : Nat) := pairs (List.finRange n) (List.finRange n) Prod.mk

private def heads (n : Nat) := pairs basis (wires n) (fun f p (x : Assignment n) => f (x p.1) (x p.2))

private theorem head_mem (f : Bool → Bool → Bool) (l r : Fin n) :
    (fun x : Assignment n => f (x l) (x r)) ∈ heads n :=
  pair_mem basis (wires n) _ f (basis_mem f) (l,r) (pair_mem _ _ _ l (List.mem_finRange _) r (List.mem_finRange _))

/-- All outputs of programs with at most t full-binary gates, allowing
repeated sources and arbitrary later reads of each stored gate. -/
def catalog (n : Nat) : Nat → List (BoolFunction n)
  | 0 => (List.finRange n).map (fun i x => x i)
  | t+1 => (List.finRange n).map (fun i x => x i) ++
    pairs (heads n) (catalog (n+1) t) (fun head tail x => tail (extend (head x) x))

private theorem outputs_one (d : CutSchedule n) (x : Assignment n) :
    (d.observe x).2.length = GroupForest.selectors d := by
  induction d with
  | outputs => simp [CutSchedule.observe,GroupForest.selectors]
  | gate op l r cut rest ih => cases cut <;> exact ih _

theorem covers {f : BoolFunction n} (h : Fits f t) : f ∈ catalog n t := by
  obtain ⟨d,cost,evaluate⟩ := h
  have one : GroupForest.selectors d = 1 := by
    have h := outputs_one d (fun _ => false)
    rw [evaluate] at h
    exact h.symm
  have obs {m : Nat} (d : CutSchedule m) (one : GroupForest.selectors d = 1) (x : Assignment m) :
      (d.observe x).2 = [(d.observe x).2.headD false] := by
    obtain ⟨b,h⟩ := List.length_eq_one_iff.mp ((outputs_one d x).trans one)
    simp [h]
  induction t generalizing n with
  | zero =>
    cases d with
    | outputs ls =>
      obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp one
      apply List.mem_map.mpr
      exact ⟨i,List.mem_finRange _,funext (fun x => by simpa [CutSchedule.observe] using evaluate x)⟩
    | gate => simp [PinMatchingAudit.gates] at cost
  | succ t ih =>
    cases d with
    | outputs ls =>
      obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp one
      exact List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange _,
        funext (fun x => by simpa [CutSchedule.observe] using evaluate x)⟩)
    | gate op l r cut rest =>
      let tail (y : Assignment (_+1)) := (rest.observe y).2.headD false
      have ht := ih (f := tail) rest (by simpa [PinMatchingAudit.gates] using cost)
        (obs rest one) one
      have mem := pair_mem _ _ (fun head tail x => tail (extend (head x) x)) _ (head_mem op l r) _ ht
      have eq : (fun x => tail (extend (op (x l) (x r)) x)) = f := by
        funext x
        have e := evaluate x
        cases cut <;> simpa [CutSchedule.observe,tail] using congrArg (List.headD · false) e
      exact List.mem_append_right _ (eq ▸ mem)

private theorem cover_size (n t w : Nat) (large : n+t+2 ≤ w) :
    (catalog n t).length ≤ w*(16*w^2)^t := by
  induction t generalizing n with
  | zero => simpa [catalog] using (show n ≤ w by omega)
  | succ t ih =>
    let K := 16*w^2
    have nsmall : n+1 ≤ w := by omega
    have sq := Nat.mul_le_mul nsmall nsmall
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at sq
    have hsize : (heads n).length+1 ≤ K := by
      change (heads n).length+1 ≤ 16*w^2
      simp only [heads,wires,pairs_len,List.length_finRange,show basis.length = 16 by decide,Nat.pow_two]
      omega
    have sub := ih (n+1) (by omega)
    have pos : 0<K := by dsimp [K]; exact Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
    have first : n ≤ w*K^t := Nat.le_trans (by omega : n≤w)
      (by simpa using Nat.mul_le_mul_left w (Nat.pow_pos pos : 1≤K^t))
    simp only [catalog,List.length_append,List.length_map,List.length_finRange,pairs_len]
    calc
      _ ≤ w*K^t+(heads n).length*(w*K^t) := Nat.add_le_add first (Nat.mul_le_mul_left _ sub)
      _ = ((heads n).length+1)*(w*K^t) := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
      _ ≤ K*(w*K^t) := Nat.mul_le_mul_right _ hsize
      _ = _ := by change _ = w*K^(t+1); rw [Nat.pow_succ]; ac_rfl

theorem size_bound (n t : Nat) : (catalog n t).length ≤ circuitCountBound n t := by
  have h := cover_size n t (n+t+2) (Nat.le_refl _)
  have first := Nat.mul_le_mul_right (n+t+2) (show 1≤t+1 by omega)
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (by simpa using first))

end PnpResearch.BinaryBasisCatalog
