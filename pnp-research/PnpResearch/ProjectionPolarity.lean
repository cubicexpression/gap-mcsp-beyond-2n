import PnpResearch.PrivateTemplateCompiler

namespace PnpResearch.PrivateProjection.Schedule

/-- Choose which value of the original selector accepts. Private checks
are conjoined after this choice and retain their original polarity. -/
def orient (bit : Bool) : Schedule w → Schedule w
  | .output i sign => .output i (sign ^^ !bit)
  | .gate op i j rest => .gate op i j (orient bit rest)
  | .block p rest => .block p (orient bit rest)

def pack (bit : Bool) (s : Schedule w) : s.Inputs → (orient bit s).Inputs :=
  match s with
  | .output .. => id
  | .gate _ _ _ rest => pack bit rest
  | .block _ rest => fun z => (z.1,pack bit rest z.2)

private theorem orient_original (bit : Bool) (s : Schedule w) (x : Assignment w) (z : s.Inputs) :
    (orient bit s).original x (pack bit s z) = (s.original x z == bit) := by
  induction s with
  | output i sign => cases h : x i <;> cases sign <;> cases bit <;> simp [orient,original,h]
  | gate op i j rest ih => exact ih _ _
  | block p rest ih => exact ih _ _

private theorem orient_single (bit : Bool) (s : Schedule w) (x : Assignment w) (z : s.Inputs) :
    s.singletonAt x z → (orient bit s).singletonAt x (pack bit s z) := by
  induction s with
  | output => exact id
  | gate _ _ _ _ ih => exact ih _ _
  | block _ _ ih => exact fun h => ⟨h.1,ih _ _ h.2⟩

private theorem orient_vary {ι : Type} (bit : Bool) (s : Schedule w) (z : ι → s.Inputs) :
    s.varyingAt z → (orient bit s).varyingAt (fun i => pack bit s (z i)) := by
  induction s with
  | output => exact id
  | gate _ _ _ _ ih => exact ih _
  | block _ _ ih => exact fun h => ⟨h.1,ih _ h.2⟩

private theorem orient_budget (bit : Bool) (s : Schedule w) (marked : Assignment w) :
    (orient bit s).budget marked = s.budget marked := by
  induction s with
  | output => rfl
  | gate _ _ _ _ ih => simp [orient,budget,ih]
  | block _ _ ih => simp [orient,budget,ih]

private theorem orient_recover (bit : Bool) (s : Schedule w) (x : Assignment w) :
    (orient bit s).recover x = pack bit s (s.recover x) := by
  induction s with
  | output => rfl
  | gate _ _ _ _ ih => exact ih _
  | block _ _ ih => exact congrArg (fun t => (_, t)) (ih _)

/-- The same physical budget works for either accepted original bit.
Every residual acceptance lifts to that particular bit. -/
theorem compiled_bit {ι : Type} (bit : Bool) (s : Schedule w) (x : ι → Assignment w)
    (raw : ι → s.Inputs) (single : ∀ i, s.singletonAt (x i) (raw i)) (vary : s.varyingAt raw)
    (lost : Nat) (inc : 2*(s.budget (fun _ => false)).constantExits ≤
      (s.budget (fun _ => false)).oldSlots + lost) :
    ∃ c : PhysicalPinReduction.Residual w, (∀ z, (c.eval z).length = 1) ∧
      (∀ i, c.eval (x i) = [s.original (x i) (raw i) == bit]) ∧
      (∀ z, c.eval z = [true] → s.original z (s.recover z) = bit) ∧
      2*c.size + 4*(s.budget (fun _ => false)).leaves ≤ 2*(s.budget (fun _ => false)).old + lost := by
  have h := PrivateTemplateCompiler.compiled_savings (orient bit s) x (fun i => pack bit s (raw i))
    (fun i => orient_single bit _ _ _ (single i)) (orient_vary bit _ _ vary) lost
    (by simpa only [orient_budget] using inc)
  obtain ⟨c,eq,anch,rec,sz⟩ := h
  refine ⟨c,fun z => by simp [eq],fun i => by simpa only [orient_original] using anch i,
    fun z pass => ?_,by simpa only [orient_budget] using sz⟩
  have h := rec z pass
  simpa only [orient_recover,orient_original,beq_iff_eq] using h

end PnpResearch.PrivateProjection.Schedule
