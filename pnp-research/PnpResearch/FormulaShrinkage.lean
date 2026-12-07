import PnpResearch.RestrictionConditioning
import PnpResearch.RestrictionFiller
import PnpResearch.RestrictionRegular

namespace PnpResearch

open RestrictionIteration

/-- Exact probabilities for distinct row symbols at star density 1 / 2^h.
Every fixed symbol also specifies a fair bit. -/
def DyadicCylinderLaw {w : Nat} (h k : Nat) (rs : List (RowRestriction w)) : Prop :=
  ∀ pins : List (Fin w × Option Bool), (pins.map Prod.fst).Nodup → pins.length ≤ k →
    let fixed := pins.countP (fun p => p.2.isSome)
    RestrictionConditioning.mass rs pins * (2^h)^pins.length * 2^fixed =
      rs.length * (2^h-1)^fixed

/-- Integer, dyadic specialization of Hatami–Hoza–Tal–Tell, Lemma 5.6.
The input has at most s leaves per formula leaf. The fair reference is the
full Boolean cube. The additive error allowance is 2^-e and 2^L bounds
s times 2^e. The two constants account for arithmetic and basis conventions.
This is an explicit external proposition, not a new axiom. -/
def LowErrorFormulaShrinkage : Prop :=
  ∃ A B : Nat, 0 < A ∧ 0 < B ∧
    ∀ (w h e L s k : Nat), 0 < w → 0 < h → 0 < e → (2^h)^2 ≤ s →
    s * 2^e ≤ 2^L → ∀ T : RestrictionTree w, T.maxLeaves ≤ s →
    T.depth + B*(2^h)^6*L ≤ k →
    ∀ rs : List (RowRestriction w), 0 < rs.length → DyadicCylinderLaw h k rs →
    ∃ shrink : RowRestriction w → RestrictionTree w,
      (∀ r ∈ rs, (shrink r).depth ≤ T.depth + B*(2^h)^6*L ∧
        (shrink r).maxLeaves * (2^h)^2 ≤ A*s ∧
        ∀ x v, (shrink r).eval x = some v → T.eval (fillRound r x) = some v) ∧
      (rs.map (fun r => failures (uniformFillings w) (shrink r))).sum * 2^e ≤
        rs.length * (failures (uniformFillings w) T * 2^e + (uniformFillings w).length)

end PnpResearch
