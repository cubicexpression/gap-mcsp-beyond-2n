import Std

namespace PnpResearch.HereditaryMenu

variable {ι : Type u}

/-- The first mask specifying a row wins. All masks refer to original row
labels, even after a circuit has forgotten or pinned some rows. -/
def overlay (masks : List (ι → Option Bool)) (base : ι → Bool) (i : ι) : Bool :=
  (masks.findSome? (fun mask => mask i)).getD (base i)

def InMenu (library : List (ι → Option Bool)) (bases : List (ι → Bool))
    (depth : Nat) (U : ι → Prop) (word : Subtype U → Bool) : Prop :=
  ∃ base ∈ bases, ∃ masks : List (ι → Option Bool), masks ⊆ library ∧ masks.length ≤ depth ∧
    ∀ i : Subtype U, word i = overlay masks base i.val

/-- Forgetting raw rows projects onto the entire child menu. -/
theorem forget_onto {library : List (ι → Option Bool)} {bases : List (ι → Bool)}
    {depth : Nat} {U V : ι → Prop} (sub : ∀ i, V i → U i) {word : Subtype V → Bool}
    (hw : InMenu library bases depth V word) :
    ∃ parent, InMenu library bases depth U parent ∧
      ∀ i : Subtype V, parent ⟨i.val,sub i.val i.property⟩ = word i := by
  obtain ⟨base,hb,masks,hm,hd,agree⟩ := hw
  exact ⟨fun i => overlay masks base i.val, ⟨base,hb,masks,hm,hd,fun _ => rfl⟩,
    fun i => (agree i).symm⟩

def Free (U : ι → Prop) (mask : ι → Option Bool) (i : ι) : Prop :=
  U i ∧ mask i = none

/-- The parent table is uniquely specified by its child's free values
together with the actual pinned bits. -/
def fill (U : ι → Prop) (mask : ι → Option Bool)
    (word : Subtype (Free U mask) → Bool) (i : Subtype U) : Bool :=
  if h : mask i.val = none then word ⟨i.val,i.property,h⟩ else (mask i.val).getD false

theorem fill_injective (U : ι → Prop) (mask : ι → Option Bool) :
    Function.Injective (fill U mask) := by
  intro a b same
  funext i
  have h := congrFun same ⟨i.val,i.property.1⟩
  simpa [fill, i.property.2] using h

/-- Using one mask consumes exactly one available menu level. The actual
pinned child word lifts into the old witness list, also for overlapping masks. -/
theorem pin_preserves_menu {library : List (ι → Option Bool)} {bases : List (ι → Bool)}
    {depth : Nat} {U : ι → Prop} {mask : ι → Option Bool} (hm : mask ∈ library)
    {word : Subtype (Free U mask) → Bool} (hw : InMenu library bases depth (Free U mask) word) :
    InMenu library bases (depth+1) U (fill U mask word) := by
  obtain ⟨base,hb,masks,hs,hd,agree⟩ := hw
  refine ⟨base,hb,mask :: masks,?_,by simpa using hd,?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | inside
    · exact hm
    · exact hs inside
  · intro i
    cases h : mask i.val with
    | none => simpa [fill, overlay, h] using (agree ⟨i.val,i.property,h⟩)
    | some val => simp [fill, overlay, h]

/-- Iterate the two available restriction moves using a common rational
ratio decrement 1/D. Good may include the surviving list and an acceptance
bound. A step may discard unused levels. This finite iteration neither
rounds a gate count nor sums an already removed physical gate again. -/
theorem iterate_drop {Good : Nat → Nat → Nat → Prop} {D : Nat} {ceiling : Int}
    (project : ∀ k m s (r : Int), Good (k+1) m s → r ≤ ceiling →
      (D:Int)*s ≤ r*m → ∃ m' s', Good k m' s' ∧ m ≤ 2*m' ∧
        (D:Int)*s' ≤ (r-1)*m')
    {k m s : Nat} {r : Int} (start : Good k m s) (cap : r ≤ ceiling)
    (cost : (D:Int)*s ≤ r*m) :
    ∃ m' s', Good 0 m' s' ∧ m ≤ 2^k*m' ∧ (D:Int)*s' ≤ (r-k)*m' := by
  induction k generalizing m s r with
  | zero => exact ⟨m,s,start,by simp,by simpa using cost⟩
  | succ k ih =>
    obtain ⟨mid,t,good,half,drop⟩ := project k m s r start cap cost
    obtain ⟨last,u,lastGood,big,final⟩ := ih good (by omega) drop
    refine ⟨last,u,lastGood,?_,?_⟩
    · exact Nat.le_trans half (by simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm,
        Nat.mul_left_comm] using Nat.mul_le_mul_left 2 big)
    · have h : (r - ((k+1:Nat):Int)) = (r-1)-k := by omega
      simpa only [h] using final

end PnpResearch.HereditaryMenu
