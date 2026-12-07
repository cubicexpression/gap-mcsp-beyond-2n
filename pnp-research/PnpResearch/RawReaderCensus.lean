import PnpResearch.AnchorProjectionInterface
import PnpResearch.CutTranscriptDegree
import PnpResearch.PhysicalPinSavings

namespace PnpResearch.RawReaderCensus

open PhysicalPinSavings

/-- Ignore internal cut annotations when counting a fiber of the actual
output. Every gate and operand stays at its original physical position. -/
def clearCuts : CutSchedule w → CutSchedule w
  | .outputs outs => .outputs outs
  | .gate f l r _ rest => .gate f l r false (clearCuts rest)

private theorem clear_output (s : CutSchedule w) (x : Assignment w) :
    (clearCuts s).observe x = ([],(s.observe x).2) := by
  induction s with
  | outputs => rfl
  | gate f l r cut _ ih => cases cut <;> exact ih _

def nonlinear (v : Node) := v.op false false ^^ v.op false true ^^ v.op true false ^^ v.op true true

private theorem output_budget (s : CutSchedule w) (env : Fin w → Port) :
    (clearCuts s).transcriptDegreeBudget = GroupForest.selectors s + (trace s env).countP nonlinear := by
  induction s with
  | outputs => simp [clearCuts,CutSchedule.transcriptDegreeBudget,GroupForest.selectors,trace]
  | gate f l r cut rest ih =>
    let id := PinMatchingAudit.gates rest+1
    let node : Node := ⟨id,f,env l,env r⟩
    let next : Fin (_+1) → Port := Fin.cases (Port.gate id) env
    change (clearCuts rest).transcriptDegreeBudget + 0 + CutSchedule.nonlinearCharge f =
      GroupForest.selectors rest + (node :: trace rest next).countP nonlinear
    have cost : CutSchedule.nonlinearCharge f = (nonlinear node).toNat := rfl
    rw [ih next,cost,List.countP_cons]
    cases b : nonlinear node <;> simp [Nat.add_assoc]

/-- A nonempty actual output fiber forces enough distinct nonlinear
gates. The degree and support lemmas account for arbitrary shared wires. -/
theorem nonlinear_gate_count (s : CutSchedule w) (anchor : Assignment w)
    (catalog : List (Assignment w)) (covers : ∀ x, (s.observe x).2 = (s.observe anchor).2 → x ∈ catalog)
    (env : Fin w → Port) :
    w ≤ (trace s env).countP nonlinear + GroupForest.selectors s + catalog.length.log2 := by
  obtain ⟨p,deg,eval⟩ := (clearCuts s).observe_indicator anchor
  obtain ⟨zs,nd,size,hit⟩ := p.support_lower_bound ⟨anchor,(eval anchor).mpr rfl⟩
  have sub : zs ⊆ catalog := by
    intro z hz
    have h := (eval z).mp (hit z hz)
    simp only [clear_output,Prod.mk.injEq,true_and] at h
    exact covers z h
  have n := nd.length_le_of_subset sub
  rw [size] at n
  have hlog := (Nat.le_log2 (by have := Nat.two_pow_pos (w-p.degree); omega)).mpr n
  rw [output_budget s env] at deg
  omega

private def isRaw : Port → Bool
  | .raw _ => true
  | .gate _ => false

def slots (v : Node) := (isRaw v.left).toNat + (isRaw v.right).toNat

def mixed (v : Node) := slots v == 1

def nonlinearReader (v : Node) := nonlinear v && (0 < slots v)

private theorem census (vs : List Node) :
    2*vs.countP nonlinear + (vs.map slots).sum + vs.countP mixed ≤
      2*vs.length + 2*vs.countP nonlinearReader := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    cases a : isRaw v.left <;> cases b : isRaw v.right <;> cases c : nonlinear v <;>
      simp [slots,mixed,nonlinearReader,a,b,c] at * <;> omega

/-- Finite mixed-reader budget used in the coefficient-53 estimate.
Raw slots, mixed gates, and nonlinear raw readers are obtained by
inspecting the two ports in the same circuit's trace. -/
theorem mixed_reader_bound (s : CutSchedule w) (x : Assignment w)
    (catalog : List (Assignment w)) (covers : ∀ y, (s.observe y).2 = (s.observe x).2 → y ∈ catalog) :
    let vs := trace s (fun i => .raw i.val)
    2*w + (vs.map slots).sum + vs.countP mixed ≤
      2*vs.length + 2*vs.countP nonlinearReader + 2*(GroupForest.selectors s + catalog.length.log2) := by
  have h := nonlinear_gate_count s x catalog covers (fun i => .raw i.val)
  have p := census (trace s (fun i => .raw i.val))
  omega

end PnpResearch.RawReaderCensus
