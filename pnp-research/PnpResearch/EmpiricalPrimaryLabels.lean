import PnpResearch.AffinePrimaryLabels
import PnpResearch.EmpiricalThinning

namespace PnpResearch.EmpiricalPrimaryLabels

open AffinePrimaryLabels
open scoped Classical

private theorem relative_cap (c pop hits samples pow den : Nat) (pos : 0 < pop)
    (law : hits*pow=pop)
    (upper : (den:Int)*((pop:Int)*c-(samples:Int)*hits) ≤ (samples:Int)*pop) :
    c*pow*den ≤ samples*(den+pow) := by
  have hp : (hits:Int)*pow = pop := by exact_mod_cast law
  have a := Int.mul_le_mul_of_nonneg_right upper (Int.natCast_nonneg pow)
  have b : (pop:Int)*(c*pow*den) ≤ (pop:Int)*(samples*(den+pow)) := calc
    _ = (den:Int)*(pop*c-samples*hits)*pow+samples*den*(hits*pow) := by grind
    _ ≤ samples*pop*pow+samples*den*(hits*pow) := Int.add_le_add_right a _
    _ = _ := by rw [hp]; grind
  exact Nat.le_of_mul_le_mul_left (show pop*(c*pow*den) ≤ pop*(samples*(den+pow)) by exact_mod_cast b) pos

/-- The same empirical raw-base list works on every subset of surviving
row names and every set of at most six selected physical labels.
The additive cylinder error 1/den incurs a relative factor 1+4096/den. -/
theorem physical_frequency (n den : Nat) (positive : 0<den)
    (bases : List (Assignment (2^n)))
    (close : ∀ pins : List (Fin (2^n) × Bool), pins.length ≤ 16 →
      EmpiricalThinning.Close 1 den (HereditarySampler.bits n) bases (matchesPins pins))
    (embed : Fin N → Fin (2^n)) (inject : Function.Injective embed)
    (d : CutSchedule N) (ls : List (Fin (AffineFrontExtraction.interface d).length))
    (nd : ls.Nodup) (sub : ls ⊆ primaries d) (six : ls.length ≤ 6) (target : Assignment ls.length) :
    bases.countP (fun x => decide (view (labels d) ls (fun i => x (embed i)) = target)) *
      2^ls.length * den ≤ bases.length*(den+4096) := by
  classical
  let fromRaw (x : Assignment (2^n)) : Assignment N := fun i => x (embed i)
  let pop := HereditarySampler.bits n
  have freq (rs : List (Fin N)) (distinct : rs.Nodup) (small : rs.length≤12) (y : Assignment rs.length) :
      ((bases.map fromRaw).map (restrict rs)).count y * 2^rs.length * den ≤
      (bases.map fromRaw).length*(den+4096) := by
    let pins := List.ofFn (fun j : Fin rs.length => (embed rs[j], y j))
    have plen : pins.length = rs.length := List.length_ofFn
    have num := close pins (by omega)
    have names : pins.map Prod.fst = rs.map embed := by
      apply List.ext_getElem (by simp [pins])
      intro j hp hr
      simp [pins]
    have disj : (rs.map embed).Nodup :=
      List.Pairwise.map embed (fun a b ne h => ne (inject h)) distinct
    have law := HereditarySampler.base_law n pins (names ▸ disj) (by omega)
    have same (x : Assignment (2^n)) :
        matchesPins pins x = decide (restrict rs (fromRaw x) = y) := by
      apply Bool.eq_iff_iff.mpr
      simp [matchesPins,pins,fromRaw]
      exact ⟨fun h => funext h,fun h i => congrFun h i⟩
    have counts : ((bases.map fromRaw).map (restrict rs)).count y = bases.countP (matchesPins pins) := by
      rw [List.count_eq_countP]
      simp only [List.countP_map,Function.comp_def]
      apply List.countP_congr
      intro x _
      rw [same]
      simp [beq_iff_eq]
    rw [counts,List.length_map]
    have cap := relative_cap (bases.countP (matchesPins pins)) pop.length
      (pop.countP (matchesPins pins)) bases.length (2^rs.length) den
      (HereditarySampler.nonempty n 0).1 (by simpa [plen,pop] using law) (by
        simpa [EmpiricalThinning.discrepancy,pop] using num.1)
    have bound : 2^rs.length ≤ 4096 := Nat.pow_le_pow_right (by decide) small
    exact Nat.le_trans cap (Nat.mul_le_mul_left _ (by omega))
  have out := six_label_frequency (labels d) ls nd sub six (bases.map fromRaw) den (den+4096)
    positive freq target
  simpa [List.countP_map,Function.comp_def,fromRaw] using out

/-- One priced empirical base works for all physical circuits and all
surviving label sets at the given address length and tolerance. -/
theorem library (n den : Nat) (hn : 0<n) (hd : 0<den)
    (budget : EmpiricalThinning.threshold 96 den ≤ n) :
    ∃ bases : List (Assignment (2^n)), bases ⊆ HereditarySampler.bits n ∧
      0<bases.length ∧ bases.length≤n^2 ∧
      ∀ N (embed : Fin N → Fin (2^n)), Function.Injective embed →
      ∀ (d : CutSchedule N) (ls : List (Fin (AffineFrontExtraction.interface d).length)),
      ls.Nodup → ls ⊆ primaries d → ls.length≤6 → ∀ target : Assignment ls.length,
      bases.countP (fun x => decide (view (labels d) ls (fun i => x (embed i)) = target)) *
        2^ls.length * den ≤ bases.length*(den+4096) := by
  obtain ⟨bases,_,included,_,pos,len,_,_,close,_⟩ :=
    EmpiricalThinning.hereditary_libraries n 0 hn den hd budget
  exact ⟨bases,included,pos,len,fun _ embed inj d ls nd sub six target =>
    physical_frequency n den hd bases close embed inj d ls nd sub six target⟩

end PnpResearch.EmpiricalPrimaryLabels
