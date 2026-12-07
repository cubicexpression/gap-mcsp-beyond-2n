import PnpResearch.AffineFrontExtraction
import PnpResearch.AffineSampleCounts

namespace PnpResearch.AffinePrimaryLabels

open AffineFrontExtraction (Form)
open scoped Classical

private def flip (f : Form N) (z : Assignment N) := f.eval z ^^ f.eval (fun _ => false)

private theorem toggles (f : Form N) (x z : Assignment N) :
    f.eval (fun i => x i ^^ z i) = (f.eval x ^^ flip f z) := by
  cases f with
  | row j => simp [Form.eval,flip]
  | pair id l r sign =>
    cases xl : x l <;> cases zl : z l <;> cases xr : x r <;> cases zr : z r <;> cases sign <;>
      simp [Form.eval,flip,xl,zl,xr,zr]

/-- Keep a physical output ID if a raw displacement toggles its bit and
preserves every previously retained bit. For a row or pair parity this
is the edge-independence test of the graph with a fixed zero vertex. -/
private def freeAt (fs : Fin k → Form N) (i : Fin k) (bs : List (Fin k)) : Bool :=
  (List.finRange (2^N)).any fun j =>
    let z := indexAssignment N j
    flip (fs i) z && bs.all (fun b => !flip (fs b) z)

def select (fs : Fin k → Form N) : List (Fin k) → List (Fin k)
  | [] => []
  | i::is =>
    let bs := select fs is
    if freeAt fs i bs then i::bs else bs

private theorem free_iff (fs : Fin k → Form N) (i : Fin k) (bs : List (Fin k)) :
    freeAt fs i bs = true ↔ ∃ z, flip (fs i) z = true ∧ ∀ b ∈ bs, flip (fs b) z = false := by
  simp only [freeAt,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,List.all_eq_true,
    Bool.not_eq_true']
  constructor
  · rintro ⟨j,ok⟩
    exact ⟨_,ok⟩
  · rintro ⟨z,ok⟩
    exact ⟨assignmentIndex z, by simpa [indexAssignment_assignmentIndex] using ok⟩

/-- The selected actual labels independently realize every assignment, and
their values determine all the original labels, including signs and duplicates. -/
theorem select_spec (fs : Fin k → Form N) (ls : List (Fin k)) :
    (select fs ls).Sublist ls ∧
    (∀ target : Assignment k, ∃ x, ∀ i ∈ select fs ls, (fs i).eval x = target i) ∧
    (∀ x y, (∀ i ∈ select fs ls, (fs i).eval x = (fs i).eval y) →
      ∀ i ∈ ls, (fs i).eval x = (fs i).eval y) := by
  induction ls with
  | nil => exact ⟨.slnil,fun _ => ⟨fun _ => false,by simp [select]⟩,by simp⟩
  | cons i ls ih =>
    obtain ⟨sub,onto,determined⟩ := ih
    cases e : freeAt fs i (select fs ls) with
    | false =>
      simp only [select,e,Bool.false_eq_true,ite_false]
      refine ⟨sub.cons _,onto,fun x y agree j hj => ?_⟩
      rcases List.mem_cons.mp hj with eq | later
      · subst j
        apply Classical.byContradiction
        intro ne
        have cancel (f : Form N) : flip f (fun t => x t ^^ y t) = (f.eval x ^^ f.eval y) := by
          unfold flip
          rw [toggles]; unfold flip
          cases f.eval x <;> cases f.eval y <;> cases f.eval (fun _ => false) <;> rfl
        have hit : flip (fs i) (fun t => x t ^^ y t) = true := by
          rw [cancel]; cases a : (fs i).eval x <;> cases b : (fs i).eval y <;> simp_all
        have freed := (free_iff fs i (select fs ls)).mpr ⟨_,hit,
          fun b hb => by rw [cancel,agree b hb]; simp⟩
        simp [e] at freed
      · exact determined x y agree _ later
    | true =>
      simp only [select,e,ite_true]
      obtain ⟨z,flipped,fixed⟩ := (free_iff fs i _).mp e
      refine ⟨sub.cons_cons i,fun t => ?_,fun x y agree j hj => ?_⟩
      · obtain ⟨x,ok⟩ := onto t
        by_cases same : (fs i).eval x = t i
        · exact ⟨x,fun j hj => (List.mem_cons.mp hj).elim (fun e => e ▸ same) (ok j)⟩
        · refine ⟨fun j => x j ^^ z j,fun j hj => ?_⟩
          rw [toggles]
          rcases List.mem_cons.mp hj with eq | later
          · subst j; rw [flipped]; cases a : (fs i).eval x <;> cases b : t i <;> simp_all
          · rw [fixed j later,ok j later]; simp
      · rcases List.mem_cons.mp hj with eq | later
        · subst j; exact agree i (.head _)
        · exact determined x y (fun a h => agree a (.tail _ h)) j later

/-- Surjectivity of the affine map forces the column rank in the existing
finite GF(2) library to equal its number of outputs. -/
theorem rank_of_surjective (col : Fin m → Assignment q) (offset : Assignment q)
    (onto : Function.Surjective (affineTranscript col (List.finRange m) offset)) :
    columnRank col (List.finRange m) = q := by
  classical
  let rows := List.finRange m
  let p := (splitColumns col rows).1
  let sample := fun i : Fin (2^q) => Classical.choose (onto (indexAssignment q i))
  let pivot := fun i => Classical.choose (splitColumns_span col rows (List.nodup_finRange _) (sample i))
  let code := fun i => assignmentIndex (fun j : Fin p.length => pivot i p[j])
  have inject : Function.Injective code := by
    intro i j eq
    have pattern : (fun t : Fin p.length => pivot i p[t]) = (fun t => pivot j p[t]) := by
      simpa [code,indexAssignment_assignmentIndex] using congrArg (indexAssignment p.length) eq
    have same := columnSum_congr col p (u:=pivot i) (v:=pivot j) (fun a ha => by
      obtain ⟨t,ht,rfl⟩ := List.getElem_of_mem ha
      exact congrFun pattern ⟨t,ht⟩)
    have pi := Classical.choose_spec (splitColumns_span col rows (List.nodup_finRange _) (sample i))
    have pj := Classical.choose_spec (splitColumns_span col rows (List.nodup_finRange _) (sample j))
    have z : columnSum col rows (sample i) = columnSum col rows (sample j) := pi.symm.trans (same.trans pj)
    have ai := Classical.choose_spec (onto (indexAssignment q i))
    have aj := Classical.choose_spec (onto (indexAssignment q j))
    have answers := congrArg (fun a : Assignment q => fun t => offset t ^^ a t) z
    change affineTranscript col rows offset (sample i) = affineTranscript col rows offset (sample j) at answers
    have sameIndex := congrArg assignmentIndex (ai.symm.trans (answers.trans aj))
    simpa only [assignmentIndex_indexAssignment] using sameIndex
  have nd : ((List.finRange _).map code).Nodup :=
    List.Pairwise.map code (fun i j ne eq => ne (inject eq)) (List.nodup_finRange _)
  have card := nd.length_le_of_subset
    (l₂:= List.finRange (2^p.length)) (fun a _ => List.mem_finRange a)
  apply Nat.le_antisymm (columnRank_le_outputs col _ (List.nodup_finRange _))
  apply (Nat.pow_le_pow_iff_right (a:=2) (by decide)).mp
  simpa [columnRank,p,rows] using card

def support : Form N → List (Fin N)
  | .row i => [i]
  | .pair _ l r _ => [l,r]

/-- Distinct original rows touched by the given original label IDs. -/
def rows (fs : Fin k → Form N) (ls : List (Fin k)) :=
  (List.finRange N).filter (fun t => (ls.flatMap (fun j => support (fs j))).contains t)

theorem row_budget (fs : Fin k → Form N) (ls : List (Fin k)) :
    (rows fs ls).Nodup ∧ (rows fs ls).length ≤ 2*ls.length := by
  have nd : (rows fs ls).Nodup := (List.nodup_finRange _).filter _
  refine ⟨nd,Nat.le_trans (nd.length_le_of_subset (l₂:=ls.flatMap (fun j => support (fs j)))
    (fun t h => List.contains_iff_mem.mp (List.mem_filter.mp h).2)) ?_⟩
  clear nd
  induction ls with
  | nil => simp
  | cons i ls ih =>
    have w : (support (fs i)).length ≤ 2 := by cases fs i <;> simp [support]
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    omega

def restrict (rs : List (Fin N)) (x : Assignment N) : Assignment rs.length := fun j => x rs[j]

private def relabel (f : Form N) (idx : ∀ t ∈ support f, Fin m) : Form m :=
  match f with
  | .row j => .row (idx j (.head _))
  | .pair g l r b => .pair g (idx l (.head _)) (idx r (.tail _ (.head _))) b

private theorem relabel_eval (f : Form N) (idx : ∀ t ∈ support f, Fin m)
    (x : Assignment N) (y : Assignment m) (agree : ∀ i h, y (idx i h) = x i) :
    (relabel f idx).eval y = f.eval x := by
  cases f with
  | row i => exact agree _ _
  | pair g l r sign =>
    have hl := agree l (.head _)
    have hr := agree r (.tail _ (.head _))
    simp only [relabel,Form.eval,hl,hr]

private theorem in_rows (fs : Fin k → Form N) (ls : List (Fin k))
    (j : Fin ls.length) (t : Fin N) (h : t∈support (fs ls[j])) : t∈rows fs ls := by
  exact List.mem_filter.mpr ⟨List.mem_finRange _,List.contains_iff_mem.mpr
    (List.mem_flatMap.mpr ⟨_,List.getElem_mem j.isLt,h⟩)⟩

def localForm (fs : Fin k → Form N) (ls : List (Fin k)) (j : Fin ls.length) :
    Form (rows fs ls).length :=
  relabel (fs ls[j]) (fun t h => ⟨(rows fs ls).idxOf t,List.idxOf_lt_length_of_mem
    (in_rows fs ls j t h)⟩)

theorem local_eval (fs : Fin k → Form N) (ls : List (Fin k)) (x : Assignment N) (j : Fin ls.length) :
    (localForm fs ls j).eval (restrict (rows fs ls) x) = (fs ls[j]).eval x := by
  apply relabel_eval
  intro i h
  exact congrArg x (List.getElem_idxOf (List.idxOf_lt_length_of_mem (in_rows fs ls j i h)))

private theorem selected_onto (fs : Fin k → Form N) (ls : List (Fin k))
    (nd : ls.Nodup) (sub : ls ⊆ select fs (List.finRange k)) (z : Assignment ls.length) :
    ∃ x, ∀ j : Fin ls.length, (fs ls[j]).eval x = z j := by
  let t := writePattern ls z (fun _ => false)
  obtain ⟨x,hit⟩ := (select_spec fs (List.finRange k)).2.1 t
  exact ⟨x,fun j => (hit _ (sub (List.getElem_mem j.isLt))).trans (writePattern_get ls nd z _ j)⟩

/-- Full rank on just the participating raw coordinates, for each
duplicate-free subset of the selected output labels. -/
theorem local_rank (fs : Fin k → Form N) (ls : List (Fin k))
    (nd : ls.Nodup) (sub : ls ⊆ select fs (List.finRange k)) :
    columnRank (fun i j => (localForm fs ls j).coeff i)
      (List.finRange (rows fs ls).length) = ls.length := by
  apply rank_of_surjective _ (fun j => (localForm fs ls j).offset)
  intro z
  obtain ⟨x,hits⟩ := selected_onto fs ls nd sub z
  refine ⟨restrict (rows fs ls) x,?_⟩
  rw [← AffineFrontExtraction.columns_for]
  exact funext fun j => (local_eval fs ls x j).trans (hits j)

def view (fs : Fin k → Form N) (ls : List (Fin k)) (x : Assignment N) : Assignment ls.length :=
  fun j => (fs ls[j]).eval x

/-- The empirical multiplicative upper bound on each pattern of at most
twelve raw rows transfers, with the same numerator and denominator, to
each pattern of at most six selected *physical* labels. -/
theorem six_label_frequency (fs : Fin k → Form N) (ls : List (Fin k))
    (nd : ls.Nodup) (sub : ls ⊆ select fs (List.finRange k)) (six : ls.length ≤ 6)
    (sample : List (Assignment N)) (den num : Nat) (positive : 0 < den)
    (raw_freq : ∀ rs : List (Fin N), rs.Nodup → rs.length ≤ 12 → ∀ y : Assignment rs.length,
      (sample.map (restrict rs)).count y * 2^rs.length * den ≤ sample.length*num)
    (target : Assignment ls.length) :
    sample.countP (fun x => decide (view fs ls x = target)) * 2^ls.length * den ≤ sample.length*num := by
  classical
  let rs := rows fs ls
  let localSample := sample.map (restrict rs)
  let d := sample.length*num / (2^rs.length*den)
  have rb := row_budget fs ls
  have small : rs.length ≤ 12 := by dsimp [rs]; omega
  have denominator : 0 < 2^rs.length * den := Nat.mul_pos (Nat.two_pow_pos _) positive
  have bound (y : Assignment rs.length) : localSample.count y ≤ d := by
    apply (Nat.le_div_iff_mul_le denominator).mpr
    simpa [localSample,Nat.mul_assoc] using raw_freq rs rb.1 small y
  have empir : 2^rs.length*d*den ≤ localSample.length*num := by
    have h := Nat.div_mul_le_self (sample.length*num) (2^rs.length*den)
    simpa [localSample,d,Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using h
  obtain ⟨anchor,agree⟩ := selected_onto fs ls nd sub target
  let col := fun i j => (localForm fs ls j).coeff i
  let off := fun j => (localForm fs ls j).offset
  have transform (x : Assignment N) :
      affineTranscript col (List.finRange rs.length) off (restrict rs x) = view fs ls x := by
    rw [show col = (fun i j => (localForm fs ls j).coeff i) from rfl,
      show off = (fun j => (localForm fs ls j).offset) from rfl, ← AffineFrontExtraction.columns_for]
    exact funext (local_eval fs ls x)
  have h := AffineSampleCounts.relative_frequency col off (local_rank fs ls nd sub)
    localSample d den num bound empir (restrict rs anchor)
  have yes : view fs ls anchor = target := funext agree
  have prob : (fun x => decide (affineTranscript col (List.finRange rs.length) off (restrict rs x) =
        affineTranscript col (List.finRange rs.length) off (restrict rs anchor))) =
      (fun x => decide (view fs ls x = target)) := by
    funext x; rw [transform x,transform anchor,yes]
  rw [← prob]
  simpa only [localSample,List.countP_map,Function.comp_def,List.length_map] using h

noncomputable def rank (fs : Fin k → Form N) := columnRank (fun i j => (fs j).coeff i) (List.finRange N)

private theorem rank_cap (fs : Fin k → Form N) : rank fs ≤ N := by
  have len := (splitColumns_perm (fun i j => (fs j).coeff i) (List.finRange N)).length_eq
  simp only [List.length_append,List.length_finRange] at len
  unfold rank columnRank
  omega

private theorem form_fiber (fs : Fin k → Form N) (a : Assignment N) :
    ∃ xs : List (Assignment N), xs.Nodup ∧ xs.length = 2^(N-rank fs) ∧
      ∀ x, x∈xs ↔ ∀ i, (fs i).eval x = (fs i).eval a := by
  obtain ⟨xs,nd,size,mem⟩ := affine_fiber_cardinality (fun i j => (fs j).coeff i) _
    (List.nodup_finRange N) (fun j => (fs j).offset) a a
  refine ⟨xs,nd,by simpa [rank] using size,fun x => ?_⟩
  rw [mem x,← AffineFrontExtraction.columns_for,← AffineFrontExtraction.columns_for]
  exact ⟨fun h i => congrFun h.2 i,fun h => ⟨fun i no => False.elim (no (List.mem_finRange i)),funext h⟩⟩

/-- The number of selected original output IDs is exactly the rank of the
full, signed interface's column matrix on all original raw rows. -/
theorem select_length (fs : Fin k → Form N) :
    (select fs (List.finRange k)).length = rank fs := by
  let bs := select fs (List.finRange k)
  let picked := fun j : Fin bs.length => fs bs[j]
  let a : Assignment N := fun _ => false
  have ⟨sub,_,determines⟩ := select_spec fs (List.finRange k)
  have nd := sub.nodup (List.nodup_finRange _)
  have rp : rank picked = bs.length := by
    apply rank_of_surjective _ (fun j => (picked j).offset)
    intro y
    obtain ⟨x,eq⟩ := selected_onto fs bs nd (fun _ hi => hi) y
    exact ⟨x,(AffineFrontExtraction.columns_for picked x).symm.trans (funext eq)⟩
  obtain ⟨xs,nx,sx,px⟩ := form_fiber fs a
  obtain ⟨ys,ny,sy,py⟩ := form_fiber picked a
  have same (x : Assignment N) : x ∈ xs ↔ x ∈ ys := by
    rw [px,py]
    refine ⟨fun h j => h _,fun h j => determines x a ?_ j (List.mem_finRange _)⟩
    intro i hi
    obtain ⟨t,ht,rfl⟩ := List.getElem_of_mem (show i∈bs from hi)
    exact h ⟨t,ht⟩
  have c := Nat.le_antisymm (nx.length_le_of_subset (fun x h => (same x).mp h))
    (ny.length_le_of_subset (fun x h => (same x).mpr h))
  rw [sx,sy] at c
  have eq : N-rank fs = N-rank picked :=
    Nat.le_antisymm ((Nat.pow_le_pow_iff_right (a:=2) (by decide)).mp (Nat.le_of_eq c))
      ((Nat.pow_le_pow_iff_right (a:=2) (by decide)).mp (Nat.le_of_eq c.symm))
  have cap := rank_cap fs
  have cp := rank_cap picked
  change bs.length = rank fs
  omega

def labels (d : CutSchedule N) (j : Fin (AffineFrontExtraction.interface d).length) : Form N :=
  (AffineFrontExtraction.interface d)[j]

def primaries (d : CutSchedule N) :=
  select (labels d) (List.finRange (AffineFrontExtraction.interface d).length)

/-- A single accepted anchor with a covering catalog forces enough
selected physical primary labels. Every raw input in its affine fiber
is accepted by the very same physical circuit. -/
theorem physical_rank_bound (d : CutSchedule N) (a : Assignment N)
    (accept : List Bool → Prop) (yes : accept (d.observe a).2) (cat : List (Assignment N))
    (cover : ∀ x, accept (d.observe x).2 → x∈cat) :
    N ≤ (primaries d).length + cat.length.log2 := by
  obtain ⟨xs,nd,size,mem⟩ := form_fiber (labels d) a
  have same (x : Assignment N) (hx : x ∈ xs) : (d.observe x).2 = (d.observe a).2 := by
    have e : (fun j => (labels d j).eval x) = (fun j => (labels d j).eval a) := funext ((mem x).mp hx)
    have eq := congrArg (fun u => ((AffineFrontExtraction.suffix d).observe u).2) e
    exact ((AffineFrontExtraction.extraction d).2.2 x).symm.trans
      (eq.trans ((AffineFrontExtraction.extraction d).2.2 a))
  have cap := nd.length_le_of_subset (l₂:=cat) (fun x hx => cover x (by rw [same _ hx]; exact yes))
  rw [size] at cap
  have lg := (Nat.le_log2 (by have := Nat.two_pow_pos (N-rank (labels d)); omega)).mpr cap
  have r := select_length (labels d)
  change N ≤ (select (labels d) _).length + _
  omega

end PnpResearch.AffinePrimaryLabels
