import ZoneBase

namespace K53
open MathProof.W53 W53Bridge
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

/-- Sites forced by a mask, numbered from zero. -/
def sitesOf (r : Nat) := (List.range 171).filter (r.testBit)

theorem in_sites {r i : Nat} (h : bits r arena) :
    i ∈ sitesOf r ↔ r.testBit i = true := by
  rw [sitesOf, List.mem_filter, List.mem_range]
  exact and_iff_right_of_imp fun hi => mem_u.mp (h i hi)

theorem omitted {r x : Nat} (h : ¬ bits r x) :
    ∃ i, r.testBit i = true ∧ x.testBit i = false := by
  apply Classical.byContradiction
  intro absent
  apply h
  intro i hi
  cases hit : x.testBit i with
  | false => exact False.elim (absent ⟨i,hi,hit⟩)
  | true => rfl

def twoMissing (r x : Nat) : Prop :=
  ∃ i j, i ≠ j ∧ r.testBit i = true ∧ r.testBit j = true ∧
    x.testBit i = false ∧ x.testBit j = false

theorem gap {r x : Nat} (h : ¬ near r x) : twoMissing r x := by
  obtain ⟨i,hi,mi⟩ := omitted (r:=r) (x:=x) (fun a => h (.inl a))
  obtain ⟨j,hj,mj⟩ := omitted (r:=diff r (one i)) (x:=x)
    (fun b => h (.inr ⟨i,hi,b⟩))
  obtain ⟨hj',ne⟩ := diff_iff.mp hj
  exact ⟨i,j,fun e => Bool.false_ne_true (ne.symm.trans (one_iff.mpr e)),hi,hj',mi,mj⟩

/-- The disjunction of the negative site literals of r. -/
def cut (r : Nat) : Clause := (sitesOf r).map fun j => (V.site j, false)

theorem accepts_cut {f : Nat → Bool} {r : Nat} (hu : bits r arena)
    (neg : ¬ bits r (extract f)) :
    ∃ l ∈ cut r, f (varId l.1) = l.2 := by
  obtain ⟨j,hj,miss⟩ := omitted neg
  refine ⟨(.site j, false), List.mem_map.mpr ⟨j,(in_sites hu).mpr hj,rfl⟩,?_⟩
  exact Bool.eq_false_iff.mpr fun hit =>
    Bool.false_ne_true (miss.symm.trans ((extract_bit f j).mpr ⟨mem_u.mp (hu j hj),hit⟩))

def cuts (rs : List Nat) : Rows :=
  rs.flatMap fun r => (sitesOf r).map fun i => cut (diff r (one i))

def reinforced : Std.Sat.CNF Nat :=
  toCNF (rows Small.masks ++ (cut first :: cuts Small.masks))

theorem cuts_valid (done : Small.masks.all testOne = true)
    {f : Nat → Bool} (ok : query.eval f = true) :
    Holds (fun v => f (varId v)) (cut first :: cuts Small.masks) := by
  have hx := candidate_of_sat ok
  intro c hc
  rcases List.mem_cons.mp hc with h | h
  · subst c
    exact accepts_cut (by rw [bits_iff]; decide +kernel) (first_closed _ hx)
  · obtain ⟨r,hr,hc⟩ := List.mem_flatMap.mp h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    have hu := listedFits hr
    exact accepts_cut (bits_trans without hu)
      fun lo => (allRows done hx hr) (.inr ⟨i,(in_sites hu).mp hi,lo⟩)

theorem preserve (done : Small.masks.all testOne = true) (f : Nat → Bool) :
    reinforced.eval f = query.eval f := by
  apply Bool.eq_iff_iff.mpr
  rw [reinforced, eval_toCNF_iff, holds_append]
  exact ⟨fun h => (eval_toCNF_iff _ _).mpr h.1,fun h =>
    ⟨(eval_toCNF_iff _ _).mp h, cuts_valid done h⟩⟩

#print axioms K53.preserve
end K53
