import Optimum

namespace K53
open MathProof.W53 W53Bridge
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

abbrev Pair := Nat × Nat

/-- For site i list the other two sites of every progression through i.
    The first, middle and last positions of i are included separately. -/
def partners (i : Nat) : List Pair :=
  (List.range 85).flatMap fun j =>
    let d := j+1
    (if i+2*d < 171 then [(i+d,i+2*d)] else []) ++
    (if d ≤ i ∧ i+d < 171 then [(i-d,i+d)] else []) ++
    (if 2*d ≤ i then [(i-2*d,i-d)] else [])

theorem partner_iff {i a b : Nat} (hi : i < 171) :
    (a,b) ∈ partners i ↔
    a < b ∧ b < 171 ∧ (i+b = 2*a ∨ a+b = 2*i ∨ a+i = 2*b) := by
  constructor
  · intro h
    obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
    simp only [List.mem_append] at h
    rcases h with (h|h)|h <;> split at h <;> simp at h <;> omega
  · rintro ⟨lt,bd,h | h | h⟩
    · refine List.mem_flatMap.mpr ⟨a-i-1,List.mem_range.mpr (by omega),?_⟩
      apply List.mem_append.mpr
      left
      apply List.mem_append.mpr
      left
      rw [ite_eq_left (by omega)]
      simp only [List.mem_singleton,Prod.mk.injEq]
      omega
    · refine List.mem_flatMap.mpr ⟨i-a-1,List.mem_range.mpr (by omega),?_⟩
      apply List.mem_append.mpr
      left
      apply List.mem_append.mpr
      right
      rw [ite_eq_left (by omega)]
      simp only [List.mem_singleton,Prod.mk.injEq]
      omega
    · refine List.mem_flatMap.mpr ⟨i-b-1,List.mem_range.mpr (by omega),?_⟩
      apply List.mem_append.mpr
      right
      rw [ite_eq_left (by omega)]
      simp only [List.mem_singleton,Prod.mk.injEq]
      omega

def surviving (i k : Nat) :=
  (partners i).filter fun p => decide (p.1 ≠ k ∧ p.2 ≠ k)

theorem reason {x i k : Nat} (hx : Candidate x) (hi : i < 171)
    (bad : ¬ plain (exchange x i k)) :
    ∃ p ∈ surviving i k, x.testBit p.1 = true ∧ x.testBit p.2 = true := by
  have bounded : bits (exchange x i k) arena :=
    subjoin (bits_trans without hx.fits) (singleBit.mpr (mem_u.mpr hi))
  have old (j : Nat) (hj : (exchange x i k).testBit j = true) (ne : i ≠ j) :
      x.testBit j = true ∧ j ≠ k := by
    rcases join_iff.mp hj with l | r
    · obtain ⟨h,n⟩ := diff_iff.mp l
      exact ⟨h, fun e => Bool.false_ne_true (n.symm.trans (one_iff.mpr e.symm))⟩
    · exact False.elim (ne (one_iff.mp r))
  apply Classical.byContradiction
  intro nope
  apply bad
  intro a d hd l m r
  have top := mem_u.mp (bounded _ r)
  by_cases e : i = a
  · obtain ⟨hm,nm⟩ := old _ m (by omega)
    obtain ⟨hr,nr⟩ := old _ r (by omega)
    exact nope ⟨(a+d,a+2*d),List.mem_filter.mpr
      ⟨(partner_iff hi).mpr (by omega),decide_eq_true ⟨nm,nr⟩⟩,hm,hr⟩
  obtain ⟨hl,nl⟩ := old _ l e
  by_cases e' : i = a+d
  · obtain ⟨hr,nr⟩ := old _ r (by omega)
    exact nope ⟨(a,a+2*d),List.mem_filter.mpr
      ⟨(partner_iff hi).mpr (by omega),decide_eq_true ⟨nl,nr⟩⟩,hl,hr⟩
  obtain ⟨hm,nm⟩ := old _ m e'
  by_cases e'' : i = a+2*d
  · exact nope ⟨(a,a+d),List.mem_filter.mpr
      ⟨(partner_iff hi).mpr (by omega),decide_eq_true ⟨nl,nm⟩⟩,hl,hm⟩
  exact hx.clear a d hd hl hm (old _ r e'').1

theorem localWitness (done : Small.masks.all testOne = true)
    {x i k : Nat} (hx : Best x) (hi : i < 171) (absent : x.testBit i = false)
    (lighter : points (one k) < points (one i)) :
    ∃ p ∈ surviving i k, x.testBit p.1 = true ∧ x.testBit p.2 = true :=
  reason hx.1 hi (blockedExchange done hx hi absent lighter)

#print axioms K53.localWitness
end K53
