import Partners
import Std.Sat.CNF.Relabel

namespace K53
open MathProof.W53 W53Bridge Std.Sat
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

abbrev Line := List (Nat × Bool)
def clausesOf (cs : List Line) : CNF Nat :=
  ⟨(cs.map CNF.Clause.ofLiterals).toArray⟩
theorem satisfy (cs : List Line) (g : Nat → Bool) :
    (clausesOf cs).eval g = true ↔ ∀ c ∈ cs, ∃ l ∈ c, g l.1 = l.2 := by
  simp [clausesOf,CNF.eval,CNF.Clause.eval,List.any_eq_true]

/-- Even variables carry the original assignment. Each odd variable names
    one pair. Its two implications suffice to witness that both sites occur. -/
def old (j : Nat) := 2*j
def site (i : Nat) := old (40*i)
def link (p : Pair) := 2*(171*p.1 + p.2)+1
def unlift (g : Nat → Bool) := g ∘ old
def lift (f : Nat → Bool) (n : Nat) :=
  if n % 2 = 0 then f (n/2)
  else f (40*(n/2/171)) && f (40*(n/2%171))

theorem lift_old (f : Nat → Bool) (n : Nat) : lift f (old n) = f n := by
  simp [old,lift]

theorem lift_link (f : Nat → Bool) {a b : Nat} (hb : b < 171) :
    lift f (link (a,b)) = (f (40*a) && f (40*b)) := by
  unfold lift link
  split
  · omega
  rw [show (2*(171*a+b)+1)/2/171 = a by omega,
      show (2*(171*a+b)+1)/2%171 = b by omega]

def pairList : List Pair :=
  (List.range 171).flatMap fun b => (List.range b).map fun a => (a,b)

theorem inPairs {a b : Nat} : (a,b) ∈ pairList ↔ a < b ∧ b < 171 := by
  constructor
  · intro hp
    obtain ⟨y,hy,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp hp
    cases eq
    exact ⟨List.mem_range.mp hx,List.mem_range.mp hy⟩
  · rintro ⟨ab,hb⟩
    exact List.mem_flatMap.mpr ⟨b,List.mem_range.mpr hb,
      List.mem_map.mpr ⟨a,List.mem_range.mpr ab,rfl⟩⟩

def implications (p : Pair) : List Line :=
  [[(link p,false),(site p.1,true)],[(link p,false),(site p.2,true)]]

def links : CNF Nat := clausesOf (pairList.flatMap implications)

theorem links_iff (g : Nat → Bool) : links.eval g = true ↔
    ∀ a b, a < b → b < 171 → g (link (a,b)) = true →
      g (site a) = true ∧ g (site b) = true := by
  rw [links,satisfy]
  constructor
  · intro h a b ab hb ok
    have m := inPairs.mpr ⟨ab,hb⟩
    have hh : ∀ c ∈ implications (a,b), ∃ l ∈ c, g l.1 = l.2 :=
      fun c hc => h c (List.mem_flatMap.mpr ⟨_,m,hc⟩)
    have force (s : Nat) (hc : [(link (a,b),false),(site s,true)] ∈ implications (a,b)) :
        g (site s) = true := by
      obtain ⟨l,hl,hit⟩ := hh _ hc
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl
      · exact False.elim (Bool.false_ne_true (hit.symm.trans ok))
      · exact hit
    exact ⟨force a (by simp [implications]),force b (by simp [implications])⟩
  · intro h c hc
    obtain ⟨⟨a,b⟩,hm,hin⟩ := List.mem_flatMap.mp hc
    obtain ⟨ab,hb⟩ := inPairs.mp hm
    have ok := h a b ab hb
    simp only [implications,List.mem_cons,List.not_mem_nil,or_false] at hin
    rcases hin with rfl | rfl <;> cases e : g (link (a,b)) <;> simp [e]
    · exact (ok e).1
    · exact (ok e).2

theorem lift_links (f : Nat → Bool) : links.eval (lift f) = true := by
  apply (links_iff _).mpr
  intro a b _ hb hit
  rw [lift_link _ hb] at hit
  simpa only [site,lift_old] using (Bool.and_eq_true _ _).mp hit

/-- k = 171 is a dummy deletion of weight zero. -/
def lowerSites (i : Nat) :=
  (List.range 172).filter fun k => Nat.blt (points (one k)) (points (one i))

def needPair (i k : Nat) : Line :=
  (site i,true) :: (surviving i k).map fun p => (link p,true)

def restrictions := clausesOf ((List.range 171).flatMap fun i =>
  (lowerSites i).map fun k => needPair i k)

theorem rules (g : Nat → Bool) : restrictions.eval g = true ↔
    ∀ i, i < 171 → ∀ k, k ∈ lowerSites i → g (site i) = true ∨
      ∃ p ∈ surviving i k, g (link p) = true := by
  rw [restrictions,satisfy]
  constructor
  · intro h i hi k hk
    have v := h (needPair i k) (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,
      List.mem_map.mpr ⟨k,hk,rfl⟩⟩)
    obtain ⟨l,hl,hit⟩ := v
    rcases List.mem_cons.mp hl with e | e
    · subst l
      exact .inl hit
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp e
      exact .inr ⟨_,hp,hit⟩
  · intro h c hc
    obtain ⟨i,hi,hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
    rcases h i (List.mem_range.mp hi) k hk with hit | ⟨p,hp,hit⟩
    · exact ⟨_,List.mem_cons_self,hit⟩
    · exact ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,hp,rfl⟩),hit⟩

theorem lift_rules (done : Small.masks.all testOne = true)
    (f : Nat → Bool) (hx : Best (extract f)) : restrictions.eval (lift f) = true := by
  apply (rules _).mpr
  intro i hi k hk
  cases off : f (40*i)
  · right
    have absent : (extract f).testBit i = false := by
      rw [Bool.eq_false_iff,Ne,extract_bit]
      simp [off]
    have lighter := (List.mem_filter.mp hk).2
    rw [Nat.blt_eq] at lighter
    obtain ⟨⟨a,b⟩,hm,ha,hb⟩ := localWitness done hx hi absent lighter
    obtain ⟨_,va⟩ := (extract_bit f a).mp ha
    obtain ⟨bt,vb⟩ := (extract_bit f b).mp hb
    exact ⟨_,hm,by rw [lift_link _ bt,va,vb]; rfl⟩
  · exact .inl ((lift_old f _).trans off)

def optimized := CNF.relabel old reinforced ++ links ++ restrictions

theorem optimized_iff (g : Nat → Bool) : optimized.eval g = true ↔
    (reinforced.eval (unlift g) = true ∧ links.eval g = true) ∧
    restrictions.eval g = true := by
  simp only [optimized,CNF.eval_append,CNF.eval_relabel,Bool.and_eq_true,unlift]

theorem pair_in_projection {g : Nat → Bool} (ok : optimized.eval g = true)
    {i k : Nat} (hi : i < 171) (hk : k ∈ lowerSites i) (absent : g (site i) = false) :
    ∃ p ∈ surviving i k, g (site p.1) = true ∧ g (site p.2) = true := by
  obtain ⟨⟨_,hl⟩,hr⟩ := (optimized_iff g).mp ok
  rcases (rules g).mp hr i hi k hk with hit | ⟨⟨a,b⟩,mem,hit⟩
  · exact False.elim (Bool.false_ne_true (absent.symm.trans hit))
  · obtain ⟨ab,bt,_⟩ := (partner_iff hi).mp (List.mem_filter.mp mem).1
    exact ⟨_,mem,(links_iff g).mp hl a b ab bt hit⟩

/-- Only satisfiability is preserved. We may have to move to a heavier
    counterexample before extending the original assignment. -/
theorem optimum_reduction (done : Small.masks.all testOne = true) :
    (∃ f, query.eval f = true) ↔ ∃ g, optimized.eval g = true := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨x,hx⟩ := heaviest (candidate_of_sat hf)
    obtain ⟨a,ha,he⟩ := realizes hx.1
    have best : Best (extract a) := he.symm ▸ hx
    have eq : unlift (lift a) = a := funext (lift_old a)
    exact ⟨lift a,(optimized_iff _).mpr
      ⟨⟨by rw [eq,preserve done]; exact ha,lift_links a⟩,lift_rules done a best⟩⟩
  · rintro ⟨g,hg⟩
    have h := ((optimized_iff _).mp hg).1.1
    rw [preserve done] at h
    exact ⟨_,h⟩

#print axioms K53.pair_in_projection
#print axioms K53.optimum_reduction
end K53
