import Far

namespace K53
open MathProof.W53 Mask W53Bridge
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

/-- Every candidate is the site projection of an actual satisfying assignment. -/
theorem realizes {x : Nat} (hx : Candidate x) :
    ∃ f, query.eval f = true ∧ extract f = x := by
  let s := Census.decode x
  have rep : representsMask s x := by
    intro i
    exact ⟨fun h => ⟨mem_u.mp (hx.fits i h), h⟩, And.right⟩
  have free : freeSet s := by
    intro a d ha hd _ l m
    apply Bool.eq_false_iff.mpr
    intro r
    change x.testBit (a-1) = true at l
    change x.testBit (a+d-1) = true at m
    change x.testBit (a+2*d-1) = true at r
    rw [show a+d-1 = a-1+d by omega] at m
    rw [show a+2*d-1 = a-1+2*d by omega] at r
    exact hx.clear _ _ hd l m r
  have miss : ¬ ∃ y ∈ Small.masks, representsMask s y := by
    rintro ⟨y,hy,ry⟩
    have eq : x = y := Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.mpr
      ((rep i).trans (ry i).symm)
    exact hx.missed (eq.symm ▸ hy)
  have high : 5980 < mass Small.values s := by
    have eq : points x = mass Small.values s :=
      mask_score Small.values (by decide +kernel) rep
    rw [← eq]
    exact hx.heavy
  let a := model Small.values s
  let f : Nat → Bool := fun j => a (decodeVar j)
  have good : Agrees a s := fun _ => rfl
  have sat : Holds a (rows Small.masks) := holds_append.mpr ⟨holds_append.mpr
    ⟨triples_ok good free,exclude_ok good miss mask_range⟩,scores_ok s high⟩
  have same : ∀ v, f (varId v) = a v := by simp [f]
  refine ⟨f,(eval_toCNF_iff _ _).mpr (by simpa only [same] using sat),?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [extract_bit,rep]
  change (i < 171 ∧ f (varId (.site i)) = true) ↔ _
  rw [same,good]

def Best (x : Nat) := Candidate x ∧ ∀ y, Candidate y → points y ≤ points x

private theorem maximumP {A : Nat → Prop} (f : Nat → Nat) (N : Nat)
    (bound : ∀ a, A a → f a ≤ N) {a : Nat} (ha : A a) :
    ∃ b, A b ∧ ∀ c, A c → f c ≤ f b := by
  suffices step : ∀ fuel b, A b → N ≤ f b + fuel → ∃ y, A y ∧ ∀ c, A c → f c ≤ f y by
    exact step N a ha (Nat.le_add_left _ _)
  intro fuel
  induction fuel with
  | zero =>
    intro b hb hi
    exact ⟨b,hb,fun c hc => Nat.le_trans (bound c hc) hi⟩
  | succ n ih =>
    intro b hb hi
    by_cases up : ∃ c, A c ∧ f b < f c
    · obtain ⟨c,hc,gain⟩ := up
      exact ih c hc (by omega)
    · exact ⟨b,hb,fun c hc => Nat.le_of_not_lt fun h => up ⟨c,hc,h⟩⟩

theorem heaviest {x : Nat} (hx : Candidate x) : ∃ y, Best y :=
  maximumP points (points arena) (A:=Candidate) (fun _ h => score_mono h.fits) hx

/-- A heaviest missing set cannot improve by discarding any number
    of its sites and then adding one. Even a listed improvement is
    excluded by the separately checked one-deletion regions. -/
theorem noGain (done : Small.masks.all testOne = true)
    {x y i : Nat} (hx : Best x) (sub : bits y x) (hi : i < 171)
    (good : plain (y ||| one i)) : points (y ||| one i) ≤ points x := by
  apply Nat.le_of_not_lt
  intro gain
  have uy := bits_trans sub hx.1.fits
  have hr : bits (y ||| one i) arena := subjoin uy (singleBit.mpr (mem_u.mpr hi))
  have miss : y ||| one i ∉ Small.masks := by
    intro old
    apply allRows done hx.1 old
    refine .inr ⟨i,join_iff.mpr (.inr (one_iff.mpr rfl)),?_⟩
    intro j hj
    obtain ⟨hit,ne⟩ := diff_iff.mp hj
    rcases join_iff.mp hit with h | h
    · exact sub j h
    · exact False.elim (Bool.false_ne_true (ne.symm.trans h))
  exact Nat.not_le_of_gt gain (hx.2 _ ⟨hr,good,Nat.lt_trans hx.1.heavy gain,miss⟩)

theorem exchangeSum {x i : Nat} (absent : x.testBit i = false) (k : Nat) :
    points x + points (one i) ≤ points (diff x (one k) ||| one i) + points (one k) := by
  have add (w : List Nat) (a : Nat) :
      amount x.testBit a w + amount (one i).testBit a w ≤
      amount (diff x (one k) ||| one i).testBit a w + amount (one k).testBit a w := by
    induction w generalizing a with
    | nil => simp [amount]
    | cons v w ih =>
      have rest := ih (a+1)
      simp only [amount]
      have head : (if x.testBit a then v else 0) + (if (one i).testBit a then v else 0) ≤
          (if (diff x (one k) ||| one i).testBit a then v else 0) +
          (if (one k).testBit a then v else 0) := by
        simp only [diff,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_and]
        cases ex : x.testBit a <;> cases ei : (one i).testBit a <;>
          cases ek : (one k).testBit a <;> simp
        all_goals
          have h := one_iff.mp ei
          subst a
          simp [absent] at ex
      omega
  exact add _ _

def exchange (x i k : Nat) := diff x (one k) ||| one i

theorem blockedExchange (done : Small.masks.all testOne = true)
    {x i k : Nat} (hx : Best x) (hi : i < 171) (absent : x.testBit i = false)
    (lighter : points (one k) < points (one i)) :
    ¬ plain (exchange x i k) := by
  intro free
  have gain := noGain done hx (y:=diff x (one k)) without hi free
  have total := exchangeSum absent k
  have aux : ∀ a b c d : Nat, c ≤ a → a + b ≤ c + d → d < b → False := by omega
  exact aux _ _ _ _ gain total lighter

#print axioms K53.realizes
#print axioms K53.heaviest
#print axioms K53.noGain
#print axioms K53.blockedExchange
end K53
