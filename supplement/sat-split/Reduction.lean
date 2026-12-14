import AllZones
import LocalSAT

namespace K53
open MathProof.W53 W53Bridge
set_option Elab.async false
set_option maxHeartbeats 1800000

theorem reduced_sat :
    Census.atLeast Small.values 5980 729 ↔ ∃ g, optimized.eval g = true :=
  exact_reduction.trans (optimum_reduction completed)

theorem reduced_unsat :
    (¬ Census.atLeast Small.values 5980 729) ↔ optimized.Unsat := by
  constructor
  · intro h g
    exact Bool.eq_false_iff.mpr fun hit => h (reduced_sat.mpr ⟨g,hit⟩)
  · intro u h
    obtain ⟨g,hg⟩ := reduced_sat.mp h
    exact Bool.false_ne_true ((u g).symm.trans hg)

theorem final_if (h : optimized.Unsat) :
    Census.atMost Small.values 5980 728 ∧ (¬ Census.atLeast Small.values 5980 729) ∧
    (∀ n : Nat, VanDerWaerden.P n ↔ 171 ≤ n) :=
  conclude (exact_unsat.mp (reduced_unsat.mpr h))

theorem from_tree (t : Tree) (ok : Accepted optimized t) :
    ¬ Census.atLeast Small.values 5980 729 :=
  reduced_unsat.mpr (accepted_sound ok)

#print axioms K53.reduced_sat
#print axioms K53.reduced_unsat
#print axioms K53.final_if
#print axioms K53.from_tree
end K53
