import Far
import Z000_012
import Z012_024
import Z024_036
import Z036_048
import Z048_060
import Z060_072
import Z072_084
import Z084_096
import Z096_108
import Z108_120
import Z120_132
import Z132_144
import Z144_156
import Z156_168
import Z168_180
import Z180_192
import Z192_204
import Z204_216
import Z216_228
import Z228_240
import Z240_252
import Z252_264
import Z264_276
import Z276_288
import Z288_300
import Z300_312
import Z312_324
import Z324_336
import Z336_348
import Z348_360
import Z360_372
import Z372_384
import Z384_396
import Z396_408
import Z408_420
import Z420_432
import Z432_444
import Z444_456
import Z456_468
import Z468_480
import Z480_492
import Z492_504
import Z504_516
import Z516_528
import Z528_540
import Z540_552
import Z552_564
import Z564_576
import Z576_588
import Z588_600
import Z600_612
import Z612_624
import Z624_636
import Z636_648
import Z648_660
import Z660_672
import Z672_684
import Z684_696
import Z696_708
import Z708_720
import Z720_728
namespace K53
open MathProof.W53 W53Bridge
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 40000

def gathered := (((((z000 ++ (z012 ++ z024)) ++ ((z036 ++ z048) ++ (z060 ++ z072))) ++ (((z084 ++ z096) ++ (z108 ++ z120)) ++ ((z132 ++ z144) ++ (z156 ++ z168)))) ++ (((z180 ++ (z192 ++ z204)) ++ ((z216 ++ z228) ++ (z240 ++ z252))) ++ (((z264 ++ z276) ++ (z288 ++ z300)) ++ ((z312 ++ z324) ++ (z336 ++ z348))))) ++ ((((z360 ++ (z372 ++ z384)) ++ ((z396 ++ z408) ++ (z420 ++ z432))) ++ (((z444 ++ z456) ++ (z468 ++ z480)) ++ ((z492 ++ z504) ++ (z516 ++ z528)))) ++ ((((z540 ++ z552) ++ (z564 ++ z576)) ++ ((z588 ++ z600) ++ (z612 ++ z624))) ++ (((z636 ++ z648) ++ (z660 ++ z672)) ++ ((z684 ++ z696) ++ (z708 ++ z720))))))
theorem sameOrder : gathered = Small.masks := by decide +kernel

theorem completed : Small.masks.all testOne = true := by
  rw [← sameOrder]
  exact (joinTests (joinTests (joinTests (joinTests (joinTests z000_ok (joinTests z012_ok z024_ok)) (joinTests (joinTests z036_ok z048_ok) (joinTests z060_ok z072_ok))) (joinTests (joinTests (joinTests z084_ok z096_ok) (joinTests z108_ok z120_ok)) (joinTests (joinTests z132_ok z144_ok) (joinTests z156_ok z168_ok)))) (joinTests (joinTests (joinTests z180_ok (joinTests z192_ok z204_ok)) (joinTests (joinTests z216_ok z228_ok) (joinTests z240_ok z252_ok))) (joinTests (joinTests (joinTests z264_ok z276_ok) (joinTests z288_ok z300_ok)) (joinTests (joinTests z312_ok z324_ok) (joinTests z336_ok z348_ok))))) (joinTests (joinTests (joinTests (joinTests z360_ok (joinTests z372_ok z384_ok)) (joinTests (joinTests z396_ok z408_ok) (joinTests z420_ok z432_ok))) (joinTests (joinTests (joinTests z444_ok z456_ok) (joinTests z468_ok z480_ok)) (joinTests (joinTests z492_ok z504_ok) (joinTests z516_ok z528_ok)))) (joinTests (joinTests (joinTests (joinTests z540_ok z552_ok) (joinTests z564_ok z576_ok)) (joinTests (joinTests z588_ok z600_ok) (joinTests z612_ok z624_ok))) (joinTests (joinTests (joinTests z636_ok z648_ok) (joinTests z660_ok z672_ok)) (joinTests (joinTests z684_ok z696_ok) (joinTests z708_ok z720_ok))))))

#print axioms K53.completed

theorem distant {x r : Nat} (hx : Candidate x) (hr : r ∈ Small.masks) :
    twoMissing r x := gap (allRows completed hx hr)

theorem sameModels (f : Nat → Bool) : reinforced.eval f = query.eval f :=
  preserve completed f

theorem remaining :
    (¬ Census.atLeast Small.values 5980 729) ↔ reinforced.Unsat := by
  rw [exact_unsat]
  constructor
  · intro h f
    rw [sameModels]
    exact h f
  · intro h f
    rw [← sameModels]
    exact h f

theorem threshold_of_remaining (h : reinforced.Unsat) :
    ∀ n : Nat, VanDerWaerden.P n ↔ 171 ≤ n :=
  threshold_of_unsat (exact_unsat.mp (remaining.mpr h))

#print axioms K53.distant
#print axioms K53.sameModels
#print axioms K53.remaining
#print axioms K53.threshold_of_remaining
end K53
