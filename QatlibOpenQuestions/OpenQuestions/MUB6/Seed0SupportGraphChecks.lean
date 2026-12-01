module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0ColoringShape
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SupportChecks.Masks0
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SupportChecks.Masks240
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SupportChecks.Masks480
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SupportChecks.Masks720
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SupportChecks.Masks960
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SupportChecks.Masks1200
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SupportChecks.Masks1440
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SupportChecks.Symmetry0
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SupportChecks.Symmetry144
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SupportChecks.Symmetry288
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SupportChecks.Symmetry432
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SupportChecks.Symmetry576
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0SupportChecks.Symmetry720

/-! Combined finite checks of all four source support domains.
oq_supports: mub6
-/
@[expose] public section
namespace QatlibOpenQuestions.MUB6.Seed0Support
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem covers_checked : checkRange 0 checkCover 741 = true := PhysicalColoring.covers
theorem actual_domains : ∀ k : Fin 4, ∀ v : Fin 741, (domain k).testBit v.val = decide (k ≤ rank v) :=
  PhysicalColoring.domains

theorem masks_checked : checkRange 0 checkMask 1583 = true :=
  (checked_append 0 checkMask 720 863 (checked_append 0 checkMask 240 480 Masks0.verified (checked_append 240 checkMask 240 240 Masks240.verified Masks480.verified)) (checked_append 720 checkMask 480 383 (checked_append 720 checkMask 240 240 Masks720.verified Masks960.verified) (checked_append 1200 checkMask 240 143 Masks1200.verified Masks1440.verified)))

theorem symmetry_checked : checkRange 0 checkSym 741 = true :=
  (checked_append 0 checkSym 432 309 (checked_append 0 checkSym 144 288 Symmetry0.verified (checked_append 144 checkSym 144 144 Symmetry144.verified Symmetry288.verified)) (checked_append 432 checkSym 144 165 Symmetry432.verified (checked_append 576 checkSym 144 21 Symmetry576.verified Symmetry720.verified)))

end QatlibOpenQuestions.MUB6.Seed0Support
