module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Covers0To80
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Covers80To160
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Covers160To240
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Covers240To320
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Covers320To400
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Covers400To480
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Covers480To560
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Covers560To640
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Covers640To720
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Covers720To741
import Lean.Util.CollectAxioms

/-! All four removal domains and all five-color neighborhood covers.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
namespace QatlibOpenQuestions.MUB6.Seed0Support.PhysicalColoring
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

theorem covers : checkRange 0 checkCover 741 = true :=
  (checked_append 0 checkCover 400 341 (checked_append 0 checkCover 160 240 (checked_append 0 checkCover 80 80 Covers0To80.verified Covers80To160.verified) (checked_append 160 checkCover 80 160 Covers160To240.verified (checked_append 240 checkCover 80 80 Covers240To320.verified Covers320To400.verified))) (checked_append 400 checkCover 160 181 (checked_append 400 checkCover 80 80 Covers400To480.verified Covers480To560.verified) (checked_append 560 checkCover 80 101 Covers560To640.verified (checked_append 640 checkCover 80 21 Covers640To720.verified Covers720To741.verified))))

theorem domains : ∀ k : Fin 4, ∀ v : Fin 741, (domain k).testBit v.val = decide (k ≤ rank v) := by
  decide +kernel

#print axioms covers
#print axioms domains
end QatlibOpenQuestions.MUB6.Seed0Support.PhysicalColoring
