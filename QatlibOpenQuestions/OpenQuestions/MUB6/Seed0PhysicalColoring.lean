module

public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0ColoringShape
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks0To64
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks64To128
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks128To192
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks192To256
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks256To320
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks320To384
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks384To448
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks448To512
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks512To576
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks576To640
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks640To704
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks704To768
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks768To832
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks832To896
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks896To960
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks960To1024
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks1024To1088
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks1088To1152
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks1152To1216
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks1216To1280
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks1280To1344
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks1344To1408
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks1408To1472
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks1472To1536
public import QatlibOpenQuestions.OpenQuestions.MUB6.Seed0IndependentMasks.Masks1536To1583
import Lean.Util.CollectAxioms

/-! All four removal domains and all independent masks of the physical graph.
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
namespace QatlibOpenQuestions.MUB6.Seed0Support.PhysicalColoring
open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

theorem masks : checkRange 0 checkMask 1583 = true :=
  (checked_append 0 checkMask 768 815 (checked_append 0 checkMask 384 384 (checked_append 0 checkMask 192 192 (checked_append 0 checkMask 64 128 Masks0To64.verified (checked_append 64 checkMask 64 64 Masks64To128.verified Masks128To192.verified)) (checked_append 192 checkMask 64 128 Masks192To256.verified (checked_append 256 checkMask 64 64 Masks256To320.verified Masks320To384.verified))) (checked_append 384 checkMask 192 192 (checked_append 384 checkMask 64 128 Masks384To448.verified (checked_append 448 checkMask 64 64 Masks448To512.verified Masks512To576.verified)) (checked_append 576 checkMask 64 128 Masks576To640.verified (checked_append 640 checkMask 64 64 Masks640To704.verified Masks704To768.verified)))) (checked_append 768 checkMask 384 431 (checked_append 768 checkMask 192 192 (checked_append 768 checkMask 64 128 Masks768To832.verified (checked_append 832 checkMask 64 64 Masks832To896.verified Masks896To960.verified)) (checked_append 960 checkMask 64 128 Masks960To1024.verified (checked_append 1024 checkMask 64 64 Masks1024To1088.verified Masks1088To1152.verified))) (checked_append 1152 checkMask 192 239 (checked_append 1152 checkMask 64 128 Masks1152To1216.verified (checked_append 1216 checkMask 64 64 Masks1216To1280.verified Masks1280To1344.verified)) (checked_append 1344 checkMask 128 111 (checked_append 1344 checkMask 64 64 Masks1344To1408.verified Masks1408To1472.verified) (checked_append 1472 checkMask 64 47 Masks1472To1536.verified Masks1536To1583.verified)))))

theorem actual : Coloring := ⟨masks,covers,domains⟩
#print axioms actual
run_cmd do
  for a in ← Lean.collectAxioms ``actual do
    unless #[``propext,``Classical.choice,``Quot.sound].contains a do throwError "unexpected axiom: {a}"
end QatlibOpenQuestions.MUB6.Seed0Support.PhysicalColoring
