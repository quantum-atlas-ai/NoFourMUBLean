module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1449.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1449
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window768 : PassesWindow (rowNatTest caps entries) 768 8 := by decide +kernel

private theorem window776 : PassesWindow (rowNatTest caps entries) 776 8 := by decide +kernel

private theorem window784 : PassesWindow (rowNatTest caps entries) 784 8 := by decide +kernel

private theorem window792 : PassesWindow (rowNatTest caps entries) 792 8 := by decide +kernel

private theorem window800 : PassesWindow (rowNatTest caps entries) 800 8 := by decide +kernel

private theorem window808 : PassesWindow (rowNatTest caps entries) 808 8 := by decide +kernel

private theorem window816 : PassesWindow (rowNatTest caps entries) 816 8 := by decide +kernel

private theorem window824 : PassesWindow (rowNatTest caps entries) 824 8 := by decide +kernel

private theorem window832 : PassesWindow (rowNatTest caps entries) 832 8 := by decide +kernel

private theorem window840 : PassesWindow (rowNatTest caps entries) 840 8 := by decide +kernel

private theorem window848 : PassesWindow (rowNatTest caps entries) 848 6 := by decide +kernel

theorem group768 : PassesWindow (rowNatTest caps entries) 768 86 :=
  (PassesWindow.join (PassesWindow.join (PassesWindow.join window768 window776) (PassesWindow.join window784 (PassesWindow.join window792 window800))) (PassesWindow.join (PassesWindow.join window808 (PassesWindow.join window816 window824)) (PassesWindow.join window832 (PassesWindow.join window840 window848))))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1449
