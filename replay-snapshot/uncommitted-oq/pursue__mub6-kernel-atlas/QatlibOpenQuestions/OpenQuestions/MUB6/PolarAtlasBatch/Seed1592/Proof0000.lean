module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1592.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1592
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window0 : PassesWindow (rowNatTest caps entries) 0 8 := by decide +kernel

private theorem window8 : PassesWindow (rowNatTest caps entries) 8 8 := by decide +kernel

private theorem window16 : PassesWindow (rowNatTest caps entries) 16 8 := by decide +kernel

private theorem window24 : PassesWindow (rowNatTest caps entries) 24 8 := by decide +kernel

private theorem window32 : PassesWindow (rowNatTest caps entries) 32 1 := by decide +kernel

theorem group0 : PassesWindow (rowNatTest caps entries) 0 33 :=
  (PassesWindow.join (PassesWindow.join window0 window8) (PassesWindow.join window16 (PassesWindow.join window24 window32)))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1592
