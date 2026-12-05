module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1637.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1637
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window512 : PassesWindow (rowNatTest caps entries) 512 8 := by decide +kernel

private theorem window520 : PassesWindow (rowNatTest caps entries) 520 8 := by decide +kernel

private theorem window528 : PassesWindow (rowNatTest caps entries) 528 8 := by decide +kernel

private theorem window536 : PassesWindow (rowNatTest caps entries) 536 4 := by decide +kernel

theorem group512 : PassesWindow (rowNatTest caps entries) 512 28 :=
  (PassesWindow.join (PassesWindow.join window512 window520) (PassesWindow.join window528 window536))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1637
