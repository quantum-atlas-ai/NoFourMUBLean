module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1628.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1628
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window384 : PassesWindow (rowNatTest caps entries) 384 8 := by decide +kernel

private theorem window392 : PassesWindow (rowNatTest caps entries) 392 3 := by decide +kernel

theorem group384 : PassesWindow (rowNatTest caps entries) 384 11 :=
  (PassesWindow.join window384 window392)

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1628
