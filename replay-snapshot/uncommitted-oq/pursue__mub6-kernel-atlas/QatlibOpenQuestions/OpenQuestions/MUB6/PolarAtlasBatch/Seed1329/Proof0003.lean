module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1329.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1329
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window384 : PassesWindow (rowNatTest caps entries) 384 7 := by decide +kernel

theorem group384 : PassesWindow (rowNatTest caps entries) 384 7 :=
  window384

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1329
