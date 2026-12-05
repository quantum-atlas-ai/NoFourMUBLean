module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1257.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1257
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window128 : PassesWindow (rowNatTest caps entries) 128 2 := by decide +kernel

theorem group128 : PassesWindow (rowNatTest caps entries) 128 2 :=
  window128

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1257
