module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1509.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1509
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window128 : PassesWindow (rowNatTest caps entries) 128 3 := by decide +kernel

theorem group128 : PassesWindow (rowNatTest caps entries) 128 3 :=
  window128

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1509
