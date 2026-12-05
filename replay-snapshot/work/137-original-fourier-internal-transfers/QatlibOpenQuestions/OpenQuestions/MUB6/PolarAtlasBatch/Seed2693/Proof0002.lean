module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2693.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2693
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window256 : PassesWindow (rowNatTest caps entries) 256 6 := by decide +kernel

theorem group256 : PassesWindow (rowNatTest caps entries) 256 6 :=
  window256

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2693
