module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2688.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2688
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window512 : PassesWindow (rowNatTest caps entries) 512 1 := by decide +kernel

theorem group512 : PassesWindow (rowNatTest caps entries) 512 1 :=
  window512

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2688
