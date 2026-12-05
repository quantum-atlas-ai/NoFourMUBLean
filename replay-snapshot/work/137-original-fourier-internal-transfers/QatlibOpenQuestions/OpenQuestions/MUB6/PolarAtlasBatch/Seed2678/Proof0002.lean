module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2678.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2678
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window256 : PassesWindow (rowNatTest caps entries) 256 8 := by decide +kernel

private theorem window264 : PassesWindow (rowNatTest caps entries) 264 8 := by decide +kernel

private theorem window272 : PassesWindow (rowNatTest caps entries) 272 8 := by decide +kernel

theorem group256 : PassesWindow (rowNatTest caps entries) 256 24 :=
  (PassesWindow.join window256 (PassesWindow.join window264 window272))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2678
