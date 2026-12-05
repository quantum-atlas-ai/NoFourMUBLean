module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1421.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1421
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window256 : PassesWindow (rowNatTest caps entries) 256 8 := by decide +kernel

private theorem window264 : PassesWindow (rowNatTest caps entries) 264 8 := by decide +kernel

theorem group256 : PassesWindow (rowNatTest caps entries) 256 16 :=
  (PassesWindow.join window256 window264)

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1421
