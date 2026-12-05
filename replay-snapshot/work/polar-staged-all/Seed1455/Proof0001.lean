module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1455.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1455
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window128 : PassesWindow (rowNatTest caps entries) 128 8 := by decide +kernel

private theorem window136 : PassesWindow (rowNatTest caps entries) 136 8 := by decide +kernel

private theorem window144 : PassesWindow (rowNatTest caps entries) 144 4 := by decide +kernel

theorem group128 : PassesWindow (rowNatTest caps entries) 128 20 :=
  (PassesWindow.join window128 (PassesWindow.join window136 window144))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1455
