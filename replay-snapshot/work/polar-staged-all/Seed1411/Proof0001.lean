module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1411.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1411
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window128 : PassesWindow (rowNatTest caps entries) 128 8 := by decide +kernel

private theorem window136 : PassesWindow (rowNatTest caps entries) 136 8 := by decide +kernel

private theorem window144 : PassesWindow (rowNatTest caps entries) 144 8 := by decide +kernel

private theorem window152 : PassesWindow (rowNatTest caps entries) 152 8 := by decide +kernel

private theorem window160 : PassesWindow (rowNatTest caps entries) 160 8 := by decide +kernel

theorem group128 : PassesWindow (rowNatTest caps entries) 128 40 :=
  (PassesWindow.join (PassesWindow.join window128 window136) (PassesWindow.join window144 (PassesWindow.join window152 window160)))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1411
