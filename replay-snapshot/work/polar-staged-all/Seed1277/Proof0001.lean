module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1277.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1277
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window128 : PassesWindow (rowNatTest caps entries) 128 8 := by decide +kernel

private theorem window136 : PassesWindow (rowNatTest caps entries) 136 8 := by decide +kernel

private theorem window144 : PassesWindow (rowNatTest caps entries) 144 8 := by decide +kernel

private theorem window152 : PassesWindow (rowNatTest caps entries) 152 8 := by decide +kernel

private theorem window160 : PassesWindow (rowNatTest caps entries) 160 8 := by decide +kernel

private theorem window168 : PassesWindow (rowNatTest caps entries) 168 4 := by decide +kernel

theorem group128 : PassesWindow (rowNatTest caps entries) 128 44 :=
  (PassesWindow.join (PassesWindow.join window128 (PassesWindow.join window136 window144)) (PassesWindow.join window152 (PassesWindow.join window160 window168)))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1277
