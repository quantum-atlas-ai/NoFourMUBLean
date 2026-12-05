module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1407.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1407
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window384 : PassesWindow (rowNatTest caps entries) 384 8 := by decide +kernel

private theorem window392 : PassesWindow (rowNatTest caps entries) 392 8 := by decide +kernel

private theorem window400 : PassesWindow (rowNatTest caps entries) 400 8 := by decide +kernel

private theorem window408 : PassesWindow (rowNatTest caps entries) 408 5 := by decide +kernel

theorem group384 : PassesWindow (rowNatTest caps entries) 384 29 :=
  (PassesWindow.join (PassesWindow.join window384 window392) (PassesWindow.join window400 window408))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1407
