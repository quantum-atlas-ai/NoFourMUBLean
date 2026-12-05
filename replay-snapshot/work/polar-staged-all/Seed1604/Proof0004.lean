module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1604.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1604
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window512 : PassesWindow (rowNatTest caps entries) 512 8 := by decide +kernel

private theorem window520 : PassesWindow (rowNatTest caps entries) 520 8 := by decide +kernel

private theorem window528 : PassesWindow (rowNatTest caps entries) 528 8 := by decide +kernel

private theorem window536 : PassesWindow (rowNatTest caps entries) 536 8 := by decide +kernel

private theorem window544 : PassesWindow (rowNatTest caps entries) 544 8 := by decide +kernel

private theorem window552 : PassesWindow (rowNatTest caps entries) 552 8 := by decide +kernel

private theorem window560 : PassesWindow (rowNatTest caps entries) 560 7 := by decide +kernel

theorem group512 : PassesWindow (rowNatTest caps entries) 512 55 :=
  (PassesWindow.join (PassesWindow.join window512 (PassesWindow.join window520 window528)) (PassesWindow.join (PassesWindow.join window536 window544) (PassesWindow.join window552 window560)))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1604
