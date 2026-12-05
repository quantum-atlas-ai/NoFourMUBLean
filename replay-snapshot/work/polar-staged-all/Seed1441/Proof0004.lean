module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1441.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1441
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window512 : PassesWindow (rowNatTest caps entries) 512 8 := by decide +kernel

private theorem window520 : PassesWindow (rowNatTest caps entries) 520 8 := by decide +kernel

private theorem window528 : PassesWindow (rowNatTest caps entries) 528 8 := by decide +kernel

private theorem window536 : PassesWindow (rowNatTest caps entries) 536 8 := by decide +kernel

private theorem window544 : PassesWindow (rowNatTest caps entries) 544 8 := by decide +kernel

private theorem window552 : PassesWindow (rowNatTest caps entries) 552 8 := by decide +kernel

private theorem window560 : PassesWindow (rowNatTest caps entries) 560 8 := by decide +kernel

private theorem window568 : PassesWindow (rowNatTest caps entries) 568 8 := by decide +kernel

private theorem window576 : PassesWindow (rowNatTest caps entries) 576 8 := by decide +kernel

private theorem window584 : PassesWindow (rowNatTest caps entries) 584 8 := by decide +kernel

private theorem window592 : PassesWindow (rowNatTest caps entries) 592 8 := by decide +kernel

theorem group512 : PassesWindow (rowNatTest caps entries) 512 88 :=
  (PassesWindow.join (PassesWindow.join (PassesWindow.join window512 window520) (PassesWindow.join window528 (PassesWindow.join window536 window544))) (PassesWindow.join (PassesWindow.join window552 (PassesWindow.join window560 window568)) (PassesWindow.join window576 (PassesWindow.join window584 window592))))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1441
