module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2649.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2649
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

private theorem window600 : PassesWindow (rowNatTest caps entries) 600 8 := by decide +kernel

private theorem window608 : PassesWindow (rowNatTest caps entries) 608 8 := by decide +kernel

private theorem window616 : PassesWindow (rowNatTest caps entries) 616 8 := by decide +kernel

private theorem window624 : PassesWindow (rowNatTest caps entries) 624 6 := by decide +kernel

theorem group512 : PassesWindow (rowNatTest caps entries) 512 118 :=
  (PassesWindow.join (PassesWindow.join (PassesWindow.join window512 (PassesWindow.join window520 window528)) (PassesWindow.join (PassesWindow.join window536 window544) (PassesWindow.join window552 window560))) (PassesWindow.join (PassesWindow.join (PassesWindow.join window568 window576) (PassesWindow.join window584 window592)) (PassesWindow.join (PassesWindow.join window600 window608) (PassesWindow.join window616 window624))))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2649
