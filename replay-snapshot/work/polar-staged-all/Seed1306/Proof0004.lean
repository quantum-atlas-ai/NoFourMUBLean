module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1306.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1306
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

private theorem window624 : PassesWindow (rowNatTest caps entries) 624 8 := by decide +kernel

private theorem window632 : PassesWindow (rowNatTest caps entries) 632 8 := by decide +kernel

theorem group512 : PassesWindow (rowNatTest caps entries) 512 128 :=
  (PassesWindow.join (PassesWindow.join (PassesWindow.join (PassesWindow.join window512 window520) (PassesWindow.join window528 window536)) (PassesWindow.join (PassesWindow.join window544 window552) (PassesWindow.join window560 window568))) (PassesWindow.join (PassesWindow.join (PassesWindow.join window576 window584) (PassesWindow.join window592 window600)) (PassesWindow.join (PassesWindow.join window608 window616) (PassesWindow.join window624 window632))))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1306
