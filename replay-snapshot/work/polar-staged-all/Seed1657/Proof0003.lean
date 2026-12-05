module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1657.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1657
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window384 : PassesWindow (rowNatTest caps entries) 384 8 := by decide +kernel

private theorem window392 : PassesWindow (rowNatTest caps entries) 392 8 := by decide +kernel

private theorem window400 : PassesWindow (rowNatTest caps entries) 400 8 := by decide +kernel

private theorem window408 : PassesWindow (rowNatTest caps entries) 408 8 := by decide +kernel

private theorem window416 : PassesWindow (rowNatTest caps entries) 416 8 := by decide +kernel

private theorem window424 : PassesWindow (rowNatTest caps entries) 424 8 := by decide +kernel

private theorem window432 : PassesWindow (rowNatTest caps entries) 432 8 := by decide +kernel

private theorem window440 : PassesWindow (rowNatTest caps entries) 440 8 := by decide +kernel

private theorem window448 : PassesWindow (rowNatTest caps entries) 448 8 := by decide +kernel

private theorem window456 : PassesWindow (rowNatTest caps entries) 456 8 := by decide +kernel

private theorem window464 : PassesWindow (rowNatTest caps entries) 464 8 := by decide +kernel

private theorem window472 : PassesWindow (rowNatTest caps entries) 472 8 := by decide +kernel

private theorem window480 : PassesWindow (rowNatTest caps entries) 480 8 := by decide +kernel

private theorem window488 : PassesWindow (rowNatTest caps entries) 488 2 := by decide +kernel

theorem group384 : PassesWindow (rowNatTest caps entries) 384 106 :=
  (PassesWindow.join (PassesWindow.join (PassesWindow.join window384 (PassesWindow.join window392 window400)) (PassesWindow.join (PassesWindow.join window408 window416) (PassesWindow.join window424 window432))) (PassesWindow.join (PassesWindow.join window440 (PassesWindow.join window448 window456)) (PassesWindow.join (PassesWindow.join window464 window472) (PassesWindow.join window480 window488))))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1657
