module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1390.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1390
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

private theorem window488 : PassesWindow (rowNatTest caps entries) 488 8 := by decide +kernel

private theorem window496 : PassesWindow (rowNatTest caps entries) 496 8 := by decide +kernel

private theorem window504 : PassesWindow (rowNatTest caps entries) 504 8 := by decide +kernel

theorem group384 : PassesWindow (rowNatTest caps entries) 384 128 :=
  (PassesWindow.join (PassesWindow.join (PassesWindow.join (PassesWindow.join window384 window392) (PassesWindow.join window400 window408)) (PassesWindow.join (PassesWindow.join window416 window424) (PassesWindow.join window432 window440))) (PassesWindow.join (PassesWindow.join (PassesWindow.join window448 window456) (PassesWindow.join window464 window472)) (PassesWindow.join (PassesWindow.join window480 window488) (PassesWindow.join window496 window504))))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1390
