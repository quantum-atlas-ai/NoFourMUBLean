module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1566.Tables

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1566
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

private theorem window640 : PassesWindow (rowNatTest caps entries) 640 8 := by decide +kernel

private theorem window648 : PassesWindow (rowNatTest caps entries) 648 8 := by decide +kernel

private theorem window656 : PassesWindow (rowNatTest caps entries) 656 8 := by decide +kernel

private theorem window664 : PassesWindow (rowNatTest caps entries) 664 8 := by decide +kernel

private theorem window672 : PassesWindow (rowNatTest caps entries) 672 8 := by decide +kernel

private theorem window680 : PassesWindow (rowNatTest caps entries) 680 8 := by decide +kernel

private theorem window688 : PassesWindow (rowNatTest caps entries) 688 8 := by decide +kernel

private theorem window696 : PassesWindow (rowNatTest caps entries) 696 8 := by decide +kernel

private theorem window704 : PassesWindow (rowNatTest caps entries) 704 8 := by decide +kernel

private theorem window712 : PassesWindow (rowNatTest caps entries) 712 8 := by decide +kernel

private theorem window720 : PassesWindow (rowNatTest caps entries) 720 8 := by decide +kernel

private theorem window728 : PassesWindow (rowNatTest caps entries) 728 8 := by decide +kernel

private theorem window736 : PassesWindow (rowNatTest caps entries) 736 8 := by decide +kernel

private theorem window744 : PassesWindow (rowNatTest caps entries) 744 8 := by decide +kernel

private theorem window752 : PassesWindow (rowNatTest caps entries) 752 8 := by decide +kernel

private theorem window760 : PassesWindow (rowNatTest caps entries) 760 8 := by decide +kernel

theorem group640 : PassesWindow (rowNatTest caps entries) 640 128 :=
  (PassesWindow.join (PassesWindow.join (PassesWindow.join (PassesWindow.join window640 window648) (PassesWindow.join window656 window664)) (PassesWindow.join (PassesWindow.join window672 window680) (PassesWindow.join window688 window696))) (PassesWindow.join (PassesWindow.join (PassesWindow.join window704 window712) (PassesWindow.join window720 window728)) (PassesWindow.join (PassesWindow.join window736 window744) (PassesWindow.join window752 window760))))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1566
