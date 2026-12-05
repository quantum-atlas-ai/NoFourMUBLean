module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1566.Proof0000
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1566.Proof0001
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1566.Proof0002
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1566.Proof0003
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1566.Proof0004
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1566.Proof0005
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1566.Proof0006
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1566.Proof0007
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1566.Proof0008

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1566
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

theorem sphereCovered {r : ℝ} (hr : 0 < r) {w : Fin 4 → ℝ}
    (hw : Real.sqrt (∑ j, w j ^ 2) = r) : ∃ j : Fin 206, (caps j).Hits r w :=
  hits_of_window caps entries (PassesWindow.join (PassesWindow.join (PassesWindow.join group0 group128) (PassesWindow.join group256 group384)) (PassesWindow.join (PassesWindow.join group512 group640) (PassesWindow.join group768 (PassesWindow.join group896 group1024)))) hr hw

#print axioms sphereCovered

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1566
