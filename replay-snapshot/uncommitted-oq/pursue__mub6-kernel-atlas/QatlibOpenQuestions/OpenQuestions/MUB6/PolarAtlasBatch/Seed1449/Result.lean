module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1449.Proof0000
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1449.Proof0001
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1449.Proof0002
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1449.Proof0003
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1449.Proof0004
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1449.Proof0005
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1449.Proof0006

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1449
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

theorem sphereCovered {r : ℝ} (hr : 0 < r) {w : Fin 4 → ℝ}
    (hw : Real.sqrt (∑ j, w j ^ 2) = r) : ∃ j : Fin 168, (caps j).Hits r w :=
  hits_of_window caps entries (PassesWindow.join (PassesWindow.join group0 (PassesWindow.join group128 group256)) (PassesWindow.join (PassesWindow.join group384 group512) (PassesWindow.join group640 group768))) hr hw

#print axioms sphereCovered

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1449
