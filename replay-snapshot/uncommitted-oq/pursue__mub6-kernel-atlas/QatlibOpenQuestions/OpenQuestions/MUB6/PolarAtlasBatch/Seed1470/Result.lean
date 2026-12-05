module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1470.Proof0000
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1470.Proof0001
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1470.Proof0002
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1470.Proof0003

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1470
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

theorem sphereCovered {r : ℝ} (hr : 0 < r) {w : Fin 4 → ℝ}
    (hw : Real.sqrt (∑ j, w j ^ 2) = r) : ∃ j : Fin 102, (caps j).Hits r w :=
  hits_of_window caps entries (PassesWindow.join (PassesWindow.join group0 group128) (PassesWindow.join group256 group384)) hr hw

#print axioms sphereCovered

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1470
