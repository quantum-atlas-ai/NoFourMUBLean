module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasFirstJacobian
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasNormalInverseBound
public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSeedZeroFrame

/-!
# The actual projected tangent of the first published seed
oq_supports: mub6
-/

@[expose] public section

open Matrix
namespace QatlibOpenQuestions.MUB6.SeedAtlas.FirstTangent

open NormalBasis NormalGram StoredJacobian ExactCenterGram Neighborhood.Seed0

noncomputable def seedFrame : Matrix Cell (Fin 4) ℝ := fun p j => coordinate (seedCell j) p.1 p.2
noncomputable def parameterPart : Matrix Cell (Fin 4) ℝ := seedFrame * lift originalFrame
noncomputable def tangent (h : H6) : Matrix Cell (Fin 4) ℝ :=
  (seedFrame-frame*(NormalGram.Seed0.canonicalLeft (normalJac h)*(jac h*seedFrame))) * lift originalFrame

end QatlibOpenQuestions.MUB6.SeedAtlas.FirstTangent
