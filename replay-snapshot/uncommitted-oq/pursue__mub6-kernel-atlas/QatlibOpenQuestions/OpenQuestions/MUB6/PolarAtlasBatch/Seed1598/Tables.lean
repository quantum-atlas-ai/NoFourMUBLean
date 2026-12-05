module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1598.CapChunk0000
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1598.VertexChunk0000

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1598
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

def caps (i : Fin 22) : Cap :=
  (CapChunk0000 i.val)

def entries (i : Fin 83) : Vertex 83 22 :=
  (VertexChunk0000 i.val)

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1598
