module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1669.CapChunk0000
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1669.VertexChunk0000

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1669
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

def caps (i : Fin 21) : Cap :=
  (CapChunk0000 i.val)

def entries (i : Fin 82) : Vertex 82 21 :=
  (VertexChunk0000 i.val)

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1669
