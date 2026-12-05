module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2690.CapChunk0000
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2690.VertexChunk0000
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2690.VertexChunk0001
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2690.VertexChunk0002

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2690
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

def caps (i : Fin 69) : Cap :=
  (CapChunk0000 i.val)

def entries (i : Fin 330) : Vertex 330 69 :=
  (if i.val < 128 then (VertexChunk0000 i.val) else (if i.val < 256 then (VertexChunk0001 i.val) else (VertexChunk0002 i.val)))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2690
