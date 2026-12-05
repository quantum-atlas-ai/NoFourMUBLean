module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2569.CapChunk0000
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2569.VertexChunk0000
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2569.VertexChunk0001
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2569.VertexChunk0002

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2569
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

def caps (i : Fin 55) : Cap :=
  (CapChunk0000 i.val)

def entries (i : Fin 261) : Vertex 261 55 :=
  (if i.val < 128 then (VertexChunk0000 i.val) else (if i.val < 256 then (VertexChunk0001 i.val) else (VertexChunk0002 i.val)))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2569
