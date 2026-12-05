module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2346.CapChunk0000
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2346.VertexChunk0000
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2346.VertexChunk0001
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2346.VertexChunk0002

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2346
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

def caps (i : Fin 58) : Cap :=
  (CapChunk0000 i.val)

def entries (i : Fin 275) : Vertex 275 58 :=
  (if i.val < 128 then (VertexChunk0000 i.val) else (if i.val < 256 then (VertexChunk0001 i.val) else (VertexChunk0002 i.val)))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2346
