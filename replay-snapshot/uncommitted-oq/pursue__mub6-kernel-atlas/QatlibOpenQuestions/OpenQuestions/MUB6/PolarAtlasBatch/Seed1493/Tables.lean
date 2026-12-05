module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1493.CapChunk0000
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1493.VertexChunk0000
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1493.VertexChunk0001

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1493
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

def caps (i : Fin 53) : Cap :=
  (CapChunk0000 i.val)

def entries (i : Fin 244) : Vertex 244 53 :=
  (if i.val < 128 then (VertexChunk0000 i.val) else (VertexChunk0001 i.val))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1493
