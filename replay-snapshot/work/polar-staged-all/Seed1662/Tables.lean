module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1662.CapChunk0000
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1662.VertexChunk0000
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1662.VertexChunk0001
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1662.VertexChunk0002
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1662.VertexChunk0003

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1662
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

def caps (i : Fin 92) : Cap :=
  (CapChunk0000 i.val)

def entries (i : Fin 457) : Vertex 457 92 :=
  (if i.val < 256 then (if i.val < 128 then (VertexChunk0000 i.val) else (VertexChunk0001 i.val)) else (if i.val < 384 then (VertexChunk0002 i.val) else (VertexChunk0003 i.val)))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1662
