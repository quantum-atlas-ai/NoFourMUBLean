module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1620.CapChunk0000
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1620.VertexChunk0000
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1620.VertexChunk0001
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1620.VertexChunk0002
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1620.VertexChunk0003
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1620.VertexChunk0004

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1620
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

def caps (i : Fin 115) : Cap :=
  (CapChunk0000 i.val)

def entries (i : Fin 607) : Vertex 607 115 :=
  (if i.val < 256 then (if i.val < 128 then (VertexChunk0000 i.val) else (VertexChunk0001 i.val)) else (if i.val < 384 then (VertexChunk0002 i.val) else (if i.val < 512 then (VertexChunk0003 i.val) else (VertexChunk0004 i.val))))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1620
