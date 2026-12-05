module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2666.CapChunk0000
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2666.CapChunk0001
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2666.VertexChunk0000
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2666.VertexChunk0001
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2666.VertexChunk0002
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2666.VertexChunk0003
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2666.VertexChunk0004

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2666
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

def caps (i : Fin 129) : Cap :=
  (if i.val < 128 then (CapChunk0000 i.val) else (CapChunk0001 i.val))

def entries (i : Fin 632) : Vertex 632 129 :=
  (if i.val < 256 then (if i.val < 128 then (VertexChunk0000 i.val) else (VertexChunk0001 i.val)) else (if i.val < 384 then (VertexChunk0002 i.val) else (if i.val < 512 then (VertexChunk0003 i.val) else (VertexChunk0004 i.val))))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2666
