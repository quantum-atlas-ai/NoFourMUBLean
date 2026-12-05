module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2657.CapChunk0000
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2657.VertexChunk0000
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed2657.VertexChunk0001

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2657
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

def caps (i : Fin 43) : Cap :=
  (CapChunk0000 i.val)

def entries (i : Fin 190) : Vertex 190 43 :=
  (if i.val < 128 then (VertexChunk0000 i.val) else (VertexChunk0001 i.val))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed2657
