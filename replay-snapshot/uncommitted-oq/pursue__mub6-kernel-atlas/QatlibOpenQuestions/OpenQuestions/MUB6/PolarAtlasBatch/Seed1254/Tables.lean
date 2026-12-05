module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1254.CapChunk0000
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1254.CapChunk0001
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1254.VertexChunk0000
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1254.VertexChunk0001
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1254.VertexChunk0002
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1254.VertexChunk0003
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1254.VertexChunk0004
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1254.VertexChunk0005

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1254
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

def caps (i : Fin 129) : Cap :=
  (if i.val < 128 then (CapChunk0000 i.val) else (CapChunk0001 i.val))

def entries (i : Fin 653) : Vertex 653 129 :=
  (if i.val < 384 then (if i.val < 128 then (VertexChunk0000 i.val) else (if i.val < 256 then (VertexChunk0001 i.val) else (VertexChunk0002 i.val))) else (if i.val < 512 then (VertexChunk0003 i.val) else (if i.val < 640 then (VertexChunk0004 i.val) else (VertexChunk0005 i.val))))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1254
