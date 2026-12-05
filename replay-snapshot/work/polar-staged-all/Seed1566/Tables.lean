module

public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1566.CapChunk0000
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1566.CapChunk0001
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1566.VertexChunk0000
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1566.VertexChunk0001
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1566.VertexChunk0002
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1566.VertexChunk0003
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1566.VertexChunk0004
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1566.VertexChunk0005
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1566.VertexChunk0006
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1566.VertexChunk0007
public import QatlibOpenQuestions.OpenQuestions.MUB6.PolarAtlasBatch.Seed1566.VertexChunk0008

@[expose] public section
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1566
open QatlibOpenQuestions.MUB6.SeedAtlas.Polar

def caps (i : Fin 206) : Cap :=
  (if i.val < 128 then (CapChunk0000 i.val) else (CapChunk0001 i.val))

def entries (i : Fin 1128) : Vertex 1128 206 :=
  (if i.val < 512 then (if i.val < 256 then (if i.val < 128 then (VertexChunk0000 i.val) else (VertexChunk0001 i.val)) else (if i.val < 384 then (VertexChunk0002 i.val) else (VertexChunk0003 i.val))) else (if i.val < 768 then (if i.val < 640 then (VertexChunk0004 i.val) else (VertexChunk0005 i.val)) else (if i.val < 896 then (VertexChunk0006 i.val) else (if i.val < 1024 then (VertexChunk0007 i.val) else (VertexChunk0008 i.val)))))

end QatlibOpenQuestions.MUB6.SeedAtlas.Polar.Generated.Seed1566
