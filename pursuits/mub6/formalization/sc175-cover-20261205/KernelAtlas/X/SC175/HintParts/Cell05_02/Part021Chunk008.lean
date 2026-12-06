import KernelAtlas.X.SC175.HintParts.Cell05_02.Part021Chunk000

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
open NoFourMUBs.KernelAtlas
private noncomputable def d4311 : List Nat := [0, 13, 3475098865637368874, 3735850246860547618]
noncomputable def suffix4311 : List Nat := d4311 ++ suffix4315
private noncomputable def low4311 : Nat := 0xcf61a00648b6988b03a0801a5ada42a0000000000000034000000000000000
noncomputable def p4311 : Nat := low4311 + (2^62)^4 * p4315
theorem ok4311 : unpackL 62 13232 p4311 = suffix4311 :=
  PackedSteps.concat (w := 62) (n := 4) (m := 13228)
    (lo := low4311) (hi := p4315) (front := d4311) (back := suffix4315)
    (by decide +kernel) (by decide +kernel) ok4315

private noncomputable def d4308 : List Nat := [0, 3030126776680194054, 2390862800624115718]
noncomputable def suffix4308 : List Nat := d4308 ++ suffix4311
private noncomputable def low4308 : Nat := 0x212e0d0cc1e56006a834b0ff11b08018000000000000000
noncomputable def p4308 : Nat := low4308 + (2^62)^3 * p4311
theorem ok4308 : unpackL 62 13235 p4308 = suffix4308 :=
  PackedSteps.concat (w := 62) (n := 3) (m := 13232)
    (lo := low4308) (hi := p4311) (front := d4308) (back := suffix4311)
    (by decide +kernel) (by decide +kernel) ok4311

private noncomputable def d4307 : List Nat := [3020367244726797786]
noncomputable def suffix4307 : List Nat := d4307 ++ suffix4308
private noncomputable def low4307 : Nat := 0x29ea8001a92a85da
noncomputable def p4307 : Nat := low4307 + (2^62)^1 * p4308
theorem ok4307 : unpackL 62 13236 p4307 = suffix4307 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 13235)
    (lo := low4307) (hi := p4308) (front := d4307) (back := suffix4308)
    (by decide +kernel) (by decide +kernel) ok4308

private noncomputable def d4306 : List Nat := [0]
noncomputable def suffix4306 : List Nat := d4306 ++ suffix4307
private noncomputable def low4306 : Nat := 0x0
noncomputable def p4306 : Nat := low4306 + (2^62)^1 * p4307
theorem ok4306 : unpackL 62 13237 p4306 = suffix4306 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 13236)
    (lo := low4306) (hi := p4307) (front := d4306) (back := suffix4307)
    (by decide +kernel) (by decide +kernel) ok4307

private noncomputable def d4292 : List Nat := [0, 243, 243, 1868578062414581766, 1238180492373987638, 243, 243, 243, 243, 243, 243, 243, 243, 5]
noncomputable def suffix4292 : List Nat := d4292 ++ suffix4306
private noncomputable def low4292 : Nat := 0x140000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cd12ee698ffc5113667ba1763f53c40180000000000000f300000000000003cc000000000000000
noncomputable def p4292 : Nat := low4292 + (2^62)^14 * p4306
theorem ok4292 : unpackL 62 13251 p4292 = suffix4292 :=
  PackedSteps.concat (w := 62) (n := 14) (m := 13237)
    (lo := low4292) (hi := p4306) (front := d4292) (back := suffix4306)
    (by decide +kernel) (by decide +kernel) ok4306

private noncomputable def d4291 : List Nat := [4610903753493734414]
noncomputable def suffix4291 : List Nat := d4291 ++ suffix4292
private noncomputable def low4291 : Nat := 0x3ffd3888c082640e
noncomputable def p4291 : Nat := low4291 + (2^62)^1 * p4292
theorem ok4291 : unpackL 62 13252 p4291 = suffix4291 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 13251)
    (lo := low4291) (hi := p4292) (front := d4291) (back := suffix4292)
    (by decide +kernel) (by decide +kernel) ok4292

private noncomputable def d4290 : List Nat := [2336873000924643334]
noncomputable def suffix4290 : List Nat := d4290 ++ suffix4291
private noncomputable def low4290 : Nat := 0x206e3d9cf1508006
noncomputable def p4290 : Nat := low4290 + (2^62)^1 * p4291
theorem ok4290 : unpackL 62 13253 p4290 = suffix4290 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 13252)
    (lo := low4290) (hi := p4291) (front := d4290) (back := suffix4291)
    (by decide +kernel) (by decide +kernel) ok4291

private noncomputable def d4289 : List Nat := [3039055370071556102]
noncomputable def suffix4289 : List Nat := d4289 ++ suffix4290
private noncomputable def low4289 : Nat := 0x2a2ce4c1e9dbc006
noncomputable def p4289 : Nat := low4289 + (2^62)^1 * p4290
theorem ok4289 : unpackL 62 13254 p4289 = suffix4289 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 13253)
    (lo := low4289) (hi := p4290) (front := d4289) (back := suffix4290)
    (by decide +kernel) (by decide +kernel) ok4290


end NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
