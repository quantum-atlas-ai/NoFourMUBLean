import KernelAtlas.X.SC175.HintParts.Cell05_02.Part018Chunk008

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
open NoFourMUBs.KernelAtlas
private noncomputable def d6223 : List Nat := [0, 123, 123, 123, 123, 387, 123, 123, 123, 123]
noncomputable def suffix6223 : List Nat := d6223 ++ suffix6233
private noncomputable def low6223 : Nat := 0x1ec00000000000007b00000000000001ec00000000000007b000000000000060c00000000000007b00000000000001ec00000000000007b00000000000001ec000000000000000
noncomputable def p6223 : Nat := low6223 + (2^62)^10 * p6233
theorem ok6223 : unpackL 62 11320 p6223 = suffix6223 :=
  PackedSteps.concat (w := 62) (n := 10) (m := 11310)
    (lo := low6223) (hi := p6233) (front := d6223) (back := suffix6233)
    (by decide +kernel) (by decide +kernel) ok6233

private noncomputable def d6196 : List Nat := [0, 387, 387, 17, 503, 387, 387, 17, 387, 387, 4373000611440590198, 387, 387, 387, 503, 387, 387, 387, 503, 503, 387, 387, 4607653315558030074, 4607424814405999622, 387, 387, 4607284257297873898]
noncomputable def suffix6196 : List Nat := d6196 ++ suffix6223
private noncomputable def low6196 : Nat := 0x3ff05c9f1f7d3bea000000000000060c000000000000183ffc371d47ff5701bff1ac4731fcbafa000000000000060c00000000000018300000000000007dc0000000000001f7000000000000060c000000000000183000000000000060c0000000000001f7000000000000060c000000000000183000000000000060fcb004e30f7b7d76000000000000060c0000000000001830000000000000044000000000000183000000000000060c0000000000001f70000000000000044000000000000183000000000000060c000000000000000
noncomputable def p6196 : Nat := low6196 + (2^62)^27 * p6223
theorem ok6196 : unpackL 62 11347 p6196 = suffix6196 :=
  PackedSteps.concat (w := 62) (n := 27) (m := 11320)
    (lo := low6196) (hi := p6223) (front := d6196) (back := suffix6223)
    (by decide +kernel) (by decide +kernel) ok6223

private noncomputable def d6195 : List Nat := [4607266554553801122]
noncomputable def suffix6195 : List Nat := d6195 ++ suffix6196
private noncomputable def low6195 : Nat := 0x3ff04c8561b799a2
noncomputable def p6195 : Nat := low6195 + (2^62)^1 * p6196
theorem ok6195 : unpackL 62 11348 p6195 = suffix6195 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 11347)
    (lo := low6195) (hi := p6196) (front := d6195) (back := suffix6196)
    (by decide +kernel) (by decide +kernel) ok6196

private noncomputable def d6164 : List Nat := [0, 387, 123, 387, 123, 387, 123, 387, 123, 387, 123, 387, 387, 123, 123, 387, 123, 387, 123, 123, 123, 387, 123, 387, 123, 387, 123, 387, 123, 387, 123]
noncomputable def suffix6164 : List Nat := d6164 ++ suffix6195
private noncomputable def low6164 : Nat := 0x7b000000000000060c00000000000007b000000000000060c00000000000007b000000000000060c00000000000007b000000000000060c00000000000007b000000000000060c00000000000007b00000000000001ec00000000000007b000000000000060c00000000000007b000000000000060c00000000000007b00000000000001ec000000000000183000000000000060c00000000000007b000000000000060c00000000000007b000000000000060c00000000000007b000000000000060c00000000000007b000000000000060c00000000000007b000000000000060c000000000000000
noncomputable def p6164 : Nat := low6164 + (2^62)^31 * p6195
theorem ok6164 : unpackL 62 11379 p6164 = suffix6164 :=
  PackedSteps.concat (w := 62) (n := 31) (m := 11348)
    (lo := low6164) (hi := p6195) (front := d6164) (back := suffix6195)
    (by decide +kernel) (by decide +kernel) ok6195

private noncomputable def d6163 : List Nat := [4347134731162809970]
noncomputable def suffix6163 : List Nat := d6163 ++ suffix6164
private noncomputable def low6163 : Nat := 0x3c54200181b8f672
noncomputable def p6163 : Nat := low6163 + (2^62)^1 * p6164
theorem ok6163 : unpackL 62 11380 p6163 = suffix6163 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 11379)
    (lo := low6163) (hi := p6164) (front := d6163) (back := suffix6164)
    (by decide +kernel) (by decide +kernel) ok6164

private noncomputable def d6156 : List Nat := [0, 17, 503, 503, 387, 503, 17]
noncomputable def suffix6156 : List Nat := d6156 ++ suffix6163
private noncomputable def low6156 : Nat := 0x1100000000000007dc00000000000018300000000000007dc0000000000001f70000000000000044000000000000000
noncomputable def p6156 : Nat := low6156 + (2^62)^7 * p6163
theorem ok6156 : unpackL 62 11387 p6156 = suffix6156 :=
  PackedSteps.concat (w := 62) (n := 7) (m := 11380)
    (lo := low6156) (hi := p6163) (front := d6156) (back := suffix6163)
    (by decide +kernel) (by decide +kernel) ok6163

private noncomputable def d6140 : List Nat := [0, 387, 387, 123, 387, 387, 123, 503, 387, 17, 387, 123, 387, 123, 123, 1950184471273665542]
noncomputable def suffix6140 : List Nat := d6140 ++ suffix6156
private noncomputable def low6140 : Nat := 0x6c41c9c6c2ffd01800000000000007b00000000000001ec00000000000018300000000000001ec000000000000183000000000000004400000000000018300000000000007dc00000000000007b000000000000060c00000000000018300000000000001ec000000000000183000000000000060c000000000000000
noncomputable def p6140 : Nat := low6140 + (2^62)^16 * p6156
theorem ok6140 : unpackL 62 11403 p6140 = suffix6140 :=
  PackedSteps.concat (w := 62) (n := 16) (m := 11387)
    (lo := low6140) (hi := p6156) (front := d6140) (back := suffix6156)
    (by decide +kernel) (by decide +kernel) ok6156

private noncomputable def d6139 : List Nat := [4165835773862876258]
noncomputable def suffix6139 : List Nat := d6139 ++ suffix6140
private noncomputable def low6139 : Nat := 0x39d0059095b61462
noncomputable def p6139 : Nat := low6139 + (2^62)^1 * p6140
theorem ok6139 : unpackL 62 11404 p6139 = suffix6139 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 11403)
    (lo := low6139) (hi := p6140) (front := d6139) (back := suffix6140)
    (by decide +kernel) (by decide +kernel) ok6140


end NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
