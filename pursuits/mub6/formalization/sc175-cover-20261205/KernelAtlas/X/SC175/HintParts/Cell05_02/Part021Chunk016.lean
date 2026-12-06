import KernelAtlas.X.SC175.HintParts.Cell05_02.Part021Chunk008

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
open NoFourMUBs.KernelAtlas
private noncomputable def d4288 : List Nat := [2696958093870241346]
noncomputable def suffix4288 : List Nat := d4288 ++ suffix4289
private noncomputable def low4288 : Nat := 0x256d8518e7401642
noncomputable def p4288 : Nat := low4288 + (2^62)^1 * p4289
theorem ok4288 : unpackL 62 13255 p4288 = suffix4288 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 13254)
    (lo := low4288) (hi := p4289) (front := d4288) (back := suffix4289)
    (by decide +kernel) (by decide +kernel) ok4289

private noncomputable def d4287 : List Nat := [3493526681360213530]
noncomputable def suffix4287 : List Nat := d4287 ++ suffix4288
private noncomputable def low4287 : Nat := 0x307b8001d7d3261a
noncomputable def p4287 : Nat := low4287 + (2^62)^1 * p4288
theorem ok4287 : unpackL 62 13256 p4287 = suffix4287 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 13255)
    (lo := low4287) (hi := p4288) (front := d4287) (back := suffix4288)
    (by decide +kernel) (by decide +kernel) ok4288

private noncomputable def d4286 : List Nat := [2110757265987343930]
noncomputable def suffix4286 : List Nat := d4286 ++ suffix4287
private noncomputable def low4286 : Nat := 0x1d4aea8cd640163a
noncomputable def p4286 : Nat := low4286 + (2^62)^1 * p4287
theorem ok4286 : unpackL 62 13257 p4286 = suffix4286 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 13256)
    (lo := low4286) (hi := p4287) (front := d4286) (back := suffix4287)
    (by decide +kernel) (by decide +kernel) ok4287

private noncomputable def d4285 : List Nat := [2948320402394322010]
noncomputable def suffix4285 : List Nat := d4285 ++ suffix4286
private noncomputable def low4285 : Nat := 0x28ea89c8fcc0145a
noncomputable def p4285 : Nat := low4285 + (2^62)^1 * p4286
theorem ok4285 : unpackL 62 13258 p4285 = suffix4285 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 13257)
    (lo := low4285) (hi := p4286) (front := d4285) (back := suffix4286)
    (by decide +kernel) (by decide +kernel) ok4286

private noncomputable def d4284 : List Nat := [1760316368013570582]
noncomputable def suffix4284 : List Nat := d4284 ++ suffix4285
private noncomputable def low4284 : Nat := 0x186de668ffc13216
noncomputable def p4284 : Nat := low4284 + (2^62)^1 * p4285
theorem ok4284 : unpackL 62 13259 p4284 = suffix4284 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 13258)
    (lo := low4284) (hi := p4285) (front := d4284) (back := suffix4285)
    (by decide +kernel) (by decide +kernel) ok4285

private noncomputable def d4283 : List Nat := [2534635526226202894]
noncomputable def suffix4283 : List Nat := d4283 ++ suffix4284
private noncomputable def low4283 : Nat := 0x232cd594ffcc510e
noncomputable def p4283 : Nat := low4283 + (2^62)^1 * p4284
theorem ok4283 : unpackL 62 13260 p4283 = suffix4283 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 13259)
    (lo := low4283) (hi := p4284) (front := d4283) (back := suffix4284)
    (by decide +kernel) (by decide +kernel) ok4284

private noncomputable def d4282 : List Nat := [2849319868245743522]
noncomputable def suffix4282 : List Nat := d4282 ++ suffix4283
private noncomputable def low4282 : Nat := 0x278ad152e64017a2
noncomputable def p4282 : Nat := low4282 + (2^62)^1 * p4283
theorem ok4282 : unpackL 62 13261 p4282 = suffix4282 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 13260)
    (lo := low4282) (hi := p4283) (front := d4282) (back := suffix4283)
    (by decide +kernel) (by decide +kernel) ok4283

private noncomputable def d4249 : List Nat := [0, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243]
noncomputable def suffix4249 : List Nat := d4249 ++ suffix4282
private noncomputable def low4249 : Nat := 0xf300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc000000000000000
noncomputable def p4249 : Nat := low4249 + (2^62)^33 * p4282
theorem ok4249 : unpackL 62 13294 p4249 = suffix4249 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 13261)
    (lo := low4249) (hi := p4282) (front := d4249) (back := suffix4282)
    (by decide +kernel) (by decide +kernel) ok4282


end NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
