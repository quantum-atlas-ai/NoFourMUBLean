import KernelAtlas.X.SC175.HintParts.Cell00_09.Part026Chunk000

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_09
open NoFourMUBs.KernelAtlas
private noncomputable def d1398 : List Nat := [0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567]
noncomputable def suffix1398 : List Nat := d1398 ++ suffix1425
private noncomputable def low1398 : Nat := 0x23700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc000000000000000
noncomputable def p1398 : Nat := low1398 + (2^62)^27 * p1425
theorem ok1398 : unpackL 62 16145 p1398 = suffix1398 :=
  PackedSteps.concat (w := 62) (n := 27) (m := 16118)
    (lo := low1398) (hi := p1425) (front := d1398) (back := suffix1425)
    (by decide +kernel) (by decide +kernel) ok1425

private noncomputable def d1369 : List Nat := [0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 9, 567, 4609759836304267274, 947, 9, 567, 693075848895907370, 947, 9, 567, 947, 947, 947, 567, 947]
noncomputable def suffix1369 : List Nat := d1369 ++ suffix1398
private noncomputable def low1369 : Nat := 0x3b300000000000008dc0000000000003b30000000000000ecc0000000000003b300000000000008dc0000000000000090000000000000ecc99e4ccfffd7c62a00000000000008dc0000000000000090000000000000ecfff92825c6c7580a00000000000008dc0000000000000090000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc000000000000000
noncomputable def p1369 : Nat := low1369 + (2^62)^29 * p1398
theorem ok1369 : unpackL 62 16174 p1369 = suffix1369 :=
  PackedSteps.concat (w := 62) (n := 29) (m := 16145)
    (lo := low1369) (hi := p1398) (front := d1369) (back := suffix1398)
    (by decide +kernel) (by decide +kernel) ok1398

private noncomputable def d1336 : List Nat := [0, 947, 947, 947, 567, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 567, 567, 947, 947, 947, 567, 947, 947, 947, 567, 947, 947, 947, 567]
noncomputable def suffix1336 : List Nat := d1336 ++ suffix1369
private noncomputable def low1336 : Nat := 0x2370000000000000ecc0000000000003b30000000000000ecc0000000000002370000000000000ecc0000000000003b30000000000000ecc0000000000002370000000000000ecc0000000000003b30000000000000ecc00000000000023700000000000008dc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000002370000000000000ecc0000000000003b30000000000000ecc000000000000000
noncomputable def p1336 : Nat := low1336 + (2^62)^33 * p1369
theorem ok1336 : unpackL 62 16207 p1336 = suffix1336 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 16174)
    (lo := low1336) (hi := p1369) (front := d1336) (back := suffix1369)
    (by decide +kernel) (by decide +kernel) ok1369

private noncomputable def d1335 : List Nat := [4277214588430440906]
noncomputable def suffix1335 : List Nat := d1335 ++ suffix1336
private noncomputable def low1335 : Nat := 0x3b5bb801ab83d9ca
noncomputable def p1335 : Nat := low1335 + (2^62)^1 * p1336
theorem ok1335 : unpackL 62 16208 p1335 = suffix1335 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16207)
    (lo := low1335) (hi := p1336) (front := d1335) (back := suffix1336)
    (by decide +kernel) (by decide +kernel) ok1336

private noncomputable def d1334 : List Nat := [4511556001144510706]
noncomputable def suffix1334 : List Nat := d1334 ++ suffix1335
private noncomputable def low1334 : Nat := 0x3e9c4447a08018f2
noncomputable def p1334 : Nat := low1334 + (2^62)^1 * p1335
theorem ok1334 : unpackL 62 16209 p1334 = suffix1334 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16208)
    (lo := low1334) (hi := p1335) (front := d1334) (back := suffix1335)
    (by decide +kernel) (by decide +kernel) ok1335

private noncomputable def d1333 : List Nat := [4267802769303894090]
noncomputable def suffix1333 : List Nat := d1333 ++ suffix1334
private noncomputable def low1333 : Nat := 0x3b3a4801c3c9784a
noncomputable def p1333 : Nat := low1333 + (2^62)^1 * p1334
theorem ok1333 : unpackL 62 16210 p1333 = suffix1333 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16209)
    (lo := low1333) (hi := p1334) (front := d1333) (back := suffix1334)
    (by decide +kernel) (by decide +kernel) ok1334

private noncomputable def d1332 : List Nat := [4610287610336941914]
noncomputable def suffix1332 : List Nat := d1332 ++ suffix1333
private noncomputable def low1332 : Nat := 0x3ffb0827be84975a
noncomputable def p1332 : Nat := low1332 + (2^62)^1 * p1333
theorem ok1332 : unpackL 62 16211 p1332 = suffix1332 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16210)
    (lo := low1332) (hi := p1333) (front := d1332) (back := suffix1333)
    (by decide +kernel) (by decide +kernel) ok1333

private noncomputable def d1331 : List Nat := [0]
noncomputable def suffix1331 : List Nat := d1331 ++ suffix1332
private noncomputable def low1331 : Nat := 0x0
noncomputable def p1331 : Nat := low1331 + (2^62)^1 * p1332
theorem ok1331 : unpackL 62 16212 p1331 = suffix1331 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16211)
    (lo := low1331) (hi := p1332) (front := d1331) (back := suffix1332)
    (by decide +kernel) (by decide +kernel) ok1332


end NoFourMUBs.KernelAtlas.X.SC175.Replay00_09
