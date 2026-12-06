import KernelAtlas.X.SC175.HintParts.Cell00_09.Part025

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_09
open NoFourMUBs.KernelAtlas
private noncomputable def d1517 : List Nat := [0, 947, 567, 567, 567, 947, 567, 567, 567, 715, 715, 947, 715, 947, 715, 947, 567, 567, 567, 567, 567, 567, 567, 567, 567, 715, 715, 947, 567, 715, 567, 567, 567]
noncomputable def suffix1517 : List Nat := d1517 ++ suffix1550
private noncomputable def low1517 : Nat := 0x23700000000000008dc0000000000002370000000000000b2c0000000000002370000000000000ecc0000000000002cb0000000000000b2c00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc0000000000002370000000000000ecc0000000000002cb0000000000000ecc0000000000002cb0000000000000ecc0000000000002cb0000000000000b2c00000000000023700000000000008dc0000000000002370000000000000ecc00000000000023700000000000008dc0000000000002370000000000000ecc000000000000000
noncomputable def p1517 : Nat := low1517 + (2^62)^33 * p1550
theorem ok1517 : unpackL 62 16026 p1517 = suffix1517 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 15993)
    (lo := low1517) (hi := p1550) (front := d1517) (back := suffix1550)
    (by decide +kernel) (by decide +kernel) ok1550

private noncomputable def d1484 : List Nat := [0, 715, 947, 715, 947, 947, 947, 947, 947, 715, 715, 715, 715, 715, 715, 715, 715, 715, 947, 715, 715, 947, 947, 715, 947, 715, 715, 715, 715, 715, 715, 715, 715]
noncomputable def suffix1484 : List Nat := d1484 ++ suffix1517
private noncomputable def low1484 : Nat := 0x2cb0000000000000b2c0000000000002cb0000000000000b2c0000000000002cb0000000000000b2c0000000000002cb0000000000000b2c0000000000003b30000000000000b2c0000000000003b30000000000000ecc0000000000002cb0000000000000b2c0000000000003b30000000000000b2c0000000000002cb0000000000000b2c0000000000002cb0000000000000b2c0000000000002cb0000000000000b2c0000000000002cb0000000000000b2c0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000b2c0000000000003b30000000000000b2c000000000000000
noncomputable def p1484 : Nat := low1484 + (2^62)^33 * p1517
theorem ok1484 : unpackL 62 16059 p1484 = suffix1484 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 16026)
    (lo := low1484) (hi := p1517) (front := d1484) (back := suffix1517)
    (by decide +kernel) (by decide +kernel) ok1517

private noncomputable def d1451 : List Nat := [0, 947, 715, 947, 715, 947, 947, 947, 947, 715, 715, 715, 715, 715, 715, 715, 715, 947, 715, 947, 715, 947, 947, 947, 947, 715, 715, 715, 715, 715, 715, 715, 715]
noncomputable def suffix1451 : List Nat := d1451 ++ suffix1484
private noncomputable def low1451 : Nat := 0x2cb0000000000000b2c0000000000002cb0000000000000b2c0000000000002cb0000000000000b2c0000000000002cb0000000000000b2c0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000002cb0000000000000ecc0000000000002cb0000000000000ecc0000000000002cb0000000000000b2c0000000000002cb0000000000000b2c0000000000002cb0000000000000b2c0000000000002cb0000000000000b2c0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000002cb0000000000000ecc0000000000002cb0000000000000ecc000000000000000
noncomputable def p1451 : Nat := low1451 + (2^62)^33 * p1484
theorem ok1451 : unpackL 62 16092 p1451 = suffix1451 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 16059)
    (lo := low1451) (hi := p1484) (front := d1451) (back := suffix1484)
    (by decide +kernel) (by decide +kernel) ok1484

private noncomputable def d1450 : List Nat := [4196000261447604730]
noncomputable def suffix1450 : List Nat := d1450 ++ suffix1451
private noncomputable def low1450 : Nat := 0x3a3b3001a507d9fa
noncomputable def p1450 : Nat := low1450 + (2^62)^1 * p1451
theorem ok1450 : unpackL 62 16093 p1450 = suffix1450 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16092)
    (lo := low1450) (hi := p1451) (front := d1450) (back := suffix1451)
    (by decide +kernel) (by decide +kernel) ok1451

private noncomputable def d1449 : List Nat := [4610617385928481106]
noncomputable def suffix1449 : List Nat := d1449 ++ suffix1450
private noncomputable def low1449 : Nat := 0x3ffc34159b81d952
noncomputable def p1449 : Nat := low1449 + (2^62)^1 * p1450
theorem ok1449 : unpackL 62 16094 p1449 = suffix1449 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16093)
    (lo := low1449) (hi := p1450) (front := d1449) (back := suffix1450)
    (by decide +kernel) (by decide +kernel) ok1450

private noncomputable def d1448 : List Nat := [4195595641596737682]
noncomputable def suffix1448 : List Nat := d1448 ++ suffix1449
private noncomputable def low1448 : Nat := 0x3a39c001be8cf892
noncomputable def p1448 : Nat := low1448 + (2^62)^1 * p1449
theorem ok1448 : unpackL 62 16095 p1448 = suffix1448 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16094)
    (lo := low1448) (hi := p1449) (front := d1448) (back := suffix1449)
    (by decide +kernel) (by decide +kernel) ok1449

private noncomputable def d1447 : List Nat := [4610173149408368546]
noncomputable def suffix1447 : List Nat := d1447 ++ suffix1448
private noncomputable def low1447 : Nat := 0x3ffaa00dbb8797a2
noncomputable def p1447 : Nat := low1447 + (2^62)^1 * p1448
theorem ok1447 : unpackL 62 16096 p1447 = suffix1447 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16095)
    (lo := low1447) (hi := p1448) (front := d1447) (back := suffix1448)
    (by decide +kernel) (by decide +kernel) ok1448

private noncomputable def d1425 : List Nat := [0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567]
noncomputable def suffix1425 : List Nat := d1425 ++ suffix1447
private noncomputable def low1425 : Nat := 0x8dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc000000000000000
noncomputable def p1425 : Nat := low1425 + (2^62)^22 * p1447
theorem ok1425 : unpackL 62 16118 p1425 = suffix1425 :=
  PackedSteps.concat (w := 62) (n := 22) (m := 16096)
    (lo := low1425) (hi := p1447) (front := d1425) (back := suffix1447)
    (by decide +kernel) (by decide +kernel) ok1447


end NoFourMUBs.KernelAtlas.X.SC175.Replay00_09
