import KernelAtlas.X.SC175.HintParts.Cell05_02.Part019

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
open NoFourMUBs.KernelAtlas
private noncomputable def d5479 : List Nat := [8907326756443126, 8045842081634026, 8090818283582254, 647830492275200006]
noncomputable def suffix5479 : List Nat := d5479 ++ suffix5483
private noncomputable def low5479 : Nat := 0x23f63999faeb401801cbe8e6dbc332e0072569a5cc75ba801fa52a9f3753f6
noncomputable def p5479 : Nat := low5479 + (2^62)^4 * p5483
theorem ok5479 : unpackL 62 12064 p5479 = suffix5479 :=
  PackedSteps.concat (w := 62) (n := 4) (m := 12060)
    (lo := low5479) (hi := p5483) (front := d5479) (back := suffix5483)
    (by decide +kernel) (by decide +kernel) ok5483

private noncomputable def d5476 : List Nat := [44336713995459210, 21, 7768816883930930]
noncomputable def suffix5476 : List Nat := d5476 ++ suffix5479
private noncomputable def low5476 : Nat := 0x1b99b2a2b11732000000000000005409d8401a8351a8a
noncomputable def p5476 : Nat := low5476 + (2^62)^3 * p5479
theorem ok5476 : unpackL 62 12067 p5476 = suffix5476 :=
  PackedSteps.concat (w := 62) (n := 3) (m := 12064)
    (lo := low5476) (hi := p5479) (front := d5476) (back := suffix5479)
    (by decide +kernel) (by decide +kernel) ok5479

private noncomputable def d5475 : List Nat := [510179789118633890]
noncomputable def suffix5475 : List Nat := d5475 ++ suffix5476
private noncomputable def low5475 : Nat := 0x71485d0adfff7a2
noncomputable def p5475 : Nat := low5475 + (2^62)^1 * p5476
theorem ok5475 : unpackL 62 12068 p5475 = suffix5475 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 12067)
    (lo := low5475) (hi := p5476) (front := d5475) (back := suffix5476)
    (by decide +kernel) (by decide +kernel) ok5476

private noncomputable def d5464 : List Nat := [0, 0, 2792238721123755826, 0, 0, 2215776998891547314, 2666768704199158698, 2540036558416259378, 3053445563483253330, 0, 3253446117872118186]
noncomputable def suffix5464 : List Nat := d5464 ++ suffix5475
private noncomputable def low5464 : Nat := 0x2d269001b7a429aa0000000000000002a60048fe8696a528d00172b33a0a4ca5024401dfeb6baa7b0015c361a5aac800000000000000000000000000000026c00652acac27320000000000000000000000000000000
noncomputable def p5464 : Nat := low5464 + (2^62)^11 * p5475
theorem ok5464 : unpackL 62 12079 p5464 = suffix5464 :=
  PackedSteps.concat (w := 62) (n := 11) (m := 12068)
    (lo := low5464) (hi := p5475) (front := d5464) (back := suffix5475)
    (by decide +kernel) (by decide +kernel) ok5475

private noncomputable def d5434 : List Nat := [17, 0, 17, 0, 2422943474553727770, 0, 2368900004495084694, 2531029342056041790, 17, 0, 17, 17, 1810453230038232270, 17, 17, 0, 2143719662500580614, 2287834386862509550, 1846481546180283814, 13, 2323864025401314414, 2495000536455597342, 2107690839737101494, 2260812651718200766, 2531029736904354322, 0, 2467978801294535902, 0, 3279939950209895426, 4210896446352870790]
noncomputable def suffix5434 : List Nat := d5434 ++ suffix5464
private noncomputable def low5434 : Nat := 0xe9c07007db45361ad84b001c0df8c02000000000000000224005a4d45aecde00000000000000023200622c0226a127d801483857d36f9d4005a6d6dfecb68a8017134761347a0400604cc5acc6e00000000000000359a0052ee463cda67f001503777437b9dc005acd55e0d0600000000000000000000000000000110000000000000045920059edae32cce000000000000004400000000000001100000000000000000000000000000118c80171b455d34fa0e00600cc59cc9600000000000000021a00640b7a02b1a00000000000000000000000000000110000000000000000000000000000011
noncomputable def p5434 : Nat := low5434 + (2^62)^30 * p5464
theorem ok5434 : unpackL 62 12109 p5434 = suffix5434 :=
  PackedSteps.concat (w := 62) (n := 30) (m := 12079)
    (lo := low5434) (hi := p5464) (front := d5434) (back := suffix5464)
    (by decide +kernel) (by decide +kernel) ok5464

private noncomputable def d5433 : List Nat := [0]
noncomputable def suffix5433 : List Nat := d5433 ++ suffix5434
private noncomputable def low5433 : Nat := 0x0
noncomputable def p5433 : Nat := low5433 + (2^62)^1 * p5434
theorem ok5433 : unpackL 62 12110 p5433 = suffix5433 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 12109)
    (lo := low5433) (hi := p5434) (front := d5433) (back := suffix5434)
    (by decide +kernel) (by decide +kernel) ok5434

private noncomputable def d5430 : List Nat := [0, 4156827496939277170, 4607670678565112282]
noncomputable def suffix5430 : List Nat := d5430 ++ suffix5433
private noncomputable def low5430 : Nat := 0x3ff1bc11d5db49dae6c01256ae912dc8000000000000000
noncomputable def p5430 : Nat := low5430 + (2^62)^3 * p5433
theorem ok5430 : unpackL 62 12113 p5430 = suffix5430 :=
  PackedSteps.concat (w := 62) (n := 3) (m := 12110)
    (lo := low5430) (hi := p5433) (front := d5430) (back := suffix5433)
    (by decide +kernel) (by decide +kernel) ok5433

private noncomputable def d5429 : List Nat := [3940655093860411226]
noncomputable def suffix5429 : List Nat := d5429 ++ suffix5430
private noncomputable def low5429 : Nat := 0x36b004edebe2275a
noncomputable def p5429 : Nat := low5429 + (2^62)^1 * p5430
theorem ok5429 : unpackL 62 12114 p5429 = suffix5429 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 12113)
    (lo := low5429) (hi := p5430) (front := d5429) (back := suffix5430)
    (by decide +kernel) (by decide +kernel) ok5430


end NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
