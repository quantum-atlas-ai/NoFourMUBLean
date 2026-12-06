import KernelAtlas.X.SC175.HintParts.Cell05_02.Part025Chunk016

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
open NoFourMUBs.KernelAtlas
private noncomputable def d1415 : List Nat := [0, 1019, 1019, 387, 1019, 123, 123, 123, 123, 1019, 1019, 1019, 1019, 123, 123, 123, 123, 1019, 1019, 1019, 1019, 123, 1019, 123, 123, 1019, 1019, 1019, 123, 1019, 123, 123]
noncomputable def suffix1415 : List Nat := d1415 ++ suffix1447
private noncomputable def low1415 : Nat := 0x1ec00000000000007b0000000000000fec00000000000007b0000000000000fec0000000000003fb0000000000000fec00000000000007b00000000000001ec0000000000003fb00000000000001ec0000000000003fb0000000000000fec0000000000003fb0000000000000fec00000000000007b00000000000001ec00000000000007b00000000000001ec0000000000003fb0000000000000fec0000000000003fb0000000000000fec00000000000007b00000000000001ec00000000000007b00000000000001ec0000000000003fb000000000000060c0000000000003fb0000000000000fec000000000000000
noncomputable def p1415 : Nat := low1415 + (2^62)^32 * p1447
theorem ok1415 : unpackL 62 16128 p1415 = suffix1415 :=
  PackedSteps.concat (w := 62) (n := 32) (m := 16096)
    (lo := low1415) (hi := p1447) (front := d1415) (back := suffix1447)
    (by decide +kernel) (by decide +kernel) ok1447

private noncomputable def d1382 : List Nat := [0, 387, 387, 387, 123, 123, 123, 123, 123, 387, 387, 387, 387, 123, 123, 123, 123, 387, 1019, 387, 387, 123, 123, 123, 123, 2994010139149328390, 1019, 387, 1019, 387, 123, 123, 123]
noncomputable def suffix1382 : List Nat := d1382 ++ suffix1415
private noncomputable def low1382 : Nat := 0x7b00000000000001ec00000000000007b000000000000060c0000000000003fb000000000000060c0000000000003fba633716f37a7801800000000000007b00000000000001ec00000000000007b00000000000001ec000000000000183000000000000060c0000000000003fb000000000000060c00000000000007b00000000000001ec00000000000007b00000000000001ec000000000000183000000000000060c000000000000183000000000000060c00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b000000000000060c000000000000183000000000000060c000000000000000
noncomputable def p1382 : Nat := low1382 + (2^62)^33 * p1415
theorem ok1382 : unpackL 62 16161 p1382 = suffix1382 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 16128)
    (lo := low1382) (hi := p1415) (front := d1382) (back := suffix1415)
    (by decide +kernel) (by decide +kernel) ok1415

private noncomputable def d1381 : List Nat := [1116890099676717174]
noncomputable def suffix1381 : List Nat := d1381 ++ suffix1382
private noncomputable def low1381 : Nat := 0xf7ffda0cc61a076
noncomputable def p1381 : Nat := low1381 + (2^62)^1 * p1382
theorem ok1381 : unpackL 62 16162 p1381 = suffix1381 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16161)
    (lo := low1381) (hi := p1382) (front := d1381) (back := suffix1382)
    (by decide +kernel) (by decide +kernel) ok1382

private noncomputable def d1380 : List Nat := [2138784062035779590]
noncomputable def suffix1380 : List Nat := d1380 ++ suffix1381
private noncomputable def low1380 : Nat := 0x1dae7cc5cce8e006
noncomputable def p1380 : Nat := low1380 + (2^62)^1 * p1381
theorem ok1380 : unpackL 62 16163 p1380 = suffix1380 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16162)
    (lo := low1380) (hi := p1381) (front := d1380) (back := suffix1381)
    (by decide +kernel) (by decide +kernel) ok1381

private noncomputable def d1369 : List Nat := [0, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019, 1019]
noncomputable def suffix1369 : List Nat := d1369 ++ suffix1380
private noncomputable def low1369 : Nat := 0x3fb0000000000000fec0000000000003fb0000000000000fec0000000000003fb0000000000000fec0000000000003fb0000000000000fec0000000000003fb0000000000000fec000000000000000
noncomputable def p1369 : Nat := low1369 + (2^62)^11 * p1380
theorem ok1369 : unpackL 62 16174 p1369 = suffix1369 :=
  PackedSteps.concat (w := 62) (n := 11) (m := 16163)
    (lo := low1369) (hi := p1380) (front := d1369) (back := suffix1380)
    (by decide +kernel) (by decide +kernel) ok1380

private noncomputable def d1340 : List Nat := [0, 2841186432686022710, 1019, 2966917785968058926, 1019, 387, 1019, 387, 387, 1019, 1019, 1019, 1019, 1019, 1019, 387, 1019, 2904175254826393694, 2274032582765019142, 2687959084885704710, 2228777139222585350, 2859104323246718982, 1019, 13, 1019, 13, 1019, 3174039388378931438, 1019]
noncomputable def suffix1340 : List Nat := d1340 ++ suffix1369
private noncomputable def low1340 : Nat := 0x3fbb031d0071db283b80000000000003fb00000000000000340000000000003fb00000000000000340000000000003fb9eb650ef6b9e0019eee34ffe2dfa0069536322f65960019f8efc95ef5f8006a136d00775a081780000000000003fb000000000000060c0000000000003fb0000000000000fec0000000000003fb0000000000000fec0000000000003fb0000000000000fec000000000000183000000000000060c0000000000003fb000000000000060c0000000000003fba4b2700719a888b80000000000003fb9db7b00773a380d8000000000000000
noncomputable def p1340 : Nat := low1340 + (2^62)^29 * p1369
theorem ok1340 : unpackL 62 16203 p1340 = suffix1340 :=
  PackedSteps.concat (w := 62) (n := 29) (m := 16174)
    (lo := low1340) (hi := p1369) (front := d1340) (back := suffix1369)
    (by decide +kernel) (by decide +kernel) ok1369

private noncomputable def d1339 : List Nat := [1143911164898411190]
noncomputable def suffix1339 : List Nat := d1339 ++ suffix1340
private noncomputable def low1339 : Nat := 0xfdffd24ce5f82b6
noncomputable def p1339 : Nat := low1339 + (2^62)^1 * p1340
theorem ok1339 : unpackL 62 16204 p1339 = suffix1339 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16203)
    (lo := low1339) (hi := p1340) (front := d1339) (back := suffix1340)
    (by decide +kernel) (by decide +kernel) ok1340

private noncomputable def d1338 : List Nat := [2157017521233379742]
noncomputable def suffix1338 : List Nat := d1338 ++ suffix1339
private noncomputable def low1338 : Nat := 0x1def4401d768c19e
noncomputable def p1338 : Nat := low1338 + (2^62)^1 * p1339
theorem ok1338 : unpackL 62 16205 p1338 = suffix1338 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16204)
    (lo := low1338) (hi := p1339) (front := d1338) (back := suffix1339)
    (by decide +kernel) (by decide +kernel) ok1339


end NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
