import KernelAtlas.X.SC175.HintParts.Cell00_09.Part026Chunk008

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_09
open NoFourMUBs.KernelAtlas
private noncomputable def d1330 : List Nat := [0]
noncomputable def suffix1330 : List Nat := d1330 ++ suffix1331
private noncomputable def low1330 : Nat := 0x0
noncomputable def p1330 : Nat := low1330 + (2^62)^1 * p1331
theorem ok1330 : unpackL 62 16213 p1330 = suffix1330 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16212)
    (lo := low1330) (hi := p1331) (front := d1330) (back := suffix1331)
    (by decide +kernel) (by decide +kernel) ok1331

private noncomputable def d1329 : List Nat := [0]
noncomputable def suffix1329 : List Nat := d1329 ++ suffix1330
private noncomputable def low1329 : Nat := 0x0
noncomputable def p1329 : Nat := low1329 + (2^62)^1 * p1330
theorem ok1329 : unpackL 62 16214 p1329 = suffix1329 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16213)
    (lo := low1329) (hi := p1330) (front := d1329) (back := suffix1330)
    (by decide +kernel) (by decide +kernel) ok1330

private noncomputable def d1328 : List Nat := [8533897618888106]
noncomputable def suffix1328 : List Nat := d1328 ++ suffix1329
private noncomputable def low1328 : Nat := 0x1e5188e01f95aa
noncomputable def p1328 : Nat := low1328 + (2^62)^1 * p1329
theorem ok1328 : unpackL 62 16215 p1328 = suffix1328 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16214)
    (lo := low1328) (hi := p1329) (front := d1328) (back := suffix1329)
    (by decide +kernel) (by decide +kernel) ok1329

private noncomputable def d1323 : List Nat := [0, 2147093213215678470, 52734488927555966, 1317349444020715526, 7541304618222294]
noncomputable def suffix1323 : List Nat := d1323 ++ suffix1328
private noncomputable def low1323 : Nat := 0x1acac6cee982d64920a95bdfa700180bb59bcfff0517e7730079b457d8018000000000000000
noncomputable def p1323 : Nat := low1323 + (2^62)^5 * p1328
theorem ok1323 : unpackL 62 16220 p1323 = suffix1323 :=
  PackedSteps.concat (w := 62) (n := 5) (m := 16215)
    (lo := low1323) (hi := p1328) (front := d1323) (back := suffix1328)
    (by decide +kernel) (by decide +kernel) ok1328

private noncomputable def d1322 : List Nat := [1008142744079981418]
noncomputable def suffix1322 : List Nat := d1322 ++ suffix1323
private noncomputable def low1322 : Nat := 0xdfda47bffc65b6a
noncomputable def p1322 : Nat := low1322 + (2^62)^1 * p1323
theorem ok1322 : unpackL 62 16221 p1322 = suffix1322 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16220)
    (lo := low1322) (hi := p1323) (front := d1322) (back := suffix1323)
    (by decide +kernel) (by decide +kernel) ok1323

private noncomputable def d1321 : List Nat := [0]
noncomputable def suffix1321 : List Nat := d1321 ++ suffix1322
private noncomputable def low1321 : Nat := 0x0
noncomputable def p1321 : Nat := low1321 + (2^62)^1 * p1322
theorem ok1321 : unpackL 62 16222 p1321 = suffix1321 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16221)
    (lo := low1321) (hi := p1322) (front := d1321) (back := suffix1322)
    (by decide +kernel) (by decide +kernel) ok1322

private noncomputable def d1320 : List Nat := [602427939888437534]
noncomputable def suffix1320 : List Nat := d1320 ++ suffix1321
private noncomputable def low1320 : Nat := 0x85c4104ffd2191e
noncomputable def p1320 : Nat := low1320 + (2^62)^1 * p1321
theorem ok1320 : unpackL 62 16223 p1320 = suffix1320 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16222)
    (lo := low1320) (hi := p1321) (front := d1320) (back := suffix1321)
    (by decide +kernel) (by decide +kernel) ok1321

private noncomputable def d1303 : List Nat := [0, 4610384453330671370, 4294947512479315970, 4340393050405607586, 4295347734321346970, 1450156227468301202, 3745684280304236042, 1427638542054413846, 3336731924675983698, 4610085807376668050, 4609970934500177538, 4304052378958567242, 4294991939570243618, 4610174086797365478, 1300350139689632870, 4151268937859863658, 675466959722677598]
noncomputable def suffix1303 : List Nat := d1303 ++ suffix1320
private noncomputable def low1303 : Nat := 0x95fbd9effc8855ee671146b210051a920bc58fffd48466ffea839ff112439bb9ae069c7401822eeec4356da005d2bff9e823e7c23682ffe942775306564ae4e7401b90479524f3ff6c29b3d585b3fb5801e84c760a507ff59f5c464e4bb9c2401b300b99af0f0b1ee8c00628bb9ab801ca46f802ffed80ef0b085c28000000000000000
noncomputable def p1303 : Nat := low1303 + (2^62)^17 * p1320
theorem ok1303 : unpackL 62 16240 p1303 = suffix1303 :=
  PackedSteps.concat (w := 62) (n := 17) (m := 16223)
    (lo := low1303) (hi := p1320) (front := d1303) (back := suffix1320)
    (by decide +kernel) (by decide +kernel) ok1320


end NoFourMUBs.KernelAtlas.X.SC175.Replay00_09
