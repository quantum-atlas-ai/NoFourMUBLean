import KernelAtlas.X.SC175.HintParts.Cell00_11.Part024Chunk008

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_11
open NoFourMUBs.KernelAtlas
private noncomputable def d983 : List Nat := [0, 683, 683, 21, 21, 683, 683, 21, 683, 683, 683, 683, 683, 683, 21, 683, 683, 683, 21, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683]
noncomputable def suffix983 : List Nat := d983 ++ suffix1015
private noncomputable def low983 : Nat := 0xaac0000000000002ab0000000000000aac0000000000002ab0000000000000aac0000000000002ab0000000000000aac0000000000002ab0000000000000aac0000000000002ab0000000000000aac0000000000002ab0000000000000aac0000000000000150000000000000aac0000000000002ab0000000000000aac0000000000000150000000000000aac0000000000002ab0000000000000aac0000000000002ab0000000000000aac0000000000002ab00000000000000540000000000002ab0000000000000aac00000000000001500000000000000540000000000002ab0000000000000aac000000000000000
noncomputable def p983 : Nat := low983 + (2^62)^32 * p1015
theorem ok983 : unpackL 62 12306 p983 = suffix983 :=
  PackedSteps.concat (w := 62) (n := 32) (m := 12274)
    (lo := low983) (hi := p1015) (front := d983) (back := suffix1015)
    (by decide +kernel) (by decide +kernel) ok1015

private noncomputable def d982 : List Nat := [4607234213859378298]
noncomputable def suffix982 : List Nat := d982 ++ suffix983
private noncomputable def low982 : Nat := 0x3ff02f1b7a1d447a
noncomputable def p982 : Nat := low982 + (2^62)^1 * p983
theorem ok982 : unpackL 62 12307 p982 = suffix982 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 12306)
    (lo := low982) (hi := p983) (front := d982) (back := suffix983)
    (by decide +kernel) (by decide +kernel) ok983

private noncomputable def d949 : List Nat := [0, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 155, 683, 683, 683, 683, 683, 683, 683, 155, 683, 683, 683, 155, 683, 155, 683, 155, 155, 155, 683]
noncomputable def suffix949 : List Nat := d949 ++ suffix982
private noncomputable def low949 : Nat := 0x2ab000000000000026c00000000000009b000000000000026c0000000000002ab000000000000026c0000000000002ab000000000000026c0000000000002ab0000000000000aac0000000000002ab000000000000026c0000000000002ab0000000000000aac0000000000002ab0000000000000aac0000000000002ab0000000000000aac0000000000002ab000000000000026c0000000000002ab0000000000000aac0000000000002ab0000000000000aac0000000000002ab0000000000000aac0000000000002ab0000000000000aac0000000000002ab0000000000000aac0000000000002ab0000000000000aac000000000000000
noncomputable def p949 : Nat := low949 + (2^62)^33 * p982
theorem ok949 : unpackL 62 12340 p949 = suffix949 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 12307)
    (lo := low949) (hi := p982) (front := d949) (back := suffix982)
    (by decide +kernel) (by decide +kernel) ok982

private noncomputable def d916 : List Nat := [0, 155, 683, 21, 21, 155, 155, 21, 3976686242847180730, 155, 155, 155, 4030729858502960730, 155, 155, 155, 155, 155, 155, 155, 683, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155, 155]
noncomputable def suffix916 : List Nat := d916 ++ suffix949
private noncomputable def low916 : Nat := 0x9b000000000000026c00000000000009b000000000000026c00000000000009b000000000000026c00000000000009b000000000000026c00000000000009b000000000000026c00000000000009b000000000000026c0000000000002ab000000000000026c00000000000009b000000000000026c00000000000009b000000000000026c00000000000009b000000000000026f7f0077359a1265a000000000000026c00000000000009b000000000000026f73007118816c7ba000000000000005400000000000009b000000000000026c00000000000001500000000000000540000000000002ab000000000000026c000000000000000
noncomputable def p916 : Nat := low916 + (2^62)^33 * p949
theorem ok916 : unpackL 62 12373 p916 = suffix916 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 12340)
    (lo := low916) (hi := p949) (front := d916) (back := suffix949)
    (by decide +kernel) (by decide +kernel) ok949

private noncomputable def d915 : List Nat := [4608254550765068694]
noncomputable def suffix915 : List Nat := d915 ++ suffix916
private noncomputable def low915 : Nat := 0x3ff3cf192cede196
noncomputable def p915 : Nat := low915 + (2^62)^1 * p916
theorem ok915 : unpackL 62 12374 p915 = suffix915 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 12373)
    (lo := low915) (hi := p916) (front := d915) (back := suffix916)
    (by decide +kernel) (by decide +kernel) ok916

private noncomputable def d914 : List Nat := [4607946580860461414]
noncomputable def suffix914 : List Nat := d914 ++ suffix915
private noncomputable def low914 : Nat := 0x3ff2b7005829e166
noncomputable def p914 : Nat := low914 + (2^62)^1 * p915
theorem ok914 : unpackL 62 12375 p914 = suffix914 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 12374)
    (lo := low914) (hi := p915) (front := d914) (back := suffix915)
    (by decide +kernel) (by decide +kernel) ok915

private noncomputable def d892 : List Nat := [0, 9, 683, 683, 683, 683, 683, 683, 683, 683, 4527101745061842950, 683, 683, 683, 683, 683, 9, 9, 683, 683, 683, 683]
noncomputable def suffix892 : List Nat := d892 ++ suffix914
private noncomputable def low892 : Nat := 0xaac0000000000002ab0000000000000aac0000000000002ab00000000000000240000000000000090000000000000aac0000000000002ab0000000000000aac0000000000002ab0000000000000aafed37f0d307650060000000000000aac0000000000002ab0000000000000aac0000000000002ab0000000000000aac0000000000002ab0000000000000aac0000000000002ab0000000000000024000000000000000
noncomputable def p892 : Nat := low892 + (2^62)^22 * p914
theorem ok892 : unpackL 62 12397 p892 = suffix892 :=
  PackedSteps.concat (w := 62) (n := 22) (m := 12375)
    (lo := low892) (hi := p914) (front := d892) (back := suffix914)
    (by decide +kernel) (by decide +kernel) ok914

private noncomputable def d871 : List Nat := [0, 9, 21, 4129809076049765874, 21, 155, 9, 9, 4607542136633336230, 4607630346139291958, 21, 155, 683, 21, 21, 4607331690999943494, 9, 155, 155, 155, 4607287487548523062]
noncomputable def suffix871 : List Nat := d871 ++ suffix892
private noncomputable def low871 : Nat := 0x3ff05f8f396e8236000000000000026c00000000000009b000000000000026c000000000000009ffc21f0c91ce451800000000000001500000000000000540000000000002ab000000000000026c000000000000015ffc65d8cd7c544dbff1472955aca1a60000000000000024000000000000009000000000000026c000000000000015e5401de5608597c80000000000000150000000000000024000000000000000
noncomputable def p871 : Nat := low871 + (2^62)^21 * p892
theorem ok871 : unpackL 62 12418 p871 = suffix871 :=
  PackedSteps.concat (w := 62) (n := 21) (m := 12397)
    (lo := low871) (hi := p892) (front := d871) (back := suffix892)
    (by decide +kernel) (by decide +kernel) ok892


end NoFourMUBs.KernelAtlas.X.SC175.Replay00_11
