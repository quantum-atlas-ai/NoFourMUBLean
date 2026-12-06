import KernelAtlas.X.SC175.HintParts.Cell05_02.Part022

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
open NoFourMUBs.KernelAtlas
private noncomputable def d3498 : List Nat := [3897487250086124258]
noncomputable def suffix3498 : List Nat := d3498 ++ suffix3499
private noncomputable def low3498 : Nat := 0x3616a80111ff5ae2
noncomputable def p3498 : Nat := low3498 + (2^62)^1 * p3499
theorem ok3498 : unpackL 62 14045 p3498 = suffix3498 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 14044)
    (lo := low3498) (hi := p3499) (front := d3498) (back := suffix3499)
    (by decide +kernel) (by decide +kernel) ok3499

private noncomputable def d3497 : List Nat := [2903309248416971082]
noncomputable def suffix3497 : List Nat := d3497 ++ suffix3498
private noncomputable def low3497 : Nat := 0x284aa06108fff94a
noncomputable def p3497 : Nat := low3497 + (2^62)^1 * p3498
theorem ok3497 : unpackL 62 14046 p3497 = suffix3497 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 14045)
    (lo := low3497) (hi := p3498) (front := d3497) (back := suffix3498)
    (by decide +kernel) (by decide +kernel) ok3498

private noncomputable def d3496 : List Nat := [3380206612520802386]
noncomputable def suffix3496 : List Nat := d3496 ++ suffix3497
private noncomputable def low3496 : Nat := 0x2ee8e80146ba9852
noncomputable def p3496 : Nat := low3496 + (2^62)^1 * p3497
theorem ok3496 : unpackL 62 14047 p3496 = suffix3496 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 14046)
    (lo := low3496) (hi := p3497) (front := d3496) (back := suffix3497)
    (by decide +kernel) (by decide +kernel) ok3497

private noncomputable def d3495 : List Nat := [9]
noncomputable def suffix3495 : List Nat := d3495 ++ suffix3496
private noncomputable def low3495 : Nat := 0x9
noncomputable def p3495 : Nat := low3495 + (2^62)^1 * p3496
theorem ok3495 : unpackL 62 14048 p3495 = suffix3495 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 14047)
    (lo := low3495) (hi := p3496) (front := d3495) (back := suffix3496)
    (by decide +kernel) (by decide +kernel) ok3496

private noncomputable def d3494 : List Nat := [2750327186349939522]
noncomputable def suffix3494 : List Nat := d3494 ++ suffix3495
private noncomputable def low3494 : Nat := 0x262b20010e7cdb42
noncomputable def p3494 : Nat := low3494 + (2^62)^1 * p3495
theorem ok3494 : unpackL 62 14049 p3494 = suffix3494 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 14048)
    (lo := low3494) (hi := p3495) (front := d3494) (back := suffix3495)
    (by decide +kernel) (by decide +kernel) ok3495

private noncomputable def d3493 : List Nat := [3119103387366734210]
noncomputable def suffix3493 : List Nat := d3493 ++ suffix3494
private noncomputable def low3493 : Nat := 0x2b4948014db63982
noncomputable def p3493 : Nat := low3493 + (2^62)^1 * p3494
theorem ok3493 : unpackL 62 14050 p3493 = suffix3493 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 14049)
    (lo := low3493) (hi := p3494) (front := d3493) (back := suffix3494)
    (by decide +kernel) (by decide +kernel) ok3494

private noncomputable def d3463 : List Nat := [0, 243, 243, 243, 243, 243, 1019, 243, 243, 1019, 1019, 1019, 1019, 9, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243]
noncomputable def suffix3463 : List Nat := d3463 ++ suffix3493
private noncomputable def low3463 : Nat := 0x3cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000000240000000000003fb0000000000000fec0000000000003fb0000000000000fec0000000000000f300000000000003cc0000000000003fb00000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc000000000000000
noncomputable def p3463 : Nat := low3463 + (2^62)^30 * p3493
theorem ok3463 : unpackL 62 14080 p3463 = suffix3463 :=
  PackedSteps.concat (w := 62) (n := 30) (m := 14050)
    (lo := low3463) (hi := p3493) (front := d3463) (back := suffix3493)
    (by decide +kernel) (by decide +kernel) ok3493

private noncomputable def d3434 : List Nat := [0, 243, 243, 243, 243, 387, 243, 243, 243, 4328975246943058818, 4121678134552509710, 4373923376817765170, 4211618254432500926, 9, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 4221289027220584714, 243, 243, 243]
noncomputable def suffix3434 : List Nat := d3434 ++ suffix3463
private noncomputable def low3434 : Nat := 0xf300000000000003cc0000000000000f3ea54200506f2e4280000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f30000000000000027a72ac7d00fffcbef2cd308c77ffeccb933246d007f3d0ef04e70346dffee080000000000000f300000000000003cc0000000000000f3000000000000060c0000000000000f300000000000003cc0000000000000f300000000000003cc000000000000000
noncomputable def p3434 : Nat := low3434 + (2^62)^29 * p3463
theorem ok3434 : unpackL 62 14109 p3434 = suffix3434 :=
  PackedSteps.concat (w := 62) (n := 29) (m := 14080)
    (lo := low3434) (hi := p3463) (front := d3434) (back := suffix3463)
    (by decide +kernel) (by decide +kernel) ok3463


end NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
