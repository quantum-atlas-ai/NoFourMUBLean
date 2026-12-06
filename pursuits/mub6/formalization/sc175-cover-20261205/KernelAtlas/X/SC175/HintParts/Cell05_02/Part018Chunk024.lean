import KernelAtlas.X.SC175.HintParts.Cell05_02.Part018Chunk016

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
open NoFourMUBs.KernelAtlas
private noncomputable def d6114 : List Nat := [0, 387, 387, 503, 387, 387, 387, 503, 387, 387, 503, 387, 387, 503, 503, 503, 387, 503, 387, 387, 503, 503, 387, 387, 503]
noncomputable def suffix6114 : List Nat := d6114 ++ suffix6139
private noncomputable def low6114 : Nat := 0x1f7000000000000060c00000000000018300000000000007dc0000000000001f7000000000000060c00000000000018300000000000007dc00000000000018300000000000007dc0000000000001f700000000000007dc000000000000183000000000000060c0000000000001f7000000000000060c00000000000018300000000000007dc000000000000183000000000000060c00000000000018300000000000007dc000000000000183000000000000060c000000000000000
noncomputable def p6114 : Nat := low6114 + (2^62)^25 * p6139
theorem ok6114 : unpackL 62 11429 p6114 = suffix6114 :=
  PackedSteps.concat (w := 62) (n := 25) (m := 11404)
    (lo := low6114) (hi := p6139) (front := d6114) (back := suffix6139)
    (by decide +kernel) (by decide +kernel) ok6139

private noncomputable def d6113 : List Nat := [3859590990065805874]
noncomputable def suffix6113 : List Nat := d6113 ++ suffix6114
private noncomputable def low6113 : Nat := 0x3590058e752baa32
noncomputable def p6113 : Nat := low6113 + (2^62)^1 * p6114
theorem ok6113 : unpackL 62 11430 p6113 = suffix6113 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 11429)
    (lo := low6113) (hi := p6114) (front := d6113) (back := suffix6114)
    (by decide +kernel) (by decide +kernel) ok6114

private noncomputable def d6080 : List Nat := [0, 387, 123, 387, 387, 387, 123, 387, 387, 387, 123, 387, 387, 387, 123, 387, 123, 387, 123, 387, 387, 387, 123, 387, 387, 387, 123, 387, 123, 387, 123, 387, 123]
noncomputable def suffix6080 : List Nat := d6080 ++ suffix6113
private noncomputable def low6080 : Nat := 0x7b000000000000060c00000000000007b000000000000060c00000000000007b000000000000060c00000000000007b000000000000060c000000000000183000000000000060c00000000000007b000000000000060c000000000000183000000000000060c00000000000007b000000000000060c00000000000007b000000000000060c00000000000007b000000000000060c000000000000183000000000000060c00000000000007b000000000000060c000000000000183000000000000060c00000000000007b000000000000060c000000000000183000000000000060c00000000000007b000000000000060c000000000000000
noncomputable def p6080 : Nat := low6080 + (2^62)^33 * p6113
theorem ok6080 : unpackL 62 11463 p6080 = suffix6080 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 11430)
    (lo := low6080) (hi := p6113) (front := d6080) (back := suffix6113)
    (by decide +kernel) (by decide +kernel) ok6113

private noncomputable def d6066 : List Nat := [0, 387, 387, 387, 387, 387, 503, 387, 387, 503, 387, 387, 387, 387]
noncomputable def suffix6066 : List Nat := d6066 ++ suffix6080
private noncomputable def low6066 : Nat := 0x60c000000000000183000000000000060c00000000000018300000000000007dc000000000000183000000000000060c0000000000001f7000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000000
noncomputable def p6066 : Nat := low6066 + (2^62)^14 * p6080
theorem ok6066 : unpackL 62 11477 p6066 = suffix6066 :=
  PackedSteps.concat (w := 62) (n := 14) (m := 11463)
    (lo := low6066) (hi := p6080) (front := d6066) (back := suffix6080)
    (by decide +kernel) (by decide +kernel) ok6080

private noncomputable def d6065 : List Nat := [0]
noncomputable def suffix6065 : List Nat := d6065 ++ suffix6066
private noncomputable def low6065 : Nat := 0x0
noncomputable def p6065 : Nat := low6065 + (2^62)^1 * p6066
theorem ok6065 : unpackL 62 11478 p6065 = suffix6065 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 11477)
    (lo := low6065) (hi := p6066) (front := d6065) (back := suffix6066)
    (by decide +kernel) (by decide +kernel) ok6066

private noncomputable def d6037 : List Nat := [0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123]
noncomputable def suffix6037 : List Nat := d6037 ++ suffix6065
private noncomputable def low6037 : Nat := 0x1ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec000000000000000
noncomputable def p6037 : Nat := low6037 + (2^62)^28 * p6065
theorem ok6037 : unpackL 62 11506 p6037 = suffix6037 :=
  PackedSteps.concat (w := 62) (n := 28) (m := 11478)
    (lo := low6037) (hi := p6065) (front := d6037) (back := suffix6065)
    (by decide +kernel) (by decide +kernel) ok6065

private noncomputable def d6015 : List Nat := [0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123]
noncomputable def suffix6015 : List Nat := d6015 ++ suffix6037
private noncomputable def low6015 : Nat := 0x1ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec000000000000000
noncomputable def p6015 : Nat := low6015 + (2^62)^22 * p6037
theorem ok6015 : unpackL 62 11528 p6015 = suffix6015 :=
  PackedSteps.concat (w := 62) (n := 22) (m := 11506)
    (lo := low6015) (hi := p6037) (front := d6015) (back := suffix6037)
    (by decide +kernel) (by decide +kernel) ok6037

private noncomputable def d6014 : List Nat := [1399931605054988294]
noncomputable def suffix6014 : List Nat := d6014 ++ suffix6015
private noncomputable def low6014 : Nat := 0x136d8e60ad252006
noncomputable def p6014 : Nat := low6014 + (2^62)^1 * p6015
theorem ok6014 : unpackL 62 11529 p6014 = suffix6014 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 11528)
    (lo := low6014) (hi := p6015) (front := d6014) (back := suffix6015)
    (by decide +kernel) (by decide +kernel) ok6015


end NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
