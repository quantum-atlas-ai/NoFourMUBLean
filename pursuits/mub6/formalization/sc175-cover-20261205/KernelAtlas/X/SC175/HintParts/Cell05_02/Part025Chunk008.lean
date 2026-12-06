import KernelAtlas.X.SC175.HintParts.Cell05_02.Part025Chunk000

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
open NoFourMUBs.KernelAtlas
private noncomputable def d1742 : List Nat := [4445716943197264562]
noncomputable def suffix1742 : List Nat := d1742 ++ suffix1743
private noncomputable def low1742 : Nat := 0x3db25c0163355ab2
noncomputable def p1742 : Nat := low1742 + (2^62)^1 * p1743
theorem ok1742 : unpackL 62 15801 p1742 = suffix1742 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 15800)
    (lo := low1742) (hi := p1743) (front := d1742) (back := suffix1743)
    (by decide +kernel) (by decide +kernel) ok1743

private noncomputable def d1709 : List Nat := [0, 387, 387, 387, 243, 387, 123, 387, 387, 387, 387, 387, 243, 387, 387, 387, 387, 387, 243, 243, 243, 387, 123, 387, 243, 387, 387, 387, 243, 387, 123, 387, 387]
noncomputable def suffix1709 : List Nat := d1709 ++ suffix1742
private noncomputable def low1709 : Nat := 0x183000000000000060c00000000000007b000000000000060c0000000000000f3000000000000060c000000000000183000000000000060c0000000000000f3000000000000060c00000000000007b000000000000060c0000000000000f300000000000003cc0000000000000f3000000000000060c000000000000183000000000000060c000000000000183000000000000060c0000000000000f3000000000000060c000000000000183000000000000060c000000000000183000000000000060c00000000000007b000000000000060c0000000000000f3000000000000060c000000000000183000000000000060c000000000000000
noncomputable def p1709 : Nat := low1709 + (2^62)^33 * p1742
theorem ok1709 : unpackL 62 15834 p1709 = suffix1709 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 15801)
    (lo := low1709) (hi := p1742) (front := d1709) (back := suffix1742)
    (by decide +kernel) (by decide +kernel) ok1742

private noncomputable def d1708 : List Nat := [3825227347774289962]
noncomputable def suffix1708 : List Nat := d1708 ++ suffix1709
private noncomputable def low1708 : Nat := 0x3515f0018132382a
noncomputable def p1708 : Nat := low1708 + (2^62)^1 * p1709
theorem ok1708 : unpackL 62 15835 p1708 = suffix1708 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 15834)
    (lo := low1708) (hi := p1709) (front := d1708) (back := suffix1709)
    (by decide +kernel) (by decide +kernel) ok1709

private noncomputable def d1682 : List Nat := [0, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243]
noncomputable def suffix1682 : List Nat := d1682 ++ suffix1708
private noncomputable def low1682 : Nat := 0x3cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc000000000000000
noncomputable def p1682 : Nat := low1682 + (2^62)^26 * p1708
theorem ok1682 : unpackL 62 15861 p1682 = suffix1682 :=
  PackedSteps.concat (w := 62) (n := 26) (m := 15835)
    (lo := low1682) (hi := p1708) (front := d1682) (back := suffix1708)
    (by decide +kernel) (by decide +kernel) ok1708

private noncomputable def d1681 : List Nat := [3933005875172608754]
noncomputable def suffix1681 : List Nat := d1681 ++ suffix1682
private noncomputable def low1681 : Nat := 0x3694d80169300af2
noncomputable def p1681 : Nat := low1681 + (2^62)^1 * p1682
theorem ok1681 : unpackL 62 15862 p1681 = suffix1681 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 15861)
    (lo := low1681) (hi := p1682) (front := d1681) (back := suffix1682)
    (by decide +kernel) (by decide +kernel) ok1682

private noncomputable def d1648 : List Nat := [0, 243, 243, 243, 243, 387, 243, 243, 243, 13, 243, 243, 243, 387, 387, 387, 243, 243, 243, 243, 243, 243, 243, 243, 243, 13, 243, 243, 243, 387, 243, 243, 243]
noncomputable def suffix1648 : List Nat := d1648 ++ suffix1681
private noncomputable def low1648 : Nat := 0xf300000000000003cc0000000000000f3000000000000060c0000000000000f300000000000003cc0000000000000f300000000000000340000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f3000000000000060c000000000000183000000000000060c0000000000000f300000000000003cc0000000000000f300000000000000340000000000000f300000000000003cc0000000000000f3000000000000060c0000000000000f300000000000003cc0000000000000f300000000000003cc000000000000000
noncomputable def p1648 : Nat := low1648 + (2^62)^33 * p1681
theorem ok1648 : unpackL 62 15895 p1648 = suffix1648 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 15862)
    (lo := low1648) (hi := p1681) (front := d1648) (back := suffix1681)
    (by decide +kernel) (by decide +kernel) ok1681

private noncomputable def d1647 : List Nat := [3510292033198516506]
noncomputable def suffix1647 : List Nat := d1647 ++ suffix1648
private noncomputable def low1647 : Nat := 0x30b7100180ae691a
noncomputable def p1647 : Nat := low1647 + (2^62)^1 * p1648
theorem ok1647 : unpackL 62 15896 p1647 = suffix1647 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 15895)
    (lo := low1647) (hi := p1648) (front := d1647) (back := suffix1648)
    (by decide +kernel) (by decide +kernel) ok1648

private noncomputable def d1614 : List Nat := [0, 243, 243, 503, 243, 387, 387, 503, 503, 243, 243, 243, 243, 387, 243, 503, 243, 243, 243, 243, 243, 387, 243, 503, 243, 243, 243, 243, 243, 387, 243, 503, 243]
noncomputable def suffix1614 : List Nat := d1614 ++ suffix1647
private noncomputable def low1614 : Nat := 0xf300000000000007dc0000000000000f3000000000000060c0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000007dc0000000000000f3000000000000060c0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000007dc0000000000000f3000000000000060c0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000001f700000000000007dc000000000000183000000000000060c0000000000000f300000000000007dc0000000000000f300000000000003cc000000000000000
noncomputable def p1614 : Nat := low1614 + (2^62)^33 * p1647
theorem ok1614 : unpackL 62 15929 p1614 = suffix1614 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 15896)
    (lo := low1614) (hi := p1647) (front := d1614) (back := suffix1647)
    (by decide +kernel) (by decide +kernel) ok1647


end NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
