import KernelAtlas.X.SC175.HintParts.Cell00_11.Part023Chunk000

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_11
open NoFourMUBs.KernelAtlas
private noncomputable def d1757 : List Nat := [0, 1267, 1267, 1267, 17, 17, 5, 1267, 17, 17, 1267, 17, 1095, 17]
noncomputable def suffix1757 : List Nat := d1757 ++ suffix1771
private noncomputable def low1757 : Nat := 0x4400000000000044700000000000000440000000000004f3000000000000004400000000000001100000000000013cc000000000000005000000000000004400000000000001100000000000013cc0000000000004f300000000000013cc000000000000000
noncomputable def p1757 : Nat := low1757 + (2^62)^14 * p1771
theorem ok1757 : unpackL 62 11532 p1757 = suffix1757 :=
  PackedSteps.concat (w := 62) (n := 14) (m := 11518)
    (lo := low1757) (hi := p1771) (front := d1757) (back := suffix1771)
    (by decide +kernel) (by decide +kernel) ok1771

private noncomputable def d1727 : List Nat := [0, 1095, 8706183839280190, 1095, 1267, 1095, 5, 1095, 1267, 1095, 8179272063675378, 1095, 1095, 1095, 7691295800540894, 1095, 1095, 1095, 17, 1095, 1095, 1095, 1095, 17, 1095, 1095, 1095, 1095, 1095, 1095]
noncomputable def suffix1727 : List Nat := d1727 ++ suffix1757
private noncomputable def low1727 : Nat := 0x111c000000000000447000000000000111c000000000000447000000000000111c0000000000004470000000000000044000000000000447000000000000111c000000000000447000000000000111c000000000000011000000000000111c000000000000447000000000000111c01b53315a0dbede000000000000111c000000000000447000000000000111c01d0f012de06bf2000000000000111c0000000000004f3000000000000111c000000000000005000000000000111c0000000000004f3000000000000111c01eee3a6316ec3e000000000000111c000000000000000
noncomputable def p1727 : Nat := low1727 + (2^62)^30 * p1757
theorem ok1727 : unpackL 62 11562 p1727 = suffix1727 :=
  PackedSteps.concat (w := 62) (n := 30) (m := 11532)
    (lo := low1727) (hi := p1757) (front := d1727) (back := suffix1757)
    (by decide +kernel) (by decide +kernel) ok1757

private noncomputable def d1714 : List Nat := [0, 1267, 1267, 1267, 1267, 1267, 1267, 1267, 1267, 1267, 1267, 1267, 1267]
noncomputable def suffix1714 : List Nat := d1714 ++ suffix1727
private noncomputable def low1714 : Nat := 0x4f300000000000013cc0000000000004f300000000000013cc0000000000004f300000000000013cc0000000000004f300000000000013cc0000000000004f300000000000013cc0000000000004f300000000000013cc000000000000000
noncomputable def p1714 : Nat := low1714 + (2^62)^13 * p1727
theorem ok1714 : unpackL 62 11575 p1714 = suffix1714 :=
  PackedSteps.concat (w := 62) (n := 13) (m := 11562)
    (lo := low1714) (hi := p1727) (front := d1714) (back := suffix1727)
    (by decide +kernel) (by decide +kernel) ok1727

private noncomputable def d1713 : List Nat := [3466709420380001542]
noncomputable def suffix1713 : List Nat := d1713 ++ suffix1714
private noncomputable def low1713 : Nat := 0x301c39d9b5401506
noncomputable def p1713 : Nat := low1713 + (2^62)^1 * p1714
theorem ok1713 : unpackL 62 11576 p1713 = suffix1713 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 11575)
    (lo := low1713) (hi := p1714) (front := d1713) (back := suffix1714)
    (by decide +kernel) (by decide +kernel) ok1714

private noncomputable def d1712 : List Nat := [5]
noncomputable def suffix1712 : List Nat := d1712 ++ suffix1713
private noncomputable def low1712 : Nat := 0x5
noncomputable def p1712 : Nat := low1712 + (2^62)^1 * p1713
theorem ok1712 : unpackL 62 11577 p1712 = suffix1712 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 11576)
    (lo := low1712) (hi := p1713) (front := d1712) (back := suffix1713)
    (by decide +kernel) (by decide +kernel) ok1713

private noncomputable def d1711 : List Nat := [5]
noncomputable def suffix1711 : List Nat := d1711 ++ suffix1712
private noncomputable def low1711 : Nat := 0x5
noncomputable def p1711 : Nat := low1711 + (2^62)^1 * p1712
theorem ok1711 : unpackL 62 11578 p1711 = suffix1711 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 11577)
    (lo := low1711) (hi := p1712) (front := d1711) (back := suffix1712)
    (by decide +kernel) (by decide +kernel) ok1712

private noncomputable def d1697 : List Nat := [0, 1267, 1267, 1267, 1267, 1267, 1267, 1267, 1267, 1267, 1267, 1267, 1267, 1267]
noncomputable def suffix1697 : List Nat := d1697 ++ suffix1711
private noncomputable def low1697 : Nat := 0x13cc0000000000004f300000000000013cc0000000000004f300000000000013cc0000000000004f300000000000013cc0000000000004f300000000000013cc0000000000004f300000000000013cc0000000000004f300000000000013cc000000000000000
noncomputable def p1697 : Nat := low1697 + (2^62)^14 * p1711
theorem ok1697 : unpackL 62 11592 p1697 = suffix1697 :=
  PackedSteps.concat (w := 62) (n := 14) (m := 11578)
    (lo := low1697) (hi := p1711) (front := d1697) (back := suffix1711)
    (by decide +kernel) (by decide +kernel) ok1711

private noncomputable def d1696 : List Nat := [3940647442965389650]
noncomputable def suffix1696 : List Nat := d1696 ++ suffix1697
private noncomputable def low1696 : Nat := 0x36affdf88f00e152
noncomputable def p1696 : Nat := low1696 + (2^62)^1 * p1697
theorem ok1696 : unpackL 62 11593 p1696 = suffix1696 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 11592)
    (lo := low1696) (hi := p1697) (front := d1696) (back := suffix1697)
    (by decide +kernel) (by decide +kernel) ok1697


end NoFourMUBs.KernelAtlas.X.SC175.Replay00_11
