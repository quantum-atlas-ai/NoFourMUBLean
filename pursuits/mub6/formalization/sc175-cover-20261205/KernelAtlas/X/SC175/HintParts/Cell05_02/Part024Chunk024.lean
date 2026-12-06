import KernelAtlas.X.SC175.HintParts.Cell05_02.Part024Chunk016

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
open NoFourMUBs.KernelAtlas
private noncomputable def d2037 : List Nat := [4185269027493308458]
noncomputable def suffix2037 : List Nat := d2037 ++ suffix2038
private noncomputable def low2037 : Nat := 0x3a151001892ee82a
noncomputable def p2037 : Nat := low2037 + (2^62)^1 * p2038
theorem ok2037 : unpackL 62 15506 p2037 = suffix2037 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 15505)
    (lo := low2037) (hi := p2038) (front := d2037) (back := suffix2038)
    (by decide +kernel) (by decide +kernel) ok2038

private noncomputable def d2004 : List Nat := [0, 387, 243, 243, 243, 387, 123, 387, 243, 387, 387, 387, 243, 387, 387, 387, 243, 387, 387, 503, 243, 387, 387, 387, 243, 13, 387, 13, 243, 387, 387, 3736008576552072226, 387]
noncomputable def suffix2004 : List Nat := d2004 ++ suffix2037
private noncomputable def low2004 : Nat := 0x183cf63e0064ccbd088000000000000183000000000000060c0000000000000f3000000000000003400000000000018300000000000000340000000000000f3000000000000060c000000000000183000000000000060c0000000000000f300000000000007dc000000000000183000000000000060c0000000000000f3000000000000060c000000000000183000000000000060c0000000000000f3000000000000060c000000000000183000000000000060c0000000000000f3000000000000060c00000000000007b000000000000060c0000000000000f300000000000003cc0000000000000f3000000000000060c000000000000000
noncomputable def p2004 : Nat := low2004 + (2^62)^33 * p2037
theorem ok2004 : unpackL 62 15539 p2004 = suffix2004 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 15506)
    (lo := low2004) (hi := p2037) (front := d2004) (back := suffix2037)
    (by decide +kernel) (by decide +kernel) ok2037

private noncomputable def d2003 : List Nat := [3726658329836922362]
noncomputable def suffix2003 : List Nat := d2003 ++ suffix2004
private noncomputable def low2003 : Nat := 0x33b7c0019d2e25fa
noncomputable def p2003 : Nat := low2003 + (2^62)^1 * p2004
theorem ok2003 : unpackL 62 15540 p2003 = suffix2003 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 15539)
    (lo := low2003) (hi := p2004) (front := d2003) (back := suffix2004)
    (by decide +kernel) (by decide +kernel) ok2004

private noncomputable def d1974 : List Nat := [0, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243, 243]
noncomputable def suffix1974 : List Nat := d1974 ++ suffix2003
private noncomputable def low1974 : Nat := 0xf300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000003cc000000000000000
noncomputable def p1974 : Nat := low1974 + (2^62)^29 * p2003
theorem ok1974 : unpackL 62 15569 p1974 = suffix1974 :=
  PackedSteps.concat (w := 62) (n := 29) (m := 15540)
    (lo := low1974) (hi := p2003) (front := d1974) (back := suffix2003)
    (by decide +kernel) (by decide +kernel) ok2003

private noncomputable def d1973 : List Nat := [3762352874926582082]
noncomputable def suffix1973 : List Nat := d1973 ++ suffix1974
private noncomputable def low1973 : Nat := 0x3436900185ab2942
noncomputable def p1973 : Nat := low1973 + (2^62)^1 * p1974
theorem ok1973 : unpackL 62 15570 p1973 = suffix1973 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 15569)
    (lo := low1973) (hi := p1974) (front := d1973) (back := suffix1974)
    (by decide +kernel) (by decide +kernel) ok1974

private noncomputable def d1942 : List Nat := [0, 243, 243, 243, 243, 387, 243, 243, 243, 13, 243, 243, 243, 13, 243, 243, 243, 13, 243, 243, 243, 13, 243, 243, 243, 13, 243, 13, 13, 13, 243]
noncomputable def suffix1942 : List Nat := d1942 ++ suffix1973
private noncomputable def low1942 : Nat := 0xf3000000000000003400000000000000d00000000000000340000000000000f300000000000000340000000000000f300000000000003cc0000000000000f300000000000000340000000000000f300000000000003cc0000000000000f300000000000000340000000000000f300000000000003cc0000000000000f300000000000000340000000000000f300000000000003cc0000000000000f300000000000000340000000000000f300000000000003cc0000000000000f3000000000000060c0000000000000f300000000000003cc0000000000000f300000000000003cc000000000000000
noncomputable def p1942 : Nat := low1942 + (2^62)^31 * p1973
theorem ok1942 : unpackL 62 15601 p1942 = suffix1942 :=
  PackedSteps.concat (w := 62) (n := 31) (m := 15570)
    (lo := low1942) (hi := p1973) (front := d1942) (back := suffix1973)
    (by decide +kernel) (by decide +kernel) ok1973

private noncomputable def d1941 : List Nat := [3452079489938040738]
noncomputable def suffix1941 : List Nat := d1941 ++ suffix1942
private noncomputable def low1941 : Nat := 0x2fe84001962b27a2
noncomputable def p1941 : Nat := low1941 + (2^62)^1 * p1942
theorem ok1941 : unpackL 62 15602 p1941 = suffix1941 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 15601)
    (lo := low1941) (hi := p1942) (front := d1941) (back := suffix1942)
    (by decide +kernel) (by decide +kernel) ok1942

private noncomputable def d1908 : List Nat := [0, 243, 243, 243, 243, 503, 243, 503, 243, 243, 243, 243, 243, 387, 243, 503, 243, 503, 243, 503, 243, 503, 503, 503, 243, 243, 243, 243, 243, 503, 243, 503, 243]
noncomputable def suffix1908 : List Nat := d1908 ++ suffix1941
private noncomputable def low1908 : Nat := 0xf300000000000007dc0000000000000f300000000000007dc0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000007dc0000000000001f700000000000007dc0000000000000f300000000000007dc0000000000000f300000000000007dc0000000000000f300000000000007dc0000000000000f3000000000000060c0000000000000f300000000000003cc0000000000000f300000000000003cc0000000000000f300000000000007dc0000000000000f300000000000007dc0000000000000f300000000000003cc0000000000000f300000000000003cc000000000000000
noncomputable def p1908 : Nat := low1908 + (2^62)^33 * p1941
theorem ok1908 : unpackL 62 15635 p1908 = suffix1908 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 15602)
    (lo := low1908) (hi := p1941) (front := d1908) (back := suffix1941)
    (by decide +kernel) (by decide +kernel) ok1941


end NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
