import KernelAtlas.X.SC175.HintParts.Cell05_02.Part026Chunk016

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
open NoFourMUBs.KernelAtlas
private noncomputable def d875 : List Nat := [0]
noncomputable def suffix875 : List Nat := d875 ++ suffix876
private noncomputable def low875 : Nat := 0x0
noncomputable def p875 : Nat := low875 + (2^62)^1 * p876
theorem ok875 : unpackL 62 16668 p875 = suffix875 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16667)
    (lo := low875) (hi := p876) (front := d875) (back := suffix876)
    (by decide +kernel) (by decide +kernel) ok876

private noncomputable def d874 : List Nat := [3218727938739258022]
noncomputable def suffix874 : List Nat := d874 ++ suffix875
private noncomputable def low874 : Nat := 0x2cab3801b92dc2a6
noncomputable def p874 : Nat := low874 + (2^62)^1 * p875
theorem ok874 : unpackL 62 16669 p874 = suffix874 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16668)
    (lo := low874) (hi := p875) (front := d874) (back := suffix875)
    (by decide +kernel) (by decide +kernel) ok875

private noncomputable def d873 : List Nat := [3452475314501706778]
noncomputable def suffix873 : List Nat := d873 ++ suffix874
private noncomputable def low873 : Nat := 0x2fe9a801acade41a
noncomputable def p873 : Nat := low873 + (2^62)^1 * p874
theorem ok873 : unpackL 62 16670 p873 = suffix873 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16669)
    (lo := low873) (hi := p874) (front := d873) (back := suffix874)
    (by decide +kernel) (by decide +kernel) ok874

private noncomputable def d872 : List Nat := [2940080906258251806]
noncomputable def suffix872 : List Nat := d872 ++ suffix873
private noncomputable def low872 : Nat := 0x28cd4401cc6e801e
noncomputable def p872 : Nat := low872 + (2^62)^1 * p873
theorem ok872 : unpackL 62 16671 p872 = suffix872 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16670)
    (lo := low872) (hi := p873) (front := d872) (back := suffix873)
    (by decide +kernel) (by decide +kernel) ok873

private noncomputable def d871 : List Nat := [3020420021318469018]
noncomputable def suffix871 : List Nat := d871 ++ suffix872
private noncomputable def low871 : Nat := 0x29eab001ab2a459a
noncomputable def p871 : Nat := low871 + (2^62)^1 * p872
theorem ok871 : unpackL 62 16672 p871 = suffix871 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16671)
    (lo := low871) (hi := p872) (front := d871) (back := suffix872)
    (by decide +kernel) (by decide +kernel) ok872

private noncomputable def d870 : List Nat := [13]
noncomputable def suffix870 : List Nat := d870 ++ suffix871
private noncomputable def low870 : Nat := 0xd
noncomputable def p870 : Nat := low870 + (2^62)^1 * p871
theorem ok870 : unpackL 62 16673 p870 = suffix870 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16672)
    (lo := low870) (hi := p871) (front := d870) (back := suffix871)
    (by decide +kernel) (by decide +kernel) ok871

private noncomputable def d869 : List Nat := [2822635471936086990]
noncomputable def suffix869 : List Nat := d869 ++ suffix870
private noncomputable def low869 : Nat := 0x272c0401bb2ae3ce
noncomputable def p869 : Nat := low869 + (2^62)^1 * p870
theorem ok869 : unpackL 62 16674 p869 = suffix869 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16673)
    (lo := low869) (hi := p870) (front := d869) (back := suffix870)
    (by decide +kernel) (by decide +kernel) ok870

private noncomputable def d836 : List Nat := [0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 123, 387, 123, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387]
noncomputable def suffix836 : List Nat := d836 ++ suffix869
private noncomputable def low836 : Nat := 0x183000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000183000000000000060c00000000000007b000000000000060c00000000000007b000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000000
noncomputable def p836 : Nat := low836 + (2^62)^33 * p869
theorem ok836 : unpackL 62 16707 p836 = suffix836 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 16674)
    (lo := low836) (hi := p869) (front := d836) (back := suffix869)
    (by decide +kernel) (by decide +kernel) ok869


end NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
