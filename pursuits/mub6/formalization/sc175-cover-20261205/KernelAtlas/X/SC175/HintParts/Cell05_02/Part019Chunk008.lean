import KernelAtlas.X.SC175.HintParts.Cell05_02.Part019Chunk000

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
open NoFourMUBs.KernelAtlas
private noncomputable def d5897 : List Nat := [0, 123, 21, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 576459399267921990, 123, 8830650065097446, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123]
noncomputable def suffix5897 : List Nat := d5897 ++ suffix5926
private noncomputable def low5897 : Nat := 0x7b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec01f5f6df04412e600000000000001ec7fffec4f8ccb04600000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000001500000000000001ec000000000000000
noncomputable def p5897 : Nat := low5897 + (2^62)^29 * p5926
theorem ok5897 : unpackL 62 11646 p5897 = suffix5897 :=
  PackedSteps.concat (w := 62) (n := 29) (m := 11617)
    (lo := low5897) (hi := p5926) (front := d5897) (back := suffix5926)
    (by decide +kernel) (by decide +kernel) ok5926

private noncomputable def d5864 : List Nat := [0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 387, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123]
noncomputable def suffix5864 : List Nat := d5864 ++ suffix5897
private noncomputable def low5864 : Nat := 0x7b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b000000000000060c00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec000000000000000
noncomputable def p5864 : Nat := low5864 + (2^62)^33 * p5897
theorem ok5864 : unpackL 62 11679 p5864 = suffix5864 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 11646)
    (lo := low5864) (hi := p5897) (front := d5864) (back := suffix5897)
    (by decide +kernel) (by decide +kernel) ok5897

private noncomputable def d5863 : List Nat := [324213787586109446]
noncomputable def suffix5863 : List Nat := d5863 ++ suffix5864
private noncomputable def low5863 : Nat := 0x47fd6b8d85aa006
noncomputable def p5863 : Nat := low5863 + (2^62)^1 * p5864
theorem ok5863 : unpackL 62 11680 p5863 = suffix5863 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 11679)
    (lo := low5863) (hi := p5864) (front := d5863) (back := suffix5864)
    (by decide +kernel) (by decide +kernel) ok5864

private noncomputable def d5862 : List Nat := [1508043981188055046]
noncomputable def suffix5862 : List Nat := d5862 ++ suffix5863
private noncomputable def low5862 : Nat := 0x14eda602cc614006
noncomputable def p5862 : Nat := low5862 + (2^62)^1 * p5863
theorem ok5862 : unpackL 62 11681 p5862 = suffix5862 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 11680)
    (lo := low5862) (hi := p5863) (front := d5862) (back := suffix5863)
    (by decide +kernel) (by decide +kernel) ok5863

private noncomputable def d5834 : List Nat := [0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123]
noncomputable def suffix5834 : List Nat := d5834 ++ suffix5862
private noncomputable def low5834 : Nat := 0x1ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec000000000000000
noncomputable def p5834 : Nat := low5834 + (2^62)^28 * p5862
theorem ok5834 : unpackL 62 11709 p5834 = suffix5834 :=
  PackedSteps.concat (w := 62) (n := 28) (m := 11681)
    (lo := low5834) (hi := p5862) (front := d5834) (back := suffix5862)
    (by decide +kernel) (by decide +kernel) ok5862

private noncomputable def d5815 : List Nat := [0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123]
noncomputable def suffix5815 : List Nat := d5815 ++ suffix5834
private noncomputable def low5815 : Nat := 0x7b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec000000000000000
noncomputable def p5815 : Nat := low5815 + (2^62)^19 * p5834
theorem ok5815 : unpackL 62 11728 p5815 = suffix5815 :=
  PackedSteps.concat (w := 62) (n := 19) (m := 11709)
    (lo := low5815) (hi := p5834) (front := d5815) (back := suffix5834)
    (by decide +kernel) (by decide +kernel) ok5834

private noncomputable def d5814 : List Nat := [260987572953317382]
noncomputable def suffix5814 : List Nat := d5814 ++ suffix5815
private noncomputable def low5814 : Nat := 0x39f36d098ac8006
noncomputable def p5814 : Nat := low5814 + (2^62)^1 * p5815
theorem ok5814 : unpackL 62 11729 p5814 = suffix5814 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 11728)
    (lo := low5814) (hi := p5815) (front := d5814) (back := suffix5815)
    (by decide +kernel) (by decide +kernel) ok5815

private noncomputable def d5813 : List Nat := [1678960760839938054]
noncomputable def suffix5813 : List Nat := d5813 ++ suffix5814
private noncomputable def low5813 : Nat := 0x174cddea9daf2006
noncomputable def p5813 : Nat := low5813 + (2^62)^1 * p5814
theorem ok5813 : unpackL 62 11730 p5813 = suffix5813 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 11729)
    (lo := low5813) (hi := p5814) (front := d5813) (back := suffix5814)
    (by decide +kernel) (by decide +kernel) ok5814


end NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
