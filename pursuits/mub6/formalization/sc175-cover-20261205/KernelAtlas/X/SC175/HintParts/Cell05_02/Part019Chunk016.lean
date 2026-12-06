import KernelAtlas.X.SC175.HintParts.Cell05_02.Part019Chunk008

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
open NoFourMUBs.KernelAtlas
private noncomputable def d5780 : List Nat := [0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123]
noncomputable def suffix5780 : List Nat := d5780 ++ suffix5813
private noncomputable def low5780 : Nat := 0x7b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec000000000000000
noncomputable def p5780 : Nat := low5780 + (2^62)^33 * p5813
theorem ok5780 : unpackL 62 11763 p5780 = suffix5780 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 11730)
    (lo := low5780) (hi := p5813) (front := d5780) (back := suffix5813)
    (by decide +kernel) (by decide +kernel) ok5813

private noncomputable def d5747 : List Nat := [0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123]
noncomputable def suffix5747 : List Nat := d5747 ++ suffix5780
private noncomputable def low5747 : Nat := 0x7b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec000000000000000
noncomputable def p5747 : Nat := low5747 + (2^62)^33 * p5780
theorem ok5747 : unpackL 62 11796 p5747 = suffix5747 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 11763)
    (lo := low5747) (hi := p5780) (front := d5747) (back := suffix5780)
    (by decide +kernel) (by decide +kernel) ok5780

private noncomputable def d5746 : List Nat := [162127742453318022]
noncomputable def suffix5746 : List Nat := d5746 ++ suffix5747
private noncomputable def low5746 : Nat := 0x23ffe52a12a8186
noncomputable def p5746 : Nat := low5746 + (2^62)^1 * p5747
theorem ok5746 : unpackL 62 11797 p5746 = suffix5746 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 11796)
    (lo := low5746) (hi := p5747) (front := d5746) (back := suffix5747)
    (by decide +kernel) (by decide +kernel) ok5747

private noncomputable def d5729 : List Nat := [0, 123, 123, 123, 123, 123, 2471874340571627526, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123]
noncomputable def suffix5729 : List Nat := d5729 ++ suffix5746
private noncomputable def low5729 : Nat := 0x7b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ee24ddc9dbf2cc00600000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec000000000000000
noncomputable def p5729 : Nat := low5729 + (2^62)^17 * p5746
theorem ok5729 : unpackL 62 11814 p5729 = suffix5729 :=
  PackedSteps.concat (w := 62) (n := 17) (m := 11797)
    (lo := low5729) (hi := p5746) (front := d5729) (back := suffix5746)
    (by decide +kernel) (by decide +kernel) ok5746

private noncomputable def d5715 : List Nat := [0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123]
noncomputable def suffix5715 : List Nat := d5715 ++ suffix5729
private noncomputable def low5715 : Nat := 0x1ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec000000000000000
noncomputable def p5715 : Nat := low5715 + (2^62)^14 * p5729
theorem ok5715 : unpackL 62 11828 p5715 = suffix5715 :=
  PackedSteps.concat (w := 62) (n := 14) (m := 11814)
    (lo := low5715) (hi := p5729) (front := d5715) (back := suffix5729)
    (by decide +kernel) (by decide +kernel) ok5729

private noncomputable def d5696 : List Nat := [0, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123, 123]
noncomputable def suffix5696 : List Nat := d5696 ++ suffix5715
private noncomputable def low5696 : Nat := 0x7b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec00000000000007b00000000000001ec000000000000000
noncomputable def p5696 : Nat := low5696 + (2^62)^19 * p5715
theorem ok5696 : unpackL 62 11847 p5696 = suffix5696 :=
  PackedSteps.concat (w := 62) (n := 19) (m := 11828)
    (lo := low5696) (hi := p5715) (front := d5696) (back := suffix5715)
    (by decide +kernel) (by decide +kernel) ok5715

private noncomputable def d5695 : List Nat := [21]
noncomputable def suffix5695 : List Nat := d5695 ++ suffix5696
private noncomputable def low5695 : Nat := 0x15
noncomputable def p5695 : Nat := low5695 + (2^62)^1 * p5696
theorem ok5695 : unpackL 62 11848 p5695 = suffix5695 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 11847)
    (lo := low5695) (hi := p5696) (front := d5695) (back := suffix5696)
    (by decide +kernel) (by decide +kernel) ok5696

private noncomputable def d5694 : List Nat := [701856371433832454]
noncomputable def suffix5694 : List Nat := d5694 ++ suffix5695
private noncomputable def low5694 : Nat := 0x9bd7ea6b6a88006
noncomputable def p5694 : Nat := low5694 + (2^62)^1 * p5695
theorem ok5694 : unpackL 62 11849 p5694 = suffix5694 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 11848)
    (lo := low5694) (hi := p5695) (front := d5694) (back := suffix5695)
    (by decide +kernel) (by decide +kernel) ok5695


end NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
