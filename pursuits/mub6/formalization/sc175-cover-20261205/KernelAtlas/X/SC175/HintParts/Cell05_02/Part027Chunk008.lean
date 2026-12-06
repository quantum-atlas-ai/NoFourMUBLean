import KernelAtlas.X.SC175.HintParts.Cell05_02.Part027Chunk000

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
open NoFourMUBs.KernelAtlas
private noncomputable def d765 : List Nat := [3452079489921611346]
noncomputable def suffix765 : List Nat := d765 ++ suffix766
private noncomputable def low765 : Nat := 0x2fe8400195307652
noncomputable def p765 : Nat := low765 + (2^62)^1 * p766
theorem ok765 : unpackL 62 16778 p765 = suffix765 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16777)
    (lo := low765) (hi := p766) (front := d765) (back := suffix766)
    (by decide +kernel) (by decide +kernel) ok766

private noncomputable def d764 : List Nat := [2786505519579362214]
noncomputable def suffix764 : List Nat := d764 ++ suffix765
private noncomputable def low764 : Nat := 0x26aba801ab3173a6
noncomputable def p764 : Nat := low764 + (2^62)^1 * p765
theorem ok764 : unpackL 62 16779 p764 = suffix764 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16778)
    (lo := low764) (hi := p765) (front := d764) (back := suffix765)
    (by decide +kernel) (by decide +kernel) ok765

private noncomputable def d763 : List Nat := [3200344103953876194]
noncomputable def suffix763 : List Nat := d763 ++ suffix764
private noncomputable def low763 : Nat := 0x2c69e801a32fc4e2
noncomputable def p763 : Nat := low763 + (2^62)^1 * p764
theorem ok763 : unpackL 62 16780 p763 = suffix763 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16779)
    (lo := low763) (hi := p764) (front := d763) (back := suffix764)
    (by decide +kernel) (by decide +kernel) ok764

private noncomputable def d731 : List Nat := [0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 13, 13, 13, 387, 387, 387, 387]
noncomputable def suffix731 : List Nat := d731 ++ suffix763
private noncomputable def low731 : Nat := 0x60c000000000000183000000000000060c000000000000183000000000000003400000000000000d0000000000000034000000000000183000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000000
noncomputable def p731 : Nat := low731 + (2^62)^32 * p763
theorem ok731 : unpackL 62 16812 p731 = suffix731 :=
  PackedSteps.concat (w := 62) (n := 32) (m := 16780)
    (lo := low731) (hi := p763) (front := d731) (back := suffix763)
    (by decide +kernel) (by decide +kernel) ok763

private noncomputable def d730 : List Nat := [3245001867925489602]
noncomputable def suffix730 : List Nat := d730 ++ suffix731
private noncomputable def low730 : Nat := 0x2d089001912d87c2
noncomputable def p730 : Nat := low730 + (2^62)^1 * p731
theorem ok730 : unpackL 62 16813 p730 = suffix730 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16812)
    (lo := low730) (hi := p731) (front := d730) (back := suffix731)
    (by decide +kernel) (by decide +kernel) ok731

private noncomputable def d729 : List Nat := [2696257605028636194]
noncomputable def suffix729 : List Nat := d729 ++ suffix730
private noncomputable def low729 : Nat := 0x256b0801a2ad6622
noncomputable def p729 : Nat := low729 + (2^62)^1 * p730
theorem ok729 : unpackL 62 16814 p729 = suffix729 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16813)
    (lo := low729) (hi := p730) (front := d729) (back := suffix730)
    (by decide +kernel) (by decide +kernel) ok730

private noncomputable def d728 : List Nat := [13]
noncomputable def suffix728 : List Nat := d728 ++ suffix729
private noncomputable def low728 : Nat := 0xd
noncomputable def p728 : Nat := low728 + (2^62)^1 * p729
theorem ok728 : unpackL 62 16815 p728 = suffix728 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16814)
    (lo := low728) (hi := p729) (front := d728) (back := suffix729)
    (by decide +kernel) (by decide +kernel) ok729

private noncomputable def d695 : List Nat := [0, 387, 387, 387, 387, 387, 123, 387, 123, 387, 123, 387, 387, 123, 123, 387, 123, 387, 387, 387, 387, 387, 123, 387, 123, 387, 387, 387, 387, 387, 123, 387, 123]
noncomputable def suffix695 : List Nat := d695 ++ suffix728
private noncomputable def low695 : Nat := 0x7b000000000000060c00000000000007b000000000000060c000000000000183000000000000060c000000000000183000000000000060c00000000000007b000000000000060c00000000000007b000000000000060c000000000000183000000000000060c000000000000183000000000000060c00000000000007b000000000000060c00000000000007b00000000000001ec000000000000183000000000000060c00000000000007b000000000000060c00000000000007b000000000000060c00000000000007b000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000000
noncomputable def p695 : Nat := low695 + (2^62)^33 * p728
theorem ok695 : unpackL 62 16848 p695 = suffix695 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 16815)
    (lo := low695) (hi := p728) (front := d695) (back := suffix728)
    (by decide +kernel) (by decide +kernel) ok728


end NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
