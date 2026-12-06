import KernelAtlas.X.SC175.HintParts.Cell00_11.Part025Chunk000

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_11
open NoFourMUBs.KernelAtlas
private noncomputable def d734 : List Nat := [21]
noncomputable def suffix734 : List Nat := d734 ++ suffix735
private noncomputable def low734 : Nat := 0x15
noncomputable def p734 : Nat := low734 + (2^62)^1 * p735
theorem ok734 : unpackL 62 12555 p734 = suffix734 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 12554)
    (lo := low734) (hi := p735) (front := d734) (back := suffix735)
    (by decide +kernel) (by decide +kernel) ok735

private noncomputable def d733 : List Nat := [4210873577979582778]
noncomputable def suffix733 : List Nat := d733 ++ suffix734
private noncomputable def low733 : Nat := 0x3a700735818d193a
noncomputable def p733 : Nat := low733 + (2^62)^1 * p734
theorem ok733 : unpackL 62 12556 p733 = suffix733 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 12555)
    (lo := low733) (hi := p734) (front := d733) (back := suffix734)
    (by decide +kernel) (by decide +kernel) ok734

private noncomputable def d732 : List Nat := [4138815872465676354]
noncomputable def suffix732 : List Nat := d732 ++ suffix733
private noncomputable def low732 : Nat := 0x3970071b8d10a842
noncomputable def p732 : Nat := low732 + (2^62)^1 * p733
theorem ok732 : unpackL 62 12557 p732 = suffix732 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 12556)
    (lo := low732) (hi := p733) (front := d732) (back := suffix733)
    (by decide +kernel) (by decide +kernel) ok733

private noncomputable def d731 : List Nat := [21]
noncomputable def suffix731 : List Nat := d731 ++ suffix732
private noncomputable def low731 : Nat := 0x15
noncomputable def p731 : Nat := low731 + (2^62)^1 * p732
theorem ok731 : unpackL 62 12558 p731 = suffix731 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 12557)
    (lo := low731) (hi := p732) (front := d731) (back := suffix732)
    (by decide +kernel) (by decide +kernel) ok732

private noncomputable def d730 : List Nat := [21]
noncomputable def suffix730 : List Nat := d730 ++ suffix731
private noncomputable def low730 : Nat := 0x15
noncomputable def p730 : Nat := low730 + (2^62)^1 * p731
theorem ok730 : unpackL 62 12559 p730 = suffix730 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 12558)
    (lo := low730) (hi := p731) (front := d730) (back := suffix731)
    (by decide +kernel) (by decide +kernel) ok731

private noncomputable def d729 : List Nat := [4607384073153332858]
noncomputable def suffix729 : List Nat := d729 ++ suffix730
private noncomputable def low729 : Nat := 0x3ff0b7675018c67a
noncomputable def p729 : Nat := low729 + (2^62)^1 * p730
theorem ok729 : unpackL 62 12560 p729 = suffix729 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 12559)
    (lo := low729) (hi := p730) (front := d729) (back := suffix730)
    (by decide +kernel) (by decide +kernel) ok730

private noncomputable def d728 : List Nat := [4607199244000535962]
noncomputable def suffix728 : List Nat := d728 ++ suffix729
private noncomputable def low728 : Nat := 0x3ff00f4d6c19a59a
noncomputable def p728 : Nat := low728 + (2^62)^1 * p729
theorem ok728 : unpackL 62 12561 p728 = suffix728 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 12560)
    (lo := low728) (hi := p729) (front := d728) (back := suffix729)
    (by decide +kernel) (by decide +kernel) ok729

private noncomputable def d727 : List Nat := [0]
noncomputable def suffix727 : List Nat := d727 ++ suffix728
private noncomputable def low727 : Nat := 0x0
noncomputable def p727 : Nat := low727 + (2^62)^1 * p728
theorem ok727 : unpackL 62 12562 p727 = suffix727 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 12561)
    (lo := low727) (hi := p728) (front := d727) (back := suffix728)
    (by decide +kernel) (by decide +kernel) ok728


end NoFourMUBs.KernelAtlas.X.SC175.Replay00_11
