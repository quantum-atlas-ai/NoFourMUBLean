import KernelAtlas.X.SC175.HintParts.Cell00_11.Part024

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_11
open NoFourMUBs.KernelAtlas
private noncomputable def d742 : List Nat := [4237895415466035058]
noncomputable def suffix742 : List Nat := d742 ++ suffix743
private noncomputable def low742 : Nat := 0x3ad0076d521c0772
noncomputable def p742 : Nat := low742 + (2^62)^1 * p743
theorem ok742 : unpackL 62 12547 p742 = suffix742 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 12546)
    (lo := low742) (hi := p743) (front := d742) (back := suffix743)
    (by decide +kernel) (by decide +kernel) ok743

private noncomputable def d741 : List Nat := [4174844832132114098]
noncomputable def suffix741 : List Nat := d741 ++ suffix742
private noncomputable def low741 : Nat := 0x39f007416b9c26b2
noncomputable def p741 : Nat := low741 + (2^62)^1 * p742
theorem ok741 : unpackL 62 12548 p741 = suffix741 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 12547)
    (lo := low741) (hi := p742) (front := d741) (back := suffix742)
    (by decide +kernel) (by decide +kernel) ok742

private noncomputable def d740 : List Nat := [3895622118604654954]
noncomputable def suffix740 : List Nat := d740 ++ suffix741
private noncomputable def low740 : Nat := 0x361007ad4e95c96a
noncomputable def p740 : Nat := low740 + (2^62)^1 * p741
theorem ok740 : unpackL 62 12549 p740 = suffix740 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 12548)
    (lo := low740) (hi := p741) (front := d740) (back := suffix741)
    (by decide +kernel) (by decide +kernel) ok741

private noncomputable def d739 : List Nat := [3940657806127335482]
noncomputable def suffix739 : List Nat := d739 ++ suffix740
private noncomputable def low739 : Nat := 0x36b007656b97083a
noncomputable def p739 : Nat := low739 + (2^62)^1 * p740
theorem ok739 : unpackL 62 12550 p739 = suffix739 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 12549)
    (lo := low739) (hi := p740) (front := d739) (back := suffix740)
    (by decide +kernel) (by decide +kernel) ok740

private noncomputable def d738 : List Nat := [9]
noncomputable def suffix738 : List Nat := d738 ++ suffix739
private noncomputable def low738 : Nat := 0x9
noncomputable def p738 : Nat := low738 + (2^62)^1 * p739
theorem ok738 : unpackL 62 12551 p738 = suffix738 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 12550)
    (lo := low738) (hi := p739) (front := d738) (back := suffix739)
    (by decide +kernel) (by decide +kernel) ok739

private noncomputable def d737 : List Nat := [9]
noncomputable def suffix737 : List Nat := d737 ++ suffix738
private noncomputable def low737 : Nat := 0x9
noncomputable def p737 : Nat := low737 + (2^62)^1 * p738
theorem ok737 : unpackL 62 12552 p737 = suffix737 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 12551)
    (lo := low737) (hi := p738) (front := d737) (back := suffix738)
    (by decide +kernel) (by decide +kernel) ok738

private noncomputable def d736 : List Nat := [4354989409056179666]
noncomputable def suffix736 : List Nat := d736 ++ suffix737
private noncomputable def low736 : Nat := 0x3c7007cb3761c5d2
noncomputable def p736 : Nat := low736 + (2^62)^1 * p737
theorem ok736 : unpackL 62 12553 p736 = suffix736 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 12552)
    (lo := low736) (hi := p737) (front := d736) (back := suffix737)
    (by decide +kernel) (by decide +kernel) ok737

private noncomputable def d735 : List Nat := [21]
noncomputable def suffix735 : List Nat := d735 ++ suffix736
private noncomputable def low735 : Nat := 0x15
noncomputable def p735 : Nat := low735 + (2^62)^1 * p736
theorem ok735 : unpackL 62 12554 p735 = suffix735 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 12553)
    (lo := low735) (hi := p736) (front := d735) (back := suffix736)
    (by decide +kernel) (by decide +kernel) ok736


end NoFourMUBs.KernelAtlas.X.SC175.Replay00_11
