import KernelAtlas.X.SC175.HintParts.Cell05_02.Part026

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
open NoFourMUBs.KernelAtlas
private noncomputable def d835 : List Nat := [3493095672669438542]
noncomputable def suffix835 : List Nat := d835 ++ suffix836
private noncomputable def low835 : Nat := 0x3079f801cfea824e
noncomputable def p835 : Nat := low835 + (2^62)^1 * p836
theorem ok835 : unpackL 62 16708 p835 = suffix835 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16707)
    (lo := low835) (hi := p836) (front := d835) (back := suffix836)
    (by decide +kernel) (by decide +kernel) ok836

private noncomputable def d834 : List Nat := [2372680971865923590]
noncomputable def suffix834 : List Nat := d834 ++ suffix835
private noncomputable def low834 : Nat := 0x20ed74c5dd65a006
noncomputable def p834 : Nat := low834 + (2^62)^1 * p835
theorem ok834 : unpackL 62 16709 p834 = suffix834 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16708)
    (lo := low834) (hi := p835) (front := d834) (back := suffix835)
    (by decide +kernel) (by decide +kernel) ok835

private noncomputable def d833 : List Nat := [3119943554041585670]
noncomputable def suffix833 : List Nat := d833 ++ suffix834
private noncomputable def low833 : Nat := 0x2b4c4421d9eb2006
noncomputable def p833 : Nat := low833 + (2^62)^1 * p834
theorem ok833 : unpackL 62 16710 p833 = suffix833 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16709)
    (lo := low833) (hi := p834) (front := d833) (back := suffix834)
    (by decide +kernel) (by decide +kernel) ok834

private noncomputable def d802 : List Nat := [0, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 387, 2336924836793614342, 3003148893520568518, 2445107658640719878, 2723979077246836742, 2291801111408861190, 503, 503, 13, 13, 2967155280840204454, 13, 2714971869385416710, 3237028210510913822, 387]
noncomputable def suffix802 : List Nat := d802 ++ suffix833
private noncomputable def low802 : Nat := 0x183b3b0f0071daf847a5ad8487d9e56006000000000000003692d7401dbe7a0a6000000000000003400000000000000d00000000000007dc0000000000001f77f3873df957b801a5cd8489dae4e00687bb11d7db78001a9ad5401dde6a0c681b9b307af7c0018000000000000183000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000000
noncomputable def p802 : Nat := low802 + (2^62)^31 * p833
theorem ok802 : unpackL 62 16741 p802 = suffix802 :=
  PackedSteps.concat (w := 62) (n := 31) (m := 16710)
    (lo := low802) (hi := p833) (front := d802) (back := suffix833)
    (by decide +kernel) (by decide +kernel) ok833

private noncomputable def d801 : List Nat := [3236328920901420442]
noncomputable def suffix801 : List Nat := d801 ++ suffix802
private noncomputable def low801 : Nat := 0x2ce9c001baa7059a
noncomputable def p801 : Nat := low801 + (2^62)^1 * p802
theorem ok801 : unpackL 62 16742 p801 = suffix801 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16741)
    (lo := low801) (hi := p802) (front := d801) (back := suffix802)
    (by decide +kernel) (by decide +kernel) ok802

private noncomputable def d800 : List Nat := [2471926447798002102]
noncomputable def suffix800 : List Nat := d800 ++ suffix801
private noncomputable def low800 : Nat := 0x224e0c01e7e4a1b6
noncomputable def p800 : Nat := low800 + (2^62)^1 * p801
theorem ok800 : unpackL 62 16743 p800 = suffix800 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16742)
    (lo := low800) (hi := p801) (front := d800) (back := suffix801)
    (by decide +kernel) (by decide +kernel) ok801

private noncomputable def d799 : List Nat := [3020622331923415974]
noncomputable def suffix799 : List Nat := d799 ++ suffix800
private noncomputable def low799 : Nat := 0x29eb6801c6e843a6
noncomputable def p799 : Nat := low799 + (2^62)^1 * p800
theorem ok799 : unpackL 62 16744 p799 = suffix799 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 16743)
    (lo := low799) (hi := p800) (front := d799) (back := suffix800)
    (by decide +kernel) (by decide +kernel) ok800

private noncomputable def d766 : List Nat := [0, 387, 387, 387, 387, 387, 123, 387, 123, 387, 387, 387, 387, 387, 123, 387, 123, 387, 387, 387, 387, 387, 123, 387, 123, 387, 387, 387, 387, 387, 123, 387, 123]
noncomputable def suffix766 : List Nat := d766 ++ suffix799
private noncomputable def low766 : Nat := 0x7b000000000000060c00000000000007b000000000000060c000000000000183000000000000060c000000000000183000000000000060c00000000000007b000000000000060c00000000000007b000000000000060c000000000000183000000000000060c000000000000183000000000000060c00000000000007b000000000000060c00000000000007b000000000000060c000000000000183000000000000060c000000000000183000000000000060c00000000000007b000000000000060c00000000000007b000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000000
noncomputable def p766 : Nat := low766 + (2^62)^33 * p799
theorem ok766 : unpackL 62 16777 p766 = suffix766 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 16744)
    (lo := low766) (hi := p799) (front := d766) (back := suffix799)
    (by decide +kernel) (by decide +kernel) ok799


end NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
