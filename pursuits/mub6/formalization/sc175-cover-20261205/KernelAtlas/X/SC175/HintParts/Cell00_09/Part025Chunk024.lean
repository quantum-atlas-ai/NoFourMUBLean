import KernelAtlas.X.SC175.HintParts.Cell00_09.Part025Chunk016

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_09
open NoFourMUBs.KernelAtlas
private noncomputable def d1637 : List Nat := [0, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567]
noncomputable def suffix1637 : List Nat := d1637 ++ suffix1667
private noncomputable def low1637 : Nat := 0x8dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc000000000000000
noncomputable def p1637 : Nat := low1637 + (2^62)^30 * p1667
theorem ok1637 : unpackL 62 15906 p1637 = suffix1637 :=
  PackedSteps.concat (w := 62) (n := 30) (m := 15876)
    (lo := low1637) (hi := p1667) (front := d1637) (back := suffix1667)
    (by decide +kernel) (by decide +kernel) ok1667

private noncomputable def d1614 : List Nat := [0, 9, 567, 9, 9, 567, 9, 9, 9, 567, 4609425774024931082, 947, 9, 567, 567, 9, 9, 9, 9, 9, 9, 567, 9]
noncomputable def suffix1614 : List Nat := d1614 ++ suffix1637
private noncomputable def low1614 : Nat := 0x900000000000008dc00000000000000900000000000000240000000000000090000000000000024000000000000009000000000000002400000000000023700000000000008dc0000000000000090000000000000ecfff7f851d749370a00000000000008dc000000000000009000000000000002400000000000000900000000000008dc00000000000000900000000000000240000000000002370000000000000024000000000000000
noncomputable def p1614 : Nat := low1614 + (2^62)^23 * p1637
theorem ok1614 : unpackL 62 15929 p1614 = suffix1614 :=
  PackedSteps.concat (w := 62) (n := 23) (m := 15906)
    (lo := low1614) (hi := p1637) (front := d1614) (back := suffix1637)
    (by decide +kernel) (by decide +kernel) ok1637

private noncomputable def d1587 : List Nat := [0, 4609338354361332922, 9, 947, 567, 947, 4500856345856057894, 947, 567, 947, 947, 947, 567, 947, 947, 947, 567, 4609259215360947466, 4410723059830313446, 4609021867063014334, 9, 4609276884772533482, 4609223979424126274, 4356477708781453598, 4248338446677205454, 4608925406652649918, 4518756536890085958]
noncomputable def suffix1587 : List Nat := d1587 ++ suffix1614
private noncomputable def low1587 : Nat := 0x3eb5d920ffced246ffd8c4f3ef3746fbaf5214effd461cef1d54593ff4e047bff740c9dfc99542ffddc39f7124d3a8000000000000009ffda23dfb131cefbd360940ffcf51e6ffdd83578523d4280000000000002370000000000000ecc0000000000003b30000000000000ecc0000000000002370000000000000ecc0000000000003b30000000000000ecc0000000000002370000000000000ecfe7640ffffd022260000000000000ecc0000000000002370000000000000ecc000000000000009ffdea33f7529d2e8000000000000000
noncomputable def p1587 : Nat := low1587 + (2^62)^27 * p1614
theorem ok1587 : unpackL 62 15956 p1587 = suffix1587 :=
  PackedSteps.concat (w := 62) (n := 27) (m := 15929)
    (lo := low1587) (hi := p1614) (front := d1587) (back := suffix1614)
    (by decide +kernel) (by decide +kernel) ok1614

private noncomputable def d1586 : List Nat := [4484090132604917890]
noncomputable def suffix1586 : List Nat := d1586 ++ suffix1587
private noncomputable def low1586 : Nat := 0x3e3ab037c6c01882
noncomputable def p1586 : Nat := low1586 + (2^62)^1 * p1587
theorem ok1586 : unpackL 62 15957 p1586 = suffix1586 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 15956)
    (lo := low1586) (hi := p1587) (front := d1586) (back := suffix1587)
    (by decide +kernel) (by decide +kernel) ok1587

private noncomputable def d1585 : List Nat := [4466164175780976522]
noncomputable def suffix1585 : List Nat := d1585 ++ suffix1586
private noncomputable def low1585 : Nat := 0x3dfb00a7b600178a
noncomputable def p1585 : Nat := low1585 + (2^62)^1 * p1586
theorem ok1585 : unpackL 62 15958 p1585 = suffix1585 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 15957)
    (lo := low1585) (hi := p1586) (front := d1585) (back := suffix1586)
    (by decide +kernel) (by decide +kernel) ok1586

private noncomputable def d1584 : List Nat := [4609821349278709490]
noncomputable def suffix1584 : List Nat := d1584 ++ suffix1585
private noncomputable def low1584 : Nat := 0x3ff96017e1c4f6f2
noncomputable def p1584 : Nat := low1584 + (2^62)^1 * p1585
theorem ok1584 : unpackL 62 15959 p1584 = suffix1584 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 15958)
    (lo := low1584) (hi := p1585) (front := d1584) (back := suffix1585)
    (by decide +kernel) (by decide +kernel) ok1585

private noncomputable def d1583 : List Nat := [4609962558936585714]
noncomputable def suffix1583 : List Nat := d1583 ++ suffix1584
private noncomputable def low1583 : Nat := 0x3ff9e085d14415f2
noncomputable def p1583 : Nat := low1583 + (2^62)^1 * p1584
theorem ok1583 : unpackL 62 15960 p1583 = suffix1583 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 15959)
    (lo := low1583) (hi := p1584) (front := d1583) (back := suffix1584)
    (by decide +kernel) (by decide +kernel) ok1584

private noncomputable def d1550 : List Nat := [0, 567, 947, 567, 567, 567, 567, 567, 567, 715, 715, 567, 715, 715, 715, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567, 715, 567, 567, 567, 567, 567, 567]
noncomputable def suffix1550 : List Nat := d1550 ++ suffix1583
private noncomputable def low1550 : Nat := 0x23700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc0000000000002cb00000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc0000000000002cb0000000000000b2c0000000000002cb00000000000008dc0000000000002cb0000000000000b2c00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc0000000000003b300000000000008dc000000000000000
noncomputable def p1550 : Nat := low1550 + (2^62)^33 * p1583
theorem ok1550 : unpackL 62 15993 p1550 = suffix1550 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 15960)
    (lo := low1550) (hi := p1583) (front := d1550) (back := suffix1583)
    (by decide +kernel) (by decide +kernel) ok1583


end NoFourMUBs.KernelAtlas.X.SC175.Replay00_09
