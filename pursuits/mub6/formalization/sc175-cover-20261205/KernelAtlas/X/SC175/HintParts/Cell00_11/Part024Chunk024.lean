import KernelAtlas.X.SC175.HintParts.Cell00_11.Part024Chunk016

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_11
open NoFourMUBs.KernelAtlas
private noncomputable def d854 : List Nat := [0, 21, 21, 21, 683, 21, 683, 21, 21, 21, 21, 683, 683, 21, 683, 683, 683]
noncomputable def suffix854 : List Nat := d854 ++ suffix871
private noncomputable def low854 : Nat := 0x2ab0000000000000aac0000000000002ab00000000000000540000000000002ab0000000000000aac000000000000015000000000000005400000000000001500000000000000540000000000002ab00000000000000540000000000002ab00000000000000540000000000000150000000000000054000000000000000
noncomputable def p854 : Nat := low854 + (2^62)^17 * p871
theorem ok854 : unpackL 62 12435 p854 = suffix854 :=
  PackedSteps.concat (w := 62) (n := 17) (m := 12418)
    (lo := low854) (hi := p871) (front := d854) (back := suffix871)
    (by decide +kernel) (by decide +kernel) ok871

private noncomputable def d853 : List Nat := [21]
noncomputable def suffix853 : List Nat := d853 ++ suffix854
private noncomputable def low853 : Nat := 0x15
noncomputable def p853 : Nat := low853 + (2^62)^1 * p854
theorem ok853 : unpackL 62 12436 p853 = suffix853 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 12435)
    (lo := low853) (hi := p854) (front := d853) (back := suffix854)
    (by decide +kernel) (by decide +kernel) ok854

private noncomputable def d820 : List Nat := [0, 21, 683, 21, 21, 5, 5, 21, 21, 683, 683, 683, 683, 683, 683, 683, 683, 683, 683, 21, 683, 5, 683, 21, 683, 683, 683, 683, 683, 683, 683, 683, 683]
noncomputable def suffix820 : List Nat := d820 ++ suffix853
private noncomputable def low820 : Nat := 0x2ab0000000000000aac0000000000002ab0000000000000aac0000000000002ab0000000000000aac0000000000002ab0000000000000aac0000000000002ab00000000000000540000000000002ab00000000000000140000000000002ab00000000000000540000000000002ab0000000000000aac0000000000002ab0000000000000aac0000000000002ab0000000000000aac0000000000002ab0000000000000aac0000000000002ab0000000000000aac0000000000000150000000000000054000000000000005000000000000001400000000000001500000000000000540000000000002ab0000000000000054000000000000000
noncomputable def p820 : Nat := low820 + (2^62)^33 * p853
theorem ok820 : unpackL 62 12469 p820 = suffix820 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 12436)
    (lo := low820) (hi := p853) (front := d820) (back := suffix853)
    (by decide +kernel) (by decide +kernel) ok853

private noncomputable def d791 : List Nat := [0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 3895621333950617850, 21, 21, 21, 21, 21, 21, 21, 21, 21, 683, 21, 21, 4102786710928021530, 4084772329623386298, 21, 21]
noncomputable def suffix791 : List Nat := d791 ++ suffix820
private noncomputable def low791 : Nat := 0x1500000000000000578b006caaf8bf8bae3c01b1ab83b606800000000000001500000000000000540000000000002ab0000000000000054000000000000015000000000000005400000000000001500000000000000540000000000000150000000000000054000000000000015000000000000005761006f69d8f58fa000000000000005400000000000001500000000000000540000000000000150000000000000054000000000000015000000000000005400000000000001500000000000000540000000000000150000000000000054000000000000000
noncomputable def p791 : Nat := low791 + (2^62)^29 * p820
theorem ok791 : unpackL 62 12498 p791 = suffix791 :=
  PackedSteps.concat (w := 62) (n := 29) (m := 12469)
    (lo := low791) (hi := p820) (front := d791) (back := suffix820)
    (by decide +kernel) (by decide +kernel) ok820

private noncomputable def d790 : List Nat := [21]
noncomputable def suffix790 : List Nat := d790 ++ suffix791
private noncomputable def low790 : Nat := 0x15
noncomputable def p790 : Nat := low790 + (2^62)^1 * p791
theorem ok790 : unpackL 62 12499 p790 = suffix790 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 12498)
    (lo := low790) (hi := p791) (front := d790) (back := suffix791)
    (by decide +kernel) (by decide +kernel) ok791

private noncomputable def d789 : List Nat := [21]
noncomputable def suffix789 : List Nat := d789 ++ suffix790
private noncomputable def low789 : Nat := 0x15
noncomputable def p789 : Nat := low789 + (2^62)^1 * p790
theorem ok789 : unpackL 62 12500 p789 = suffix789 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 12499)
    (lo := low789) (hi := p790) (front := d789) (back := suffix790)
    (by decide +kernel) (by decide +kernel) ok790

private noncomputable def d763 : List Nat := [0, 21, 21, 21, 21, 21, 21, 683, 683, 683, 683, 21, 21, 21, 21, 683, 21, 21, 4610501106069525762, 683, 21, 21, 683, 683, 683, 683]
noncomputable def suffix763 : List Nat := d763 ++ suffix789
private noncomputable def low763 : Nat := 0xaac0000000000002ab0000000000000aac0000000000002ab00000000000000540000000000000150000000000000aafffbca5417d1d50200000000000000540000000000000150000000000000aac000000000000015000000000000005400000000000001500000000000000540000000000002ab0000000000000aac0000000000002ab0000000000000aac000000000000015000000000000005400000000000001500000000000000540000000000000150000000000000054000000000000000
noncomputable def p763 : Nat := low763 + (2^62)^26 * p789
theorem ok763 : unpackL 62 12526 p763 = suffix763 :=
  PackedSteps.concat (w := 62) (n := 26) (m := 12500)
    (lo := low763) (hi := p789) (front := d763) (back := suffix789)
    (by decide +kernel) (by decide +kernel) ok789

private noncomputable def d743 : List Nat := [0, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 4607374586577454178, 21, 21]
noncomputable def suffix743 : List Nat := d743 ++ suffix763
private noncomputable def low743 : Nat := 0x54000000000000015ffc2bb1a3072118800000000000001500000000000000540000000000000150000000000000054000000000000015000000000000005400000000000001500000000000000540000000000000150000000000000054000000000000015000000000000005400000000000001500000000000000540000000000000150000000000000054000000000000000
noncomputable def p743 : Nat := low743 + (2^62)^20 * p763
theorem ok743 : unpackL 62 12546 p743 = suffix743 :=
  PackedSteps.concat (w := 62) (n := 20) (m := 12526)
    (lo := low743) (hi := p763) (front := d743) (back := suffix763)
    (by decide +kernel) (by decide +kernel) ok763


end NoFourMUBs.KernelAtlas.X.SC175.Replay00_11
