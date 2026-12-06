import KernelAtlas.X.SC175.HintParts.Cell00_11.Part022Chunk000

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_11
open NoFourMUBs.KernelAtlas
private noncomputable def d2304 : List Nat := [3934782687778103846]
noncomputable def suffix2304 : List Nat := d2304 ++ suffix2305
private noncomputable def low2304 : Nat := 0x369b2801d55ee226
noncomputable def p2304 : Nat := low2304 + (2^62)^1 * p2305
theorem ok2304 : unpackL 62 10985 p2304 = suffix2304 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 10984)
    (lo := low2304) (hi := p2305) (front := d2304) (back := suffix2305)
    (by decide +kernel) (by decide +kernel) ok2305

private noncomputable def d2303 : List Nat := [4546595401936904198]
noncomputable def suffix2303 : List Nat := d2303 ++ suffix2304
private noncomputable def low2303 : Nat := 0x3f18c06ddddfa006
noncomputable def p2303 : Nat := low2303 + (2^62)^1 * p2304
theorem ok2303 : unpackL 62 10986 p2303 = suffix2303 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 10985)
    (lo := low2303) (hi := p2304) (front := d2303) (back := suffix2304)
    (by decide +kernel) (by decide +kernel) ok2304

private noncomputable def d2302 : List Nat := [4161085222340793534]
noncomputable def suffix2302 : List Nat := d2302 ++ suffix2303
private noncomputable def low2302 : Nat := 0x39bf24f69dc014be
noncomputable def p2302 : Nat := low2302 + (2^62)^1 * p2303
theorem ok2302 : unpackL 62 10987 p2302 = suffix2302 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 10986)
    (lo := low2302) (hi := p2303) (front := d2302) (back := suffix2303)
    (by decide +kernel) (by decide +kernel) ok2303

private noncomputable def d2301 : List Nat := [4609724910553420302]
noncomputable def suffix2301 : List Nat := d2301 ++ suffix2302
private noncomputable def low2301 : Nat := 0x3ff90861fdce520e
noncomputable def p2301 : Nat := low2301 + (2^62)^1 * p2302
theorem ok2301 : unpackL 62 10988 p2301 = suffix2301 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 10987)
    (lo := low2301) (hi := p2302) (front := d2301) (back := suffix2302)
    (by decide +kernel) (by decide +kernel) ok2302

private noncomputable def d2300 : List Nat := [3709915241965649926]
noncomputable def suffix2300 : List Nat := d2300 ++ suffix2301
private noncomputable def low2300 : Nat := 0x337c4441b02b8006
noncomputable def p2300 : Nat := low2300 + (2^62)^1 * p2301
theorem ok2300 : unpackL 62 10989 p2300 = suffix2300 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 10988)
    (lo := low2300) (hi := p2301) (front := d2300) (back := suffix2301)
    (by decide +kernel) (by decide +kernel) ok2301

private noncomputable def d2299 : List Nat := [3835396542612209670]
noncomputable def suffix2299 : List Nat := d2299 ++ suffix2300
private noncomputable def low2299 : Nat := 0x353a10d5af298006
noncomputable def p2299 : Nat := low2299 + (2^62)^1 * p2300
theorem ok2299 : unpackL 62 10990 p2299 = suffix2299 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 10989)
    (lo := low2299) (hi := p2300) (front := d2299) (back := suffix2300)
    (by decide +kernel) (by decide +kernel) ok2300

private noncomputable def d2284 : List Nat := [0, 1267, 2498851287976584562, 1267, 17, 3444159055033069574, 3039503179247276038, 1267, 1267, 3682831796978507862, 2976206459910128174, 1267, 1267, 3057121719722041902, 17]
noncomputable def suffix2284 : List Nat := d2284 ++ suffix2299
private noncomputable def low2284 : Nat := 0x11a9b45006eca788b80000000000004f300000000000013ce94d9c01b52a822ecc70300709ab81580000000000004f300000000000013cea2e7c099cb45006bf3071a684c3c01800000000000001100000000000013ce2adb401c65f257200000000000013cc000000000000000
noncomputable def p2284 : Nat := low2284 + (2^62)^15 * p2299
theorem ok2284 : unpackL 62 11005 p2284 = suffix2284 :=
  PackedSteps.concat (w := 62) (n := 15) (m := 10990)
    (lo := low2284) (hi := p2299) (front := d2284) (back := suffix2299)
    (by decide +kernel) (by decide +kernel) ok2299

private noncomputable def d2283 : List Nat := [3871776943034892294]
noncomputable def suffix2283 : List Nat := d2283 ++ suffix2284
private noncomputable def low2283 : Nat := 0x35bb509dbb248006
noncomputable def p2283 : Nat := low2283 + (2^62)^1 * p2284
theorem ok2283 : unpackL 62 11006 p2283 = suffix2283 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 11005)
    (lo := low2283) (hi := p2284) (front := d2283) (back := suffix2284)
    (by decide +kernel) (by decide +kernel) ok2284


end NoFourMUBs.KernelAtlas.X.SC175.Replay00_11
