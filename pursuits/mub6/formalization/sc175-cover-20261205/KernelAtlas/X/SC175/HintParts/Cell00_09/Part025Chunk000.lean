import KernelAtlas.X.SC175.HintParts.Cell00_09.Part024

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay00_09
open NoFourMUBs.KernelAtlas
private noncomputable def d2297 : List Nat := [0, 947, 947, 947, 567, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 567, 567, 567, 947, 947, 947, 567, 947, 715, 947, 567, 947, 947, 947, 567]
noncomputable def suffix2297 : List Nat := d2297 ++ suffix2330
private noncomputable def low2297 : Nat := 0x2370000000000000ecc0000000000003b30000000000000ecc0000000000002370000000000000ecc0000000000002cb0000000000000ecc0000000000002370000000000000ecc0000000000003b30000000000000ecc00000000000023700000000000008dc0000000000002370000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000002370000000000000ecc0000000000003b30000000000000ecc000000000000000
noncomputable def p2297 : Nat := low2297 + (2^62)^33 * p2330
theorem ok2297 : unpackL 62 15246 p2297 = suffix2297 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 15213)
    (lo := low2297) (hi := p2330) (front := d2297) (back := suffix2330)
    (by decide +kernel) (by decide +kernel) ok2330

private noncomputable def d2264 : List Nat := [0, 947, 947, 947, 947, 947, 947, 947, 947, 715, 947, 715, 715, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 715, 715, 715, 715, 947, 947, 947, 947]
noncomputable def suffix2264 : List Nat := d2264 ++ suffix2297
private noncomputable def low2264 : Nat := 0x3b30000000000000ecc0000000000003b30000000000000ecc0000000000002cb0000000000000b2c0000000000002cb0000000000000b2c0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000002cb0000000000000b2c0000000000003b30000000000000b2c0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc000000000000000
noncomputable def p2264 : Nat := low2264 + (2^62)^33 * p2297
theorem ok2264 : unpackL 62 15279 p2264 = suffix2264 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 15246)
    (lo := low2264) (hi := p2297) (front := d2264) (back := suffix2297)
    (by decide +kernel) (by decide +kernel) ok2297

private noncomputable def d2231 : List Nat := [0, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 715, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 947, 715, 947, 715, 947, 947, 947, 947]
noncomputable def suffix2231 : List Nat := d2231 ++ suffix2264
private noncomputable def low2231 : Nat := 0x3b30000000000000ecc0000000000003b30000000000000ecc0000000000002cb0000000000000ecc0000000000002cb0000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000002cb0000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc0000000000003b30000000000000ecc000000000000000
noncomputable def p2231 : Nat := low2231 + (2^62)^33 * p2264
theorem ok2231 : unpackL 62 15312 p2231 = suffix2231 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 15279)
    (lo := low2231) (hi := p2264) (front := d2231) (back := suffix2264)
    (by decide +kernel) (by decide +kernel) ok2264

private noncomputable def d2230 : List Nat := [504400755560768762]
noncomputable def suffix2230 : List Nat := d2230 ++ suffix2231
private noncomputable def low2230 : Nat := 0x6fffdd093a364fa
noncomputable def p2230 : Nat := low2230 + (2^62)^1 * p2231
theorem ok2230 : unpackL 62 15313 p2230 = suffix2230 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 15312)
    (lo := low2230) (hi := p2231) (front := d2230) (back := suffix2231)
    (by decide +kernel) (by decide +kernel) ok2231

private noncomputable def d2229 : List Nat := [7409820985611810]
noncomputable def suffix2229 : List Nat := d2229 ++ suffix2230
private noncomputable def low2229 : Nat := 0x1a533163b25622
noncomputable def p2229 : Nat := low2229 + (2^62)^1 * p2230
theorem ok2229 : unpackL 62 15314 p2229 = suffix2229 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 15313)
    (lo := low2229) (hi := p2230) (front := d2229) (back := suffix2230)
    (by decide +kernel) (by decide +kernel) ok2230

private noncomputable def d2228 : List Nat := [153119577493930358]
noncomputable def suffix2228 : List Nat := d2228 ++ suffix2229
private noncomputable def low2228 : Nat := 0x21ffd71c8af0176
noncomputable def p2228 : Nat := low2228 + (2^62)^1 * p2229
theorem ok2228 : unpackL 62 15315 p2228 = suffix2228 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 15314)
    (lo := low2228) (hi := p2229) (front := d2228) (back := suffix2229)
    (by decide +kernel) (by decide +kernel) ok2229

private noncomputable def d2227 : List Nat := [7137340601995566]
noncomputable def suffix2227 : List Nat := d2227 ++ suffix2228
private noncomputable def low2227 : Nat := 0x195b5f9b39112e
noncomputable def p2227 : Nat := low2227 + (2^62)^1 * p2228
theorem ok2227 : unpackL 62 15316 p2227 = suffix2227 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 15315)
    (lo := low2227) (hi := p2228) (front := d2227) (back := suffix2228)
    (by decide +kernel) (by decide +kernel) ok2228

private noncomputable def d2211 : List Nat := [0, 567, 567, 567, 947, 947, 567, 567, 567, 567, 567, 567, 567, 567, 567, 567]
noncomputable def suffix2211 : List Nat := d2211 ++ suffix2227
private noncomputable def low2211 : Nat := 0x8dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc00000000000023700000000000008dc0000000000002370000000000000ecc0000000000003b300000000000008dc00000000000023700000000000008dc000000000000000
noncomputable def p2211 : Nat := low2211 + (2^62)^16 * p2227
theorem ok2211 : unpackL 62 15332 p2211 = suffix2211 :=
  PackedSteps.concat (w := 62) (n := 16) (m := 15316)
    (lo := low2211) (hi := p2227) (front := d2211) (back := suffix2227)
    (by decide +kernel) (by decide +kernel) ok2227


end NoFourMUBs.KernelAtlas.X.SC175.Replay00_09
