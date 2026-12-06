import KernelAtlas.X.SC175.HintParts.Cell05_02.Part018Chunk000

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
open NoFourMUBs.KernelAtlas
private noncomputable def d6326 : List Nat := [4147821753452414282]
noncomputable def suffix6326 : List Nat := d6326 ++ suffix6327
private noncomputable def low6326 : Nat := 0x399005e89e2b454a
noncomputable def p6326 : Nat := low6326 + (2^62)^1 * p6327
theorem ok6326 : unpackL 62 11217 p6326 = suffix6326 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 11216)
    (lo := low6326) (hi := p6327) (front := d6326) (back := suffix6327)
    (by decide +kernel) (by decide +kernel) ok6327

private noncomputable def d6303 : List Nat := [0, 1950417079441515046, 387, 503, 503, 2703948272869130246, 387, 123, 503, 123, 123, 2125706071472288198, 2687375076422352902, 503, 503, 503, 2380805662488641542, 3092636967534993414, 123, 503, 503, 2642374341695995910, 2364612214854852614]
noncomputable def suffix6303 : List Nat := d6303 ++ suffix6326
private noncomputable def low6303 : Nat := 0x20d0ca47f9f9200692ae65db019600180000000000001f700000000000007dc00000000000007babad03bef4a8801a10a5222cfdfc00600000000000007dc0000000000001f700000000000007de54b7964c8648006760019a35bfcc71800000000000007b00000000000001ec0000000000001f700000000000001ec00000000000018396196a831d9500180000000000001f700000000000007dc0000000000001836c4517ffffdd8898000000000000000
noncomputable def p6303 : Nat := low6303 + (2^62)^23 * p6326
theorem ok6303 : unpackL 62 11240 p6303 = suffix6303 :=
  PackedSteps.concat (w := 62) (n := 23) (m := 11217)
    (lo := low6303) (hi := p6326) (front := d6303) (back := suffix6326)
    (by decide +kernel) (by decide +kernel) ok6326

private noncomputable def d6302 : List Nat := [3887953958943981574]
noncomputable def suffix6302 : List Nat := d6302 ++ suffix6303
private noncomputable def low6302 : Nat := 0x35f4c986c1ee0006
noncomputable def p6302 : Nat := low6302 + (2^62)^1 * p6303
theorem ok6302 : unpackL 62 11241 p6302 = suffix6302 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 11240)
    (lo := low6302) (hi := p6303) (front := d6302) (back := suffix6303)
    (by decide +kernel) (by decide +kernel) ok6303

private noncomputable def d6269 : List Nat := [0, 503, 387, 503, 503, 503, 503, 503, 503, 387, 387, 503, 503, 503, 387, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 387, 503, 503, 503, 503, 503, 503]
noncomputable def suffix6269 : List Nat := d6269 ++ suffix6302
private noncomputable def low6269 : Nat := 0x1f700000000000007dc0000000000001f700000000000007dc0000000000001f700000000000007dc00000000000018300000000000007dc0000000000001f700000000000007dc0000000000001f700000000000007dc0000000000001f700000000000007dc0000000000001f700000000000007dc0000000000001f700000000000007dc00000000000018300000000000007dc0000000000001f700000000000007dc000000000000183000000000000060c0000000000001f700000000000007dc0000000000001f700000000000007dc0000000000001f700000000000007dc00000000000018300000000000007dc000000000000000
noncomputable def p6269 : Nat := low6269 + (2^62)^33 * p6302
theorem ok6269 : unpackL 62 11274 p6269 = suffix6269 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 11241)
    (lo := low6269) (hi := p6302) (front := d6269) (back := suffix6302)
    (by decide +kernel) (by decide +kernel) ok6302

private noncomputable def d6268 : List Nat := [4553144818064828194]
noncomputable def suffix6268 : List Nat := d6268 ++ suffix6269
private noncomputable def low6268 : Nat := 0x3f300516a3aa2722
noncomputable def p6268 : Nat := low6268 + (2^62)^1 * p6269
theorem ok6268 : unpackL 62 11275 p6268 = suffix6268 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 11274)
    (lo := low6268) (hi := p6269) (front := d6268) (back := suffix6269)
    (by decide +kernel) (by decide +kernel) ok6269

private noncomputable def d6235 : List Nat := [0, 387, 387, 387, 387, 387, 123, 387, 387, 387, 123, 387, 387, 387, 123, 387, 123, 387, 387, 503, 387, 503, 387, 503, 503, 387, 387, 387, 387, 387, 123, 503, 387]
noncomputable def suffix6235 : List Nat := d6235 ++ suffix6268
private noncomputable def low6235 : Nat := 0x18300000000000007dc00000000000007b000000000000060c000000000000183000000000000060c000000000000183000000000000060c0000000000001f700000000000007dc00000000000018300000000000007dc00000000000018300000000000007dc000000000000183000000000000060c00000000000007b000000000000060c00000000000007b000000000000060c000000000000183000000000000060c00000000000007b000000000000060c000000000000183000000000000060c00000000000007b000000000000060c000000000000183000000000000060c000000000000183000000000000060c000000000000000
noncomputable def p6235 : Nat := low6235 + (2^62)^33 * p6268
theorem ok6235 : unpackL 62 11308 p6235 = suffix6235 :=
  PackedSteps.concat (w := 62) (n := 33) (m := 11275)
    (lo := low6235) (hi := p6268) (front := d6235) (back := suffix6268)
    (by decide +kernel) (by decide +kernel) ok6268

private noncomputable def d6234 : List Nat := [3467939955533472290]
noncomputable def suffix6234 : List Nat := d6234 ++ suffix6235
private noncomputable def low6234 : Nat := 0x30209903fff4e222
noncomputable def p6234 : Nat := low6234 + (2^62)^1 * p6235
theorem ok6234 : unpackL 62 11309 p6234 = suffix6234 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 11308)
    (lo := low6234) (hi := p6235) (front := d6234) (back := suffix6235)
    (by decide +kernel) (by decide +kernel) ok6235

private noncomputable def d6233 : List Nat := [4021720773565987026]
noncomputable def suffix6233 : List Nat := d6233 ++ suffix6234
private noncomputable def low6233 : Nat := 0x37d005bc4e35b8d2
noncomputable def p6233 : Nat := low6233 + (2^62)^1 * p6234
theorem ok6233 : unpackL 62 11310 p6233 = suffix6233 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 11309)
    (lo := low6233) (hi := p6234) (front := d6233) (back := suffix6234)
    (by decide +kernel) (by decide +kernel) ok6234


end NoFourMUBs.KernelAtlas.X.SC175.Replay05_02
