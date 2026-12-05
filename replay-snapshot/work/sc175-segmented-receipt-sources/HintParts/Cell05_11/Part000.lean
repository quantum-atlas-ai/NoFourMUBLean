import KernelAtlas.X.SC175.HintParts.Cell05_11.Base

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay05_11
open NoFourMUBs.KernelAtlas
private noncomputable def d4364 : List Nat := [1, 6644059453500758, 7566515803752330, 7725128945755866, 7488080161689078, 21, 3136748351183801654, 1534038818965483518, 1, 1, 13]
noncomputable def suffix4364 : List Nat := d4364 ++ suffix4375
private noncomputable def low4364 : Nat := 0xd0000000000000004000000000000001552800b67063bffab87f801961a4d36000000000000005401a9a5e86164df6006dc7dafa9f9b6801ae1b4beab878a005e6af28e5eb558000000000000001
noncomputable def p4364 : Nat := low4364 + (2^62)^11 * p4375
theorem ok4364 : unpackL 62 11 p4364 = suffix4364 :=
  PackedSteps.concat (w := 62) (n := 11) (m := 0)
    (lo := low4364) (hi := p4375) (front := d4364) (back := suffix4375)
    (by decide +kernel) (by decide +kernel) ok4375

private noncomputable def d4343 : List Nat := [51970275113918462, 6934235966614982, 21, 7690004158473930, 0, 7708077774595458, 0, 647733710726758406, 0, 0, 3019251888987053558, 2272576922494386174, 0, 3527455818087668950, 0, 1, 0, 2245572186111331454, 3449764196380233614, 1, 1]
noncomputable def suffix4343 : List Nat := d4343 ++ suffix4364
private noncomputable def low4343 : Nat := 0x10000000000000006fe006424c1acf8e7ca78005daa731f80000000000000000000000000000004000000000000000c3d02982580073580000000000000007e2742ae781cfffa9e68998aa801df6000000000000000000000000000000023f4d98323a80018000000000000000006d89d2d69f9608000000000000000006d481278bf9b2800000000000001500628a9a7e50b7180b8a2b09b0b5ffe
noncomputable def p4343 : Nat := low4343 + (2^62)^21 * p4364
theorem ok4343 : unpackL 62 32 p4343 = suffix4343 :=
  PackedSteps.concat (w := 62) (n := 21) (m := 11)
    (lo := low4343) (hi := p4364) (front := d4343) (back := suffix4364)
    (by decide +kernel) (by decide +kernel) ok4364

private noncomputable def d4341 : List Nat := [3341677976213089798, 2379591901250047718]
noncomputable def suffix4341 : List Nat := d4341 ++ suffix4343
private noncomputable def low4341 : Nat := 0x841808e8019f3b9ae60066a15ed6e06
noncomputable def p4341 : Nat := low4341 + (2^62)^2 * p4343
theorem ok4341 : unpackL 62 34 p4341 = suffix4341 :=
  PackedSteps.concat (w := 62) (n := 2) (m := 32)
    (lo := low4341) (hi := p4343) (front := d4341) (back := suffix4343)
    (by decide +kernel) (by decide +kernel) ok4343

private noncomputable def d4331 : List Nat := [0, 0, 2090662992396603390, 907715508619513854, 2711974663286333438, 1, 0, 151893228439023614, 1, 8027553003368054]
noncomputable def suffix4331 : List Nat := d4331 ++ suffix4341
private noncomputable def low4331 : Nat := 0x72141154b9b9d8000000000000001086e88589394bff800000000000000000000000000000065a2de966d0a9ffe326369c881843ff9d0386ea2edacffe0000000000000000000000000000000
noncomputable def p4331 : Nat := low4331 + (2^62)^10 * p4341
theorem ok4331 : unpackL 62 44 p4331 = suffix4331 :=
  PackedSteps.concat (w := 62) (n := 10) (m := 34)
    (lo := low4331) (hi := p4341) (front := d4331) (back := suffix4341)
    (by decide +kernel) (by decide +kernel) ok4341

private noncomputable def d4327 : List Nat := [0, 8212279932153398, 8036993156361982, 647494500974694398]
noncomputable def suffix4327 : List Nat := d4327 ++ suffix4331
private noncomputable def low4327 : Nat := 0x23f17345b2763ff801c8d9a4a25aefe0074b419b09bb8d8000000000000000
noncomputable def p4327 : Nat := low4327 + (2^62)^4 * p4331
theorem ok4327 : unpackL 62 48 p4327 = suffix4327 :=
  PackedSteps.concat (w := 62) (n := 4) (m := 44)
    (lo := low4327) (hi := p4331) (front := d4327) (back := suffix4331)
    (by decide +kernel) (by decide +kernel) ok4331

private noncomputable def d4326 : List Nat := [674292979833896958]
noncomputable def suffix4326 : List Nat := d4326 ++ suffix4327
private noncomputable def low4326 : Nat := 0x95b91e48189fffe
noncomputable def p4326 : Nat := low4326 + (2^62)^1 * p4327
theorem ok4326 : unpackL 62 49 p4326 = suffix4326 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 48)
    (lo := low4326) (hi := p4327) (front := d4326) (back := suffix4327)
    (by decide +kernel) (by decide +kernel) ok4327

private noncomputable def d4325 : List Nat := [2019761528034565678]
noncomputable def suffix4325 : List Nat := d4325 ++ suffix4326
private noncomputable def low4325 : Nat := 0x1c07a26899801e2e
noncomputable def p4325 : Nat := low4325 + (2^62)^1 * p4326
theorem ok4325 : unpackL 62 50 p4325 = suffix4325 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 49)
    (lo := low4325) (hi := p4326) (front := d4325) (back := suffix4326)
    (by decide +kernel) (by decide +kernel) ok4326

private noncomputable def d4324 : List Nat := [1795232002518031718]
noncomputable def suffix4324 : List Nat := d4324 ++ suffix4325
private noncomputable def low4324 : Nat := 0x18e9f1fea7801d66
noncomputable def p4324 : Nat := low4324 + (2^62)^1 * p4325
theorem ok4324 : unpackL 62 51 p4324 = suffix4324 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 50)
    (lo := low4324) (hi := p4325) (front := d4324) (back := suffix4325)
    (by decide +kernel) (by decide +kernel) ok4325

private noncomputable def d4323 : List Nat := [7888250032844422]
noncomputable def suffix4323 : List Nat := d4323 ++ suffix4324
private noncomputable def low4323 : Nat := 0x1c0652551b6e86
noncomputable def p4323 : Nat := low4323 + (2^62)^1 * p4324
theorem ok4323 : unpackL 62 52 p4323 = suffix4323 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 51)
    (lo := low4323) (hi := p4324) (front := d4323) (back := suffix4324)
    (by decide +kernel) (by decide +kernel) ok4324

private noncomputable def d4322 : List Nat := [709584004072546302]
noncomputable def suffix4322 : List Nat := d4322 ++ suffix4323
private noncomputable def low4322 : Nat := 0x9d8f2e4650b1ffe
noncomputable def p4322 : Nat := low4322 + (2^62)^1 * p4323
theorem ok4322 : unpackL 62 53 p4322 = suffix4322 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 52)
    (lo := low4322) (hi := p4323) (front := d4322) (back := suffix4323)
    (by decide +kernel) (by decide +kernel) ok4323

private noncomputable def d4321 : List Nat := [8037406202293646]
noncomputable def suffix4321 : List Nat := d4321 ++ suffix4322
private noncomputable def low4321 : Nat := 0x1c8dfa759a6d8e
noncomputable def p4321 : Nat := low4321 + (2^62)^1 * p4322
theorem ok4321 : unpackL 62 54 p4321 = suffix4321 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 53)
    (lo := low4321) (hi := p4322) (front := d4321) (back := suffix4322)
    (by decide +kernel) (by decide +kernel) ok4322

private noncomputable def d4320 : List Nat := [70872949858803710]
noncomputable def suffix4320 : List Nat := d4320 ++ suffix4321
private noncomputable def low4320 : Nat := 0xfbca9288849ffe
noncomputable def p4320 : Nat := low4320 + (2^62)^1 * p4321
theorem ok4320 : unpackL 62 55 p4320 = suffix4320 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 54)
    (lo := low4320) (hi := p4321) (front := d4320) (back := suffix4321)
    (by decide +kernel) (by decide +kernel) ok4321

private noncomputable def d4312 : List Nat := [0, 719179064686886910, 1, 1, 1, 1, 1, 1]
noncomputable def suffix4312 : List Nat := d4312 ++ suffix4320
private noncomputable def low4312 : Nat := 0x40000000000000010000000000000004000000000000001000000000000000400000000000000127ec2632223cfff8000000000000000
noncomputable def p4312 : Nat := low4312 + (2^62)^8 * p4320
theorem ok4312 : unpackL 62 63 p4312 = suffix4312 :=
  PackedSteps.concat (w := 62) (n := 8) (m := 55)
    (lo := low4312) (hi := p4320) (front := d4312) (back := suffix4320)
    (by decide +kernel) (by decide +kernel) ok4320

private noncomputable def d4299 : List Nat := [0, 1, 1, 2793136120194408006, 1632389949385121790, 2909473911789854654, 1, 2991615114811022590, 2235836694710460086, 1, 2271224415985344102, 1, 1]
noncomputable def suffix4299 : List Nat := d4299 ++ suffix4312
private noncomputable def low4299 : Nat := 0x10000000000000005f850292a8001e660000000000000005f0749a0bc001eb6a6116862fc0073f8000000000000001a1821c6e4e007ef96a76a029c049ffe9b0cda02b60079180000000000000010000000000000004000000000000000
noncomputable def p4299 : Nat := low4299 + (2^62)^13 * p4312
theorem ok4299 : unpackL 62 76 p4299 = suffix4299 :=
  PackedSteps.concat (w := 62) (n := 13) (m := 63)
    (lo := low4299) (hi := p4312) (front := d4299) (back := suffix4312)
    (by decide +kernel) (by decide +kernel) ok4312

private noncomputable def d4296 : List Nat := [0, 530805205630836734, 269421273988956158]
noncomputable def suffix4296 : List Nat := d4296 ++ suffix4299
private noncomputable def low4296 : Nat := 0x3bd2d38a30b7ffe1d773216ba377ff8000000000000000
noncomputable def p4296 : Nat := low4296 + (2^62)^3 * p4299
theorem ok4296 : unpackL 62 79 p4296 = suffix4296 :=
  PackedSteps.concat (w := 62) (n := 3) (m := 76)
    (lo := low4296) (hi := p4299) (front := d4296) (back := suffix4299)
    (by decide +kernel) (by decide +kernel) ok4299

private noncomputable def d4283 : List Nat := [0, 2550666877156203838, 1650887515168579390, 2758499834104126478, 1687939472786005430, 2748781065656081686, 1525102899737141230, 2992151049726336046, 2299501918830992846, 2047107680081812798, 962852064029843334, 2145650885462597054, 1043288790921150462]
noncomputable def suffix4283 : List Nat := d4283 ++ suffix4296
private noncomputable def low4283 : Nat := 0xe7a81a0b5007ffe771b8872e00076f8d5cbcd9cfc01f8671a3265b210074f9fe978cfd8401dcea619061b450070b952a4101c8c01fee989687431f00745976cc401e5c51db69920a3ef930070396e92172c1c01f3e8d97280b050074f8000000000000000
noncomputable def p4283 : Nat := low4283 + (2^62)^13 * p4296
theorem ok4283 : unpackL 62 92 p4283 = suffix4283 :=
  PackedSteps.concat (w := 62) (n := 13) (m := 79)
    (lo := low4283) (hi := p4296) (front := d4283) (back := suffix4296)
    (by decide +kernel) (by decide +kernel) ok4296

private noncomputable def d4266 : List Nat := [0, 1, 1, 7787120259403462, 7967139724316134, 7470941426929622, 1, 124862749583437822, 8063536355823310, 1, 1, 7795993900731974, 21, 1, 1, 1, 1]
noncomputable def suffix4266 : List Nat := d4266 ++ suffix4283
private noncomputable def low4266 : Nat := 0x100000000000000040000000000000010000000000000004000000000000015006ec9a91c7f3918000000000000001000000000000000401ca5be5c1f4ece06ee68096a65bff8000000000000001006a2b20678f3f5801c4e124524cde6006ea960e38a3b180000000000000010000000000000004000000000000000
noncomputable def p4266 : Nat := low4266 + (2^62)^17 * p4283
theorem ok4266 : unpackL 62 109 p4266 = suffix4266 :=
  PackedSteps.concat (w := 62) (n := 17) (m := 92)
    (lo := low4266) (hi := p4283) (front := d4266) (back := suffix4283)
    (by decide +kernel) (by decide +kernel) ok4283

private noncomputable def d4151 : List Nat := [0, 1658379358320689150, 574361468231028734, 1, 2216623063468875742, 1, 1, 1496320423146844158, 0, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 1, 1, 1, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 1811106495779614718, 700146142865747966, 0, 955, 955, 955, 955, 2801712843416673798, 955, 1, 955, 955, 955, 955, 955, 955, 955, 955, 955, 1, 1407, 1, 1407, 1407, 1, 1407, 955, 2332926048280649726, 955, 1407, 955, 1, 955, 0, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 955, 1, 1, 955, 955, 955, 955, 955, 955, 955, 955, 2432189528338554878, 1253727970323075070, 1, 1, 1, 952075138488160254, 7418242781532150, 1, 1640729766137176062, 610583625063104510, 1, 1]
noncomputable def suffix4151 : List Nat := d4151 ++ suffix4266
private noncomputable def low4151 : Nat := 0x100000000000000048793a926d8e7ffe5b142c1e0c107ff800000000000000100696b68f7673fd8d36734b4d114ffe0000000000000004000000000000001000000000000000516622f24c140ffe87037df57c2d7ff80000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec00000000000000100000000000000040000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000000000000000000000eec0000000000000010000000000000eec00000000000057f0000000000000eee06037e16b061ffe0000000000000eec00000000000057f000000000000000400000000000057f00000000000015fc00000000000000100000000000015fc0000000000000010000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000000010000000000000eee6e1aefcaa801e060000000000000eec0000000000003bb0000000000000eec0000000000003bb00000000000000009b76b35185f6ffe64895f0c8d62bff80000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec00000000000000100000000000000040000000000000010000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec000000000000000530ffdfcef51bff80000000000000010000000000000005ec306ee9b001fde00000000000000047f88ab656950ffe5c0efcf5ae2dfff8000000000000000
noncomputable def p4151 : Nat := low4151 + (2^62)^115 * p4266
theorem ok4151 : unpackL 62 224 p4151 = suffix4151 :=
  PackedSteps.concat (w := 62) (n := 115) (m := 109)
    (lo := low4151) (hi := p4266) (front := d4151) (back := suffix4266)
    (by decide +kernel) (by decide +kernel) ok4266

private noncomputable def d4135 : List Nat := [0, 8309355151339054, 7984483405647550, 143188714474033150, 8423721230536006, 8388485293862134, 8090079119674870, 8160267559284070, 8915233780936318, 8326912834883422, 8379603393441326, 7914363844931150, 8177903063690590, 7984766647201222, 8432406198931046, 8116321998253798]
noncomputable def suffix4135 : List Nat := d4135 ++ suffix4151
private noncomputable def low4135 : Nat := 0x735701e65abb9801df53a9016ce66007178696e7bb71801d0dc26f1e6d5e00707849b666b93801dc534739fee2e00765521e6653d7801fac5b9e9a2e7e0073f6e16492b59801cbde254220df600773521b893b3d801ded546fa20d4607f2d58238473ff801c5dd8691bcebe00761542086eb8b8000000000000000
noncomputable def p4135 : Nat := low4135 + (2^62)^16 * p4151
theorem ok4135 : unpackL 62 240 p4135 = suffix4135 :=
  PackedSteps.concat (w := 62) (n := 16) (m := 224)
    (lo := low4135) (hi := p4151) (front := d4135) (back := suffix4151)
    (by decide +kernel) (by decide +kernel) ok4151

private noncomputable def d4134 : List Nat := [349919655106445310]
noncomputable def suffix4134 : List Nat := d4134 ++ suffix4135
private noncomputable def low4134 : Nat := 0x4db2a12868bfffe
noncomputable def p4134 : Nat := low4134 + (2^62)^1 * p4135
theorem ok4134 : unpackL 62 241 p4134 = suffix4134 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 240)
    (lo := low4134) (hi := p4135) (front := d4134) (back := suffix4135)
    (by decide +kernel) (by decide +kernel) ok4135

private noncomputable def d4133 : List Nat := [1371111412172070902]
noncomputable def suffix4133 : List Nat := d4133 ++ suffix4134
private noncomputable def low4133 : Nat := 0x13072a909e001ff6
noncomputable def p4133 : Nat := low4133 + (2^62)^1 * p4134
theorem ok4133 : unpackL 62 242 p4133 = suffix4133 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 241)
    (lo := low4133) (hi := p4134) (front := d4133) (back := suffix4134)
    (by decide +kernel) (by decide +kernel) ok4134

private noncomputable def d4132 : List Nat := [89339041958985726]
noncomputable def suffix4132 : List Nat := d4132 ++ suffix4133
private noncomputable def low4132 : Nat := 0x13d6562a489fffe
noncomputable def p4132 : Nat := low4132 + (2^62)^1 * p4133
theorem ok4132 : unpackL 62 243 p4132 = suffix4132 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 242)
    (lo := low4132) (hi := p4133) (front := d4132) (back := suffix4133)
    (by decide +kernel) (by decide +kernel) ok4133

private noncomputable def d4131 : List Nat := [1236662426372415262]
noncomputable def suffix4131 : List Nat := d4131 ++ suffix4132
private noncomputable def low4131 : Nat := 0x112981ecb7001f1e
noncomputable def p4131 : Nat := low4131 + (2^62)^1 * p4132
theorem ok4131 : unpackL 62 244 p4131 = suffix4131 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 243)
    (lo := low4131) (hi := p4132) (front := d4131) (back := suffix4132)
    (by decide +kernel) (by decide +kernel) ok4132

private noncomputable def d4130 : List Nat := [7760801257008902]
noncomputable def suffix4130 : List Nat := d4130 ++ suffix4131
private noncomputable def low4130 : Nat := 0x1b92685a18af06
noncomputable def p4130 : Nat := low4130 + (2^62)^1 * p4131
theorem ok4130 : unpackL 62 245 p4130 = suffix4130 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 244)
    (lo := low4130) (hi := p4131) (front := d4130) (back := suffix4131)
    (by decide +kernel) (by decide +kernel) ok4131

private noncomputable def d4129 : List Nat := [610346534144172030]
noncomputable def suffix4129 : List Nat := d4129 ++ suffix4130
private noncomputable def low4129 : Nat := 0x87862f0658ddffe
noncomputable def p4129 : Nat := low4129 + (2^62)^1 * p4130
theorem ok4129 : unpackL 62 246 p4129 = suffix4129 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 245)
    (lo := low4129) (hi := p4130) (front := d4129) (back := suffix4130)
    (by decide +kernel) (by decide +kernel) ok4130

private noncomputable def d4128 : List Nat := [8063777267773006]
noncomputable def suffix4128 : List Nat := d4128 ++ suffix4129
private noncomputable def low4128 : Nat := 0x1ca5f67397ee4e
noncomputable def p4128 : Nat := low4128 + (2^62)^1 * p4129
theorem ok4128 : unpackL 62 247 p4128 = suffix4128 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 246)
    (lo := low4128) (hi := p4129) (front := d4128) (back := suffix4129)
    (by decide +kernel) (by decide +kernel) ok4129

private noncomputable def d4127 : List Nat := [268705723310571518]
noncomputable def suffix4127 : List Nat := d4127 ++ suffix4128
private noncomputable def low4127 : Nat := 0x3baa26e830a7ffe
noncomputable def p4127 : Nat := low4127 + (2^62)^1 * p4128
theorem ok4127 : unpackL 62 248 p4127 = suffix4127 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 247)
    (lo := low4127) (hi := p4128) (front := d4127) (back := suffix4128)
    (by decide +kernel) (by decide +kernel) ok4128

private noncomputable def d4126 : List Nat := [1]
noncomputable def suffix4126 : List Nat := d4126 ++ suffix4127
private noncomputable def low4126 : Nat := 0x1
noncomputable def p4126 : Nat := low4126 + (2^62)^1 * p4127
theorem ok4126 : unpackL 62 249 p4126 = suffix4126 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 248)
    (lo := low4126) (hi := p4127) (front := d4126) (back := suffix4127)
    (by decide +kernel) (by decide +kernel) ok4127

private noncomputable def d4125 : List Nat := [1722260156038782646]
noncomputable def suffix4125 : List Nat := d4125 ++ suffix4126
private noncomputable def low4125 : Nat := 0x17e6b27cab801eb6
noncomputable def p4125 : Nat := low4125 + (2^62)^1 * p4126
theorem ok4125 : unpackL 62 250 p4125 = suffix4125 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 249)
    (lo := low4125) (hi := p4126) (front := d4125) (back := suffix4126)
    (by decide +kernel) (by decide +kernel) ok4126

private noncomputable def d4124 : List Nat := [1641652278806978078]
noncomputable def suffix4124 : List Nat := d4124 ++ suffix4125
private noncomputable def low4124 : Nat := 0x16c8520cbb001e1e
noncomputable def p4124 : Nat := low4124 + (2^62)^1 * p4125
theorem ok4124 : unpackL 62 251 p4124 = suffix4124 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 250)
    (lo := low4124) (hi := p4125) (front := d4124) (back := suffix4125)
    (by decide +kernel) (by decide +kernel) ok4125

private noncomputable def d4123 : List Nat := [34624078389182462]
noncomputable def suffix4123 : List Nat := d4123 ++ suffix4124
private noncomputable def low4123 : Nat := 0x7b026a750ffffe
noncomputable def p4123 : Nat := low4123 + (2^62)^1 * p4124
theorem ok4123 : unpackL 62 252 p4123 = suffix4123 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 251)
    (lo := low4123) (hi := p4124) (front := d4123) (back := suffix4124)
    (by decide +kernel) (by decide +kernel) ok4124

private noncomputable def d4122 : List Nat := [979342533966774270]
noncomputable def suffix4122 : List Nat := d4122 ++ suffix4123
private noncomputable def low4122 : Nat := 0xd9752d88a853ffe
noncomputable def p4122 : Nat := low4122 + (2^62)^1 * p4123
theorem ok4122 : unpackL 62 253 p4122 = suffix4122 :=
  PackedSteps.concat (w := 62) (n := 1) (m := 252)
    (lo := low4122) (hi := p4123) (front := d4122) (back := suffix4123)
    (by decide +kernel) (by decide +kernel) ok4123


theorem lit4122 : p4122 = 0xd0000000000000004000000000000001552800b67063bffab87f801961a4d36000000000000005401a9a5e86164df6006dc7dafa9f9b6801ae1b4beab878a005e6af28e5eb5580000000000000010000000000000004000000000000001bf801909306b3e39f29e00176a9cc7e000000000000000000000000000000100000000000000030f40a6096001cd60000000000000001f89d0ab9e073ffea79a2662aa0077d800000000000000000000000000000008fd3660c8ea0006000000000000000001b6274b5a7e582000000000000000001b52049e2fe6ca0000000000000054018a2a69f942dc602e28ac26c2d7ffa106023a0067cee6b98019a857b5b81801c8504552e6e76000000000000000421ba21624e52ffe0000000000000000000000000000001968b7a59b42a7ff8c98da7220610ffe740e1ba8bb6b3ff800000000000000000000000000000008fc5cd16c9d8ffe007236692896bbf801d2d066c26ee36000000000000000095b91e48189fffe701e89a2660078b98e9f1fea7801d6600701949546dba189d8f2e4650b1ffe007237e9d669b6380fbca9288849ffe00000000000000040000000000000010000000000000004000000000000001000000000000000400000000000000127ec2632223cfff800000000000000000000000000000040000000000000017e140a4aa00079980000000000000017c1d2682f0007ada9845a18bf001cfe0000000000000006860871b93801fbe5a9da80a70127ffa6c33680ad801e46000000000000000400000000000000100000000000000003bd2d38a30b7ffe1d773216ba377ff800000000000000039ea0682d401fff9dc6e21cb8001dbe3572f3673f007e19c68c996c8401d3e7fa5e33f6100773a9864186d1401c2e54a9040723007fba625a1d0c7c01d165db31007971476da64828fbe4c01c0e5ba485cb07007cfa365ca02c1401d3e000000000000000000000000000000100000000000000040000000000000010000000000000004000000000000015006ec9a91c7f3918000000000000001000000000000000401ca5be5c1f4ece06ee68096a65bff8000000000000001006a2b20678f3f5801c4e124524cde6006ea960e38a3b180000000000000010000000000000004000000000000000000000000000000400000000000000121e4ea49b639fff96c50b0783041ffe000000000000000401a5ada3dd9cff634d9cd2d34453ff8000000000000001000000000000000400000000000000145988bc930503ffa1c0df7d5f0b5ffe0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb00000000000000040000000000000010000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb00000000000000000000000000003bb00000000000000040000000000003bb00000000000015fc0000000000003bb8180df85ac187ff80000000000003bb00000000000015fc00000000000000100000000000015fc00000000000057f000000000000000400000000000057f00000000000000040000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb00000000000000040000000000003bb9b86bbf2aa0078180000000000003bb0000000000000eec0000000000003bb0000000000000eec00000000000000026ddacd4617dbff992257c32358affe0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb000000000000000400000000000000100000000000000040000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb0000000000000eec0000000000003bb00000000000000014c3ff7f3bd46ffe00000000000000040000000000000017b0c1bba6c007f780000000000000011fe22ad95a543ff9703bf3d6b8b7ffe000000000000000001cd5c07996aee60077d4ea405b399801c5e1a5b9eedc600743709bc79b57801c1e126d99ae4e007714d1ce7fb8b801d954879994f5e007eb16e7a68b9f801cfdb85924ad660072f789508837d801dcd486e24ecf60077b551be8835181fcb5608e11cffe00717761a46f3af801d8550821bae2e00000000000000004db2a12868bfffe4c1caa4278007fd813d6562a489fffe44a607b2dc007c7801b92685a18af0621e18bc196377ff801ca5f67397ee4e0eea89ba0c29fff80000000000000015f9ac9f2ae007ad96c8520cbb001e1e01ec09a9d43ffff8d9752d88a853ffe := by
  simp only [p4122, p4123, p4124, p4125, p4126, p4127, p4128, p4129, p4130, p4131, p4132, p4133, p4134, p4135, p4151, p4266, p4283, p4296, p4299, p4312, p4320, p4321, p4322, p4323, p4324, p4325, p4326, p4327, p4331, p4341, p4343, p4364, lit4375] <;> decide +kernel
end NoFourMUBs.KernelAtlas.X.SC175.Replay05_11
