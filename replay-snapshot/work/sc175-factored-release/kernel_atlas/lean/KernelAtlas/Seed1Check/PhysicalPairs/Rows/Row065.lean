import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row065

private def oHint (j : Nat) : Nat := (if j < 489 then (if j < 210 then (if j < 103 then (if j < 101 then (if j = 99 then 0x43105729edffc391b796bd1c12c6b71938d else 0) else (if j < 102 then (if j = 101 then 0x40d1f799f6fc40123f97bbda9236d620393 else 0) else (if j = 102 then 0x480ff6721effc1321f9db2dc83929b1779d else 0))) else (if j < 208 then (if j < 207 then (if j = 103 then 0x4d0f276219ffc152475dae9e236e9e19b92 else 0) else (if j = 207 then 0x754b6467338d02f923127a75c0061b4f35f else 0)) else (if j < 209 then (if j = 208 then 0x740bc4e72a86c578b30973f680060756367 else 0) else (if j = 209 then 0x7a0b83fb3e9701190b1d82f5e006314a338 else 0)))) else (if j < 214 then (if j < 212 then (if j < 211 then (if j = 210 then 0x7a0b54673b8e4408771e7a3750061b4f347 else 0) else (if j = 211 then 0x7d498437238ac3d91f2a77b780062b45366 else 0)) else (if j < 213 then (if j = 212 then 0x7f49843f318805d863366d79f0060f4c767 else 0) else (if j = 213 then 0x834a741b379441e8773c7fb800063e44b2c else 0))) else (if j < 487 then (if j < 292 then (if j = 214 then 0x898854933087c0f85f716aba90063740b70 else 0) else (if j = 292 then 0x978332bf538c8368ef646cfff00e581af82 else 0)) else (if j < 488 then (if j = 487 then 0xba5fc86d6dffe505a0d43a1ba88b535fe66 else 0) else (if j = 488 then 0xb91f88497affe485c4cf3b9a68a35a65651 else 0))))) else (if j < 496 then (if j < 492 then (if j < 490 then (if j = 489 then 0xbaa1184561ffe465d4e5385bf8475b60272 else 0) else (if j < 491 then (if j = 490 then 0xbc20e84144ffe7e61cb939daf897625da6a else 0) else (if j = 491 then 0xb9e1079969ffe5f614de3c1a98636c60a5c else 0))) else (if j < 494 then (if j < 493 then (if j = 492 then 0xbaa127f564ffe385a511391ad84f6d65a55 else 0) else (if j = 493 then 0xbd61d83941ffe675d8e8361ac87f6f61a65 else 0)) else (if j < 495 then (if j = 494 then 0xbd61d7d540ffe605c10e37db585f755f261 else 0) else (if j = 495 then 0xbca0d7c548ffe7a5f0e43ada48b7725fa52 else 0)))) else (if j < 500 then (if j < 498 then (if j < 497 then (if j = 496 then 0xbf20b86539ffe6b58cf5365ad8c76b60a58 else 0) else (if j = 497 then 0xbc20d7b54dffe68608ef3b5948b37a65641 else 0)) else (if j < 499 then (if j = 498 then 0xbca327a122ffe82640f5391b4837785b674 else 0) else (if j = 499 then 0xbfe2a8150cffe885f8fd35dba863765ae73 else 0))) else (if j < 502 then (if j < 501 then (if j = 500 then 0xbda297292dffe8863d053b1a08738c5d654 else 0) else (if j = 501 then 0xbee2879916ffe9f64ce438d9d89f855d65d else 0)) else (if j < 510 then (if j = 502 then 0xbfe2a7d10dffe775f51f36da587f8a61a4f else 0) else (if j = 510 then 0xcce6c32a9d253fac110b266e3007d3c998c else 0))))))

private def uHint (j : Nat) : Nat := (if j < 419 then (if j < 258 then (if j < 191 then (if j < 149 then (if j < 144 then (if j < 140 then (if j = 136 then 0x8035d54d9350e07ffdd566173755cbde1e0 else 0) else (if j = 140 then 0x8035ed42458257a5ed6fffdf44a2174f98e else 0)) else (if j < 145 then (if j = 144 then 0x80356d91ff7ed5b59de9ffe0045e225257e else 0) else (if j < 146 then (if j = 145 then 0x80355dcddb7a98448230ffdfe46e1755d78 else 0) else (if j = 146 then 0x80352d7a1b86d6452dc3ffdf4482215317d else 0)))) else (if j < 167 then (if j < 165 then (if j = 149 then 0x8035ed8204875724fdd8ffdf84562153184 else 0) else (if j < 166 then (if j = 165 then 0x8000199ca1782288e6bb7a254352898365d else 0) else (if j = 166 then 0x800017954f64a4b9569e7124c3da8987256 else 0))) else (if j < 168 then (if j = 167 then 0x800015a58576252a565971a414128b8d637 else 0) else (if j < 189 then (if j = 168 then 0x8000143a1b5a273a76646aa3a46e9090a30 else 0) else (if j = 189 then 0x8035c665944f9ffffd9a6257179dbfe05e1 else 0))))) else (if j < 247 then (if j < 244 then (if j < 242 then (if j = 191 then 0x8037158d515d22dffdae6856f725c0e41da else 0) else (if j < 243 then (if j = 242 then 0x80001bd03f7ae21776e57e65c30a8c7ca6b else 0) else (if j = 243 then 0x800017e94f7862d9126a75a4b4127d86646 else 0))) else (if j < 245 then (if j = 244 then 0x800017991d7b6498fa8e7564c3d68b84a4f else 0) else (if j < 246 then (if j = 245 then 0x80001a3cf06662283eb9766553ae8181e5f else 0) else (if j = 246 then 0x80001665fa4fe62966776c64346e858a642 else 0)))) else (if j < 252 then (if j < 248 then (if j = 247 then 0x800016a9936ae6694a646fe4643a8e87e42 else 0) else (if j < 250 then (if j = 248 then 0x80001485f86f664a423b6e63c48e8e8e623 else 0) else (if j = 250 then 0x800016d9a65ce619e25d6da45432898c240 else 0))) else (if j < 254 then (if j = 252 then 0x8000192c9778e5c94e8f7625237e9085253 else 0) else (if j < 255 then (if j = 254 then 0x80001b3015722548b2d8796593069980668 else 0) else (if j = 255 then 0x800019d8b66626491e9473a533969085257 else 0)))))) else (if j < 312 then (if j < 278 then (if j < 261 then (if j < 259 then (if j = 258 then 0x80001c00305de5b886de7665932a998026a else 0) else (if j = 259 then 0x80001a74e669245782b66fe5e3e67f81267 else 0)) else (if j < 262 then (if j = 261 then 0x80001929775224f8a28370a4d4228185652 else 0) else (if j < 263 then (if j = 262 then 0x80001675fb4d2859765363e464d2878de38 else 0) else (if j = 263 then 0x80001db45b4924d76aec77e5e34a8f7ce6d else 0)))) else (if j < 291 then (if j < 279 then (if j = 278 then 0x800016ca3e84d23bede0992446edaf8f9ab else 0) else (if j < 283 then (if j = 279 then 0x8000172a358f943b09bf96249755ab8c5ab else 0) else (if j = 283 then 0x8000182a637a913b79b997e5171991901b4 else 0))) else (if j < 310 then (if j = 291 then 0x80001882307f958b1d9397e4673d8c905bc else 0) else (if j < 311 then (if j = 310 then 0x8000178a6c7b515c918c9be5a6c1938c9bd else 0) else (if j = 311 then 0x8000193a787b874eb92e8f66271d759a9b5 else 0))))) else (if j < 326 then (if j < 322 then (if j < 320 then (if j = 312 then 0x800017563c8c144c217398251721998c5ba else 0) else (if j < 321 then (if j = 320 then 0x803db3be5c8b965ffd1ac2d5a6d2e5411f9 else 0) else (if j = 321 then 0x803ff501f497dbad6d4ac516a6fae33c5ed else 0))) else (if j < 323 then (if j = 322 then 0x803ff3d5f0a318ae9d4fc815d6caf03e9e2 else 0) else (if j < 325 then (if j = 323 then 0x803cf542369e143ffcb4c097466af83fdf4 else 0) else (if j = 325 then 0x803ff4666c95510f752dc114d6d7123f9e6 else 0)))) else (if j < 397 then (if j < 327 then (if j = 326 then 0x803ff555eca497fbdda9c1d62712f9425ce else 0) else (if j < 331 then (if j = 327 then 0x803ff3cdceb1166e1d7fc49626e302415c8 else 0) else (if j = 331 then 0x803ff599ffac932d7949be56b6d7193f1cc else 0))) else (if j < 416 then (if j = 397 then 0x803ff3761c815b79fac9e65d77123972cc7 else 0) else (if j < 417 then (if j = 416 then 0x803ff3b61aa2168cadd3bdd54792fd445bf else 0) else (if j = 417 then 0x803ff34e51a48f0f1d87c11446f317445ce else 0))))))) else (if j < 688 then (if j < 536 then (if j < 514 then (if j < 511 then (if j < 421 then (if j = 419 then 0x803f331212af52affd37bd1667130d411ca else 0) else (if j = 421 then 0x803ff4da2eb3485c4231aad6481b104b9a8 else 0)) else (if j < 512 then (if j = 511 then 0x803ff76b9960e53162637b7e11cde856e82 else 0) else (if j < 513 then (if j = 512 then 0x803ff53fe45ef15518fb89fec1c9e951a54 else 0) else (if j = 513 then 0x803fb9174b5c52b007d56f7c91d9f15aaac else 0)))) else (if j < 517 then (if j < 515 then (if j = 514 then 0x8039793b0a6ccdf05bff6cf5b2f9f866aa2 else 0) else (if j < 516 then (if j = 515 then 0x80390947045dddd0075871b56345f066290 else 0) else (if j = 516 then 0x803ff7f77448aa90e68f7bbcf1f1ea56e89 else 0))) else (if j < 518 then (if j = 517 then 0x803cf8cb3457281006bf773a323dea5d29b else 0) else (if j < 519 then (if j = 518 then 0x803ff7779863304011fc7fbd21b1e559683 else 0) else (if j = 519 then 0x8037f99ef961d55007c36bb35365f76a2a7 else 0))))) else (if j < 598 then (if j < 594 then (if j < 585 then (if j = 536 then 0x803ff1e785bfdfb5c59630aa0b71ce5d27e else 0) else (if j < 589 then (if j = 585 then 0x803ff6b36e7049e553337c3ed15df951e8c else 0) else (if j = 589 then 0x803b18070d7b83c31fff74394231fc5e299 else 0))) else (if j < 596 then (if j = 594 then 0x803ff7d751585ae1af43767db1b1ed56e9c else 0) else (if j < 597 then (if j = 596 then 0x8039f8971b6c9c20074d743772b1ee63a94 else 0) else (if j = 597 then 0x803cf80f386024500702787a022deb5ee93 else 0)))) else (if j < 632 then (if j < 630 then (if j = 598 then 0x803b9976f85c92b043ff6c37028dfb63eb3 else 0) else (if j < 631 then (if j = 630 then 0x80001942733f21141b2caaa8a29e5c4f28d else 0) else (if j = 631 then 0x80001a3a7825e4c52aceae68a2c2624a283 else 0))) else (if j < 634 then (if j = 632 then 0x800017465b54d9574716a7a712f24959688 else 0) else (if j < 635 then (if j = 634 then 0x80001bee88415d155256dee2937a2f4ea16 else 0) else (if j = 635 then 0x80001bf258419f75625adaa1c37a404f21f else 0)))))) else (if j < 700 then (if j < 694 then (if j < 691 then (if j < 689 then (if j = 688 then 0x80001db240425f046248e662231a454ba0c else 0) else (if j = 689 then 0x80001c026646dd05c63fdce2838e394e610 else 0)) else (if j < 692 then (if j = 691 then 0x80001b42814b1bf57669da229382324fe1f else 0) else (if j < 693 then (if j = 692 then 0x80001b6a5f4e1a563e5cd9e273ae384ee15 else 0) else (if j = 693 then 0x80001d3a28405e056a53e222035a454b60f else 0)))) else (if j < 697 then (if j < 695 then (if j = 694 then 0x80001e160745dfd43659e4a1c302524ba10 else 0) else (if j < 696 then (if j = 695 then 0x80001cb21e4ede451e52dde213464f4da12 else 0) else (if j = 696 then 0x80001c36474d1d94e269dce22346414ea1f else 0))) else (if j < 698 then (if j = 697 then 0x80001cc2503b9b95ba6fde2253b2314ca15 else 0) else (if j < 699 then (if j = 698 then 0x80001f5df7311dd49272ee61b3124546209 else 0) else (if j = 699 then 0x80001dbde444de25067ae0a183424c4b21d else 0))))) else (if j < 745 then (if j < 704 then (if j < 701 then (if j = 700 then 0x80001fe5c1355f14327aef61e2d25845203 else 0) else (if j < 702 then (if j = 701 then 0x80035ffd7a46a0c3ca75e061034e584da0b else 0) else (if j = 702 then 0x80001dddfc4c5ce43684e42222fa4d4a61a else 0))) else (if j < 705 then (if j = 704 then 0x80001fd1a841dfc37a86ec61e2a66446e08 else 0) else (if j < 706 then (if j = 705 then 0x8001cffd813e1d446e9de761b3265247a0d else 0) else (if j = 706 then 0x800bcffd404be0c42280ce20e4564a571fd else 0)))) else (if j < 748 then (if j < 746 then (if j = 745 then 0x80044ffd2e4c9f442ea3dc61535e5d4d20f else 0) else (if j < 747 then (if j = 746 then 0x80043ffd085220d3daacd860f3426c4f215 else 0) else (if j = 747 then 0x800ecffd0a4ee054ce87c1a094d6465c203 else 0))) else (if j < 749 then (if j = 748 then 0x800edffd084ce2144e91c360a4a6515b9fd else 0) else (if j < 751 then (if j = 749 then 0x800e4ffd034ba1e48a8fbf6044925a5ca0d else 0) else (if j = 751 then 0x80117ffd5235a374da6bb79ff50a5461604 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 65 oHint uHint (65+k)) 704 14 := by
  decide +kernel


theorem checked : Rows 65 66 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 (append_segment pass544 pass560)) (append_segment pass576 (append_segment pass592 pass608))) (append_segment (append_segment pass624 (append_segment pass640 pass656)) (append_segment pass672 (append_segment pass688 pass704))))))

end Row065

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
