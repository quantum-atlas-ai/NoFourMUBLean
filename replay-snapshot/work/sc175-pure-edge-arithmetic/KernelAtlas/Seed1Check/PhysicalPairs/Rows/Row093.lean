import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row093

private def oHint (j : Nat) : Nat := (if j < 637 then (if j < 391 then (if j < 382 then (if j < 380 then (if j = 379 then 0x564bc3a5b3ffdf729abc25fba6ef0322642 else 0) else (if j < 381 then (if j = 380 then 0x534c23c1d9ffdf92c28325fb26b71827a30 else 0) else (if j = 381 then 0x590b441decffe1b12e9a24bd96a2ea2ba32 else 0))) else (if j < 389 then (if j < 383 then (if j = 382 then 0x5e091361f4ff5c125ad424fff6ced61ba52 else 0) else (if j = 383 then 0x570b23da12ffdfc20e70273ca683082b224 else 0)) else (if j < 390 then (if j = 389 then 0x510e3341a5ffde23f2a62d76f7274321a25 else 0) else (if j = 390 then 0x51cc7339beffddc41e8b2db8170f4e20e12 else 0)))) else (if j < 395 then (if j < 393 then (if j < 392 then (if j = 391 then 0x530d9381e8ffe11272842b38d6db3029e17 else 0) else (if j = 392 then 0x520e92ddbeffe063a29a3375374b60251f8 else 0)) else (if j < 394 then (if j = 393 then 0x508e13bdc3ffe302da612e362713642c9e8 else 0) else (if j = 394 then 0x5809f3619dffde6332ce26fc7737151a62d else 0))) else (if j < 397 then (if j < 396 then (if j = 395 then 0x59cbd351b3ffe04252d72c3a87331520621 else 0) else (if j = 396 then 0x574b22d5e4ffdb33c6bc2bbb26ff1d1a636 else 0)) else (if j < 636 then (if j = 397 then 0x4ec8d36225ffe0c2525c20fe068f5d1e200 else 0) else (if j = 636 then 0x566d2d1a6b66050a7de3772ec0062887ad1 else 0))))) else (if j < 645 then (if j < 641 then (if j < 639 then (if j < 638 then (if j = 637 then 0x502b2cb67174c02a3e1c6dee70063a822fe else 0) else (if j = 638 then 0x64f09e066b554a9bb9448eac1005ea99a94 else 0)) else (if j < 640 then (if j = 639 then 0x5baefd96825409cae98d7e2e40060e8eeb9 else 0) else (if j = 640 then 0x54ac8d368969c1db19c0762d00062788aec else 0))) else (if j < 643 then (if j < 642 then (if j = 641 then 0x4aaa4c627c71c0a9b64964af8006497d717 else 0) else (if j = 642 then 0x4c69dc127b754019ae5b676eb05a4d7bf09 else 0)) else (if j < 644 then (if j = 643 then 0x4be75b6e797ec019367c61ed10f2517971a else 0) else (if j = 644 then 0x4de69b167e8240190a8b62ac41725277b0c else 0)))) else (if j < 707 then (if j < 654 then (if j < 651 then (if j = 645 then 0x5aee5d467760c55b19b7812d40061c8b6be else 0) else (if j = 651 then 0x3a9473b19add6444ba951515ea41c37c7ff else 0)) else (if j < 656 then (if j = 654 then 0x3c1412f5bfdfe405de511893fa35b784bff else 0) else (if j = 656 then 0x4952b3c9c5cf25a3c6c425d59a359d777ff else 0))) else (if j < 709 then (if j < 708 then (if j = 707 then 0x4fea9c765375c01a02536daef00e4284ee6 else 0) else (if j = 708 then 0x51650aa66a86001916a565ab11da4f7c6ec else 0)) else (if j < 710 then (if j = 709 then 0x4c66eb1e578040190eb162eda0f6537cb00 else 0) else (if j = 710 then 0x436347fea58bc0165ba8526ef16e6a6db3b else 0))))))

private def uHint (j : Nat) : Nat := (if j < 221 then (if j < 158 then (if j < 140 then (if j < 119 then (if j < 117 then (if j = 116 then 0x803ff5d79f331f36727a38f4512a7397a9f else 0) else (if j < 118 then (if j = 117 then 0x803ff3db603edd78da893d7411026e98699 else 0) else (if j = 118 then 0x803ff5136b1f5f280ec93cf401866c97683 else 0))) else (if j < 120 then (if j = 119 then 0x803ff3eb9939e377c6494132a13a6297aa3 else 0) else (if j < 127 then (if j = 120 then 0x803ff56bae3ae397f1c23af2e0ea6d99abb else 0) else (if j = 127 then 0x803ff3e77c1ae8d8c64c443181aa5799e8e else 0)))) else (if j < 144 then (if j < 142 then (if j = 140 then 0x80001872768a98c91570846566a20f73612 else 0) else (if j < 143 then (if j = 142 then 0x800017164b9ad5b79a407965ca214560276 else 0) else (if j = 143 then 0x80001636338fd608d6707725fa69325ce87 else 0))) else (if j < 151 then (if j < 146 then (if j = 144 then 0x800018ae628416289dda84e656ea1367e1b else 0) else (if j = 146 then 0x800018466492d79829bc84e637020d6ba0c else 0)) else (if j < 157 then (if j = 151 then 0x80001772169456083e507b653a354a5da76 else 0) else (if j = 157 then 0x8000163e3b4b21184eea57e6a4ca43ab614 else 0))))) else (if j < 196 then (if j < 165 then (if j < 162 then (if j = 158 then 0x800015363f5ce368e69658a6849253a7a1e else 0) else (if j < 163 then (if j = 162 then 0x80001586585c621832ae5866e49e46a7e23 else 0) else (if j = 163 then 0x800015d61d5d2327f2d15c2624b644a821a else 0))) else (if j < 167 then (if j = 165 then 0x800019a2883edcd7ce506ba6c45a1797256 else 0) else (if j < 168 then (if j = 167 then 0x800018b69a471dc822346d25545a1e99e53 else 0) else (if j = 168 then 0x8000194ee3231e879e697165c3ca169ba62 else 0)))) else (if j < 200 then (if j < 197 then (if j = 196 then 0x80001682779f11c8c21b7725fa893760e70 else 0) else (if j < 199 then (if j = 197 then 0x8000158e43a299686a1b7565aa752c6567a else 0) else (if j = 199 then 0x800014d64295979a0a3974260ac91962280 else 0))) else (if j < 204 then (if j < 201 then (if j = 200 then 0x800015e206965b28ee4077654a653062681 else 0) else (if j = 201 then 0x800016a26e8613297e4278e6ca4d365d674 else 0)) else (if j < 205 then (if j = 204 then 0x800015e61884d57a66747725bab5275ae89 else 0) else (if j = 205 then 0x8000177e649091d8ba2e7b662a35495d269 else 0)))))) else (if j < 292 then (if j < 247 then (if j < 242 then (if j < 222 then (if j = 221 then 0x800018fabe55a168657a72dde4a214b7239 else 0) else (if j < 227 then (if j = 222 then 0x8000194ecf4663b8c156709e44861cba62e else 0) else (if j = 227 then 0x80001b36d55cd898893b7e5e24760abc609 else 0))) else (if j < 243 then (if j = 242 then 0x80001a165d4c9f26d2416aa6f4a61693654 else 0) else (if j < 244 then (if j = 243 then 0x800019c2be411dd71e236d6634560c97e61 else 0) else (if j = 244 then 0x80001932a3475fd6e6386d66446a1a95a57 else 0)))) else (if j < 252 then (if j < 249 then (if j = 247 then 0x80001a7ab23321d64a2d6ea5f44a129825d else 0) else (if j < 251 then (if j = 249 then 0x80001a2b032c1d46824772a663d2029926f else 0) else (if j = 251 then 0x8000178f443c5d872a3f7b66739e189ce34 else 0))) else (if j < 259 then (if j < 254 then (if j = 252 then 0x80001a32384821979a1668e5a4ce1f98e48 else 0) else (if j = 254 then 0x80001afa25362117565669a6b48e1e9724c else 0)) else (if j < 264 then (if j = 259 then 0x80001bb27234e0c59a5570a7b4720e94e42 else 0) else (if j = 264 then 0x80001bee71359f650a7d75e8a42e0997a27 else 0))))) else (if j < 569 then (if j < 523 then (if j < 520 then (if j = 292 then 0x803ffc719b87639a107128a6682a3c5cf3b else 0) else (if j < 522 then (if j = 520 then 0x803123afff851a096913866fa891a7631a2 else 0) else (if j = 522 then 0x8032b46bff861c590cd286b0c8d5906159c else 0))) else (if j < 525 then (if j < 524 then (if j = 523 then 0x8033739bff825c791111873228d98f60986 else 0) else (if j = 524 then 0x8033f38bff919da86cec86f218ad8961595 else 0)) else (if j < 526 then (if j = 525 then 0x8032f3a3ff8899d90524877128cd9e61188 else 0) else (if j = 526 then 0x8036245bff8c9ea824d086f36901786217b else 0)))) else (if j < 678 then (if j < 574 then (if j = 569 then 0x8000160710981568e57a42da1849df8eb1f else 0) else (if j < 588 then (if j = 574 then 0x800015d7119cda17dd68425b7885e486b16 else 0) else (if j = 588 then 0x8000173e2d58701d18598be12576cd8d561 else 0))) else (if j < 682 then (if j < 681 then (if j = 678 then 0x8037783729005f6d7d7185d3c68d4ef45f5 else 0) else (if j = 681 then 0x8038651f0f369a9e917d82d2c62d67ffde1 else 0)) else (if j < 685 then (if j = 682 then 0x803903030e51981ee9a87fd3261d81ffdd0 else 0) else (if j = 685 then 0x8038c442d34a57eec1bd7ed3262579ffdd9 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 93 oHint uHint (93+k)) 688 2 := by
  decide +kernel


theorem checked : Rows 93 94 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))) (append_segment (append_segment pass608 (append_segment pass624 pass640)) (append_segment pass656 (append_segment pass672 pass688))))))

end Row093

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
