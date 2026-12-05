import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row073

private def oHint (j : Nat) : Nat := (if j < 489 then (if j < 210 then (if j < 103 then (if j < 101 then (if j = 99 then 0x3a11f81ddcffc120f7c4ae5bf176c62bbc4 else 0) else (if j < 102 then (if j = 101 then 0x3d943859ecf4001213a0a89b219acd373aa else 0) else (if j = 102 then 0x4192075213fbc0119bb6a51c728ea42b7bd else 0))) else (if j < 208 then (if j < 207 then (if j = 103 then 0x4690d82614fc4011cf759f9e428e9f2d3b4 else 0) else (if j = 207 then 0x7907f3db6d7dc218a768623ab0060c443aa else 0)) else (if j < 209 then (if j = 208 then 0x798764336c7704580b71577cd005f4483bc else 0) else (if j = 209 then 0x7b8963df5f8900e8a3596f7920062145b73 else 0)))) else (if j < 214 then (if j < 212 then (if j < 211 then (if j = 210 then 0x7d88341367800387e76d63bbf0060b46789 else 0) else (if j = 211 then 0x814643ef547a0368877f5ffc1006223a7af else 0)) else (if j < 213 then (if j = 212 then 0x85c583bf67778527a79f517ff016023efb4 else 0) else (if j = 213 then 0x84c8843f4f860227fb716c3b00063041765 else 0))) else (if j < 487 then (if j < 292 then (if j = 214 then 0x8dc5347b597600a7cbc351bf10062e37bb7 else 0) else (if j = 292 then 0x97c3234b5b7b85586f7f5e7ff0c24d1b398 else 0)) else (if j < 488 then (if j = 487 then 0xb99dd88d66ffe39618cb33dbd86f606665a else 0) else (if j = 488 then 0xb81d485570ffe32658c6375a387f696be43 else 0))))) else (if j < 496 then (if j < 492 then (if j < 490 then (if j = 489 then 0xb99ea86152ffe2e674df345bd8236a67a5c else 0) else (if j < 491 then (if j = 490 then 0xbb5e685d38ffe646c0b0355ab8837165653 else 0) else (if j = 491 then 0xb91eb7b55effe4b6a8d3379a98437b6764c else 0))) else (if j < 494 then (if j < 493 then (if j = 492 then 0xba5ec81155ffe2164508349ad82b7d6c644 else 0) else (if j = 493 then 0xbcdf285132ffe4b684e131da98677f69a4e else 0)) else (if j < 495 then (if j = 494 then 0xbd9f980535ffe486510331db884b8465a50 else 0) else (if j = 495 then 0xbc9ec7e144ffe64674d8349a68a37f65e44 else 0)))) else (if j < 500 then (if j < 498 then (if j < 497 then (if j = 496 then 0xbf1e788932ffe50620e9301af8bb7b67647 else 0) else (if j = 497 then 0xbc5e57c943ffe526ace236d928978b6ba30 else 0)) else (if j < 499 then (if j = 498 then 0xbce077cd11ffe676ecec34db38238763a59 else 0) else (if j = 499 then 0xc020084cfdffe6b6a0f1305b985f8762e58 else 0))) else (if j < 502 then (if j < 501 then (if j = 500 then 0xbe60575922ffe726ccf7351a38639b63a43 else 0) else (if j = 501 then 0xbf5fe7bd0bffe846f8d83419b89b9464e44 else 0)) else (if j < 510 then (if j = 502 then 0xc1201800ffffe5c6a113315a68739b68639 else 0) else (if j = 510 then 0xc8aa438e97287d3bc5241aef3007c2c65c6 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 584 then (if j < 326 then (if j < 283 then (if j < 262 then (if j < 248 then (if j < 194 then (if j = 166 then 0x800017d1405e25295ead54a7f3327d8eaad else 0) else (if j = 194 then 0x8036968da353de4ffd8a54979729c9e560e else 0)) else (if j < 250 then (if j = 248 then 0x800014ade66ae70a5e4355e653d28c95273 else 0) else (if j = 250 then 0x80001705945726c9fa69526753868293a92 else 0))) else (if j < 278 then (if j < 264 then (if j = 262 then 0x80001689ef47a929925c5026a4468592e75 else 0) else (if j = 264 then 0x8000184e0a38a7c7aa99526864266589a9c else 0)) else (if j < 279 then (if j = 278 then 0x800016d63e84117c09e6816636e99996de5 else 0) else (if j = 279 then 0x8000173a368f136b2dc27ee6874597939e4 else 0)))) else (if j < 320 then (if j < 311 then (if j < 310 then (if j = 283 then 0x80001836637a508b89bf8166f7197f969e9 else 0) else (if j = 310 then 0x8000178e6d7ad05cb5948367b6c97d941f5 else 0)) else (if j < 312 then (if j = 311 then 0x80001966737b069ea93b83676759609e9ca else 0) else (if j = 312 then 0x800017623d8bd34c4d7881e7072183939ed else 0))) else (if j < 322 then (if j < 321 then (if j = 320 then 0x803d4416608895affd1ba7570662d84b653 else 0) else (if j = 321 then 0x803ff555fc93db0d9d40a998065ed945e4f else 0)) else (if j < 323 then (if j = 322 then 0x803ff415f6a097fee542ad170636e947e42 else 0) else (if j < 325 then (if j = 323 then 0x803c858e3a9b13dffcb3a598b602e84a24b else 0) else (if j = 325 then 0x803ff4b67391d07f9d24a356364f0849e49 else 0)))))) else (if j < 512 then (if j < 416 then (if j < 331 then (if j < 327 then (if j = 326 then 0x803ff5a5f3a1177c1998a697666af24c231 else 0) else (if j = 327 then 0x803ff405d5af15ee6d6aa9d7364afd4a629 else 0)) else (if j < 369 then (if j = 331 then 0x803ff5e207a992edb535a1d8163f1149230 else 0) else (if j = 369 then 0x800019b56c595ef9627c8419273dc693a7c else 0))) else (if j < 419 then (if j < 417 then (if j = 416 then 0x803ff3fa219ed5fcf1c2a21666f2fa4d622 else 0) else (if j = 417 then 0x803ff38a58a1ce8f6576a3d57667114e632 else 0)) else (if j < 511 then (if j = 419 then 0x803e336e17abd2bffd2ba257a69f004b623 else 0) else (if j = 511 then 0x803fc8177762235062b0573ff23dc7646c3 else 0)))) else (if j < 516 then (if j < 514 then (if j < 513 then (if j = 512 then 0x803f25fbbc60b024054267fff261c35f690 else 0) else (if j = 513 then 0x803d69871660d1c007e84fbc42a9d869ad8 else 0)) else (if j < 515 then (if j = 514 then 0x8038497ae96f0dc087ff54f5f389e5716c3 else 0) else (if j = 515 then 0x8038298ae7609c60076e583603b9db70ab7 else 0))) else (if j < 518 then (if j < 517 then (if j = 516 then 0x803ff89f544aa89012d0577f0251ca646ca else 0) else (if j = 517 then 0x803ae927065ae5b006ec587a2301d06b2c6 else 0)) else (if j < 519 then (if j = 518 then 0x803d08075966ad30063b5fbc52a9c768eb0 else 0) else (if j < 536 then (if j = 519 then 0x8037f9d2e663945007d1537483bde473acb else 0) else (if j = 536 then 0x803ff29f67bea035b98520eb7b21da63695 else 0))))))) else (if j < 691 then (if j < 595 then (if j < 589 then (if j < 586 then (if j < 585 then (if j = 584 then 0x803d557b967d5148f1c5637ff219d75d6a3 else 0) else (if j = 585 then 0x803ef7833e7248746b7556fff1fdd8612cb else 0)) else (if j < 588 then (if j = 586 then 0x803dd71b835e2274a9ef5d3ff261cc5eab2 else 0) else (if j = 588 then 0x803d5527d95cad078cb96d3ff281c85a282 else 0))) else (if j < 591 then (if j < 590 then (if j = 589 then 0x8038887adb7c852303ff5978631de46beba else 0) else (if j = 590 then 0x803f18d72161d8108782503ff1d5ce64aef else 0)) else (if j < 594 then (if j = 591 then 0x803eb773855aeeb275ae5ffff229c460ab8 else 0) else (if j = 594 then 0x803ff8932e5a18d0d38552ffb219ce642d8 else 0)))) else (if j < 632 then (if j < 597 then (if j < 596 then (if j = 595 then 0x8039892ac9698eb16fff53b902f5e06c2d6 else 0) else (if j = 596 then 0x803878eef56e1ae0076959b7a355d86f6b9 else 0)) else (if j < 598 then (if j = 597 then 0x803ad8930863a25007205c79b2f1d26c2b9 else 0) else (if j = 598 then 0x803a69c2d76051f067ff51777325e66fed7 else 0))) else (if j < 635 then (if j < 634 then (if j = 632 then 0x800017024d5a59276b1b9ea9535a255ae8d else 0) else (if j = 634 then 0x80001ace96445e859a58bee393aa225ba53 else 0)) else (if j < 677 then (if j = 635 then 0x80001ab26f45e0a5a65cbae2b3ae335ca5a else 0) else (if j < 688 then (if j = 677 then 0x8000192ace47d7276e7e4961bad1698aa7b else 0) else (if j = 688 then 0x80001c6256479ff4c648c6a303563259a49 else 0)))))) else (if j < 702 then (if j < 697 then (if j < 694 then (if j < 693 then (if j = 691 then 0x80001a228e4edd85ba68bb6393b2235ca5a else 0) else (if j = 693 then 0x80001bf23c479ef5be4fc2e2d3a2315964a else 0)) else (if j < 696 then (if j = 694 then 0x80001c9e214ce094a257c4e2934a3d5a24c else 0) else (if j = 696 then 0x80001af25a525ed53a68bde3137e305c25a else 0))) else (if j < 699 then (if j < 698 then (if j = 697 then 0x80001b8a62419ce5fa6bc3e2e3ee2158a46 else 0) else (if j = 698 then 0x80001dea1a369ed4ee6ecf22834e2f54a47 else 0)) else (if j < 700 then (if j = 699 then 0x80001c3e074b5f455a76c162637e3859659 else 0) else (if j < 701 then (if j = 700 then 0x80001e59e13f1f84aa6fcf62a32a3c54a41 else 0) else (if j = 701 then 0x80001efda0476173d27ccba1d312495724a else 0))))) else (if j < 710 then (if j < 705 then (if j < 704 then (if j = 702 then 0x80001c7216531de4a27ec522f3363658e57 else 0) else (if j = 704 then 0x80001e2dca4c20140a7acbe2b3064556a46 else 0)) else (if j < 706 then (if j = 705 then 0x80001ebda6435de4aa99cda293323b53a4b else 0) else (if j = 706 then 0x80077ffd4c48e113da8dc4e1a3de3e5b62e else 0))) else (if j < 747 then (if j < 745 then (if j = 710 then 0x803ff8ad2daaa15809e43beb1b31e54f674 else 0) else (if j = 745 then 0x80001f354a4f5f942aaac96253124b55a50 else 0)) else (if j < 748 then (if j = 747 then 0x800afffd104c20948e96b9a124723c5fa2f else 0) else (if j < 749 then (if j = 748 then 0x800abffd104b62440a9dbb215446445fa2a else 0) else (if j = 749 then 0x80092ffd0949e2342aa3b720e40a535fe3f else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 73 oHint uHint (73+k)) 704 6 := by
  decide +kernel


theorem checked : Rows 73 74 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 (append_segment pass544 pass560)) (append_segment pass576 (append_segment pass592 pass608))) (append_segment (append_segment pass624 (append_segment pass640 pass656)) (append_segment pass672 (append_segment pass688 pass704))))))

end Row073

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
