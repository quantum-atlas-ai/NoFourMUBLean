import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row374

private def oHint (j : Nat) : Nat := (if j < 418 then (if j < 408 then (if j < 405 then (if j < 404 then (if j = 403 then 0xc991116ec540bff8c5a03ab8863e7259a2b else 0) else (if j = 404 then 0xc9d1f1bab9463ff871993739465a6554647 else 0)) else (if j < 406 then (if j = 405 then 0xcad36166d8483ff865893df9b6068154e1c else 0) else (if j < 407 then (if j = 406 then 0xc8d4521ecb4d3ff7e1783a38f6169a55219 else 0) else (if j = 407 then 0xcb12519ad448bff84987393825caac5ca0d else 0)))) else (if j < 414 then (if j < 409 then (if j = 408 then 0xca52f192e944fff8597d3d7865cac55c9e0 else 0) else (if j < 410 then (if j = 409 then 0xcad452aab83c3ff8ad743777c68e855522e else 0) else (if j = 410 then 0xcb14f2d6ad42bff8597234b886a2754fe4e else 0))) else (if j < 416 then (if j = 414 then 0xd093f1cad242bff8c97139b855ea945762e else 0) else (if j < 417 then (if j = 416 then 0x2eeb7ba5267150bffd23c795174134f9ca6 else 0) else (if j = 417 then 0x332a7bbd47768e6fe910bb94774952ffca8 else 0))))) else (if j < 586 then (if j < 512 then (if j < 419 then (if j = 418 then 0x3da78b6d507d4dddfd85abd6479954ffcb5 else 0) else (if j < 511 then (if j = 419 then 0x37e8db8d347a516f012bb49757194affcaa else 0) else (if j = 511 then 0x88f301c2efc7c5ec021b00725b7974c317f else 0))) else (if j < 584 then (if j = 512 then 0x95f2723eeeba411a86e10075baa954c6d8f else 0) else (if j < 585 then (if j = 584 then 0x88ac938a72bf401c429527ec6a05dbaf986 else 0) else (if j = 585 then 0x7af3e046b8de86bdb5de006f9c01cec312d else 0)))) else (if j < 589 then (if j < 587 then (if j = 586 then 0x8a717276bfcac01bce7d05f16af5a4c4166 else 0) else (if j < 588 then (if j = 587 then 0x8deac55e3daf0018d3722c2cd969e6b9963 else 0) else (if j = 588 then 0x956fc372abb68019a72d0e72da2581c3d85 else 0))) else (if j < 592 then (if j = 589 then 0x7475102ec7df539e30e7006e1ceda8b456a else 0) else (if j < 593 then (if j = 592 then 0x7f32b1e695cfcc1a0e680070abc1adcd925 else 0) else (if j = 593 then 0x9c7053e2afae801783b40734da016cc958c else 0))))))

private def uHint (j : Nat) : Nat := (if j < 619 then (if j < 473 then (if j < 397 then (if j < 385 then (if j = 384 then 0x800018764341b5032a7459a785439e7fd35 else 0) else (if j < 386 then (if j = 385 then 0x800018a6514e30b38e576167356b587e95a else 0) else (if j = 386 then 0x800017ea5b49b0342e6d5c67b577727f947 else 0))) else (if j < 467 then (if j < 466 then (if j = 397 then 0x800019c69352aeb778e98867751293d104d else 0) else (if j = 466 then 0x800017fa5d52f133067d5be7854b6d82550 else 0)) else (if j < 470 then (if j = 467 then 0x800017ee3a526f8426795d26e583678214e else 0) else (if j = 470 then 0x800017926154acd45a7e5de7758f4a8195e else 0)))) else (if j < 493 then (if j < 488 then (if j = 473 then 0x800017364a522fc4528959675577858253a else 0) else (if j < 492 then (if j = 488 then 0x803796abff6896c4d6135fb9e5f62f8cd04 else 0) else (if j = 492 then 0x8036c7cbff5d56c47a105d79a6221a964f4 else 0))) else (if j < 496 then (if j < 495 then (if j = 493 then 0x8036a717ff625485820b5e79963a24920f4 else 0) else (if j = 495 then 0x80366607ff7497e48e0d623975e6418fce6 else 0)) else (if j < 497 then (if j = 496 then 0x8035e61fff7713d4f2266038d60648928df else 0) else (if j = 497 then 0x803666dbff65d7c49a126138c6262e938e9 else 0))))) else (if j < 672 then (if j < 622 then (if j < 620 then (if j = 619 then 0x80001962815130c3ede670ab54edd18f640 else 0) else (if j < 621 then (if j = 620 then 0x800018ca85672ac431ff726a6525db90e29 else 0) else (if j = 621 then 0x800019b2765def5401bf752a54f1d48ca44 else 0))) else (if j < 628 then (if j < 623 then (if j = 622 then 0x800018b23f53f0f549ed6bea3555c19da24 else 0) else (if j = 623 then 0x800018824049b4d48a14692ab521bf9f22f else 0)) else (if j < 671 then (if j = 628 then 0x800018b1f648763586016929a55daea2e35 else 0) else (if j = 671 then 0x800018a9fd4e7b57012b9457950f186da29 else 0)))) else (if j < 676 then (if j < 674 then (if j < 673 then (if j = 672 then 0x8003b32bff3be26865ff7d245636c578995 else 0) else (if j = 673 then 0x800234a3ff35a5f77dc0832315fecc70db8 else 0)) else (if j < 675 then (if j = 674 then 0x80009233ff59e327a9e87ea3560ee3721a4 else 0) else (if j = 675 then 0x800012ebb85de437c9da80e3462ad56b9be else 0))) else (if j < 682 then (if j < 677 then (if j = 676 then 0x8000118bc065a09872177c63266edb7399a else 0) else (if j = 677 then 0x8000132fb757a2c7d1f880e2263ad871db0 else 0)) else (if j < 683 then (if j = 682 then 0x800012631d8b2297ae028261469ecd639e0 else 0) else (if j = 683 then 0x800012a308936157361983a036a6cb635ec else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 374 oHint uHint (374+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 374 oHint uHint (374+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 374 oHint uHint (374+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 374 oHint uHint (374+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 374 oHint uHint (374+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 374 oHint uHint (374+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 374 oHint uHint (374+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 374 oHint uHint (374+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 374 oHint uHint (374+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 374 oHint uHint (374+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 374 oHint uHint (374+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 374 oHint uHint (374+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 374 oHint uHint (374+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 374 oHint uHint (374+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 374 oHint uHint (374+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 374 oHint uHint (374+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 374 oHint uHint (374+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 374 oHint uHint (374+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 374 oHint uHint (374+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 374 oHint uHint (374+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 374 oHint uHint (374+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 374 oHint uHint (374+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 374 oHint uHint (374+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 374 oHint uHint (374+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 374 oHint uHint (374+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 374 oHint uHint (374+k)) 400 9 := by
  decide +kernel


theorem checked : Rows 374 375 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment pass256 (append_segment pass272 pass288))) (append_segment (append_segment pass304 (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)))))

end Row374

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
