import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row409

private def oHint (j : Nat) : Nat := (if j < 663 then (if j < 659 then (if j < 454 then (if j < 453 then (if j = 442 then 0x3553721fb572e0d831e329ea82c7ff9f575 else 0) else (if j = 453 then 0x3a9243539864a7c5d6142468f3e3ff8f1a0 else 0)) else (if j < 455 then (if j = 454 then 0x344e82bff65ee18749f713eab2e3ffa61a9 else 0) else (if j = 455 then 0x3c4e4287ff63a177edc118e852fff0ad5a9 else 0))) else (if j < 661 then (if j < 660 then (if j = 659 then 0xf3a5bfa9d21915bf08bcf10a86d4eeffd0b else 0) else (if j = 660 then 0xf6a6bfaa0800584f68a8f5c7578cbafa94c else 0)) else (if j < 662 then (if j = 661 then 0xf9e6efa9c012952f18ecf808475cb8ffd2a else 0) else (if j = 662 then 0xf5e5bf8dd61c91af30e9ffcb36710af9cd8 else 0)))) else (if j < 667 then (if j < 665 then (if j < 664 then (if j = 663 then 0xf324fffdae25521e5103f08b56f12cfc0c7 else 0) else (if j = 664 then 0xf7664f85eb0c53df58e9ffc99700d1f8d0f else 0)) else (if j < 666 then (if j = 665 then 0xf467ff0e0c1b548fc084ffc9965cf3f7519 else 0) else (if j = 666 then 0xf6676ffdfa1951af28b7fc48f6dd21f94dd else 0))) else (if j < 669 then (if j < 668 then (if j = 667 then 0xf4682f6a1d0c93bf58beffc8173cebf0122 else 0) else (if j = 668 then 0xf8691f9e0615570fb059f7068710deffd37 else 0)) else (if j < 670 then (if j = 669 then 0xfb67cffdad20917eb107fd09170cf7ffcda else 0) else (if j < 671 then (if j = 670 then 0xeca98e9da43ace3d7586ffcd06c4eeeacfa else 0) else (if j = 671 then 0xfbe91e699d25d73e4528ffc597acacf8d48 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 566 then (if j < 469 then (if j < 456 then (if j < 447 then (if j < 444 then (if j = 440 then 0x800019ae085da07a298492a0d4b262acd66 else 0) else (if j = 444 then 0x8000157e8cba5688fd8a5de3454af0921c2 else 0)) else (if j < 448 then (if j = 447 then 0x800015aa92ac9868d19a5f632566de93dc2 else 0) else (if j = 448 then 0x800014b673c8d389f1925be2f542fe931c0 else 0))) else (if j < 466 then (if j < 457 then (if j = 456 then 0x800015ce86b991e919c15ae36582e591dc9 else 0) else (if j = 457 then 0x800014f6aeba14884dd55a23c59aed8e5c4 else 0)) else (if j < 468 then (if j = 466 then 0x800017525a8ce4c7318987a51916426357a else 0) else (if j = 468 then 0x8000175e25952558414d87e519563d6017b else 0)))) else (if j < 474 then (if j < 472 then (if j < 471 then (if j = 469 then 0x800017b24c956167cd6b88e4b9322e64185 else 0) else (if j = 471 then 0x800016668394a23845628526f91a3964168 else 0)) else (if j < 473 then (if j = 472 then 0x800017262392e259854786a639263861d77 else 0) else (if j = 473 then 0x800015ce3e8a2619557783a7290e546115c else 0))) else (if j < 520 then (if j < 475 then (if j = 474 then 0x8000168a599da2e9391885a6e9563461169 else 0) else (if j = 475 then 0x8000152e6f8f63f961798267e90e4964152 else 0)) else (if j < 523 then (if j = 520 then 0x800011c7fd9413ac3d007b54889d61a6eb7 else 0) else (if j = 523 then 0x80001383438c191b0d5a7b95989d69a36aa else 0))))) else (if j < 757 then (if j < 573 then (if j < 568 then (if j < 567 then (if j = 566 then 0x8035c583ff7b98370d6d7879d60e3d59d57 else 0) else (if j = 567 then 0x80356683ff88d64689387478363a505e152 else 0)) else (if j < 569 then (if j = 568 then 0x8035c63bff8717f681397738f61e365c962 else 0) else (if j = 569 then 0x8035a603ff8815e69d5c7579661a4b5a956 else 0))) else (if j < 754 then (if j < 574 then (if j = 573 then 0x80373643ff9959e5052f70faf5f6455c554 else 0) else (if j = 574 then 0x803675e7ff8b1955cd5572f9a632485cd4f else 0)) else (if j < 756 then (if j = 754 then 0x80001772978c5697a20c90673739e65a62a else 0) else (if j = 756 then 0x8000180e8a7d1697524291a726e1f25aa2d else 0)))) else (if j < 766 then (if j < 759 then (if j < 758 then (if j = 757 then 0x800018b68e90d5264a1d9326d6d9ff59228 else 0) else (if j = 758 then 0x8000196e568615e57e769525a682085be33 else 0)) else (if j < 761 then (if j = 759 then 0x800019327f82d515f65a9326d6b2045862d else 0) else (if j = 761 then 0x80001846a78d96a741d8926766f5fa59a1c else 0))) else (if j < 781 then (if j < 767 then (if j = 766 then 0x800016fa567a5c9a05b88fe2c66666749be else 0) else (if j = 767 then 0x80001706338661d9996e92a2564a677d59c else 0)) else (if j < 782 then (if j = 781 then 0x800017a626889ed9419093e1f6965d775aa else 0) else (if j = 782 then 0x80001775fc96a2e8e16395a196aa5b7d58f else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 409 oHint uHint (409+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 409 oHint uHint (409+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 409 oHint uHint (409+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 409 oHint uHint (409+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 409 oHint uHint (409+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 409 oHint uHint (409+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 409 oHint uHint (409+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 409 oHint uHint (409+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 409 oHint uHint (409+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 409 oHint uHint (409+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 409 oHint uHint (409+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 409 oHint uHint (409+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 409 oHint uHint (409+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 409 oHint uHint (409+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 409 oHint uHint (409+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 409 oHint uHint (409+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 409 oHint uHint (409+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 409 oHint uHint (409+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 409 oHint uHint (409+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 409 oHint uHint (409+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 409 oHint uHint (409+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 409 oHint uHint (409+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 409 oHint uHint (409+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 409 oHint uHint (409+k)) 368 6 := by
  decide +kernel


theorem checked : Rows 409 410 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368)))))

end Row409

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
