import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row411

private def oHint (j : Nat) : Nat := (if j < 665 then (if j < 662 then (if j < 660 then (if j = 659 then 0xeee3cf91d916587e38cde60ab7ccc3ffd23 else 0) else (if j < 661 then (if j = 660 then 0xefa46f7211005b6e64bce807f8a099f6569 else 0) else (if j = 661 then 0xf6a48fb9c610180e40f4ec47f87493ffd40 else 0))) else (if j < 663 then (if j = 662 then 0xf563ffc9de1613fe88eff94a9768cdffce5 else 0) else (if j < 664 then (if j = 663 then 0xef630ffdb32294ad8d0fe6cb47d502fe4d9 else 0) else (if j = 664 then 0xf9246fe9f303563ecce8fa48780893ffd1b else 0)))) else (if j < 668 then (if j < 666 then (if j = 665 then 0xf7666f7e1511d6af4c7efc886764abffd22 else 0) else (if j < 667 then (if j = 666 then 0xf2655ffe0216946e48c5f20917d0f0fb8f1 else 0) else (if j = 667 then 0xf9265ffe280195eeecb1fd465840abf9927 else 0))) else (if j < 670 then (if j < 669 then (if j = 668 then 0xf466af9a0d1359fecc65eb46981cb9ffd4a else 0) else (if j = 669 then 0xf6a54ff5b220146db914efc93814d5ffcf0 else 0)) else (if j < 671 then (if j = 670 then 0xf5e81f61a3324f9cf182ffca5778b9fc0ed else 0) else (if j = 671 then 0xfe662eb1a2225b2d5d19f40358a8a0ffd50 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 527 then (if j < 469 then (if j < 438 then (if j < 433 then (if j < 431 then (if j = 428 then 0x80001a128b56a378095ea0210521fda3d9c else 0) else (if j = 431 then 0x800019fa2961e3b89d709c60453e13a4599 else 0)) else (if j < 436 then (if j = 433 then 0x80001a5e5246a27961809c602541faab59a else 0) else (if j < 437 then (if j = 436 then 0x80001a51f17bdeb8059c9da0557e169cd97 else 0) else (if j = 437 then 0x80001a360173dd69357e9ae0256213a219e else 0)))) else (if j < 466 then (if j < 439 then (if j = 438 then 0x80001b09708cdcc895a49c5fc58e359c185 else 0) else (if j = 439 then 0x80001a49ca731ef8a5bd9a9fb5a614a1196 else 0)) else (if j < 467 then (if j = 466 then 0x8000178e529064e7217590247a260b5618e else 0) else (if j < 468 then (if j = 467 then 0x8000177a188c246851848fe49a120a5718e else 0) else (if j = 468 then 0x8000179a1d992598393590e48a72065198f else 0))))) else (if j < 474 then (if j < 471 then (if j < 470 then (if j = 469 then 0x800017ea4699a187bd5591641a49f856199 else 0) else (if j = 470 then 0x800016da5e8a22184d958e65c9f20759581 else 0)) else (if j < 472 then (if j = 471 then 0x800016a27d98e2283d4b8e264a39fd5657e else 0) else (if j < 473 then (if j = 472 then 0x8000175e1c9762b9712e9065aa4dfc5318a else 0) else (if j = 473 then 0x8000160a338de6694d618da68a26185396f else 0)))) else (if j < 520 then (if j < 475 then (if j = 474 then 0x800016c653a2230930fd8f264a81f85257f else 0) else (if j < 476 then (if j = 475 then 0x8000156a6793641955628c674a320956967 else 0) else (if j = 476 then 0x800016ce3b956298757b8d252a3a075957f else 0))) else (if j < 523 then (if j = 520 then 0x8001b1afff93549c09027b1539e12f95ed4 else 0) else (if j < 524 then (if j = 523 then 0x80001337548c198b09547ad599cd34962d0 else 0) else (if j = 524 then 0x800012b37fa29aea45097555ea293c93acd else 0)))))) else (if j < 756 then (if j < 569 then (if j < 566 then (if j < 565 then (if j = 527 then 0x8000146af18f9aba816b7a1599b14498abe else 0) else (if j = 565 then 0x8036a603ff875a7659287f7aa6e1ed54160 else 0)) else (if j < 567 then (if j = 566 then 0x80360563ff7c58973562827a06d9f152165 else 0) else (if j < 568 then (if j = 567 then 0x8035c65fff8996d6b12c7ef876f60656d5d else 0) else (if j = 568 then 0x80361613ff881876a92c813926e1ed55170 else 0)))) else (if j < 574 then (if j < 573 then (if j = 569 then 0x8035f5dbff891666c9507ff9a6e20052963 else 0) else (if j = 573 then 0x80378617ff9a9a7531217c7b56c9f454161 else 0)) else (if j < 753 then (if j = 574 then 0x8036b5bfff8bd9e5f5497cf9e6ce0757157 else 0) else (if j < 754 then (if j = 753 then 0x8000180a728e98c761ef96a7184da752232 else 0) else (if j = 754 then 0x800017129b8f15c80a0993e8189d914e240 else 0))))) else (if j < 761 then (if j < 758 then (if j < 757 then (if j = 756 then 0x800017b2918015a7b23d952828419d4da45 else 0) else (if j = 757 then 0x8000185e93931456ba189627c841aa4ce3c else 0)) else (if j < 759 then (if j = 758 then 0x800019165d899515e26e9766b7e5b64f648 else 0) else (if j < 760 then (if j = 759 then 0x800018e6848594264e5694e7f7ddbf4da3d else 0) else (if j = 760 then 0x8000178e828158285dff95a768659f51238 else 0)))) else (if j < 767 then (if j < 762 then (if j = 761 then 0x800017faab8f55d7a9d595e85855a64da30 else 0) else (if j < 766 then (if j = 762 then 0x8000174eb08813388e0890e8c89da84b634 else 0) else (if j = 766 then 0x80001756657b9a2985d594a4c78e0861dee else 0))) else (if j < 781 then (if j = 767 then 0x8000175a46875f79198896e4276a096b9ce else 0) else (if j < 782 then (if j = 781 then 0x800017fe3a89dc38c9ab9863e7b601651da else 0) else (if j = 782 then 0x800017ce15982038657a99e357c2006bdc0 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 411 oHint uHint (411+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 411 oHint uHint (411+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 411 oHint uHint (411+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 411 oHint uHint (411+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 411 oHint uHint (411+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 411 oHint uHint (411+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 411 oHint uHint (411+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 411 oHint uHint (411+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 411 oHint uHint (411+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 411 oHint uHint (411+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 411 oHint uHint (411+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 411 oHint uHint (411+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 411 oHint uHint (411+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 411 oHint uHint (411+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 411 oHint uHint (411+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 411 oHint uHint (411+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 411 oHint uHint (411+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 411 oHint uHint (411+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 411 oHint uHint (411+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 411 oHint uHint (411+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 411 oHint uHint (411+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 411 oHint uHint (411+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 411 oHint uHint (411+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 411 oHint uHint (411+k)) 368 4 := by
  decide +kernel


theorem checked : Rows 411 412 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368)))))

end Row411

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
