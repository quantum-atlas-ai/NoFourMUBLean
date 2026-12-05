import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row405

private def oHint (j : Nat) : Nat := (if j < 662 then (if j < 454 then (if j < 450 then (if j < 449 then (if j = 442 then 0x34d25277da6ae05825d212acf39bff9a98a else 0) else (if j = 449 then 0x398f0383ff57e486e1c3016b243ff699dd2 else 0)) else (if j < 451 then (if j = 450 then 0x3612b3c7d85e63c649f30bad245bff92993 else 0) else (if j < 453 then (if j = 451 then 0x3a1112f7dd63a3c71dd50f2ae40fff981a8 else 0) else (if j = 453 then 0x3a9133bbbb5be795c2010eab34a3ff8a9b5 else 0)))) else (if j < 659 then (if j < 455 then (if j = 454 then 0x388e4377ff57a11735e800acb417db9f9c9 else 0) else (if j = 455 then 0x41ce5353ff5da0e7d5b5082a443fc2a65c8 else 0)) else (if j < 660 then (if j = 659 then 0xf4660f49cd12d78f18d0eccd67489cffd24 else 0) else (if j < 661 then (if j = 660 then 0xf266af0202005a2f38c7eb4b681471f5570 else 0) else (if j = 661 then 0xfbe70f59b50d56df38fdf2cb27f061ffd45 else 0))))) else (if j < 667 then (if j < 664 then (if j < 663 then (if j = 662 then 0xf8665f45d413135f58fcffcdd6d0b0fb4e9 else 0) else (if j = 663 then 0xf8256fe9a41bd3ae950cf04d6758daffcd1 else 0)) else (if j < 665 then (if j = 664 then 0xfb26cf59e502954fa0f8ffcc076c70fc123 else 0) else (if j < 666 then (if j = 665 then 0xf628ceb20e11961fec9cffcca6b890f912e else 0) else (if j = 666 then 0xfce84ffdf70c92df94bdff8af72cbfff8e5 else 0)))) else (if j < 669 then (if j < 668 then (if j = 667 then 0xf728af321b03951f98cdffcaa7988ef2936 else 0) else (if j = 668 then 0xf8e96f32020f98cfc46ff289c78486ffd51 else 0)) else (if j < 670 then (if j = 669 then 0xfda80fada41a534ec91af98bc78ca6ffcef else 0) else (if j < 671 then (if j = 670 then 0xec699e3da535d02d7192ffceb6fcb2eb10d else 0) else (if j = 671 then 0xff695e299c1ed95e692bffc7680858fc15e else 0))))))

private def uHint (j : Nat) : Nat := (if j < 524 then (if j < 466 then (if j < 439 then (if j < 436 then (if j < 431 then (if j = 428 then 0x800019e6925463d84954912484ce24a5187 else 0) else (if j < 433 then (if j = 431 then 0x800019ca2f5fa418dd668ce3c4ea3ba5585 else 0) else (if j = 433 then 0x80001a32594422e9a1768d23c4ea20acd85 else 0))) else (if j < 437 then (if j = 436 then 0x80001a1df57adef83d958de3b5363e9d187 else 0) else (if j < 438 then (if j = 437 then 0x80001a060671ddc96d758ae395163aa2d8d else 0) else (if j = 438 then 0x80001ad1738c1d08c99f8c2305525c9b978 else 0)))) else (if j < 448 then (if j < 444 then (if j = 439 then 0x80001a19ce71df38ddb68ba305623aa1585 else 0) else (if j < 447 then (if j = 444 then 0x8000156aa5bb94d8a1a348e6f676df855d4 else 0) else (if j = 447 then 0x80001592abae16a87db24b26b67ece87dd3 else 0))) else (if j < 456 then (if j = 448 then 0x800014968eca11a99dab4666b676ed859d4 else 0) else (if j < 457 then (if j = 456 then 0x800015b2a2bb0ff8c9d94626e6a2d785ddd else 0) else (if j = 457 then 0x800014dacabb92b7eded456756bedd821d7 else 0))))) else (if j < 472 then (if j < 469 then (if j < 467 then (if j = 466 then 0x8000170a658de4a771807ca7f99a435b573 else 0) else (if j < 468 then (if j = 467 then 0x80001706298963c8a9907ca7d97a445cd76 else 0) else (if j = 468 then 0x800017222e96a53881407da7d9d63d58175 else 0))) else (if j < 470 then (if j = 469 then 0x800017725696a128195f7e27a9b62f5c57e else 0) else (if j < 471 then (if j = 470 then 0x8000165a7086e1a8a5a17a292962455ed67 else 0) else (if j = 471 then 0x8000161a8f95e208895779e9d9a23a5c560 else 0)))) else (if j < 475 then (if j < 473 then (if j = 472 then 0x800016f22c946229c53b7ca8d9a6385a172 else 0) else (if j < 474 then (if j = 473 then 0x8000158a498b65e98d6e7a29998a5759957 else 0) else (if j = 474 then 0x8000164a649f62c9750a7b6999de3459563 else 0))) else (if j < 520 then (if j < 476 then (if j = 475 then 0x800014e67c90a3d99570782a79964b5c94c else 0) else (if j = 476 then 0x800016524d92a228c5867b2839aa3f5ed66 else 0)) else (if j < 523 then (if j = 520 then 0x8001618fff96d5fbf0ee641a29dd409a2c1 else 0) else (if j = 523 then 0x80001327528f9acae143661a39c94499abc else 0)))))) else (if j < 573 then (if j < 567 then (if j < 564 then (if j < 527 then (if j = 524 then 0x800012ab7ca55c4a20f85f5a9a294a97abb else 0) else (if j < 562 then (if j = 527 then 0x8000144af2931bea61596699c9b5519b6af else 0) else (if j = 562 then 0x80381607ff8b1895dd556bfa76825259d49 else 0))) else (if j < 565 then (if j = 564 then 0x803755a3ff7d1a5675646fba068a4159d50 else 0) else (if j < 566 then (if j = 565 then 0x8037662bff885a46192d6ff9f68a2f5a962 else 0) else (if j = 566 then 0x8036b58fff7d5876f96573f956823058566 else 0)))) else (if j < 570 then (if j < 568 then (if j = 567 then 0x8036a677ff8a16c679327077e696455d15e else 0) else (if j < 569 then (if j = 568 then 0x8036e633ff8898667531733886862a5b570 else 0) else (if j = 569 then 0x8036b5ffff8996568d5570f906864059564 else 0))) else (if j < 571 then (if j = 570 then 0x803875b3ff925c44dd536c3ba65a365a55a else 0) else (if j < 572 then (if j = 571 then 0x803815dbff945905ad406efaf6622f57d6b else 0) else (if j = 572 then 0x80387573ff9398c5497b6b3b565a5258150 else 0))))) else (if j < 759 then (if j < 756 then (if j < 574 then (if j = 573 then 0x8038763fff9b5a64e9276bfa966a385b163 else 0) else (if j < 754 then (if j = 574 then 0x8037a5e3ff8cd9c5b94e7038c682425c95b else 0) else (if j = 754 then 0x800016f6aa8ed5d7f60687e90851ba50a3f else 0))) else (if j < 757 then (if j = 756 then 0x800017929f7fd5b7a63a88e907fdc550643 else 0) else (if j < 758 then (if j = 757 then 0x8000183aa2931466aa1489a8b801d34ee3c else 0) else (if j = 758 then 0x800018ee6d895515da6b8ba7a7addc51a46 else 0)))) else (if j < 766 then (if j < 761 then (if j = 759 then 0x800018be9385943646528c2857b5e04ee3e else 0) else (if j < 762 then (if j = 761 then 0x800017d6ba8f55e79dd089294815cf4fe31 else 0) else (if j = 762 then 0x80001732be87d3587e0489a8d869c64ce38 else 0))) else (if j < 781 then (if j < 767 then (if j = 766 then 0x800016f2697a5aa99ddf8326477e3c63de0 else 0) else (if j = 767 then 0x800016f649861fe9399485e5d75a3f6c9bf else 0)) else (if j < 782 then (if j = 781 then 0x800017a23d885cb8e1b787a587a63466dcd else 0) else (if j = 782 then 0x8000176e1796a0b88187892517b2336cdb2 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 405 oHint uHint (405+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 405 oHint uHint (405+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 405 oHint uHint (405+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 405 oHint uHint (405+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 405 oHint uHint (405+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 405 oHint uHint (405+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 405 oHint uHint (405+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 405 oHint uHint (405+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 405 oHint uHint (405+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 405 oHint uHint (405+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 405 oHint uHint (405+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 405 oHint uHint (405+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 405 oHint uHint (405+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 405 oHint uHint (405+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 405 oHint uHint (405+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 405 oHint uHint (405+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 405 oHint uHint (405+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 405 oHint uHint (405+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 405 oHint uHint (405+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 405 oHint uHint (405+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 405 oHint uHint (405+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 405 oHint uHint (405+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 405 oHint uHint (405+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 405 oHint uHint (405+k)) 368 10 := by
  decide +kernel


theorem checked : Rows 405 406 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368)))))

end Row405

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
