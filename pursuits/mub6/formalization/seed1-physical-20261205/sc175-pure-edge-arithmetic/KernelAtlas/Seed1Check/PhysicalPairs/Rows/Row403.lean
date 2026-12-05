import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row403

private def oHint (j : Nat) : Nat := (if j < 661 then (if j < 452 then (if j < 449 then (if j < 442 then (if j = 441 then 0x3ad4c3ef7c6966e5da031eab0447ff8b58b else 0) else (if j = 442 then 0x37d0624bbf6ea008b5c9166b7313ffa119c else 0)) else (if j < 450 then (if j = 449 then 0x3b8cd33fee5b644759bd02a973b7ffa19e5 else 0) else (if j < 451 then (if j = 450 then 0x3890b39bc2626336b1f20dabb3e7ff98da6 else 0) else (if j = 451 then 0x3d0f32c3c467a39799d012694397ff9edba else 0)))) else (if j < 455 then (if j < 453 then (if j = 452 then 0x3b9354738c5e68f53a0413aac4b7ff879b0 else 0) else (if j < 454 then (if j = 453 then 0x3c8f4387a55fa7260e091069d43bff909c9 else 0) else (if j = 454 then 0x39cba323f85aa097b9e2006b6373eaa7dd8 else 0))) else (if j < 659 then (if j = 455 then 0x428ba2e7ff6060e861a20628f38fdcafdd3 else 0) else (if j < 660 then (if j = 659 then 0xfae92fa1ea0dd4cfd0b1fe0b961cebffcf5 else 0) else (if j = 660 then 0xf3697efa1c0057cf90bef80a2700cef014c else 0))))) else (if j < 666 then (if j < 663 then (if j < 662 then (if j = 661 then 0xfb2a1f39da0d148f88f4ffca66bcbef9522 else 0) else (if j = 662 then 0xefa88eb1f51b91ff1905ffcee5cd24eb8de else 0)) else (if j < 664 then (if j = 663 then 0xfa285ffdc41a910f00fcfccc963d30fb0ac else 0) else (if j < 665 then (if j = 664 then 0xf128deae050d540f4903ffccf668edeb114 else 0) else (if j = 665 then 0xecaade1e2c1a54df98aaffcdb5ad0ce911e else 0)))) else (if j < 669 then (if j < 667 then (if j = 666 then 0xf32a5f561516518f4ccaffcbf62d36eecdb else 0) else (if j < 668 then (if j = 667 then 0xeceaae86340e53df40e1ffcbb69905e2528 else 0) else (if j = 668 then 0xf6ac4f022211568ffc6bfd893660e8f7932 else 0))) else (if j < 670 then (if j = 669 then 0xf72aaf35ce1e919ec91bffcc56650cf38dc else 0) else (if j < 671 then (if j = 670 then 0xe22b5dc1bf3e0e6d559affd0862d08db507 else 0) else (if j = 671 then 0xef2b6d6db62a962e3551ffca6700c0e7d52 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 506 then (if j < 469 then (if j < 448 then (if j < 445 then (if j < 444 then (if j = 443 then 0x800015c295a51a2815bf48e515b71d8b9c7 else 0) else (if j = 444 then 0x8000153ea0c094d8e58f41259573448c5c9 else 0)) else (if j < 446 then (if j = 445 then 0x800015faa7afd477e1dd4265b5d32589dd0 else 0) else (if j < 447 then (if j = 446 then 0x8000159e5bb7950961bd44e4e59b368bdcb else 0) else (if j = 447 then 0x8000156ea7b256c8b99f43a575872f8e9c6 else 0)))) else (if j < 457 then (if j < 456 then (if j = 448 then 0x8000146a84cfd199e9983ee54577518d1c8 else 0) else (if j = 456 then 0x800015929bc04fa905ca3e65a5b3358c9d1 else 0)) else (if j < 466 then (if j = 457 then 0x800014aec6c0928829de3d2605c741889ca else 0) else (if j < 468 then (if j = 466 then 0x8000170e5f8ba507598c7626d9027e5f979 else 0) else (if j = 468 then 0x800017222b93e598615076a6b93a7a5cd7b else 0))))) else (if j < 474 then (if j < 471 then (if j < 470 then (if j = 469 then 0x800017725093e1a7fd6e7766791a6a60d84 else 0) else (if j = 470 then 0x8000165e6a84621891ae72a818c6816316e else 0)) else (if j < 472 then (if j = 471 then 0x800016268792e298656772a8a8fe7960d68 else 0) else (if j < 473 then (if j = 472 then 0x800016ee27912289a94d74a7c902775f178 else 0) else (if j = 473 then 0x8000158e4688a6396d7c71e8a8f2935e15e else 0)))) else (if j < 476 then (if j < 475 then (if j = 474 then 0x8000164e5d9c2339511d73a87936735e16b else 0) else (if j = 475 then 0x800014f2758da43975806fa978f28a61155 else 0)) else (if j < 504 then (if j = 476 then 0x8000165648902298a9947427591e7362d6e else 0) else (if j < 505 then (if j = 504 then 0x800015c667a956f92dcb4764d5b3208ddca else 0) else (if j = 505 then 0x800014b67fb317c8ddd744e525bb338a5c5 else 0)))))) else (if j < 574 then (if j < 566 then (if j < 523 then (if j < 520 then (if j = 506 then 0x8000154ab6a6586761ff4565a60317881cb else 0) else (if j = 520 then 0x800041bfff9654cc20ed66d708fd9f9e6ae else 0)) else (if j < 562 then (if j = 523 then 0x8000137b458e9a0aed4b69d7b8f59d9bea3 else 0) else (if j < 565 then (if j = 562 then 0x8037562fff899785d1665f3a95eaab5a944 else 0) else (if j = 565 then 0x8036b64fff8699460540643a35ee845b15a else 0)))) else (if j < 568 then (if j < 567 then (if j = 566 then 0x803625b3ff7b9786e57668b9a5ee8258d5e else 0) else (if j = 567 then 0x8035e69fff8895c6694364f8160e955d558 else 0)) else (if j < 569 then (if j = 568 then 0x80363663ff86d7665d436838d5fa7a5bd68 else 0) else (if j < 573 then (if j = 569 then 0x8036062fff87d5467966657935fa9059d5d else 0) else (if j = 573 then 0x8037a66fff98d934dd3a5fbab5d28f5bd5d else 0))))) else (if j < 759 then (if j < 756 then (if j < 754 then (if j = 574 then 0x8036f613ff8b18b5a95e6539460a865cd57 else 0) else (if j = 754 then 0x8000176a9c8c5637aa0b8427c73e1756231 else 0)) else (if j < 757 then (if j = 756 then 0x800017fe8f7d16475e4285a7b6ee2256a32 else 0) else (if j < 758 then (if j = 757 then 0x800018a6959114b65a1b86a786ea2d5462f else 0) else (if j = 758 then 0x800019565d8655759675896656963457a37 else 0)))) else (if j < 767 then (if j < 761 then (if j = 759 then 0x8000191a858394a60a598a6756c62555232 else 0) else (if j < 766 then (if j = 761 then 0x8000183aad8e16474dd685a807062955624 else 0) else (if j = 766 then 0x800016b252795c8a35c57e2406a6a76edb6 else 0))) else (if j < 781 then (if j = 767 then 0x800016be2f84e1b9d17f8123a686a977194 else 0) else (if j < 782 then (if j = 781 then 0x8000176622875eb9759f82a336d29d719a3 else 0) else (if j = 782 then 0x80001731f89562b9197484a2d6e69b77588 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 403 oHint uHint (403+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 403 oHint uHint (403+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 403 oHint uHint (403+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 403 oHint uHint (403+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 403 oHint uHint (403+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 403 oHint uHint (403+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 403 oHint uHint (403+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 403 oHint uHint (403+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 403 oHint uHint (403+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 403 oHint uHint (403+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 403 oHint uHint (403+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 403 oHint uHint (403+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 403 oHint uHint (403+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 403 oHint uHint (403+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 403 oHint uHint (403+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 403 oHint uHint (403+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 403 oHint uHint (403+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 403 oHint uHint (403+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 403 oHint uHint (403+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 403 oHint uHint (403+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 403 oHint uHint (403+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 403 oHint uHint (403+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 403 oHint uHint (403+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 403 oHint uHint (403+k)) 368 12 := by
  decide +kernel


theorem checked : Rows 403 404 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368)))))

end Row403

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
