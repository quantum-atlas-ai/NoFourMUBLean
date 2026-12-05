import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row112

private def oHint (j : Nat) : Nat := (if j < 440 then (if j < 409 then (if j < 406 then (if j < 404 then (if j = 403 then 0x4bea485dc2d8aa15c4c03b5a59a7ff49dd2 else 0) else (if j < 405 then (if j = 404 then 0x4c2b7859d5de2a5588a4359b8973ff499e3 else 0) else (if j = 405 then 0x47aa5891b8dce80614be369a59dfff451e7 else 0))) else (if j < 407 then (if j = 406 then 0x476b48bdbee229a588a22e5bb9dbff451f2 else 0) else (if j < 408 then (if j = 407 then 0x48aa28c5aadbeaa5a0b5349afa0bff465d5 else 0) else (if j = 408 then 0x46e918f195da2895e8d53819aa43ff45dd0 else 0)))) else (if j < 412 then (if j < 410 then (if j = 409 then 0x4b2a1861b5e1e795ccd037dc498bff441dc else 0) else (if j < 411 then (if j = 410 then 0x4b2b7859cde7680590ae305dd953ff42df3 else 0) else (if j = 411 then 0x466978d198e56685e4d1329c09f3ff40de6 else 0))) else (if j < 414 then (if j < 413 then (if j = 412 then 0x466888bd96e124f658e53a1a89fbff419dc else 0) else (if j = 413 then 0x41a8494972e3659640db32d9ea93ff401e0 else 0)) else (if j < 415 then (if j = 414 then 0x4768e89d97df277644d138db39f7ff419d6 else 0) else (if j = 415 then 0x486a9881b6e2ea65b49d309d59bfff415e5 else 0))))) else (if j < 665 then (if j < 661 then (if j < 659 then (if j = 440 then 0x2aa0ea78712cf80483a4964e42e7ff0afd4 else 0) else (if j < 660 then (if j = 659 then 0x579087b3856e0d55c68a2de9670e0e33fff else 0) else (if j = 660 then 0x5e8fd857835e8f25d6802cac26d60030fff else 0))) else (if j < 663 then (if j < 662 then (if j = 661 then 0x620fc8175c6c8da552b9306a9671f83c3ff else 0) else (if j = 662 then 0x509097bba4728bf5069c2428078e2135fff else 0)) else (if j < 664 then (if j = 663 then 0x569077a383750b2532bc2ca82716073b7ff else 0) else (if j = 664 then 0x5750780f8f694dc53a97282a073e0d343ff else 0)))) else (if j < 668 then (if j < 666 then (if j = 665 then 0x53cf17f3ac6b4cb59a7120aa2756342f7ff else 0) else (if j < 667 then (if j = 666 then 0x530f3803a96b4b056a9820aa777e242fbff else 0) else (if j = 667 then 0x56cf0857ac60cda53a8d1f2c17721c2d7ff else 0))) else (if j < 670 then (if j < 669 then (if j = 668 then 0x5d4e88038b664de5ee7b282c06d6172ffff else 0) else (if j = 669 then 0x5e4f47e367750bc4b6dd2ba926ae0040fff else 0)) else (if j < 671 then (if j = 670 then 0x518ec78b6f854da2a71218a9e7be24363ff else 0) else (if j = 671 then 0x66ce3753406bd25456fd2a6db5f2043afff else 0))))))

private def uHint (j : Nat) : Nat := (if j < 191 then (if j < 147 then (if j < 137 then (if j < 133 then (if j < 129 then (if j = 128 then 0x80001852847a99ca494f802487263e65220 else 0) else (if j < 130 then (if j = 129 then 0x800017fa788edb69793c80647742396820f else 0) else (if j = 130 then 0x800017ca58829ad931b380a597623860e13 else 0))) else (if j < 135 then (if j < 134 then (if j = 133 then 0x800017ea3088d687c25a8b2599e57d56230 else 0) else (if j = 134 then 0x800018f25d9695d6820d8c65e98d9a5761f else 0)) else (if j < 136 then (if j = 135 then 0x800017b2838f5058523b88a68a397853229 else 0) else (if j = 136 then 0x8000166e537e1469ce6388a63a715a55231 else 0)))) else (if j < 141 then (if j < 139 then (if j < 138 then (if j = 137 then 0x8000171e219897984a2989a50a4d7159a26 else 0) else (if j = 138 then 0x800017b282a1d4173df88765ea1d8459e1d else 0)) else (if j < 140 then (if j = 139 then 0x800014268248e5fa625b4b28b4ba9092242 else 0) else (if j = 140 then 0x800014faa8566549b9fd4ca875327a8d24d else 0))) else (if j < 145 then (if j < 144 then (if j = 141 then 0x8000138e8b6027d9ba254e2814da808e657 else 0) else (if j = 144 then 0x800015c26b4d61c97a794fe7d52e7991e37 else 0)) else (if j < 146 then (if j = 145 then 0x8000165e4546a3c862ba5127b5327b92a2d else 0) else (if j = 146 then 0x8000154a7561e398e64152a7654a6c8de4a else 0))))) else (if j < 157 then (if j < 153 then (if j < 148 then (if j = 147 then 0x80001536315825f94e725267551e7f8f63d else 0) else (if j < 152 then (if j = 148 then 0x800014ae7954e858aa5a4de834ee838e64c else 0) else (if j = 152 then 0x800018a25f881a78e17a852527723260a0c else 0))) else (if j < 155 then (if j < 154 then (if j = 153 then 0x8000186a76971757a9b68426f7d21458219 else 0) else (if j = 154 then 0x800019526f8c15670df588a7d7f20550620 else 0)) else (if j < 156 then (if j = 155 then 0x800018ce3f971a7729c388a657d21e5adfb else 0) else (if j = 156 then 0x800019f22e88d4e54e928ca95851f747a10 else 0)))) else (if j < 162 then (if j < 160 then (if j < 158 then (if j = 157 then 0x8000196a3e7ed7968e52892837f20a4fe15 else 0) else (if j = 158 then 0x8000185e2b8d5b47bde7856627ae2d5c9ff else 0)) else (if j < 161 then (if j = 160 then 0x800018928385d7481dc88367579a1258227 else 0) else (if j = 161 then 0x8000190a48881b7761c7896667961e5cdff else 0))) else (if j < 189 then (if j < 164 then (if j = 162 then 0x800018e64e8ed7a64a32876888020550e12 else 0) else (if j = 164 then 0x8000198239925975fa0c8da7d7de06569f6 else 0)) else (if j < 190 then (if j = 189 then 0x800017ea5e7f9428fa2a8be64a097954622 else 0) else (if j = 190 then 0x800017d6949510c8a5ed89a66a497d55618 else 0)))))) else (if j < 510 then (if j < 272 then (if j < 194 then (if j < 192 then (if j = 191 then 0x8000165e278f18699e1a89654a855d5ae23 else 0) else (if j < 193 then (if j = 192 then 0x800017fa718d167782158a2689b98358a22 else 0) else (if j = 193 then 0x8000163276979449061a8766aa595c5ce1a else 0))) else (if j < 231 then (if j < 229 then (if j = 194 then 0x8000177e8489d568fde18a66da01735a614 else 0) else (if j = 229 then 0x80001c5e7d525ce8d524831bd58e66ae9b0 else 0)) else (if j < 232 then (if j = 231 then 0x80001b3eab42e1c9211a7d1c256666b05c4 else 0) else (if j = 232 then 0x80001bf6685b623868f5839c45727dab5a1 else 0)))) else (if j < 277 then (if j < 274 then (if j < 273 then (if j = 272 then 0x8000184565a1820cfea9a1d6ea8cf7742a4 else 0) else (if j = 273 then 0x80062779b799801e2280991859fd3174e99 else 0)) else (if j < 276 then (if j = 274 then 0x8000198176960fd95a81a1578a11227be71 else 0) else (if j = 276 then 0x800017fd73a1402dda94a096ea74f975aa8 else 0))) else (if j < 291 then (if j < 280 then (if j = 277 then 0x800019658793c9bb1e72a296ba01157be8a else 0) else (if j = 280 then 0x800019058b98903a6e379e17fa09297ce6e else 0)) else (if j < 397 then (if j = 291 then 0x80001a216f9359482a22a118299d3684650 else 0) else (if j = 397 then 0x803ff5893f9b2a3a0dcd3b46bd52838c293 else 0))))) else (if j < 612 then (if j < 608 then (if j < 586 then (if j = 510 then 0x803ffbc4dda60e9b79d7aca0055ad24e5ea else 0) else (if j < 588 then (if j = 586 then 0x800017ae71669d5f9051a16546b2827a512 else 0) else (if j = 588 then 0x8003376674661aaffc729e6566da827711f else 0))) else (if j < 610 then (if j < 609 then (if j = 608 then 0x800016da1199e5484d668ba11b121350da8 else 0) else (if j = 609 then 0x8000185dd78fa6281d6790201aea124d9bf else 0)) else (if j < 611 then (if j = 610 then 0x8000174e5aa21ff6cd928a5f9b1e0953dc3 else 0) else (if j = 611 then 0x800017ce3294e137a9858de04af208515c1 else 0)))) else (if j < 674 then (if j < 616 then (if j < 615 then (if j = 612 then 0x800016861fa5a0c945478b620b3a01509a3 else 0) else (if j = 615 then 0x8000191e6fa3deb55d708c9e5b06094f1ea else 0)) else (if j < 618 then (if j = 616 then 0x800018361ba2e467b1158ca0cb221349dc3 else 0) else (if j = 618 then 0x8000189ddfb1a1c775339060dae5f0549ba else 0))) else (if j < 703 then (if j < 676 then (if j = 674 then 0x800018ed52a4e40696076850b9da5b93630 else 0) else (if j = 676 then 0x800018913e95e2d7d631651149965096e41 else 0)) else (if j < 705 then (if j = 703 then 0x803884a66669976e45c48051060df3ffd7f else 0) else (if j = 705 then 0x8039b86a0444581d81ef8610963ddcffd79 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 112 oHint uHint (112+k)) 656 15 := by
  decide +kernel


theorem checked : Rows 112 113 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 pass432) (append_segment pass448 (append_segment pass464 pass480)))) (append_segment (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))) (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))))))

end Row112

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
