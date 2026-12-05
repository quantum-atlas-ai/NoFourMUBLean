import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row205

private def oHint (j : Nat) : Nat := (if j < 767 then (if j < 519 then (if j < 514 then (if j = 513 then 0xc0d6a847662ad9978e6b5beb42f609ffd2a else 0) else (if j < 515 then (if j = 514 then 0xc05687fb7d2e5707628c5daa828a10ffd45 else 0) else (if j = 515 then 0xc198389b73239d768a695ceb12f20fffd27 else 0))) else (if j < 598 then (if j = 519 then 0xbf57282f8c22db371e6e5c2952a61fffd4b else 0) else (if j < 766 then (if j = 598 then 0xc0980833722458a7b6805ea902f214ffd3b else 0) else (if j = 766 then 0x690ce6b7ff37cf69b61dc6e1933c926d7df else 0)))) else (if j < 780 then (if j < 778 then (if j = 767 then 0x730ad717ff3291aa85c0d3a163306377fb8 else 0) else (if j < 779 then (if j = 778 then 0x6c0b4707ff3a4e399a17ce61a3408a67fdb else 0) else (if j = 779 then 0x768c069fff3a506a5ddfcf2122f8807bbb0 else 0))) else (if j < 781 then (if j = 780 then 0x78c9671bff3c0eea19e1db2163087070fb2 else 0) else (if j < 782 then (if j = 781 then 0x708c1747ff3f5018ee00ca201304a0733d3 else 0) else (if j = 782 then 0x7e4a775bff3f11197dc9d79f92cc877cfa6 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 626 then (if j < 283 then (if j < 214 then (if j < 210 then (if j < 208 then (if j = 207 then 0x803ff4628bc1dbc9095f8e9fc3f20469f2a else 0) else (if j < 209 then (if j = 208 then 0x803ff4d2c7ac1f182162866023fdf471f35 else 0) else (if j = 209 then 0x803ff46a95d7963975398ea0b3be076732d else 0))) else (if j < 212 then (if j < 211 then (if j = 210 then 0x803ff4c6cdc05a488d3e86e133c1f76e339 else 0) else (if j = 211 then 0x803ff49e67c41b0a49288ce1539dd06ff48 else 0)) else (if j < 213 then (if j = 212 then 0x803ff556c9ab5ec8f11383a113d9d672755 else 0) else (if j = 213 then 0x803ff51ab4d31479c1088822838de66bf43 else 0)))) else (if j < 275 then (if j < 270 then (if j < 264 then (if j = 214 then 0x803ff62e97b61829892686a223eddc6af48 else 0) else (if j = 264 then 0x803e5ffcd47b5b5376a552ab78a93ab15c9 else 0)) else (if j < 274 then (if j = 270 then 0x8036cffd9f6dde064d39ce2078a170565c0 else 0) else (if j = 274 then 0x803946ea435d001e16f8a5e4d47084afaca else 0))) else (if j < 278 then (if j < 277 then (if j = 275 then 0x8034f5ba386a001eb2f79fe2a4fccda62b8 else 0) else (if j = 277 then 0x80366762415f801e12d59de3c50cbea52c1 else 0)) else (if j < 280 then (if j = 278 then 0x803ec6064946801f0f45b1a5f3c81ab86fe else 0) else (if j = 280 then 0x8037267a2569c01e62eda4a3f494a2a62d9 else 0))))) else (if j < 420 then (if j < 353 then (if j < 337 then (if j < 309 then (if j = 283 then 0x803ff82e7432822d6f24b067141808b6afd else 0) else (if j = 309 then 0x803926424d53401e8324a76394ac82a9ae3 else 0)) else (if j < 351 then (if j = 337 then 0x800014d600a5a4577e156863384981c6d74 else 0) else (if j = 351 then 0x800ed4a66c9220fffc1271a0e7f9dcacd9b else 0))) else (if j < 355 then (if j < 354 then (if j = 353 then 0x800b144a629366af48016f61883de0afd7f else 0) else (if j = 354 then 0x800cf4ae6990a80e98017021a831e2ad188 else 0)) else (if j < 397 then (if j = 355 then 0x800954be53952b2dd8016e226891e2add6b else 0) else (if j = 397 then 0x8000149ab42b2afa264552282472419d25a else 0)))) else (if j < 621 then (if j < 619 then (if j < 510 then (if j = 420 then 0x80001b1636aed77429cf8fe5d9ca5d6ccd1 else 0) else (if j = 510 then 0x803ff52d6b8b28a81686731f798a7e18eef else 0)) else (if j < 620 then (if j = 619 then 0x800019de75692167b579a1e6e82d508b573 else 0) else (if j = 620 then 0x800019766685dba7d57f9fe428955488d9c else 0))) else (if j < 623 then (if j < 622 then (if j = 621 then 0x80001a46537f5f77d93ba4a4f86d3f89196 else 0) else (if j = 622 then 0x800019923f7421587961a1a5d8513f8e588 else 0)) else (if j < 624 then (if j = 623 then 0x80001956536423f7cd9fa026d835548d56e else 0) else (if j = 624 then 0x8000195e6276dd38a177a02558494c8f188 else 0)))))) else (if j < 712 then (if j < 664 then (if j < 659 then (if j < 628 then (if j < 627 then (if j = 626 then 0x8000199e298b1cc8456ba1e2f8b54c889aa else 0) else (if j = 627 then 0x800019ba398d1b08f53ba2a368893e8c9ab else 0)) else (if j < 629 then (if j = 628 then 0x800019a61969a4b85d7da225d8414c8e97a else 0) else (if j = 629 then 0x800019262d7d1dd9396ea02488614490995 else 0))) else (if j < 661 then (if j < 660 then (if j = 659 then 0x800018ea3e742128259b862528c17690da8 else 0) else (if j = 660 then 0x800018d67f662497499986a5c87d5e8f9c9 else 0)) else (if j < 662 then (if j = 661 then 0x800018965d72227701ce8865d89552901c6 else 0) else (if j = 662 then 0x800019723f7b9e0791b18be5a8e5688a1ac else 0)))) else (if j < 668 then (if j < 666 then (if j < 665 then (if j = 664 then 0x8000194a5d7060f73db08aa5c8ad5d8cdbb else 0) else (if j = 665 then 0x8000194e627c6127b55989e4a8f572895b8 else 0)) else (if j < 667 then (if j = 666 then 0x8000193e767b5d86f9b68aa6f8d95985dbe else 0) else (if j = 667 then 0x8000195a9673a0b659a38aa698b55485dd4 else 0))) else (if j < 710 then (if j < 669 then (if j = 668 then 0x8000188e81776347557484e578c5688bdc8 else 0) else (if j = 669 then 0x800018b2627f5eb649f88b26f8c142899c8 else 0)) else (if j < 711 then (if j = 710 then 0x803ff858e99d5ee93252815ec81deee1097 else 0) else (if j = 711 then 0x803ff6db135522e93568c95ae814e579e61 else 0))))) else (if j < 770 then (if j < 764 then (if j < 762 then (if j < 719 then (if j = 712 then 0x803ff55ebb74e2da156acc1c5788e379e66 else 0) else (if j = 719 then 0x8038a74401e5afa5723f5f9d3aaf84658ef else 0)) else (if j < 763 then (if j = 762 then 0x8000197e039954fb2121bfd91a9d6467dbc else 0) else (if j = 763 then 0x803ff9bfd70f23e87524c8199868e777e6a else 0))) else (if j < 768 then (if j < 765 then (if j = 764 then 0x80363af791006248417fb119e86d5678e4b else 0) else (if j = 765 then 0x80312b8b640064b7918aa5dba855777ae34 else 0)) else (if j < 769 then (if j = 768 then 0x803ff7675a45e1a9ad32cbdb27f4df77e6d else 0) else (if j = 769 then 0x803ff8af5d29e0094982c898885d0877262 else 0)))) else (if j < 774 then (if j < 772 then (if j < 771 then (if j = 770 then 0x803ff7731b4b1d9a5172cc99c7cd0576e6a else 0) else (if j = 771 then 0x803ff5fb1b4fa30a0d77d0db87bcec79e4a else 0)) else (if j < 773 then (if j = 772 then 0x803ff893bb05a2c98d7dce9a5850f57364f else 0) else (if j = 773 then 0x803ff7876036de0a9d5ed01a77c8fd74e63 else 0))) else (if j < 776 then (if j < 775 then (if j = 774 then 0x803ff5b70d5ddfeaf158d09bc770f576a63 else 0) else (if j = 775 then 0x803ff7d369362538a550cd5a4810e87ea45 else 0)) else (if j < 777 then (if j = 776 then 0x803ff923831fded9d158cc5878050f7965d else 0) else (if j = 777 then 0x803ffa03c015e2a90101c7d8a829057ba5f else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 205 oHint uHint (205+k)) 576 2 := by
  decide +kernel


theorem checked : Rows 205 206 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 (append_segment pass480 pass496))) (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))))))

end Row205

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
