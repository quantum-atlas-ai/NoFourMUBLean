import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row164

private def oHint (j : Nat) : Nat := (if j < 206 then (if j < 200 then (if j < 198 then (if j < 197 then (if j = 196 then 0x47db1b4c4e73e25ac65ba59bdc4e758a401 else 0) else (if j = 197 then 0x49db1a703e75a5ea5e79a41cdc0e778b401 else 0)) else (if j < 199 then (if j = 198 then 0x49d8db105d772509c265a1db8c868e86001 else 0) else (if j = 199 then 0x4e58aa64377d686986749b1c2c629e87c01 else 0))) else (if j < 204 then (if j < 201 then (if j = 200 then 0x4d998a301d77a7ba428d9fdd3bf2868b801 else 0) else (if j = 201 then 0x4d57cb205a72e64992709b9b3c7ea188c01 else 0)) else (if j < 205 then (if j = 204 then 0x4f98bab01d76273a367f9b9c7c2e968b801 else 0) else (if j = 205 then 0x4a58db604a7222fa9e63a25b9c668589401 else 0)))) else (if j < 779 then (if j < 767 then (if j < 766 then (if j = 206 then 0x4d984a902383266a3e569f1c9c5a9186001 else 0) else (if j = 766 then 0xaca702027069e5f936c578636c0e7a00670 else 0)) else (if j < 778 then (if j = 767 then 0xad26d1fe6869657972c879a4ebde7100669 else 0) else (if j = 778 then 0xaaa7d1ce767125e94aab7962bc368a0065f else 0))) else (if j < 781 then (if j < 780 then (if j = 779 then 0xad6731f6686b25190ae479257bea640066c else 0) else (if j = 780 then 0xaaa7919a6b74e5895ab57aa43c167b00658 else 0)) else (if j < 782 then (if j = 781 then 0xaae7925e756ca5292aae77a3cc26790066a else 0) else (if j = 782 then 0xabe7123a686ea4394ac379a59bf26600665 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 415 then (if j < 300 then (if j < 282 then (if j < 276 then (if j < 273 then (if j < 272 then (if j = 222 then 0x803ff6b57cb1e9c4d24192ded3ce079ca59 else 0) else (if j = 272 then 0x8001651942a60bf86bff908df8d64e29bc3 else 0)) else (if j < 274 then (if j = 273 then 0x8004b5956ba488285bff904fc8aa4932b93 else 0) else (if j < 275 then (if j = 274 then 0x8000169166961736339891cee8e64c2b3a2 else 0) else (if j = 275 then 0x800015f1529d53f65fe091cdd8de5525fc1 else 0)))) else (if j < 278 then (if j < 277 then (if j = 276 then 0x800015d936a410775be0934e990a50263ac else 0) else (if j = 277 then 0x80001741699356d6477593d068e6452e779 else 0)) else (if j < 279 then (if j = 278 then 0x800016394994dab5efaa908e58d258267ba else 0) else (if j < 280 then (if j = 279 then 0x800016b966975ed57f40908fe916512cb7d else 0) else (if j = 280 then 0x800016c964999bd5d34e929019224c2c377 else 0))))) else (if j < 295 then (if j < 292 then (if j < 284 then (if j = 282 then 0x800016e169915e556f54908fa8ea512cf89 else 0) else (if j = 284 then 0x800017197195237546ea9011591e5430b50 else 0)) else (if j < 293 then (if j = 292 then 0x803ffc29ce59146b11baa8d768ea1aa5cff else 0) else (if j < 294 then (if j = 293 then 0x80001a72469363542d90ab64c8063d47da8 else 0) else (if j = 294 then 0x80001aee6a9929027548afe627de3442da4 else 0)))) else (if j < 297 then (if j < 296 then (if j = 295 then 0x80001aa2599a6da2dd00b125378e39421bf else 0) else (if j = 296 then 0x80001aae74a23101c0d3b16677723640db7 else 0)) else (if j < 298 then (if j = 297 then 0x80001a8a85a26e52c4b3af2637de33401b0 else 0) else (if j < 299 then (if j = 298 then 0x80001a3a669ba6f4112aaa6538163a451ae else 0) else (if j = 299 then 0x80001a5e6b9660449d7aaa25d8423d45998 else 0)))))) else (if j < 333 then (if j < 305 then (if j < 302 then (if j < 301 then (if j = 300 then 0x800019ae4c99577671d3a4e4b88a484b192 else 0) else (if j = 301 then 0x80001a525a9527c37563a9e5b7ca3b485ad else 0)) else (if j < 303 then (if j = 302 then 0x80001a4e54905d44f1c8a825683a414a195 else 0) else (if j < 304 then (if j = 303 then 0x80001a9e598da683a975ace5d7c23b461a8 else 0) else (if j = 304 then 0x80001a9289986a2360f4ae6737d63640da1 else 0)))) else (if j < 308 then (if j < 306 then (if j = 305 then 0x800019ae56949f358597a4654836434a5a2 else 0) else (if j = 306 then 0x800018f647a08b18de16a02468d6564ed80 else 0)) else (if j < 313 then (if j = 308 then 0x800115a93fa5d0e6b7ff934df8ea57247bc else 0) else (if j < 332 then (if j = 313 then 0x800454e62f9323cffc198b9548ea32506df else 0) else (if j = 332 then 0x80001a6e74942674651dada5f7f63a42da5 else 0))))) else (if j < 378 then (if j < 335 then (if j < 334 then (if j = 333 then 0x800019c657969ea60173a6a4c85244485a5 else 0) else (if j = 334 then 0x800019d66390a585313fa7e577e63f481af else 0)) else (if j < 336 then (if j = 335 then 0x800019ea629417e68db3a665487a4848590 else 0) else (if j < 337 then (if j = 336 then 0x80001956599bd457a1b9a2a4d8ae4d48598 else 0) else (if j = 337 then 0x80001a0a7e96a2d55d20a32738023a4cd92 else 0)))) else (if j < 400 then (if j < 398 then (if j = 378 then 0x800019553b9d28a4de3897d10a36bb44e3b else 0) else (if j < 399 then (if j = 398 then 0x800019dad05ee6763d3cb093c6a25337f2c else 0) else (if j = 399 then 0x80001a13274aa985e50db49356925130f44 else 0))) else (if j < 401 then (if j = 400 then 0x8000193f4849ede51d13b29236ca642d74a else 0) else (if j < 402 then (if j = 401 then 0x80001a3b4138eab684f7b593f6764e2eb49 else 0) else (if j = 402 then 0x800018e2e15c29860552ae5356de5434b37 else 0))))))) else (if j < 494 then (if j < 482 then (if j < 465 then (if j < 462 then (if j < 458 then (if j = 415 then 0x803ffc817886de755e1cd69cf71e045c19f else 0) else (if j = 458 then 0x80001a418549a657927fa852661a3c8127a else 0)) else (if j < 463 then (if j = 462 then 0x8000195db34a63a6fad7a612661a2185e86 else 0) else (if j < 464 then (if j = 463 then 0x800018bdb55b60172ae5a394260e088a67d else 0) else (if j = 464 then 0x8000193d9f50e4078eaea492d6422782684 else 0)))) else (if j < 478 then (if j < 477 then (if j = 465 then 0x800019019b5421e742e9a5d296061485a97 else 0) else (if j = 477 then 0x80001aa2bd506466f54db154b67a5038725 else 0)) else (if j < 479 then (if j = 478 then 0x800019aee150a9959969af92f6e25f32b35 else 0) else (if j < 480 then (if j = 479 then 0x800019daaf5a6447654aae55668a453bb1f else 0) else (if j = 480 then 0x8000198ee6536966b91eb053f6925834f33 else 0))))) else (if j < 489 then (if j < 484 then (if j < 483 then (if j = 482 then 0x800019de8655e676b590ab5476d65b39f18 else 0) else (if j = 483 then 0x8000199aed40e9b67968af5406d25331f38 else 0)) else (if j < 487 then (if j = 484 then 0x80001a3e9d4de4078573ad95c69a473b718 else 0) else (if j < 488 then (if j = 487 then 0x803ff76602ed1db82c97aa17d36e384ef96 else 0) else (if j = 488 then 0x803ff7c643d860a7788eaa55b3d64943bb8 else 0)))) else (if j < 491 then (if j < 490 then (if j = 489 then 0x803ff829f5d8ddc8e893a997a3aa2549bb2 else 0) else (if j = 490 then 0x803ff77ddae12228d877af1613ae3947fa8 else 0)) else (if j < 492 then (if j = 491 then 0x803ff6ee36cea2e8509ca556d3c6264f3b2 else 0) else (if j < 493 then (if j = 492 then 0x803ff7be46c160178ceba69673fe36473b3 else 0) else (if j = 493 then 0x803ff7f5fdc861c860bcb0150406413f7b7 else 0)))))) else (if j < 509 then (if j < 499 then (if j < 496 then (if j < 495 then (if j = 494 then 0x803ff6b9f4d3a0883104a7d7d39e2a53f8b else 0) else (if j = 495 then 0x803ff62214db2387c0daa9d653ae4050f8d else 0)) else (if j < 497 then (if j = 496 then 0x803ff719e5e1205798f2b01643a24f49787 else 0) else (if j < 498 then (if j = 497 then 0x803ff6ea4ec164e734e1aa54641e4e44faf else 0) else (if j = 498 then 0x803ff741b8c8a33994c7ab96e3d61b4eba1 else 0)))) else (if j < 501 then (if j < 500 then (if j = 499 then 0x803ff72d91d8e0f934efafd723ae2f4df84 else 0) else (if j = 500 then 0x803ff5b60bc626183109a69683d2265778c else 0)) else (if j < 502 then (if j = 501 then 0x803ff679dfc9e648a8d6af94d3f63d4979c else 0) else (if j < 508 then (if j = 502 then 0x803ff6d5e7c2a347e934ad55c402414b786 else 0) else (if j = 508 then 0x800019619e53a187beb7a59336261b8727a else 0))))) else (if j < 550 then (if j < 547 then (if j < 532 then (if j = 509 then 0x800019a5794a2407eebca7d1a6222782694 else 0) else (if j = 532 then 0x800014be4ba529888d3468a0ba528872175 else 0)) else (if j < 548 then (if j = 547 then 0x800016a5f1a127b7d1706ea03a466972186 else 0) else (if j < 549 then (if j = 548 then 0x8000180d7ea326c71dbc765f6a365e71d83 else 0) else (if j = 549 then 0x800015d5d0aee9b7f9636d605a8a7674562 else 0)))) else (if j < 755 then (if j < 551 then (if j = 550 then 0x800015c1fda3267895786de03a5a6f73d77 else 0) else (if j < 649 then (if j = 551 then 0x80001745e89e648839756ee05a4a5575586 else 0) else (if j = 649 then 0x80001405ef9cddef60e65e5fc85a36cc910 else 0))) else (if j < 758 then (if j = 755 then 0x800015fabe99d688a1d07f266a65a050a2a else 0) else (if j < 762 then (if j = 758 then 0x8000167e9da75656662a7aa81a719f55210 else 0) else (if j = 762 then 0x80001457479a145ab15079a71a959149a52 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 164 oHint uHint (164+k)) 608 11 := by
  decide +kernel


theorem checked : Rows 164 165 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288))))) (append_segment (append_segment (append_segment (append_segment pass304 pass320) (append_segment pass336 (append_segment pass352 pass368))) (append_segment (append_segment pass384 pass400) (append_segment pass416 (append_segment pass432 pass448)))) (append_segment (append_segment (append_segment pass464 pass480) (append_segment pass496 (append_segment pass512 pass528))) (append_segment (append_segment pass544 pass560) (append_segment pass576 (append_segment pass592 pass608))))))

end Row164

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
