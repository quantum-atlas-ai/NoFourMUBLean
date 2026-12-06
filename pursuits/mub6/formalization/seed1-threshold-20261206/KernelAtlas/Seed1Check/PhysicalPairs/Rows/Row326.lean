import KernelAtlas.Seed1Check.PhysicalPairs.CachedBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row326

private def oHint (j : Nat) : Nat := (if j < 372 then (if j < 354 then (if j < 351 then (if j < 349 then (if j = 348 then 0xc0233cbd5686857ccddc9e96b7192dffd2e else 0) else (if j < 350 then (if j = 349 then 0xc2643c81618605fdcd99a1d5973d30ffd28 else 0) else (if j = 350 then 0xc463ecb146840c0d3177a495f760f9ffd47 else 0))) else (if j < 352 then (if j = 351 then 0xc8e5acb15b804cfe3520ab145764f3ffd4c else 0) else (if j < 353 then (if j = 352 then 0xc625bc5169820cbee0fba414c75521ffd35 else 0) else (if j = 353 then 0xc9e80cb5597a910e64e9ad14d730f4ffd47 else 0)))) else (if j < 357 then (if j < 355 then (if j = 354 then 0xc6a73c61667c506e70f0ab54e7510dffd2a else 0) else (if j < 356 then (if j = 355 then 0xc9a90cad6877142ed897ae54e6f91fffd20 else 0) else (if j = 356 then 0xcda97cbd5a77d1df10b8b7d39718fcffd2b else 0))) else (if j < 358 then (if j = 357 then 0xcd2aed0d6d73528f009cb69296f534ffd0d else 0) else (if j < 359 then (if j = 358 then 0xc5a95cad717590de0900ab93c75928ffd1c else 0) else (if j = 359 then 0xc5eaecb55170160dd0eeb19676f50dffd0b else 0))))) else (if j < 449 then (if j < 375 then (if j < 373 then (if j = 372 then 0xd0ec8d053d7093bf10c1c213d6e0e9ffd1e else 0) else (if j < 374 then (if j = 373 then 0xcfee1d654c6a561ee897c354965927ffcec else 0) else (if j = 374 then 0xc82c1ce15b6f932e20f5b453c73917ffd10 else 0))) else (if j < 441 then (if j = 375 then 0xd46d6d394d6fd0dfc0a8c85067110dffd0a else 0) else (if j < 442 then (if j = 441 then 0xc8ab7ce15a6e555e58cab7d526d12affcf1 else 0) else (if j = 442 then 0xc7ed5d6d7768d4ddd8c6b694a6796cffccf else 0)))) else (if j < 452 then (if j < 450 then (if j = 449 then 0xd6732de12f5ed51ffc8ee01285ed44f68b9 else 0) else (if j < 451 then (if j = 450 then 0xcd6dad3d5c6a52eee8c4c29266d93fffcda else 0) else (if j = 451 then 0xce315dd9485f16de90b5cb5525f954ffcaa else 0))) else (if j < 454 then (if j < 453 then (if j = 452 then 0xd5aebd4d2d6b138fbcacd19286a4f8ffcf0 else 0) else (if j = 453 then 0xd3f18d892664d4df78bad053269101ffce8 else 0)) else (if j < 455 then (if j = 454 then 0xd4313dcd4f65516f88b0cfcfc6bd4bffcc7 else 0) else (if j = 455 then 0xd234fe6d4454d3bf5cbcdd1255e17fffc69 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 477 then (if j < 400 then (if j < 344 then (if j < 341 then (if j < 340 then (if j = 338 then 0x803ffb6dc774a323f65d72e6e619e5ca13b else 0) else (if j = 340 then 0x803ffcca47651cf36e476d26e615f1c894c else 0)) else (if j < 342 then (if j = 341 then 0x803ff9e1966629541ebf74a69679dacd120 else 0) else (if j < 343 then (if j = 342 then 0x803ffaf1f84be384c2b36ee736a1e4c5536 else 0) else (if j = 343 then 0x803ffb22285820d44e8e71e5762e15cad1c else 0)))) else (if j < 346 then (if j < 345 then (if j = 344 then 0x803ffca1ab655d04ea8d70e89639e5c293b else 0) else (if j = 345 then 0x803ffb7646639d1552276de6263a06c254e else 0)) else (if j < 398 then (if j = 346 then 0x803ffcc9df4f1b64cec87167762e10c8d0b else 0) else (if j < 399 then (if j = 398 then 0x803c8ffdab531808298dfdd426a69b2d1c3 else 0) else (if j = 399 then 0x803cfffe1232dbc85561fcd336c29e265e6 else 0))))) else (if j < 429 then (if j < 422 then (if j < 401 then (if j = 400 then 0x803d3ffe1d2ddfe7e940fe5396be99249e8 else 0) else (if j = 401 then 0x803cbffe3c1dde18c54af6d366faa7249e9 else 0)) else (if j < 426 then (if j = 422 then 0x803ffb81425b64b493017268b675d4ce108 else 0) else (if j < 427 then (if j = 426 then 0x803ff481d1c38c4b9a54509c979b10e2871 else 0) else (if j = 427 then 0x803ff5c979db0c7a56464e1d879b0fdb48e else 0)))) else (if j < 435 then (if j < 432 then (if j = 429 then 0x803ff3fdb0a9d2dc7a62531ca7c303e7050 else 0) else (if j = 432 then 0x803ff5915fc58b8c026e531d87b72cd805b else 0)) else (if j < 440 then (if j = 435 then 0x803ff55cd3cbcf2be2bd535ed7eb24db033 else 0) else (if j < 459 then (if j = 440 then 0x803f225572c84dec1af34adfa7b304f9401 else 0) else (if j = 459 then 0x800017f66768a9f4e6247f63e626cc55618 else 0)))))) else (if j < 577 then (if j < 482 then (if j < 479 then (if j < 478 then (if j = 477 then 0x803c0ffd964a5768b1adf594f6e697305bc else 0) else (if j = 478 then 0x803c2ffdbe401b37f59ffad476da992b5c6 else 0)) else (if j < 480 then (if j = 479 then 0x803b3ffdb3491648f995f5d496eeb22c5b4 else 0) else (if j < 481 then (if j = 480 then 0x803bfffdc43fdcb8a558f754d6d6a32b5c4 else 0) else (if j = 481 then 0x803b9ffd615d1607f5dcf99526dea03199f else 0)))) else (if j < 484 then (if j < 483 then (if j = 482 then 0x803b0ffd5b5019585dc6f2d5f7029c32da2 else 0) else (if j = 483 then 0x803b6ffe0025dbc89596f4542722ae279cb else 0)) else (if j < 486 then (if j = 484 then 0x803aaffda53f96c90dbceed55726ad2fdac else 0) else (if j < 575 then (if j = 486 then 0x803aaffd655a5278a5eff115a712aa3618e else 0) else (if j = 575 then 0x80001b9da060af548de6bcd626724b40eb8 else 0))))) else (if j < 650 then (if j < 580 then (if j < 578 then (if j = 577 then 0x80001b8190512cb621ffbe16866649402b5 else 0) else (if j = 578 then 0x80001b9d9f5fa9e49e3fbbd6d6764c436a5 else 0)) else (if j < 582 then (if j = 580 then 0x80001b85964e66262a69bc57266a4d41ea7 else 0) else (if j < 646 then (if j = 582 then 0x80001bc56d59e6c5ea5bc056b6624d4269c else 0) else (if j = 646 then 0x80001b4d7566ee55b1d1bb16968a4843eaa else 0)))) else (if j < 710 then (if j < 652 then (if j = 650 then 0x80001afd756128f6f202bad7368e474469f else 0) else (if j = 652 then 0x80001b657b5f63759e97b99726765743e9c else 0)) else (if j < 745 then (if j = 710 then 0x800017fd406da307b6f097d165f6c94d316 else 0) else (if j < 749 then (if j = 745 then 0x8002eba801c6a284b6a2a0d807ca7813f45 else 0) else (if j = 749 then 0x800c6da401a2a294fea09799680a663b6be else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 0 16 := by
  exact cached_segment 326 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 16 16 := by
  exact cached_segment 326 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 32 16 := by
  exact cached_segment 326 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 48 16 := by
  exact cached_segment 326 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 64 16 := by
  exact cached_segment 326 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 80 16 := by
  exact cached_segment 326 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 96 16 := by
  exact cached_segment 326 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 112 16 := by
  exact cached_segment 326 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 128 16 := by
  exact cached_segment 326 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 144 16 := by
  exact cached_segment 326 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 160 16 := by
  exact cached_segment 326 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 176 16 := by
  exact cached_segment 326 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 192 16 := by
  exact cached_segment 326 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 208 16 := by
  exact cached_segment 326 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 224 16 := by
  exact cached_segment 326 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 240 16 := by
  exact cached_segment 326 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 256 16 := by
  exact cached_segment 326 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 272 16 := by
  exact cached_segment 326 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 288 16 := by
  exact cached_segment 326 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 304 16 := by
  exact cached_segment 326 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 320 16 := by
  exact cached_segment 326 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 336 16 := by
  exact cached_segment 326 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 352 16 := by
  exact cached_segment 326 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 368 16 := by
  exact cached_segment 326 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 384 16 := by
  exact cached_segment 326 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 400 16 := by
  exact cached_segment 326 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 416 16 := by
  exact cached_segment 326 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 432 16 := by
  exact cached_segment 326 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 326 oHint uHint (326+k)) 448 9 := by
  exact cached_segment 326 oHint uHint 448 9 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 326 327 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208)))) (append_segment (append_segment (append_segment pass224 (append_segment pass240 pass256)) (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320))) (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)) (append_segment (append_segment pass400 pass416) (append_segment pass432 pass448)))))

end Row326

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
