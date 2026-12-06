import KernelAtlas.Seed1Check.PhysicalPairs.CachedBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row314

private def oHint (j : Nat) : Nat := (if j < 442 then (if j < 358 then (if j < 354 then (if j < 352 then (if j = 351 then 0xb9255ab982844caffcfcac17c808a4e9199 else 0) else (if j < 353 then (if j = 352 then 0xa7a298cdbb8b132ffcb89c98486916b8204 else 0) else (if j = 353 then 0xb9276aa5777e50fffcdcaf17c7e49de61a7 else 0))) else (if j < 356 then (if j < 355 then (if j = 354 then 0xb3e599f99684922ffcbca9579824bfd91c2 else 0) else (if j = 355 then 0xb3e65a158881167ffc8aa9974810cbd35d0 else 0)) else (if j < 357 then (if j = 356 then 0xb967caa1787e12bffcc1b4d6c7ecacde5aa else 0) else (if j = 357 then 0xb7278a817e7dd54ffc9aaf958824d9d5db6 else 0)))) else (if j < 373 then (if j < 359 then (if j = 358 then 0xb5272a35927d135ffcbcab15e850c2d99c3 else 0) else (if j < 372 then (if j = 359 then 0xbd2a3aed4e79149ffccdb61797dc76f4979 else 0) else (if j = 372 then 0xbe2abb0d4c77933ffce4c016a7cc8de7184 else 0))) else (if j < 375 then (if j < 374 then (if j = 373 then 0xbcea9b09487855effcbabc9697b8b7e3d76 else 0) else (if j = 374 then 0xbb2a7ad96476532ffcdfb615d8249dea585 else 0)) else (if j < 441 then (if j = 375 then 0xbb69dadd667952affcd8bdd4d810c7da98e else 0) else (if j = 441 then 0xbc697ae55b7b954ffcaeb6d697e8a0eb17d else 0))))) else (if j < 455 then (if j < 451 then (if j < 449 then (if j = 442 then 0xbd29fb315b78d69ffc8fb31547fccaed165 else 0) else (if j < 450 then (if j = 449 then 0xbcec7b152e75557ffce3c9d597acecd8947 else 0) else (if j = 450 then 0xbcea4b055b79940ffcc1bb94d80cc6e516d else 0))) else (if j < 453 then (if j < 452 then (if j = 451 then 0xbf2cbb692a74166ffcc9c1d647a8c4ed932 else 0) else (if j = 452 then 0xbe6b3b094177d3cffce5c695e7c8a8e0d70 else 0)) else (if j < 454 then (if j = 453 then 0xbceceafd317314dffcf9c59617e0afe0d64 else 0) else (if j = 454 then 0xbcabab195076d3affcd8c053d820eade15b else 0)))) else (if j < 656 then (if j < 654 then (if j < 649 then (if j = 455 then 0xbeedbb852872d4effce1c754c7c8f8e9106 else 0) else (if j = 649 then 0x4211e1bb279e401b77082079f99089ad252 else 0)) else (if j < 655 then (if j = 654 then 0x3dd070e741aa401bfecf153bb9d06abaa40 else 0) else (if j = 655 then 0x4fd532caeca3801c1ebe31339968e6a623c else 0))) else (if j < 748 then (if j < 657 then (if j = 656 then 0x44d420971fb4c01d627f1db68a4097ba22a else 0) else (if j = 657 then 0x5254c2cae9ad001cd26f30b24988f2a4a47 else 0)) else (if j < 751 then (if j = 748 then 0x796d9d62a500615969965170d83471f616c else 0) else (if j = 751 then 0x73688607ce2edeca9569526e8858feffcc0 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 457 then (if j < 411 then (if j < 406 then (if j < 404 then (if j < 403 then (if j = 401 then 0x80355df5d1431d290995c420165ad39f801 else 0) else (if j = 403 then 0x8002588a5346f4f7ad3184e8f54604ffc1b else 0)) else (if j < 405 then (if j = 404 then 0x8002a95a7b4d730734f888a9c4fa22fbc01 else 0) else (if j = 405 then 0x800019326c52ef377d2687a9b53218f6019 else 0))) else (if j < 409 then (if j < 407 then (if j = 406 then 0x800159f690596e76e0ea8aea54f230f3c01 else 0) else (if j = 407 then 0x80008912675472e74cfe86a9d50212ffc06 else 0)) else (if j < 410 then (if j = 409 then 0x8000597a584731c7c91b89a9551a0cffc03 else 0) else (if j = 410 then 0x8000aa2e894e30174cda8ea9a4ce26f7c01 else 0)))) else (if j < 444 then (if j < 440 then (if j < 415 then (if j = 411 then 0x800019ee68596ba765228ba955321af0821 else 0) else (if j = 415 then 0x800019ca5d5c309774d68e6754f1fde8484 else 0)) else (if j < 443 then (if j = 440 then 0x803073e15aa2983b42d159a7577259fc401 else 0) else (if j = 443 then 0x8038870bff5c1bf4220c68fd15c20abd428 else 0))) else (if j < 447 then (if j < 445 then (if j = 444 then 0x803996abff6559d4a602673ea57a1cb6430 else 0) else (if j = 445 then 0x8038974bff5e19441e21667d65ba09bd430 else 0)) else (if j < 456 then (if j = 447 then 0x803936ebff595a050e05677d95c60eb683a else 0) else (if j = 456 then 0x803876cbff6015c5622365fd45d215b5c40 else 0))))) else (if j < 484 then (if j < 477 then (if j < 460 then (if j < 459 then (if j = 457 then 0x8037f5ffff6ad8a47637697c95a62db9c21 else 0) else (if j = 459 then 0x8000179a6f626cf47e39672ba51b3ca9084 else 0)) else (if j < 461 then (if j = 460 then 0x800016625261ad053e7762eb154f55af061 else 0) else (if j = 461 then 0x8000179e3e656d74ce42676ab52b52aac71 else 0))) else (if j < 481 then (if j < 480 then (if j = 477 then 0x8033dd81656618c8dde0be612662b9a7001 else 0) else (if j = 480 then 0x80337d8578605c78e1a9be217652bfa6001 else 0)) else (if j < 482 then (if j = 481 then 0x80323d114b7618285e01bb619672b6a9001 else 0) else (if j = 482 then 0x80327d4d3f6b5a98a9eeb9a1e67eb7a8001 else 0)))) else (if j < 506 then (if j < 504 then (if j < 486 then (if j = 484 then 0x8032ad65735ed8991deab9215696c8a4c01 else 0) else (if j = 486 then 0x80325d2d4f7255d8d20db921668ec2a6c01 else 0)) else (if j < 505 then (if j = 504 then 0x8037c6efff5898356611677cd60205bc828 else 0) else (if j = 505 then 0x803715cfff6999a4ca246afc25ce26bdc0d else 0))) else (if j < 635 then (if j < 615 then (if j = 506 then 0x8036f67fff63dac3de346afb05ea1bc001d else 0) else (if j = 615 then 0x8000195ea569e6a3a60881ab554e008a1d8 else 0)) else (if j < 760 then (if j = 635 then 0x8000139bdd3da7f6921e90a426633a6d0f9 else 0) else (if j = 760 then 0x800016915e7526381ac063def8f20b9f1c5 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 0 16 := by
  exact cached_segment 314 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 16 16 := by
  exact cached_segment 314 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 32 16 := by
  exact cached_segment 314 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 48 16 := by
  exact cached_segment 314 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 64 16 := by
  exact cached_segment 314 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 80 16 := by
  exact cached_segment 314 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 96 16 := by
  exact cached_segment 314 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 112 16 := by
  exact cached_segment 314 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 128 16 := by
  exact cached_segment 314 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 144 16 := by
  exact cached_segment 314 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 160 16 := by
  exact cached_segment 314 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 176 16 := by
  exact cached_segment 314 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 192 16 := by
  exact cached_segment 314 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 208 16 := by
  exact cached_segment 314 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 224 16 := by
  exact cached_segment 314 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 240 16 := by
  exact cached_segment 314 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 256 16 := by
  exact cached_segment 314 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 272 16 := by
  exact cached_segment 314 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 288 16 := by
  exact cached_segment 314 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 304 16 := by
  exact cached_segment 314 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 320 16 := by
  exact cached_segment 314 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 336 16 := by
  exact cached_segment 314 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 352 16 := by
  exact cached_segment 314 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 368 16 := by
  exact cached_segment 314 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 384 16 := by
  exact cached_segment 314 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 400 16 := by
  exact cached_segment 314 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 416 16 := by
  exact cached_segment 314 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 432 16 := by
  exact cached_segment 314 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 448 16 := by
  exact cached_segment 314 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 314 oHint uHint (314+k)) 464 5 := by
  exact cached_segment 314 oHint uHint 464 5 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 314 315 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336))) (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)) (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)))))

end Row314

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
