import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row347

private def oHint (j : Nat) : Nat := (if j < 541 then (if j < 528 then (if j < 523 then (if j < 521 then (if j = 520 then 0x6830b7e4019eb5ca3d86a861691205b5c17 else 0) else (if j < 522 then (if j = 521 then 0x6a2e0874019f719a15aea36228c206adc54 else 0) else (if j = 522 then 0x72ee59880192ae7a35c7a923d819d5b246d else 0))) else (if j < 525 then (if j < 524 then (if j = 523 then 0x6faf593c0191706a11c6aba3b831e0b6043 else 0) else (if j = 524 then 0x726f4944018c6e9ac5cab423b7e9c7b2c5a else 0)) else (if j < 526 then (if j = 525 then 0x772dda7c01886c59ede7aaa567adb8b6477 else 0) else (if j = 526 then 0x792eaac8017fe9da71feb5658751a2b487f else 0)))) else (if j < 537 then (if j < 529 then (if j = 528 then 0x776e0aac0183aaea15fbae257781b7b547a else 0) else (if j < 530 then (if j = 529 then 0x74ee59d40187ab6ac9ecb4a44785c0b047b else 0) else (if j = 530 then 0x746daa0401876b4a85f3b0a4b799c3b007e else 0))) else (if j < 539 then (if j < 538 then (if j = 537 then 0xcae6698deb420f36e3ff60ba324925bfa16 else 0) else (if j = 538 then 0xd2649a25ea349016e7ff67b8122cffcd60f else 0)) else (if j < 540 then (if j = 539 then 0xcfa5da39a5468f56ffff6b3801d117c9612 else 0) else (if j = 540 then 0xcf26ba01d73e1026c3ff5ef9f2011fc5221 else 0))))) else (if j < 559 then (if j < 555 then (if j < 542 then (if j = 541 then 0xd5a4dac19c3d0e576bff737601b0f8d6e01 else 0) else (if j < 554 then (if j = 542 then 0xd4a5da35d1359126efff6af6d218f7d2211 else 0) else (if j = 554 then 0xc968388e1438d2370bff5f3a22f514bba11 else 0))) else (if j < 557 then (if j < 556 then (if j = 555 then 0xc6699881fb3ed26717ff5b3ac2e52ab7e17 else 0) else (if j = 556 then 0xd325b9bdf32ed1373fff6e75b29cebd2dfc else 0)) else (if j < 558 then (if j = 557 then 0xd4273a2de03150572fff5ef9521907ce219 else 0) else (if j = 558 then 0xd06879b1d13851b723ff61b872490fca617 else 0)))) else (if j < 600 then (if j < 560 then (if j = 559 then 0xd627da1dcc2e51477fff68b6823cf0d7a06 else 0) else (if j < 561 then (if j = 560 then 0xc8e9b8421332d38767ff61b893610abea05 else 0) else (if j = 561 then 0xcce81949ca41103773ff6977c27912c6e02 else 0))) else (if j < 604 then (if j < 602 then (if j = 600 then 0x78ed7abc018268caa5fcb2e5374da9b0499 else 0) else (if j = 602 then 0x796d9bb4017b67ba0a11afa67741a1b508d else 0)) else (if j < 607 then (if j = 604 then 0x7b2cfc440178e38a5a2ab0e617059ab20b2 else 0) else (if j = 607 then 0x78edabdc0172a49ae229b7e5b7119baf4a3 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 518 then (if j < 410 then (if j < 406 then (if j < 404 then (if j < 403 then (if j = 384 then 0x803ffa0d085fb3549e9177b4a83cce82de5 else 0) else (if j = 403 then 0x803ff24a2b7a76c74225db6415bc62a3ded else 0)) else (if j < 405 then (if j = 404 then 0x803ff2e6238774c67228db23258c66a220c else 0) else (if j = 405 then 0x803ff25a497f74d71219dd6445706fa41e7 else 0))) else (if j < 408 then (if j < 407 then (if j = 406 then 0x803ff34a588434e63deed425d56475a49ef else 0) else (if j = 407 then 0x803ff2aa647837e721d0d2a8159c62a95c3 else 0)) else (if j < 409 then (if j = 408 then 0x803ff25e7f6c38079dd6d5a8f5585eb01a3 else 0) else (if j = 409 then 0x803ff3321d76f5675618d963f5c868a59e8 else 0)))) else (if j < 414 then (if j < 412 then (if j < 411 then (if j = 410 then 0x803ff3b216853366821cd66285e8779e212 else 0) else (if j = 411 then 0x803ff386587434f739ded3a6f57072ab1c4 else 0)) else (if j < 413 then (if j = 412 then 0x803ff2c24d6ef517ea03db65858070aadbc else 0) else (if j = 413 then 0x803ff2e29571b597b1abd3ea35086fb2590 else 0))) else (if j < 467 then (if j < 415 then (if j = 414 then 0x803ff2864175b6a7f9e5d6e5f60c70a39c1 else 0) else (if j = 415 then 0x803ff33e3180b5b715e1ce2436d08692dfe else 0)) else (if j < 503 then (if j = 467 then 0x803ff954f76d30955a9b70b4f840f1835d9 else 0) else (if j < 506 then (if j = 503 then 0x803ff316fa8f25347e9848774675e3a6551 else 0) else (if j = 506 then 0x803ff333208ee433a6b047b5b6c1eba894c else 0)))))) else (if j < 750 then (if j < 544 then (if j < 531 then (if j < 519 then (if j = 518 then 0x803ff7a9d6ccfad0b53753d23d6ab98516b else 0) else (if j = 519 then 0x803a28cdb6b7239007026f9f4b0e1398518 else 0)) else (if j < 532 then (if j = 531 then 0x8000150e936128ad10d7c1e01341d4d60ef else 0) else (if j = 532 then 0x800015d2246329ec5525b4a10395e7d1100 else 0))) else (if j < 619 then (if j < 596 then (if j = 544 then 0x800015f1fa5facdce103b7a0c3b1e0d00fb else 0) else (if j = 596 then 0x803bc881b0c06ca00667615b7c36438fd37 else 0)) else (if j < 621 then (if j = 619 then 0x80371e5a1c735f345d7fffda8685637a56e else 0) else (if j < 749 then (if j = 621 then 0x8037be2220755f249575ffda768d6179d71 else 0) else (if j = 749 then 0x800c4ffca76ce5d45e32d218176dcf70dc5 else 0))))) else (if j < 768 then (if j < 763 then (if j < 751 then (if j = 750 then 0x800e5ffd164c2724ce16d25c2769ad75194 else 0) else (if j = 751 then 0x8007fffd6045e95401f4db9c6745af73578 else 0)) else (if j < 765 then (if j = 763 then 0x800017530474e745598dbfe1a655df7a186 else 0) else (if j = 765 then 0x8000189f8446e8653d6ac223b6ddce76d55 else 0))) else (if j < 772 then (if j < 771 then (if j = 768 then 0x8000173ade7d6605a19abc215661e779d91 else 0) else (if j = 771 then 0x800016f2b98326b571b9bc20e625e77c59e else 0)) else (if j < 775 then (if j = 772 then 0x80001773016e2605a1a6bce1f65de57a982 else 0) else (if j < 777 then (if j = 775 then 0x800016fece832864e1aac220a60ddf7ad9e else 0) else (if j = 777 then 0x800017cb3f68e6559567bd61b735e26f97e else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 347 oHint uHint (347+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 347 oHint uHint (347+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 347 oHint uHint (347+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 347 oHint uHint (347+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 347 oHint uHint (347+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 347 oHint uHint (347+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 347 oHint uHint (347+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 347 oHint uHint (347+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 347 oHint uHint (347+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 347 oHint uHint (347+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 347 oHint uHint (347+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 347 oHint uHint (347+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 347 oHint uHint (347+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 347 oHint uHint (347+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 347 oHint uHint (347+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 347 oHint uHint (347+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 347 oHint uHint (347+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 347 oHint uHint (347+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 347 oHint uHint (347+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 347 oHint uHint (347+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 347 oHint uHint (347+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 347 oHint uHint (347+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 347 oHint uHint (347+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 347 oHint uHint (347+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 347 oHint uHint (347+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 347 oHint uHint (347+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 347 oHint uHint (347+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 347 oHint uHint (347+k)) 432 4 := by
  decide +kernel


theorem checked : Rows 347 348 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208)))) (append_segment (append_segment (append_segment pass224 (append_segment pass240 pass256)) (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320))) (append_segment (append_segment pass336 (append_segment pass352 pass368)) (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)))))

end Row347

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
