import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row010

private def oHint (j : Nat) : Nat := (if j < 402 then (if j < 222 then (if j < 217 then (if j < 41 then (if j < 40 then (if j = 36 then 0x466e61a2f2cdc9bffcc1267e0043b98797f else 0) else (if j = 40 then 0x4eaf21d6d3beca8ffd042ebb00bba483d98 else 0)) else (if j < 215 then (if j = 41 then 0x4430528703ca804ffd1b203f300bcd88d7a else 0) else (if j < 216 then (if j = 215 then 0x43ebd3efff835ae2f6864febc2f1c47e786 else 0) else (if j = 216 then 0x442bb32bff7adda3329f5369d319a98079e else 0)))) else (if j < 219 then (if j < 218 then (if j = 217 then 0x412c22ebff751db35ebb4dabe2edaf7dba2 else 0) else (if j = 218 then 0x44aa83d7ff75ddc2e6984cea434dbe7ef95 else 0)) else (if j < 220 then (if j = 219 then 0x46aa04a3ff84dac2827154297331c583f74 else 0) else (if j < 221 then (if j = 220 then 0x432af477ff899ab1f68d4bac9311cc80f70 else 0) else (if j = 221 then 0x40ab42f3ff7e5da296c652aba319988238f else 0))))) else (if j < 227 then (if j < 224 then (if j < 223 then (if j = 222 then 0x3c6bf29bff76de22c2e94b2e32dd9c7ef9b else 0) else (if j = 223 then 0x3cac532bff761d231ebf47aed2edb3767a5 else 0)) else (if j < 225 then (if j = 224 then 0x40eb33d3ff78dbe336954e6c0315b67a39d else 0) else (if j < 226 then (if j = 225 then 0x3c2b7263ff6ce00336e44d2bc3218c7d7bd else 0) else (if j = 226 then 0x3e6be3b7ff829b8282a94b2e4309b27ab8a else 0)))) else (if j < 399 then (if j < 228 then (if j = 227 then 0x422a64d3ff8798e2727a50ebe32dc07fb71 else 0) else (if j < 398 then (if j = 228 then 0x40ea439bff7a5e1232be4aac3349b07ff8b else 0) else (if j = 398 then 0x66be8f0d083d9beffc8beece550432f3e1a else 0))) else (if j < 400 then (if j = 399 then 0x673f5ff54b1de03fc458efcbf61001f7a1a else 0) else (if j < 401 then (if j = 400 then 0x5f7b9f2d7212633f687ade11864c01e7639 else 0) else (if j = 401 then 0x60fc0ffd7a0e649f0051e10e66701bf2e0f else 0)))))) else (if j < 711 then (if j < 481 then (if j < 478 then (if j < 477 then (if j = 402 then 0x5f3f5f88fc379e0fbc7fe8cd05780fffe1c else 0) else (if j = 477 then 0x63fdff8d142c1e2ffc84f38f74ac48f55ec else 0)) else (if j < 479 then (if j = 478 then 0x5ffebf8d1c201fcffc91f00ff52815f5208 else 0) else (if j < 480 then (if j = 479 then 0x5efd2f4cf3455d9f587fe60e04d856ffdf7 else 0) else (if j = 480 then 0x5abcdf8d1029e20ffc55e39085181ef8e1b else 0)))) else (if j < 484 then (if j < 482 then (if j = 481 then 0x5e3e0ecce33d5bbffcc4f111b41452f4df1 else 0) else (if j < 483 then (if j = 482 then 0x577c4f28e52c1faffcb5ead404144df41ec else 0) else (if j = 483 then 0x5abd0ffd3317a2ef0c8ae50f25bc25fc1f1 else 0))) else (if j < 485 then (if j = 484 then 0x58bccfd8f62d1fbf7c92e9d0449054ffdd7 else 0) else (if j < 486 then (if j = 485 then 0x55bd5f08c83f9eefb4a8e4d1645c3fffdfc else 0) else (if j = 486 then 0x587dff3cce415b0fd4c3f25133a868ffdcd else 0))))) else (if j < 765 then (if j < 762 then (if j < 712 then (if j = 711 then 0xab7a4b260054fff1956ab9fb082669064ef else 0) else (if j = 712 then 0xb6ba8b95f24bbff2654cc7f5b9223d050fd else 0)) else (if j < 763 then (if j = 762 then 0xbb1b6615f3e8a932d19e5c557ffde13668c else 0) else (if j < 764 then (if j = 763 then 0x9cfa08ca3a693f521d629ebff7529905513 else 0) else (if j = 764 then 0x8eb668265d67fb22859a913ff6a29419127 else 0)))) else (if j < 771 then (if j < 768 then (if j = 765 then 0x8c76b6f2877439c3297e873ff6aaa918139 else 0) else (if j < 769 then (if j = 768 then 0xa3b9e91630637ff2a943a77c882a7302124 else 0) else (if j = 769 then 0x9d397a7a2554bf212d9aab3ff7467b0c0e7 else 0))) else (if j < 772 then (if j = 771 then 0xaa7c6aee1856fff1d549b5fa99165101cf4 else 0) else (if j < 775 then (if j = 772 then 0x9abab89a476abe826559993ff80e8f0390b else 0) else (if j = 775 then 0xa1fc6a9e2561fff0dd63aefdf81a6e050ed else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 367 then (if j < 337 then (if j < 295 then (if j < 281 then (if j < 80 then (if j = 79 then 0x80001819c37d630832096424c6ca3188e1b else 0) else (if j < 81 then (if j = 80 then 0x800016a1ac7ce5086e51632236d63d8b630 else 0) else (if j = 81 then 0x8000181a0c689fe7fa526be4f6561f8a620 else 0))) else (if j < 285 then (if j < 282 then (if j = 281 then 0x803ff6754f8a71ad507d4e9a2a3513c726c else 0) else (if j = 282 then 0x803ff4d1a383ec7de4d847993abcf5cfe73 else 0)) else (if j < 294 then (if j = 285 then 0x803ff5499694705da8584b569ac4e5da672 else 0) else (if j = 294 then 0x803ff52e2678432cdf4442b6f6069696d17 else 0)))) else (if j < 304 then (if j < 301 then (if j < 297 then (if j = 295 then 0x803ff4e9d2794d4cc30b41f6c6ae7b90d27 else 0) else (if j = 297 then 0x803ff486108e0a2c06f34577861e968bd2a else 0)) else (if j < 303 then (if j = 301 then 0x803ff37df37fc6ed03814ab5f65e8c9310d else 0) else (if j = 303 then 0x803ff53a0c66854cf77b477436a28c97511 else 0))) else (if j < 332 then (if j < 311 then (if j = 304 then 0x803ff5663e76068bb33c4ab4c64e9f9011b else 0) else (if j = 311 then 0x803aa6ca1a74e29ffc3850dad9955eb9a70 else 0)) else (if j < 334 then (if j = 332 then 0x803ff5a9f97981cd534844745686a490927 else 0) else (if j = 334 then 0x803ff41dc382464d2b804c3366de988c91e else 0))))) else (if j < 344 then (if j < 340 then (if j < 338 then (if j = 337 then 0x803ff4ca048dc06cdb584d338662ba8bd18 else 0) else (if j < 339 then (if j = 338 then 0x800018b9b076a487a61573da783dcf8e673 else 0) else (if j = 339 then 0x80001955b96e23673a3772db8845c78aa7c else 0))) else (if j < 342 then (if j < 341 then (if j = 340 then 0x80001935ed6a61d7821e6e1b8871c98ba7e else 0) else (if j = 341 then 0x800017f5b168e6c7c6516c1bd7d1e58de84 else 0)) else (if j < 343 then (if j = 342 then 0x80001869da57e4881e5c655d17f5e28d288 else 0) else (if j = 343 then 0x800017f20060a2b7fa55655cf7f9db8ca93 else 0)))) else (if j < 363 then (if j < 361 then (if j < 346 then (if j = 344 then 0x80001991956d21f8262b731b7845c78e66c else 0) else (if j = 346 then 0x80001905d55b20783a68679dc7fdcf8be8a else 0)) else (if j < 362 then (if j = 361 then 0x800019b63c5ae0569a4451e5a5867d7ea83 else 0) else (if j = 362 then 0x8000189e356824b6821c54e6057a807d676 else 0))) else (if j < 365 then (if j < 364 then (if j = 363 then 0x800016f2735ee5d756235125e5b2738027e else 0) else (if j = 364 then 0x800019aa2167a465763856a6152a8f7aa7e else 0)) else (if j < 366 then (if j = 365 then 0x800018ce58586535c25450a6353e8b7ca8c else 0) else (if j = 366 then 0x8000184e52576237a23350a4f5e66e8227e else 0)))))) else (if j < 532 then (if j < 378 then (if j < 370 then (if j < 368 then (if j = 367 then 0x800019ca3a55a4d5de3e50e5e54a987ca7f else 0) else (if j < 369 then (if j = 368 then 0x800017ca4d54e3b76a5a5124b5ca6c81a8d else 0) else (if j = 369 then 0x800019562a4fe3c662715224b572847e691 else 0))) else (if j < 376 then (if j < 371 then (if j = 370 then 0x80001979f86325f58a6058e4d532907ae87 else 0) else (if j = 371 then 0x8000184a0d6c27361a3b5865755a847c27d else 0)) else (if j < 377 then (if j = 376 then 0x8000185e4e5a67e61a305225f556977ca7a else 0) else (if j = 377 then 0x8000197a3b5a27e4da505425e502a67a682 else 0)))) else (if j < 516 then (if j < 512 then (if j < 422 then (if j = 378 then 0x800017be485426a6ba6355e4458a877f67f else 0) else (if j = 422 then 0x800018f97f6264f816666f1ca7d1dc8d676 else 0)) else (if j < 515 then (if j = 512 then 0x803369d6336dac1b8401c71f8561b785dc6 else 0) else (if j = 515 then 0x803fff8575586f431d92fae5f3818375175 else 0))) else (if j < 518 then (if j < 517 then (if j = 516 then 0x803ffdd5bf4ab706f07bf963e3bd7f7b97c else 0) else (if j = 517 then 0x803ffeb57860361570a3f7e4b3957f79186 else 0)) else (if j < 519 then (if j = 518 then 0x803c8ce5df6bf6a74c01e862a3fd8f809a1 else 0) else (if j = 519 then 0x803ebffd4e5ce6c1f25af667b3898f70971 else 0))))) else (if j < 596 then (if j < 588 then (if j < 582 then (if j < 551 then (if j = 532 then 0x80001846498f9a45925e92e1590d4665a81 else 0) else (if j = 551 then 0x800019ca8289d2053e759d5f09413861a8c else 0)) else (if j < 586 then (if j = 582 then 0x803aff5989565684e6a7ffd815919c7d188 else 0) else (if j = 586 then 0x8037fb7e0167ac8af401df2044cda2805a9 else 0))) else (if j < 591 then (if j < 590 then (if j = 588 then 0x8031290a3e73e5ad5c01bf5ed5b5c4869ce else 0) else (if j = 590 then 0x803f8eed6963706680aeffe3e365827917c else 0)) else (if j < 595 then (if j = 591 then 0x80369b65ef6eb069e801d46114e9a7815b5 else 0) else (if j = 595 then 0x803ecfd9295ee85449d4ffe5e34d8a7456c else 0)))) else (if j < 730 then (if j < 632 then (if j < 617 then (if j = 596 then 0x803fff7d7c6730a3612dffa5131d8778579 else 0) else (if j = 617 then 0x803586d17354bff5ce1457e555238b6fdbb else 0)) else (if j < 710 then (if j = 632 then 0x803ff11a33a61f372f33aa55392a5d90d1a else 0) else (if j = 710 then 0x8000185a0162d8e9ba618c2c54de158b98f else 0))) else (if j < 739 then (if j < 731 then (if j = 730 then 0x8002eefea1006717d93b7af084ba3b8ad81 else 0) else (if j = 731 then 0x80064e3687006628a562796e44fe3e8dd8a else 0)) else (if j < 746 then (if j = 739 then 0x80001b266f3da529851e79ee94524992d89 else 0) else (if j = 746 then 0x8005bd1001d0583752258893ab5d5890239 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 752 16 := by
  decide +kernel


private theorem pass768 :
    segment (fun k => checkPair 10 oHint uHint (10+k)) 768 5 := by
  decide +kernel


theorem checked : Rows 10 11 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment (append_segment pass720 pass736) (append_segment pass752 pass768))))))

end Row010

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
