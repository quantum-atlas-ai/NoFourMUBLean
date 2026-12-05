import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row011

private def oHint (j : Nat) : Nat := (if j < 399 then (if j < 220 then (if j < 215 then (if j < 36 then (if j < 33 then (if j = 29 then 0x513041bed8b8c87ffd3f26b8c0b7cb8f586 else 0) else (if j = 33 then 0x5671524ac2b7469ffd5823b7e10bd7869a3 else 0)) else (if j < 40 then (if j = 36 then 0x4d30f0d719c38b8fbceb1e3c0007ed87d9a else 0) else (if j < 41 then (if j = 40 then 0x53f240c704b5cc2ffd2124b9f03fe3825b6 else 0) else (if j = 41 then 0x4af271db22bf42cfa14418fcc007f688d97 else 0)))) else (if j < 217 then (if j < 216 then (if j = 215 then 0x45ecc3e7ff871ce2be654aeaa305d67bba0 else 0) else (if j = 216 then 0x45ecc30bff7f5fa2f6844ea8d321b97d3be else 0)) else (if j < 218 then (if j = 217 then 0x42ed02dfff791f932a9c48aad2f9c07afc0 else 0) else (if j < 219 then (if j = 218 then 0x46ab93c3ff795fe2aa7e47a9435dcf7c3b3 else 0) else (if j = 219 then 0x48eb148fff885cf242554ee85351d680f8f else 0))))) else (if j < 225 then (if j < 222 then (if j < 221 then (if j = 220 then 0x456bc477ff8cdc81ca6d46eb632ddf7eb87 else 0) else (if j = 221 then 0x422bf2fbff829f1262a94eaa9315aa7ffa8 else 0)) else (if j < 223 then (if j = 222 then 0x3deca2abff7bdf6292c946ed12d9af7cfb4 else 0) else (if j < 224 then (if j = 223 then 0x3e2d2337ff7a5ed2e69d42adc2f5c3747c2 else 0) else (if j = 224 then 0x426c43cbff7cdde2f678492b0321c577bbb else 0)))) else (if j < 227 then (if j < 226 then (if j = 225 then 0x3d2c3257ff712182fecc48aaf3159a7a7df else 0) else (if j = 226 then 0x3fec93cfff871ce24e88472d430dc378fa2 else 0)) else (if j < 228 then (if j = 227 then 0x43eb14e3ff8b9a623e5c4caae33dd07d38a else 0) else (if j < 398 then (if j = 228 then 0x42aaf39fff7ddf9202a2466b2351c17dfa4 else 0) else (if j = 398 then 0x64bbde79073fd9dffccaea5144ec4de6e1c else 0)))))) else (if j < 483 then (if j < 478 then (if j < 401 then (if j < 400 then (if j = 399 then 0x63fcff69461d9deffc98ed0f45d018eb61c else 0) else (if j = 400 then 0x5a39dedd6e0ba14fdcaedd54660801dea43 else 0)) else (if j < 402 then (if j = 401 then 0x5cbbcffd6807e29fb472e610161414eee10 else 0) else (if j < 477 then (if j = 402 then 0x5bfcef08fc359baffcbde690354821f2624 else 0) else (if j = 477 then 0x63bbaef50f30dc4ffcb8f051b4a467e99eb else 0)))) else (if j < 480 then (if j < 479 then (if j = 478 then 0x5ebbbee51b23dd9ffcd0ead2d51c36e6e0c else 0) else (if j = 479 then 0x5bbd1f54dc429b4ffc9cec0f348452fbdf7 else 0)) else (if j < 481 then (if j = 480 then 0x59ba3ef9102b600ffc94dfd335043deba1e else 0) else (if j < 482 then (if j = 481 then 0x5dfb6e44e340d9dffcf6ecd3f42c6be7df6 else 0) else (if j = 482 then 0x57fa0ea4e3309dcffce3e7d5c42467e85ef else 0))))) else (if j < 763 then (if j < 485 then (if j < 484 then (if j = 483 then 0x56fcaffd1e14209fb8a8ea10a56c20f71f2 else 0) else (if j = 484 then 0x567c8fc4e32cddaffcacef11545455fadd5 else 0)) else (if j < 486 then (if j = 485 then 0x53fbaebcc23edcaffcd5e49364444bf4e03 else 0) else (if j < 711 then (if j = 486 then 0x583c4ed8cc43596ffce6f212f3b477f49d0 else 0) else (if j = 711 then 0xa6396ac5f05a7ff14990b9fbc7be57170cb else 0)))) else (if j < 769 then (if j < 765 then (if j = 763 then 0x96f8b85e2b6fbeb1ed8a9cbff6f68317cfc else 0) else (if j < 768 then (if j = 765 then 0x87b5b6927a79b972f59e85bff6669426d29 else 0) else (if j = 768 then 0x9ef918be20683ff25d6aa7bd07be6113103 else 0))) else (if j < 772 then (if j = 769 then 0x973829fa135cfe9109bda87ff6f6671e0d1 else 0) else (if j < 775 then (if j = 772 then 0x9539482e3b6fbe12318098bff79e79160f2 else 0) else (if j = 775 then 0x9cbb4a2e1866fff08d8baf3ec7aa5c160ca else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 421 then (if j < 339 then (if j < 296 then (if j < 282 then (if j < 81 then (if j < 80 then (if j = 79 then 0x800017e5cd7ca3485a03676306963f979ed else 0) else (if j = 80 then 0x80001669b67be548964c6620969a4d99605 else 0)) else (if j < 82 then (if j = 81 then 0x800017e617676018224d6f63462e2b989f4 else 0) else (if j < 281 then (if j = 82 then 0x800016720c92e1174e2b6b2326c24b8c9f4 else 0) else (if j = 281 then 0x803ff675558b2efd689954db595d2ec4a66 else 0)))) else (if j < 285 then (if j < 284 then (if j = 282 then 0x803ff501a384ac8db4d65159099d27d7e43 else 0) else (if j = 284 then 0x803ff471b98eaefec0545718194923d9a4e else 0)) else (if j < 294 then (if j = 285 then 0x803ff55594946f1dc866551699ad1be0242 else 0) else (if j < 295 then (if j = 294 then 0x803ff53a3474c13ccf6447f3a5aeb6ac4d6 else 0) else (if j = 295 then 0x803ff4f5e1754b7c9f2e46b3b64a9ba68e6 else 0))))) else (if j < 311 then (if j < 301 then (if j < 297 then (if j = 296 then 0x803ff4a233728ebb23264d34461295a5cd9 else 0) else (if j = 297 then 0x803ff49a1d8a486bdb1749f455c2b4a28e8 else 0)) else (if j < 303 then (if j = 301 then 0x803ff395ff7cc51ceb9f4fb2c60aaaa80cd else 0) else (if j < 304 then (if j = 303 then 0x803ff54a1863c39cd7974cf12646abab8d2 else 0) else (if j = 304 then 0x803ff5824972850b7f5d4fb1b5fabca50db else 0)))) else (if j < 334 then (if j < 332 then (if j = 311 then 0x803a86c61c76204ffc58555b98e174b866c else 0) else (if j = 332 then 0x803fe5ba0576401d236c49b1462ac2a5ce8 else 0)) else (if j < 337 then (if j = 334 then 0x803ff431ce7f849cffa25130567eb7a24dc else 0) else (if j < 338 then (if j = 337 then 0x803ee4fa0f8ac01c7f6a52704642c79c0f1 else 0) else (if j = 338 then 0x800018bd9c7b6537ca047e98e801d796249 else 0)))))) else (if j < 365 then (if j < 346 then (if j < 342 then (if j < 341 then (if j = 339 then 0x80001955a672a3f762257d59f809ce92a51 else 0) else (if j = 341 then 0x800018019f6e2747ea3c765a2795ed9625c else 0)) else (if j < 343 then (if j = 342 then 0x8000186dc75d250842486f5b57b9ea95662 else 0) else (if j < 344 then (if j = 343 then 0x800017f5ee6563481a446f1b57b5e394a6e else 0) else (if j = 344 then 0x800019958171a2984a197dd9e80dce96642 else 0)))) else (if j < 362 then (if j < 361 then (if j = 346 then 0x80001909c25fa1085a56719c27c5d693e64 else 0) else (if j = 361 then 0x800019d2385ae0969a3c54e474f69589a69 else 0)) else (if j < 363 then (if j = 362 then 0x800018b231686506861357a4e4f29788a5c else 0) else (if j < 364 then (if j = 363 then 0x800017066e5fa6275e195464d526898ae62 else 0) else (if j = 364 then 0x800019c61e67a4a576305964e49aa886663 else 0))))) else (if j < 370 then (if j < 367 then (if j < 366 then (if j = 365 then 0x800018f25458e575be4b53e514a6a487e70 else 0) else (if j = 366 then 0x8000185e4e57a287ae2a53a3f55e848c665 else 0)) else (if j < 368 then (if j = 367 then 0x800019ea36556525de3553a4c4aeb388664 else 0) else (if j < 369 then (if j = 368 then 0x800017e24755a40772505463b53a828c272 else 0) else (if j = 369 then 0x8000197a255024066268556394d69e89a75 else 0)))) else (if j < 377 then (if j < 371 then (if j = 370 then 0x80001999f462e6458a595be3b49aa98666b else 0) else (if j < 376 then (if j = 371 then 0x80001862096c678622325b6454ce9b87a60 else 0) else (if j = 376 then 0x8000187e4a5aa8461e2654a4f4caad86e61 else 0))) else (if j < 378 then (if j = 377 then 0x800019a2375a2834d64756a4d46ebe84e69 else 0) else (if j < 420 then (if j = 378 then 0x800017de425466f6be5a57e3c5229484e75 else 0) else (if j = 420 then 0x8000192996b4220551e2ab61089a436e91f else 0))))))) else (if j < 595 then (if j < 519 then (if j < 514 then (if j < 511 then (if j < 422 then (if j = 421 then 0x800018a5e4ab13f7ca1fa7e2284a506b135 else 0) else (if j = 422 then 0x800019056c6765683e52799b07a5df94a51 else 0)) else (if j < 512 then (if j = 511 then 0x803f3d21f76133682801fd2023a9978dd4f else 0) else (if j < 513 then (if j = 512 then 0x80336992396f2b5bcc01c7deb551c78f1a0 else 0) else (if j = 513 then 0x803e7ee197572b54b976ffe2a3bd9684939 else 0)))) else (if j < 516 then (if j < 515 then (if j = 514 then 0x803e7fc5766124c26235ffe483799981136 else 0) else (if j = 515 then 0x803fff297d5a6f836d80fda403a98883d41 else 0)) else (if j < 517 then (if j = 516 then 0x803ffd69cb4d36a74470fb6223c98d8a942 else 0) else (if j < 518 then (if j = 517 then 0x803ffe59836275f5c095fa22f3ad8987951 else 0) else (if j = 518 then 0x803c1c75e76e35b7ac01e8a134159d8d971 else 0))))) else (if j < 582 then (if j < 577 then (if j < 551 then (if j = 519 then 0x803fdffd4d5d67a1f24cfda60391887e53c else 0) else (if j = 551 then 0x800019aa8d8712d57a60a25e38a15e6be5f else 0)) else (if j < 578 then (if j = 577 then 0x80392f11ac4b5f14665bffd64611a884d5a else 0) else (if j < 580 then (if j = 578 then 0x8039bf35c458daf2faa0ffd5b5c1b588d58 else 0) else (if j = 580 then 0x8039cf51a64bd6747ed1ffd665c9b588d4d else 0)))) else (if j < 588 then (if j < 586 then (if j = 582 then 0x803a3efd975755f4d6baffd78595b186557 else 0) else (if j < 587 then (if j = 586 then 0x8037fb360a696bdb2801e0df34bdb38bd79 else 0) else (if j = 587 then 0x802ee852308956dffc2aba5dd5a5e68f9b4 else 0))) else (if j < 590 then (if j = 588 then 0x803138ce457564cd9801c01e3599d58edab else 0) else (if j < 591 then (if j = 590 then 0x803ede757965b036b4a9ffe2338d9287547 else 0) else (if j = 591 then 0x80367b19f8706fca1c01d4e024edb68b58e else 0)))))) else (if j < 728 then (if j < 632 then (if j < 597 then (if j < 596 then (if j = 595 then 0x803e0f613a60a8d479c5ffe3f389948293b else 0) else (if j = 596 then 0x803f5f01886930a3b921ffe333519186d46 else 0)) else (if j < 598 then (if j = 597 then 0x803ffe85885af574a8f1ff24234d8c88939 else 0) else (if j < 617 then (if j = 598 then 0x803f1ffd3150e8e30242ffa6838d8e7ed26 else 0) else (if j = 617 then 0x8035b6ed7b533ff59a1855e3c51792795b2 else 0)))) else (if j < 710 then (if j < 653 then (if j = 632 then 0x803ff10a31a7de67433bb25659325a940db else 0) else (if j = 653 then 0x8039fef9815ec9e65b10ffd8753dbe89549 else 0)) else (if j < 721 then (if j = 710 then 0x8000184e0461d919fe52922c54fe058ed75 else 0) else (if j < 727 then (if j = 721 then 0x80001c764e3024b8e9517ceda4764597576 else 0) else (if j = 727 then 0x80001c2a6c2825c92d44792d544a5d99975 else 0))))) else (if j < 738 then (if j < 730 then (if j < 729 then (if j = 728 then 0x80001b3e4742232961577d6cf4724599179 else 0) else (if j = 729 then 0x80001a423d46a2e9d9737c6b948e4d9b978 else 0)) else (if j < 731 then (if j = 730 then 0x80037ebaa10067481539796ed48e4e94974 else 0) else (if j < 736 then (if j = 731 then 0x80070df28c006638d560782cc4d64f9617e else 0) else (if j = 736 then 0x80001d728b1265c8c54377ef1446599856a else 0)))) else (if j < 745 then (if j < 739 then (if j = 738 then 0x800018da6b4d238a615a79eb24565e9ed77 else 0) else (if j < 740 then (if j = 739 then 0x80001b027a39a579d11478ed93ee629d174 else 0) else (if j = 740 then 0x80001a9e9035e559c52a766d54166a9c174 else 0))) else (if j < 746 then (if j = 745 then 0x8000ed1001d9d547ce0f8c90db49649de16 else 0) else (if j < 748 then (if j = 746 then 0x8004fd2801ce18176a218c92dae17898614 else 0) else (if j = 748 then 0x800bbde401b85a46fa428915ba159c93618 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 752 16 := by
  decide +kernel


private theorem pass768 :
    segment (fun k => checkPair 11 oHint uHint (11+k)) 768 4 := by
  decide +kernel


theorem checked : Rows 11 12 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment (append_segment pass720 pass736) (append_segment pass752 pass768))))))

end Row011

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
