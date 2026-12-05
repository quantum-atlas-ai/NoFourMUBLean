import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row067

private def oHint (j : Nat) : Nat := (if j < 492 then (if j < 213 then (if j < 209 then (if j < 103 then (if j = 102 then 0x49d1665e17ffc302976ebadc93e68d19f6d else 0) else (if j < 208 then (if j = 103 then 0x4e50874e16ffc332b72ab6de13c2901bb64 else 0) else (if j = 208 then 0x6b4f75c2fc8c86f936ae87b140060f6432d else 0))) else (if j < 211 then (if j < 210 then (if j = 209 then 0x724e54b71c9b428962cf9231e0063456b07 else 0) else (if j = 210 then 0x718e752716938558f2c98b72b006215c714 else 0)) else (if j < 212 then (if j = 211 then 0x73ccf50afb90c55992ce89b2c0062a5532d else 0) else (if j = 212 then 0x750d050f088e8738fad281b47006145bf2f else 0)))) else (if j < 488 then (if j < 292 then (if j < 214 then (if j = 213 then 0x7b4cb49b209982f8def28ef4400641502fc else 0) else (if j = 214 then 0x7ecb55370f8f4268db137db590063650737 else 0)) else (if j < 487 then (if j = 292 then 0x89c71397269485395b017ef9f0064d3334a else 0) else (if j = 487 then 0xbc1fc87572ffe65530d3381be8db3e5f66e else 0))) else (if j < 490 then (if j < 489 then (if j = 488 then 0xbb5fe85983ffe5d538ce37daf8fb436465d else 0) else (if j = 489 then 0xbd6178596dffe5e540df341c889b445de84 else 0)) else (if j < 491 then (if j = 490 then 0xbea1684d4fffe97590b6361b98e74c5be79 else 0) else (if j = 491 then 0xbbe157a972ffe74590dc391b18af565f66b else 0))))) else (if j < 499 then (if j < 495 then (if j < 493 then (if j = 492 then 0xbce1980170ffe4d51910355b78a75564664 else 0) else (if j < 494 then (if j = 493 then 0xc022784d4effe80538e3311b88d7585fa78 else 0) else (if j = 494 then 0xbf21f7d948ffe765410f359ba8a75f5e26e else 0))) else (if j < 497 then (if j < 496 then (if j = 495 then 0xbe60f7c54effe8e580e638da99035c5f65a else 0) else (if j = 496 then 0xc0e0e86141ffe81508f8341b391b5560260 else 0)) else (if j < 498 then (if j = 497 then 0xbde157c156ffe7d57cf137d9e9036264a4d else 0) else (if j = 498 then 0xbf63c7b12effe9d5a8ef351be87f6158a8b else 0)))) else (if j < 510 then (if j < 501 then (if j < 500 then (if j = 499 then 0xc223181517ffea2564fc331c28ab6059285 else 0) else (if j = 500 then 0xbf22c72d34ffe9d5bd0738da68b3755c662 else 0)) else (if j < 502 then (if j = 501 then 0xc123179d21ffeb95b8e3351a78e76e5b66f else 0) else (if j = 502 then 0xc1a317d119ffe8f5592133dae8c77160660 else 0))) else (if j < 717 then (if j < 686 then (if j = 510 then 0xce6483369d257ffc19002eee3087c0c7964 else 0) else (if j = 686 then 0x88b36985239bb686a0f9ffe2b30f5f4589b else 0)) else (if j < 723 then (if j = 717 then 0x84f2fc50769c75e59940ffe0c34f57480a7 else 0) else (if j = 723 then 0x8070ff880186b4e4c588fa1eb38f464d4cd else 0))))))

private def uHint (j : Nat) : Nat := (if j < 419 then (if j < 254 then (if j < 168 then (if j < 146 then (if j < 140 then (if j < 136 then (if j = 108 then 0x800015d65383665869aa989b36929e7e1b4 else 0) else (if j = 136 then 0x803685558650a10ffdd66c17c7fdc3de59d else 0)) else (if j < 144 then (if j = 140 then 0x80347cbe41841805dd8cffde64fe4056d3e else 0) else (if j < 145 then (if j = 144 then 0x8033fd0dfd80d63589ffffdf14ba4c59131 else 0) else (if j = 145 then 0x8033ed4dda7d18a47644ffdef4c2425c12e else 0)))) else (if j < 165 then (if j < 149 then (if j = 146 then 0x8033ccfa1987d6b525dcffde84e24959d2f else 0) else (if j < 150 then (if j = 149 then 0x80347d0601889784f1f1ffdea4b24a59939 else 0) else (if j = 150 then 0x80347da5d68456047a3effdf04b6435b133 else 0))) else (if j < 166 then (if j = 165 then 0x800018c0d57be2c9229d872364429f881e1 else 0) else (if j < 167 then (if j = 166 then 0x800016d5836664f982857de314d29b8c5da else 0) else (if j = 167 then 0x80001505b378251a72467ce2b5129a921bf else 0))))) else (if j < 246 then (if j < 242 then (if j < 189 then (if j = 168 then 0x800013b2485a671a82557662756e9d94db6 else 0) else (if j < 191 then (if j = 189 then 0x8036666d854ee09ffd9e6817a84db7e099d else 0) else (if j = 191 then 0x8037c591425ce38ffdb36ed787d1b9e4192 else 0))) else (if j < 244 then (if j = 242 then 0x80001ac8757ee267dac58c63b3eea6815ef else 0) else (if j < 245 then (if j = 244 then 0x800016c5517ce4b93e7681a314c69e899d5 else 0) else (if j = 245 then 0x8000196924686298829b836384969686de6 else 0)))) else (if j < 250 then (if j < 247 then (if j = 246 then 0x800015d22a4f2649826478a2d55e948f1ca else 0) else (if j < 248 then (if j = 247 then 0x80001605c56ae65976527c22f5229e8c9cb else 0) else (if j = 248 then 0x800013fe236fe61a562e7962a5829b925af else 0))) else (if j < 252 then (if j = 250 then 0x80001641d65da619f64a7962e5229890dca else 0) else (if j < 253 then (if j = 252 then 0x80001864cd7ba5b9827682a36462a489ddf else 0) else (if j = 253 then 0x8009adc0016ce27762db91e2f43a8e7b9fe else 0)))))) else (if j < 311 then (if j < 263 then (if j < 256 then (if j < 255 then (if j = 254 then 0x80001a384f762568f2bc87a383eab2859ea else 0) else (if j = 255 then 0x80001914ee6826394a7b80a36476a589de0 else 0)) else (if j < 258 then (if j = 256 then 0x80001cf4226d61b77ef48f23f39eac7f9f4 else 0) else (if j < 260 then (if j = 258 then 0x80001b186b60e5e8bec185238402b2859eb else 0) else (if j = 260 then 0x80076f50015e224672f191e314329c7a1f6 else 0)))) else (if j < 283 then (if j < 279 then (if j = 263 then 0x80001ccc8e4d6517aece85e3d40aa6821fa else 0) else (if j < 282 then (if j = 279 then 0x800017023692d46aa5cea12457fdd58ad32 else 0) else (if j = 282 then 0x8000179a2e8c16e985ec9ce40839ce8d537 else 0))) else (if j < 284 then (if j = 283 then 0x80001812667d510b21c8a2a4f7b1bb8f13f else 0) else (if j < 291 then (if j = 284 then 0x80001752228f1b29cda89fe43819cf88545 else 0) else (if j = 291 then 0x8000186a318215aac9a0a22427d9b38f54c else 0))))) else (if j < 326 then (if j < 322 then (if j < 312 then (if j = 311 then 0x8000190a897e06bef51995e647419e96178 else 0) else (if j < 320 then (if j = 312 then 0x8000173a3e8f152ba97ba2e4c7b1c58a149 else 0) else (if j = 320 then 0x803ef38a4e8d147ffd4bddd3e707014596e else 0))) else (if j < 323 then (if j = 322 then 0x803ff3c1e0a3170e5190dfd4a7170146953 else 0) else (if j < 325 then (if j = 323 then 0x803de50e279f120ffcebdad5a693134496d else 0) else (if j = 325 then 0x803ff44e5b960f3f3d6ada1397272247154 else 0)))) else (if j < 397 then (if j < 327 then (if j = 326 then 0x803ff52ddfa4564bb5e4d994e777074a93a else 0) else (if j < 331 then (if j = 327 then 0x803ff3b5c2b0549de9bcdbd517331049d39 else 0) else (if j = 331 then 0x803ff56df2ac114d5588d6d587332847538 else 0))) else (if j < 416 then (if j = 397 then 0x803ff35a1b7f1bc9b6e6f19de7667373842 else 0) else (if j < 417 then (if j = 416 then 0x803ff3a20ca254ec8a05d49447fb084cd2c else 0) else (if j = 417 then 0x803ff33e42a48d6ef1bdd913474b244c93b else 0))))))) else (if j < 688 then (if j < 596 then (if j < 514 then (if j < 511 then (if j < 421 then (if j = 419 then 0x803ff2e606afd09ff96cd555274f1e47d42 else 0) else (if j = 421 then 0x803ff4922fb0874c9e46bb15c8030c51163 else 0)) else (if j < 512 then (if j = 511 then 0x803ff6f3ba5ee5c22a2e89fdb2360657216 else 0) else (if j < 513 then (if j = 512 then 0x803fe4d7ff5d30d5dcd998fe22120c51ded else 0) else (if j = 513 then 0x803ff89f715953c08fa67d7c923a0859e47 else 0)))) else (if j < 518 then (if j < 515 then (if j = 514 then 0x803af8ff35694db03fff7736e2fa0864660 else 0) else (if j < 516 then (if j = 515 then 0x803a090b2a5a1e8007477b76236a0164e47 else 0) else (if j = 516 then 0x803ff77f98462b31826589bca25e0556e20 else 0))) else (if j < 519 then (if j = 518 then 0x803ff713b96130a0bdcd8dfcc2120459619 else 0) else (if j < 536 then (if j = 519 then 0x80385973165ed5b007b974b3939e0569267 else 0) else (if j = 536 then 0x803ff14f92c85e5599ae39278c45cd61a3d else 0))))) else (if j < 635 then (if j < 631 then (if j < 598 then (if j = 596 then 0x803ba8474c69dca007357fb8c2aa0361646 else 0) else (if j < 630 then (if j = 598 then 0x803cd927235752e033ff777802a20b6166c else 0) else (if j = 630 then 0x8000194e813fe183ff16ab6722aa7351a7e else 0))) else (if j < 632 then (if j = 631 then 0x80001a3e8627251512bbaee732c2794ca76 else 0) else (if j < 634 then (if j = 632 then 0x8000174a675619d72f01a7e5831e5f5ca73 else 0) else (if j = 634 then 0x80001c5a80415ca54a4deea233aa4c4d9b8 else 0)))) else (if j < 643 then (if j < 641 then (if j = 635 then 0x80001c724c419f155a50ea6173ae5a4e1c3 else 0) else (if j < 642 then (if j = 641 then 0x803ff879588731ba48c162632a625f51606 else 0) else (if j = 642 then 0x803ff93d4b7eae39a5255de319fe7054e14 else 0))) else (if j < 644 then (if j = 643 then 0x803ff934eb99a95af9135d639a025e52a29 else 0) else (if j < 645 then (if j = 644 then 0x803ff9b0e393260a55775b6379867455634 else 0) else (if j = 645 then 0x803ff97dc05f765970a856e0f9b69657a2f else 0)))))) else (if j < 702 then (if j < 696 then (if j < 691 then (if j < 689 then (if j = 688 then 0x80001e3635415ec44a41f6e1d3366349db0 else 0) else (if j = 689 then 0x80001c6a60461cb5ba38ebe213b6554d9b7 else 0)) else (if j < 693 then (if j = 691 then 0x80001bae7a4b1b656e61e96223ba4d4f5c2 else 0) else (if j < 694 then (if j = 693 then 0x80001dba1b3f1dc55a4df221a376644a1b5 else 0) else (if j = 694 then 0x80001eb5f5449fa41a52f521831e7049db5 else 0)))) else (if j < 699 then (if j < 697 then (if j = 696 then 0x80001cba3a4cdd24d661ec61c37a5c4d9c3 else 0) else (if j < 698 then (if j = 697 then 0x80001d3a443adb25b26aebe203be4b4b5cb else 0) else (if j = 698 then 0x80001ffde2309da47a6dff61731e66445ac else 0))) else (if j < 700 then (if j = 699 then 0x80001e69ca44ddc4f674f0e1336a684a1c0 else 0) else (if j < 701 then (if j = 700 then 0x80025ffdac391f245270f821732e74475ac else 0) else (if j = 701 then 0x80061ffd674ba0840e66e5e0d3c669505c0 else 0))))) else (if j < 709 then (if j < 706 then (if j < 704 then (if j = 702 then 0x80001e89e64bdc741e80f521c31e6b491bb else 0) else (if j < 705 then (if j = 704 then 0x80028ffd90451fd3a67cf521730e7d491af else 0) else (if j = 705 then 0x80049ffd6a439d54a28fed21439e694b5ba else 0))) else (if j < 707 then (if j = 706 then 0x800d9ffd304f60c44e78d360b48e5c589c5 else 0) else (if j < 708 then (if j = 707 then 0x803ff7959f8df248e0e85ba1ca426458e1c else 0) else (if j = 708 then 0x803ff894faa8218add77576359ca5755e52 else 0)))) else (if j < 748 then (if j < 745 then (if j = 709 then 0x803ff7b9219ee9d9cd666123fa72475320e else 0) else (if j < 747 then (if j = 745 then 0x80074ffd1b511f346e95e1e0e3da7050dc0 else 0) else (if j = 747 then 0x80107ffcfc526044f27dc6606506555d9d3 else 0))) else (if j < 749 then (if j = 748 then 0x8010affcfa4fa224768ac86074d6615d1cc else 0) else (if j < 751 then (if j = 749 then 0x8010affcf64ea1c4c683c3a014da665edd8 else 0) else (if j = 751 then 0x80136ffd4438a3650a62badff5265e625e4 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 67 oHint uHint (67+k)) 704 12 := by
  decide +kernel


theorem checked : Rows 67 68 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 (append_segment pass544 pass560)) (append_segment pass576 (append_segment pass592 pass608))) (append_segment (append_segment pass624 (append_segment pass640 pass656)) (append_segment pass672 (append_segment pass688 pass704))))))

end Row067

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
