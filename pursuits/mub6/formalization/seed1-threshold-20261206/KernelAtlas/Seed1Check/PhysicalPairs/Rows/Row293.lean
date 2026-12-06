import KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row293

private def oHint (j : Nat) : Nat := (if j < 580 then (if j < 469 then (if j < 420 then (if j < 386 then (if j < 385 then (if j = 384 then 0x31f512d41f999d3fdb0e6d01affd1188b11 else 0) else (if j = 385 then 0x32342360339a5bbfc6f16700effd3787f11 else 0)) else (if j < 387 then (if j = 386 then 0x2e72827875911b8ff30873401f99288a30c else 0) else (if j < 388 then (if j = 387 then 0x2e32733c5c975aefeae26f002ffd328b6f5 else 0) else (if j = 388 then 0x2af492c81495ddcfff197080ffcd0587b2c else 0)))) else (if j < 466 then (if j < 421 then (if j = 420 then 0x79f1f9bef5379b057ea28ae7d4747372fff else 0) else (if j = 421 then 0x7c72293b0836164606e282a9a498856d3ff else 0)) else (if j < 467 then (if j = 466 then 0x2e70c2e0649b5acfaaf470c0bffd4f7eef9 else 0) else (if j < 468 then (if j = 467 then 0x28f2d2c81a9b5d1fbf186d008ffd297b740 else 0) else (if j = 468 then 0x2d31f368199e5d5f4afd6ec2dffd217f70b else 0))))) else (if j < 474 then (if j < 471 then (if j < 470 then (if j = 469 then 0x2b30e3684b9b9b4f82ec6c409ffd477ef16 else 0) else (if j = 470 then 0x2c6f22a499911abf96fd74001f615a7e713 else 0)) else (if j < 472 then (if j = 471 then 0x2c6db2d4ac931a2fa2dd77c01f8d61826e1 else 0) else (if j < 473 then (if j = 472 then 0x25b2c32c2296dd0fb30d6ec01fdd1383340 else 0) else (if j = 473 then 0x26b1a1ec47979cefff2678805fed0e7ff22 else 0)))) else (if j < 476 then (if j < 475 then (if j = 474 then 0x262fd3005e97dbcf8ef676403ffd2083709 else 0) else (if j = 475 then 0x26ee11e897925c0f87177bc01f992b7f712 else 0)) else (if j < 577 then (if j = 476 then 0x256f2290539c9c4f2f1a7280affd2878335 else 0) else (if j < 578 then (if j = 577 then 0x72853e811d5889ee15b3d74ff68829ffde6 else 0) else (if j = 578 then 0x78c30e794855460f1993ddd0c5d466ffdad else 0)))))) else (if j < 655 then (if j < 650 then (if j < 582 then (if j < 581 then (if j = 580 then 0x7dc69e055b54486e3db4cdd2567470ffda0 else 0) else (if j = 581 then 0x76c65e893c64887da992cecff62c37ffe11 else 0)) else (if j < 583 then (if j = 582 then 0x85467db17756c7df4969d414856c79ffd9c else 0) else (if j < 646 then (if j = 583 then 0x8287be01745f062e2999c692a6047cffdc9 else 0) else (if j = 646 then 0x7f456e19265c0d1e357cd353e59c32ffde6 else 0)))) else (if j < 652 then (if j < 651 then (if j = 650 then 0x8848cd8d575ccd5dd580c495c5c85cffdcb else 0) else (if j = 651 then 0x8f078d7d81590b3e9d5ac8d7052490ffd9c else 0)) else (if j < 653 then (if j = 652 then 0x8b06dd8d6f524bae558dc99615d895ffd75 else 0) else (if j < 654 then (if j = 653 then 0x8f4a2d31955a895e617fbf1695d09affd93 else 0) else (if j = 654 then 0x8c094dad79638b6d856fbcd585907bffdde else 0))))) else (if j < 661 then (if j < 657 then (if j < 656 then (if j = 655 then 0x8acb0d958466079d8d98b5d4862483ffde0 else 0) else (if j = 656 then 0x94cbcd15a05f896df980b31745dcafffda1 else 0)) else (if j < 659 then (if j = 657 then 0x978c9cdda664896e8951b49855649dffdb9 else 0) else (if j < 660 then (if j = 659 then 0x7239b06d109be02a8bcd30d56ffdd07ee1c else 0) else (if j = 660 then 0x6d3a301d15a15e5a0fff30d37fddaf7ae72 else 0)))) else (if j < 664 then (if j < 662 then (if j = 661 then 0x6d7a20051d9da01a47e333d5bfd59d7ba55 else 0) else (if j < 663 then (if j = 662 then 0x7379215d0d969f3a37ce2b96bffdc97de26 else 0) else (if j = 663 then 0x76fb10950f93223af7ab2cd59ffdb78e603 else 0))) else (if j < 668 then (if j = 664 then 0x6fb9d0ed089addfa07fc2b158ffdb979e5b else 0) else (if j < 669 then (if j = 668 then 0x68b8000548a59f49c3c73993afd5bf7864a else 0) else (if j = 669 then 0x6dfa70253699617a57ba32d5effd9683635 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 435 then (if j < 346 then (if j < 341 then (if j < 339 then (if j < 338 then (if j = 310 then 0x80001ab9c664ac069197b2d5668a4d65e55 else 0) else (if j = 338 then 0x803ff6d67864a09b854b9c12e7d4d68b76e else 0)) else (if j < 340 then (if j = 339 then 0x803ff8126959de0b09809a117820f789f60 else 0) else (if j = 340 then 0x803ff846cb581b2b612b9bd0b7f1018bf5c else 0))) else (if j < 343 then (if j < 342 then (if j = 341 then 0x803ff656195ca3ec41879f92e85cb88ab62 else 0) else (if j = 342 then 0x803ff7ae6142607c81749e516864e386762 else 0)) else (if j < 344 then (if j = 343 then 0x803ff6a6a758db7c3d77a4512824f284b53 else 0) else (if j < 345 then (if j = 344 then 0x803ff7ee744e5efbb170975257d8ff82b84 else 0) else (if j = 345 then 0x803ff6e6e958dbfc29209ed217b0f98576b else 0))))) else (if j < 425 then (if j < 366 then (if j < 347 then (if j = 346 then 0x803ff7d68846da8c0db09dd10825187cf67 else 0) else (if j = 347 then 0x803ff7c69b47debbe56196d377fcfe85f5d else 0)) else (if j < 422 then (if j = 366 then 0x800016c68291965ab96d77e2198535a95c2 else 0) else (if j = 422 then 0x803ff78ded48635c11cb9893185ce082f73 else 0))) else (if j < 430 then (if j < 427 then (if j = 425 then 0x803baffd83539e67fd53f6d6d5adbe49e66 else 0) else (if j = 427 then 0x803d5ffd0f79d937699ffed5a54e0740252 else 0)) else (if j < 432 then (if j = 430 then 0x803bcffd0e6b9c57e18df797358de64225f else 0) else (if j < 434 then (if j = 432 then 0x803c0ffcf37817886d9ef716b579fb3e26a else 0) else (if j = 434 then 0x803d7ffcd67cd7f7b5cdfb96556e093e652 else 0)))))) else (if j < 571 then (if j < 538 then (if j < 536 then (if j < 438 then (if j = 435 then 0x803c0ffca57fd8d825c9f5d7b582003b666 else 0) else (if j = 438 then 0x803e7ff071a353373a01ffd5f51a4034254 else 0)) else (if j < 537 then (if j = 536 then 0x8000161e66bf504859fa9f18b9dca07a6fb else 0) else (if j = 537 then 0x803ffbc62f5a1464bf054fe8984926cadd8 else 0))) else (if j < 541 then (if j < 540 then (if j = 538 then 0x803ffa61fd4e1cd4c7355468289508cfdc7 else 0) else (if j = 540 then 0x803ffb3226651ae3d6d95526a7fd11d3de5 else 0)) else (if j < 542 then (if j = 541 then 0x803ff9a9885d9f45734a5a28f894f8cd9bc else 0) else (if j < 557 then (if j = 542 then 0x803ff939ef61a284430558a6b878e2d49e6 else 0) else (if j = 557 then 0x803ff9f2214edc6583035725e86138d29b0 else 0))))) else (if j < 760 then (if j < 630 then (if j < 573 then (if j = 571 then 0x8036865594ffe1958d5f75971e15bf609f2 else 0) else (if j = 573 then 0x8037471989ffe1d4a5707415ee59cc615eb else 0)) else (if j < 631 then (if j = 630 then 0x80001721e36370954a706662b61f097d9b7 else 0) else (if j = 631 then 0x800018a1d23f36071de865e2a62f157d9a9 else 0))) else (if j < 780 then (if j < 778 then (if j = 760 then 0x80001492357a24ae98d25e99696a30c5952 else 0) else (if j = 778 then 0x80001855427bdfc55b687692ca6248959c2 else 0)) else (if j < 781 then (if j = 780 then 0x80001821528be134c3337752aa7a4a90dcd else 0) else (if j < 782 then (if j = 781 then 0x800019053f8a1d55bf127a131a7e4e8bdca else 0) else (if j = 782 then 0x800018ed4e961ef52ae57a92ea9e4e875d5 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 0 16 := by
  exact threshold_segment 293 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 16 16 := by
  exact threshold_segment 293 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 32 16 := by
  exact threshold_segment 293 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 48 16 := by
  exact threshold_segment 293 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 64 16 := by
  exact threshold_segment 293 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 80 16 := by
  exact threshold_segment 293 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 96 16 := by
  exact threshold_segment 293 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 112 16 := by
  exact threshold_segment 293 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 128 16 := by
  exact threshold_segment 293 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 144 16 := by
  exact threshold_segment 293 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 160 16 := by
  exact threshold_segment 293 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 176 16 := by
  exact threshold_segment 293 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 192 16 := by
  exact threshold_segment 293 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 208 16 := by
  exact threshold_segment 293 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 224 16 := by
  exact threshold_segment 293 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 240 16 := by
  exact threshold_segment 293 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 256 16 := by
  exact threshold_segment 293 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 272 16 := by
  exact threshold_segment 293 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 288 16 := by
  exact threshold_segment 293 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 304 16 := by
  exact threshold_segment 293 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 320 16 := by
  exact threshold_segment 293 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 336 16 := by
  exact threshold_segment 293 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 352 16 := by
  exact threshold_segment 293 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 368 16 := by
  exact threshold_segment 293 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 384 16 := by
  exact threshold_segment 293 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 400 16 := by
  exact threshold_segment 293 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 416 16 := by
  exact threshold_segment 293 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 432 16 := by
  exact threshold_segment 293 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 448 16 := by
  exact threshold_segment 293 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 464 16 := by
  exact threshold_segment 293 oHint uHint 464 16 (by decide) (by decide) (by decide +kernel)


private theorem pass480 :
    segment (fun k => checkPair 293 oHint uHint (293+k)) 480 10 := by
  exact threshold_segment 293 oHint uHint 480 10 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 293 294 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment (append_segment pass240 pass256) (append_segment pass272 pass288)) (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352))) (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)) (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)))))

end Row293

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
