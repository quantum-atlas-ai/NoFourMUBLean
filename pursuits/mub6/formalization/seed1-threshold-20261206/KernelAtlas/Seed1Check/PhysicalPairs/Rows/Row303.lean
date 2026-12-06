import KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row303

private def oHint (j : Nat) : Nat := (if j < 471 then (if j < 421 then (if j < 387 then (if j < 385 then (if j = 384 then 0x3a3543541590de9fcb096c85affd1a88ec9 else 0) else (if j < 386 then (if j = 385 then 0x3a34a3d02d925d0fa6ef66850ffd34886d1 else 0) else (if j = 386 then 0x34b382cc65889cdfff0d72038fc9238aad2 else 0))) else (if j < 388 then (if j = 387 then 0x36338398588f1c5faae86e044ffd238bec3 else 0) else (if j < 420 then (if j = 388 then 0x3235f31c018bdf7ff3276f047ffcf6892f7 else 0) else (if j = 420 then 0x7cf3195b1d38d885de9d94a843b0946b3ff else 0)))) else (if j < 468 then (if j < 466 then (if j = 421 then 0x7fb308df2c3854064ede8b29f3e8a6663ff else 0) else (if j < 467 then (if j = 466 then 0x35f1135460945bef86ed7004cffd557eeb4 else 0) else (if j = 467 then 0x31f3634414925e9f8f186c84bffd287cafb else 0))) else (if j < 469 then (if j = 468 then 0x35f2d3cc16961eeeff026e06dffd18806d4 else 0) else (if j < 470 then (if j = 469 then 0x333213bc49939ccf32f46b44bffd367f6e5 else 0) else (if j = 470 then 0x2db112a4798a5b9fff117241eff9497eee8 else 0))))) else (if j < 582 then (if j < 474 then (if j < 472 then (if j = 471 then 0x2f2fa2dc988d1b1fc6ef76028ffd4b82abc else 0) else (if j < 473 then (if j = 472 then 0x2d35334c168c1f3f5b2e6d03fffce784f27 else 0) else (if j = 473 then 0x2eb262643e8e5e6fd32777845ffd10802df else 0))) else (if j < 475 then (if j = 474 then 0x2df203285c8e9d9f1b1375046ffcfc83eee else 0) else (if j < 476 then (if j = 475 then 0x2a7021f0838a9d5f93307ac2cffd137f6ec else 0) else (if j = 476 then 0x2df062e852949dced3237244dffd1b78700 else 0)))) else (if j < 659 then (if j < 653 then (if j = 582 then 0x73c38ec90f6801ff599ce310852c4dffde2 else 0) else (if j < 657 then (if j = 653 then 0x82077e15416a433e9dacca93a5787bffdce else 0) else (if j = 657 then 0x8d8a1d99647104dead6fbe9684cc86ffdef else 0))) else (if j < 663 then (if j < 661 then (if j = 659 then 0x7bfa10b0f791613aebd526178ffd918de29 else 0) else (if j = 661 then 0x76fb201d0093211ab3f928179ffd6189262 else 0)) else (if j < 744 then (if j = 663 then 0x847c80cce786a41bafa92097bffd64a520c else 0) else (if j = 744 then 0x4e6a5ca5ad571551e3ffc72154f55b2bb88 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 432 then (if j < 343 then (if j < 340 then (if j < 312 then (if j = 310 then 0x80001ad1c0616bf685a7b8d8756e845ca3f else 0) else (if j < 338 then (if j = 312 then 0x80001ac9966fead6a9a4b69895a2865e632 else 0) else (if j = 338 then 0x803ff6e2686bdf0bd940abd6c6c11080b25 else 0))) else (if j < 341 then (if j = 340 then 0x803ff84aba5f999bbd1fab5486dd3581f17 else 0) else (if j < 342 then (if j = 341 then 0x803ff66e0a64223c9978af96d750ef7f719 else 0) else (if j = 342 then 0x803ff7c2524a5eecd965add53759137c320 else 0)))) else (if j < 346 then (if j < 344 then (if j = 343 then 0x803ff6b69760d9dc916ab3d4f719277a70c else 0) else (if j < 345 then (if j = 344 then 0x803ff7ee6755dd7c0164a69636c53278f3f else 0) else (if j = 345 then 0x803ff6f2d8605a8c7515ae95d69d2c7bb27 else 0))) else (if j < 427 then (if j < 425 then (if j = 346 then 0x803ff7e2784ed8ec61a3acd4b7314873b21 else 0) else (if j = 425 then 0x803baffd685a5e580d51fa19a4c2093fa44 else 0)) else (if j < 430 then (if j = 427 then 0x803d2fe0f580d9077da4ffd8b4664838a34 else 0) else (if j = 430 then 0x803beffcf2725c27ed8efa99e4a62a39240 else 0))))) else (if j < 539 then (if j < 438 then (if j < 434 then (if j = 432 then 0x803c2ffcd67ed76875a1fa59848e3d3524d else 0) else (if j < 435 then (if j = 434 then 0x803daffcb883d7c7c1d0fed924824a35a36 else 0) else (if j = 435 then 0x803c3ffc888698a82dcbf8da54a2413224a else 0))) else (if j < 537 then (if j < 536 then (if j = 438 then 0x803e3fc45ca9d3274606ffd8e43e762ea3a else 0) else (if j = 536 then 0x8000162a5eb612086605a11a6980e872ac4 else 0)) else (if j < 538 then (if j = 537 then 0x803ffbfe235ed2b4c70953ad36bd6eb91df else 0) else (if j = 538 then 0x803ffaadf4521af4cf3757ece7054dbe5cf else 0)))) else (if j < 557 then (if j < 540 then (if j = 539 then 0x803ffb19b76f5a84530c5bed668d3ebc5ea else 0) else (if j < 541 then (if j = 540 then 0x803ffb7e18689923eade58eb86615bc19ec else 0) else (if j = 541 then 0x803ff9fd8260dd357b4b5dada70940bbdc2 else 0))) else (if j < 631 then (if j < 630 then (if j = 557 then 0x803ffa521152da957f0759eac6cd76c29ba else 0) else (if j = 630 then 0x80001709e8663005526d5ee3d58ee78a1d5 else 0)) else (if j < 632 then (if j = 631 then 0x800018a9d53ef5e751d75e23e59af28b5c5 else 0) else (if j = 632 then 0x800014bdf8746a37c2745da435befc879bf else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 0 16 := by
  exact threshold_segment 303 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 16 16 := by
  exact threshold_segment 303 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 32 16 := by
  exact threshold_segment 303 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 48 16 := by
  exact threshold_segment 303 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 64 16 := by
  exact threshold_segment 303 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 80 16 := by
  exact threshold_segment 303 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 96 16 := by
  exact threshold_segment 303 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 112 16 := by
  exact threshold_segment 303 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 128 16 := by
  exact threshold_segment 303 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 144 16 := by
  exact threshold_segment 303 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 160 16 := by
  exact threshold_segment 303 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 176 16 := by
  exact threshold_segment 303 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 192 16 := by
  exact threshold_segment 303 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 208 16 := by
  exact threshold_segment 303 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 224 16 := by
  exact threshold_segment 303 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 240 16 := by
  exact threshold_segment 303 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 256 16 := by
  exact threshold_segment 303 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 272 16 := by
  exact threshold_segment 303 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 288 16 := by
  exact threshold_segment 303 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 304 16 := by
  exact threshold_segment 303 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 320 16 := by
  exact threshold_segment 303 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 336 16 := by
  exact threshold_segment 303 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 352 16 := by
  exact threshold_segment 303 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 368 16 := by
  exact threshold_segment 303 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 384 16 := by
  exact threshold_segment 303 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 400 16 := by
  exact threshold_segment 303 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 416 16 := by
  exact threshold_segment 303 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 432 16 := by
  exact threshold_segment 303 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 448 16 := by
  exact threshold_segment 303 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 303 oHint uHint (303+k)) 464 16 := by
  exact threshold_segment 303 oHint uHint 464 16 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 303 304 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336))) (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)) (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)))))

end Row303

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
