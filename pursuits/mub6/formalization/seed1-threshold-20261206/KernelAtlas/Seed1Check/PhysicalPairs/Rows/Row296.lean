import KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row296

private def oHint (j : Nat) : Nat := (if j < 421 then (if j < 384 then (if j < 325 then (if j < 319 then (if j < 318 then (if j = 315 then 0xacf0269fe847a8f6611c49edc51c8e89bff else 0) else (if j = 318 then 0x9db117ef814a5fe4a62461abc474a97e7ff else 0)) else (if j < 324 then (if j = 319 then 0x9972981f813b1fa5063f686d1454a5753ff else 0) else (if j = 324 then 0x9371886b5e439c147a8d6e6ab45cb973bff else 0))) else (if j < 329 then (if j < 328 then (if j = 325 then 0x8cf328e75d329c749ea377eb1450b56a3ff else 0) else (if j = 328 then 0x9072a8d7544359c42ab56e2a9460cd6fbff else 0)) else (if j < 330 then (if j = 329 then 0x9872e79f884757c63a5c64ace478b8733ff else 0) else (if j = 330 then 0x95f22803564b96c48ae2676c1470bb73fff else 0)))) else (if j < 388 then (if j < 386 then (if j < 385 then (if j = 384 then 0x3eb7d3cc1188a3ad6b525f0b1ffd147bee0 else 0) else (if j = 385 then 0x3ef853f82689e37d2b42570a8ffd1f7b303 else 0)) else (if j < 387 then (if j = 386 then 0x36b7c2d8577fa20dc77564086ffd037c709 else 0) else (if j = 387 then 0x39b8339c5085221d175e6109fffcff7b703 else 0))) else (if j < 419 then (if j < 417 then (if j = 388 then 0x35b99364038224dd5388614a8ffce777f20 else 0) else (if j = 417 then 0x8bf2e8bb533a98e486da77ab7440cf63fff else 0)) else (if j < 420 then (if j = 419 then 0x8a72088b4a41d6e4fad671e9c494d569fff else 0) else (if j = 420 then 0x6a353993312ad2787671b2e79318d847fff else 0))))) else (if j < 473 then (if j < 469 then (if j < 467 then (if j < 466 then (if j = 421 then 0x6fb44927402d8e686eb7a2a8e378eb487ff else 0) else (if j = 466 then 0x3af4c3685b8d217d2745610a2ffd38736e5 else 0)) else (if j < 468 then (if j = 467 then 0x35f733481a8b647cef725c4a8ffd0f6eb30 else 0) else (if j = 468 then 0x393703dc158e643c4f70608c9ffcf97130a else 0))) else (if j < 471 then (if j < 470 then (if j = 469 then 0x36778368468ba35c6f6f5b8a9ffd076ef39 else 0) else (if j = 470 then 0x3135d2587a82e19d837e61c78ffd1b70b35 else 0)) else (if j < 472 then (if j = 471 then 0x3234c27c9584a04d4b7369081ffd1672f0a else 0) else (if j = 472 then 0x2efb72ec1a82257c4fc65d4aaffcb06f389 else 0)))) else (if j < 587 then (if j < 475 then (if j < 474 then (if j = 473 then 0x3235f288418762cd578d6a4a1ffcf671f0b else 0) else (if j = 474 then 0x2ef8829c5b8522cc2fc3690acffcb76eb52 else 0)) else (if j < 476 then (if j = 475 then 0x2c35517c8883a1cd07be6e089ffcdb6e73e else 0) else (if j = 476 then 0x2fb5b270568f62fc2ba6634a8ffce568757 else 0))) else (if j < 659 then (if j < 588 then (if j = 587 then 0x9b14daea256aa39ce801981795f4f5e621a else 0) else (if j = 588 then 0x9814db0e246628dbc0019595a658f0e7a29 else 0)) else (if j < 661 then (if j = 659 then 0x903e70e4b086668dbf2f21568ffd1cc9dcf else 0) else (if j = 661 then 0x86ff0040d786259d575c24d74ffd04baa0b else 0))))))

private def uHint (j : Nat) : Nat := (if j < 571 then (if j < 463 then (if j < 434 then (if j < 312 then (if j = 310 then 0x80001a79bb6629e6d1c4b2db2716ee499a3 else 0) else (if j = 312 then 0x80001a598d74e86715c7b05b273ee94d19b else 0)) else (if j < 438 then (if j = 434 then 0x803d9ff496885767adeaffdc260ac51a98f else 0) else (if j = 438 then 0x803e3fb83cae12b72a23ffdbf5deef14590 else 0))) else (if j < 538 then (if j < 537 then (if j = 463 then 0x800016e6819e924776496be5ca46455e99e else 0) else (if j = 537 then 0x803ffc0a235750559318532db7fe179a959 else 0)) else (if j < 541 then (if j = 538 then 0x803ffab5f449d8c5a744582d6835f69f94b else 0) else (if j < 557 then (if j = 541 then 0x803ffa0186581b164b575eae3835e99cd3c else 0) else (if j = 557 then 0x803ffa760d4ad8564f1459ab380217a553b else 0))))) else (if j < 631 then (if j < 576 then (if j < 573 then (if j = 571 then 0x8036c6b190ffdf05e1616dda7f025649960 else 0) else (if j = 573 then 0x8037978d87ffdf04f1706b197f566749d55 else 0)) else (if j < 630 then (if j = 576 then 0x800015cabb71ac17e55d6d6ac74ae859d72 else 0) else (if j = 630 then 0x800016e9e664b005966e56626636ee8d5d1 else 0))) else (if j < 760 then (if j < 632 then (if j = 631 then 0x800018a9d3397677e1c354a2764af88f5c0 else 0) else (if j = 632 then 0x80001459f87429e85e6b54e2c656fc8c5bf else 0)) else (if j < 778 then (if j = 760 then 0x800014fe2f7d24cd88f362dda90a6fa9145 else 0) else (if j < 780 then (if j = 778 then 0x800017f14d7b20e6033c71d879de848d17e else 0) else (if j = 780 then 0x800017b5598aa275770c725869f68889184 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 0 16 := by
  exact threshold_segment 296 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 16 16 := by
  exact threshold_segment 296 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 32 16 := by
  exact threshold_segment 296 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 48 16 := by
  exact threshold_segment 296 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 64 16 := by
  exact threshold_segment 296 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 80 16 := by
  exact threshold_segment 296 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 96 16 := by
  exact threshold_segment 296 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 112 16 := by
  exact threshold_segment 296 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 128 16 := by
  exact threshold_segment 296 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 144 16 := by
  exact threshold_segment 296 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 160 16 := by
  exact threshold_segment 296 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 176 16 := by
  exact threshold_segment 296 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 192 16 := by
  exact threshold_segment 296 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 208 16 := by
  exact threshold_segment 296 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 224 16 := by
  exact threshold_segment 296 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 240 16 := by
  exact threshold_segment 296 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 256 16 := by
  exact threshold_segment 296 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 272 16 := by
  exact threshold_segment 296 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 288 16 := by
  exact threshold_segment 296 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 304 16 := by
  exact threshold_segment 296 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 320 16 := by
  exact threshold_segment 296 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 336 16 := by
  exact threshold_segment 296 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 352 16 := by
  exact threshold_segment 296 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 368 16 := by
  exact threshold_segment 296 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 384 16 := by
  exact threshold_segment 296 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 400 16 := by
  exact threshold_segment 296 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 416 16 := by
  exact threshold_segment 296 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 432 16 := by
  exact threshold_segment 296 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 448 16 := by
  exact threshold_segment 296 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 464 16 := by
  exact threshold_segment 296 oHint uHint 464 16 (by decide) (by decide) (by decide +kernel)


private theorem pass480 :
    segment (fun k => checkPair 296 oHint uHint (296+k)) 480 7 := by
  exact threshold_segment 296 oHint uHint 480 7 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 296 297 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment (append_segment pass240 pass256) (append_segment pass272 pass288)) (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352))) (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)) (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)))))

end Row296

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
