import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row214

private def oHint (j : Nat) : Nat := (if j < 644 then (if j < 495 then (if j < 491 then (if j < 489 then (if j < 488 then (if j = 487 then 0xb955affd428fd899dc93ae92038a04d89e7 else 0) else (if j = 488 then 0xb9554ffd558a996a0c7ab68f93ca10d91d0 else 0)) else (if j < 490 then (if j = 489 then 0xbc15affd308b59aa9c74b59153c5e8db5d9 else 0) else (if j = 490 then 0xb9d67ffd2e839bfa4883ae5103f1f6dd5d9 else 0))) else (if j < 493 then (if j < 492 then (if j = 491 then 0xbf55fffd1e8c5aeaf05aba8fc395f4dc9da else 0) else (if j = 492 then 0xc3155ffd2c89191ab087c44ec38dfade9b6 else 0)) else (if j < 494 then (if j = 493 then 0xbed64ffd2d7edb9a7c92b94f73f9f6e09b8 else 0) else (if j = 494 then 0xc4969ffd028c195a9ca7bad12339f3dfdcf else 0)))) else (if j < 499 then (if j < 497 then (if j < 496 then (if j = 495 then 0xc0976ffd238a195a3ca4b650f3260cdcddb else 0) else (if j = 496 then 0xbed68ffd2e875939a8cbb2d1237a10de5c6 else 0)) else (if j < 498 then (if j = 497 then 0xc296affd2e831a7a8492c10e237611df9b9 else 0) else (if j = 498 then 0xc317affcf2811c8b2c88b81103add5e29d0 else 0))) else (if j < 501 then (if j < 500 then (if j = 499 then 0xc2978ffcfe825b2a80b9b391d389e7e35ca else 0) else (if j = 500 then 0xc8588ffce9861a8b389dbf1062e9f3e19d7 else 0)) else (if j < 502 then (if j = 501 then 0xc2181ffd067c5caab8a3b6cff3a1f6e31c6 else 0) else (if j = 502 then 0xc857fffcfb80da4a9ccbc08ff345fce41ae else 0))))) else (if j < 769 then (if j < 763 then (if j < 711 then (if j < 708 then (if j = 644 then 0x95f0eca0bdce85a4c769ffca51e35767df9 else 0) else (if j = 708 then 0x99b13ce0bcc304451b88ffc8b1c378705d8 else 0)) else (if j < 712 then (if j = 711 then 0xb6c587b2b55ebff5e06befeeb7fe3f36825 else 0) else (if j = 712 then 0xaec2174f3445fff5e06bda7638ba0d2a837 else 0))) else (if j < 765 then (if j < 764 then (if j = 763 then 0xbb887876d5567dc6b02effeb06e26434c4b else 0) else (if j = 764 then 0xbacd992a4a637a06f481ffe576a6634487a else 0)) else (if j < 768 then (if j = 765 then 0xbbcd49b6dc3bbb670057ffe716227f3c085 else 0) else (if j = 768 then 0xbac55827234abff6ac05fc7097564328c33 else 0)))) else (if j < 773 then (if j < 771 then (if j < 770 then (if j = 769 then 0xbcca3896236efdd63090ffe807765043832 else 0) else (if j = 770 then 0xbc863876cd4dfff66846fd2f07e62231026 else 0)) else (if j < 772 then (if j = 771 then 0xbac7277ef948bff65473ebf1a7ba3e3182e else 0) else (if j = 772 then 0xbf49b806ef453ee6d45dffec66ee6f31834 else 0))) else (if j < 775 then (if j < 774 then (if j = 773 then 0xbe4848730f407ed72025ffefc736352a443 else 0) else (if j = 774 then 0xb983d7f362343ff6d424ef7697da1a1f035 else 0)) else (if j < 776 then (if j = 775 then 0xbfc8c7d6b4593ff6286bf56da7265b3a82c else 0) else (if j < 777 then (if j = 776 then 0xbf0c78d681597c96f461ffe9d6e6433dc5d else 0) else (if j = 777 then 0xbe4d6972c24ebb47342cffe9662a5e3b082 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 402 then (if j < 287 then (if j < 234 then (if j < 231 then (if j < 229 then (if j = 224 then 0x8000198a608b24c5d9509fe3e9124e5695a else 0) else (if j < 230 then (if j = 229 then 0x800019328462217845809fdcc60a0a83a20 else 0) else (if j = 230 then 0x8000188a346d2208e19f96dbd62a1a88e26 else 0))) else (if j < 232 then (if j = 231 then 0x800017ce7a6366588d7d969be6920e87a1e else 0) else (if j < 233 then (if j = 232 then 0x800017f26b702678116e991b66822584217 else 0) else (if j = 233 then 0x800018b62076a03891b09a1b460e2486e26 else 0)))) else (if j < 237 then (if j < 235 then (if j = 234 then 0x8000177e526f241879b3971aa6921288e25 else 0) else (if j < 236 then (if j = 235 then 0x8000181e3f7ee33819869c1a864a2f84e18 else 0) else (if j = 236 then 0x800016ce138423b889cc949906a62a8aa24 else 0))) else (if j < 239 then (if j = 237 then 0x800017967d7624f7c9859d9a669a1a84e17 else 0) else (if j < 240 then (if j = 239 then 0x800016e9d87ce4791dec8d19b6962c8ce2e else 0) else (if j = 240 then 0x80001685fb78e79929be8b19e6ca2d8ce28 else 0))))) else (if j < 361 then (if j < 329 then (if j < 313 then (if j = 287 then 0x800017418779577ad694819996a1a2a8283 else 0) else (if j < 315 then (if j = 313 then 0x803826239260b0697c01a034a439ba5e600 else 0) else (if j = 315 then 0x8035150bab62253cf8019a339499cd5e9ff else 0))) else (if j < 359 then (if j = 329 then 0x803ff46fee7389fc69759ebc4241d34ea2b else 0) else (if j < 360 then (if j = 359 then 0x80001562918b5e7f0c4081a448a97e9eda0 else 0) else (if j = 360 then 0x8000188e848ad6f9f93b8626689d689719d else 0)))) else (if j < 398 then (if j < 362 then (if j = 361 then 0x8000192e4d8bd5f9a96b88e50891729799c else 0) else (if j < 366 then (if j = 362 then 0x800018323b97d9e9a94c896408f95f9919d else 0) else (if j = 366 then 0x8000189a6d89179a413b8765c891659a99a else 0))) else (if j < 400 then (if j < 399 then (if j = 398 then 0x800015f1999a6547465f955568da366a63d else 0) else (if j = 399 then 0x800015f5d2886767aa319294f8be456f237 else 0)) else (if j < 401 then (if j = 400 then 0x80001551ce82eb47ca2e91d3e8da5b6e632 else 0) else (if j = 401 then 0x800015f1d6752a089a1790d458ae5572232 else 0)))))) else (if j < 514 then (if j < 480 then (if j < 477 then (if j < 421 then (if j = 402 then 0x800014c5af912897ce6393d3c90a406de3a else 0) else (if j < 440 then (if j = 421 then 0x803df6a33e84401483ef7d76a282065ae86 else 0) else (if j = 440 then 0x803ff529ce5e1e785f7266dac985317cf34 else 0))) else (if j < 478 then (if j = 477 then 0x800016b16b90a477e26c9755e89e3868242 else 0) else (if j < 479 then (if j = 478 then 0x800015c58090a7b76a799754b8c24368242 else 0) else (if j = 479 then 0x80001595818f25a87e69951498ea366d23c else 0)))) else (if j < 483 then (if j < 481 then (if j = 480 then 0x8000157d8785ea08924392d428ea536d632 else 0) else (if j < 482 then (if j = 481 then 0x800015d139a2e49732b79b9548d22b62a4e else 0) else (if j = 482 then 0x800016150593a7382ab09b14d8be3f62a49 else 0))) else (if j < 485 then (if j < 484 then (if j = 483 then 0x8000156d937c29888e6c9693b8be4b6ca3e else 0) else (if j = 484 then 0x80001621488625e8ce8d98d4b8b63a68e45 else 0)) else (if j < 486 then (if j = 485 then 0x800014953d95e8c846af991389123c67643 else 0) else (if j = 486 then 0x800016011d9c22a816c99c1558ce2462254 else 0))))) else (if j < 543 then (if j < 532 then (if j < 519 then (if j = 514 then 0x803ff86a2b53f006c1ba8f8e6a1d62b5a23 else 0) else (if j < 531 then (if j = 519 then 0x803ff9b20b48f19599e58b8e7a4d72b9204 else 0) else (if j = 531 then 0x8000175e9964a5c9b537a095d59290985d1 else 0))) else (if j < 533 then (if j = 532 then 0x800017c23e66e6e9457a9ed5e5ca7f969de else 0) else (if j < 534 then (if j = 533 then 0x800017624f616509d5919a5635e2709a9e6 else 0) else (if j = 534 then 0x800017fa5f5b6399d18b9d1525fa6f9a5e7 else 0)))) else (if j < 552 then (if j < 544 then (if j = 543 then 0x80001885f957a649a5bc9a95560e669a1f1 else 0) else (if j < 546 then (if j = 544 then 0x800018121663a80991759ad665ae83991e0 else 0) else (if j = 546 then 0x800018464f6427098142a315459686991d5 else 0))) else (if j < 639 then (if j < 598 then (if j = 552 then 0x80001955d157645945e79b15164e51995fb else 0) else (if j = 598 then 0x803ff856083d71c7ddd9948f0a3158b6606 else 0)) else (if j < 658 then (if j = 639 then 0x800015769d4773a9595059668a556e925e1 else 0) else (if j = 658 then 0x803ff5210364222937b07015a9bd258e71c else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 214 oHint uHint (214+k)) 560 9 := by
  decide +kernel


theorem checked : Rows 214 215 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)) (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))))))

end Row214

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
