import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row223

private def oHint (j : Nat) : Nat := (if j < 483 then (if j < 477 then (if j < 400 then (if j < 398 then (if j = 285 then 0x5b6b9901f5767ff48cde675ba55311b9d64 else 0) else (if j < 399 then (if j = 398 then 0x4816059cc9a7f71811c3409bdffe7b485a2 else 0) else (if j = 399 then 0x459655fcde9a389871a03adbfffe9448d99 else 0))) else (if j < 401 then (if j = 400 then 0x4594d644d59739c8d17a365c4ffeb644995 else 0) else (if j < 402 then (if j = 401 then 0x48d43658ef8a3be8a17a31dcaffea3459b0 else 0) else (if j = 402 then 0x47d50558c7a8b7188db6409beffe9444996 else 0)))) else (if j < 480 then (if j < 478 then (if j = 477 then 0x4c93d5f4cb9b39e7c5c7381d1ffe6a471c5 else 0) else (if j < 479 then (if j = 478 then 0x48d41604baa0f8483db83adcfffe8d451a0 else 0) else (if j = 479 then 0x4e538534cfa4395819c33d1c5ffe6f441c4 else 0))) else (if j < 481 then (if j = 480 then 0x4d12e5e0c89cbaa8819134dcaffe98411c1 else 0) else (if j < 482 then (if j = 481 then 0x4c93857caaacb767d5e3429cfffe64459aa else 0) else (if j = 482 then 0x515105ec9ba1ba57f5cd371e1ffe72401cb else 0))))) else (if j < 621 then (if j < 486 then (if j < 484 then (if j = 483 then 0x4bd27608c895ba787da6361daffe9441dae else 0) else (if j < 485 then (if j = 484 then 0x52d145acbf9a7b67e5c8361e1ffe6640dda else 0) else (if j = 485 then 0x4f91c524a2adf88851cc3e9d2ffe813e9b5 else 0))) else (if j < 619 then (if j = 486 then 0x5291e534b2a8392799f140ddbffe46435cb else 0) else (if j < 620 then (if j = 619 then 0x8bb0464f4db48639419b57ad10074fbb199 else 0) else (if j = 620 then 0x912f853752b68679eda253ed300762b25b5 else 0)))) else (if j < 627 then (if j < 624 then (if j = 621 then 0x93af355f65ad491959a350ed00076bad5cf else 0) else (if j < 626 then (if j = 624 then 0x91f024bb36bd05ca9d9d54edc0076baf9aa else 0) else (if j = 626 then 0x932f54b357ae87aa61a950ec30077cac1cf else 0))) else (if j < 629 then (if j = 627 then 0x99af33e745b6c8dab99f4fedb00784a1ddc else 0) else (if j < 710 then (if j = 629 then 0x93b003bb1bbe078bb58c576cc0077faa5b0 else 0) else (if j = 710 then 0x2b5c528767e8c46b1d53007a8ff4b6a2916 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 566 then (if j < 371 then (if j < 364 then (if j < 360 then (if j < 356 then (if j = 354 then 0x80383bda006e555bf4feffdaa6295a91d29 else 0) else (if j < 358 then (if j = 356 then 0x80376d35cb6a57c69620ffdae6915c8d51e else 0) else (if j = 358 then 0x80382c1e0b6bd0c9e9bbffd996396694d20 else 0))) else (if j < 361 then (if j = 360 then 0x80001892cb9092a5d630a12188d92665e70 else 0) else (if j < 362 then (if j = 361 then 0x800019f276925075825f9ea168fd286327d else 0) else (if j = 362 then 0x800018ba619a5675ae389a61f8c53867e72 else 0)))) else (if j < 368 then (if j < 365 then (if j = 364 then 0x800019d63f9f948452779ca269011a63683 else 0) else (if j < 367 then (if j = 365 then 0x800018d68993d554b2749f6298cd1a64a7c else 0) else (if j = 367 then 0x800019c6568d16a536509be218b93267275 else 0))) else (if j < 369 then (if j = 368 then 0x8000180a748d96364e5e9b61d8914367672 else 0) else (if j < 370 then (if j = 369 then 0x8000198e3a8dd585328c9c2258b52f64a7f else 0) else (if j = 370 then 0x800019b5ed9ed7c452a099a308c92763a85 else 0))))) else (if j < 495 then (if j < 488 then (if j < 377 then (if j = 371 then 0x8000186212a259e5266996e2f8a13a67e77 else 0) else (if j < 487 then (if j = 377 then 0x800019724494d9241a799b2338d51f64e7c else 0) else (if j = 487 then 0x800018795e9a24e76def6796f6d6a7a0a17 else 0))) else (if j < 489 then (if j = 488 then 0x8000185daf86e4c745fb6dd746b2a6a0a05 else 0) else (if j < 493 then (if j = 489 then 0x800019753e87a6a7d5e26617168aaea321f else 0) else (if j = 493 then 0x800017b998762598622a6a58f686a2a29ff else 0)))) else (if j < 563 then (if j < 499 then (if j = 495 then 0x800017457289a8c772286ad7e6beb19ea01 else 0) else (if j < 562 then (if j = 499 then 0x8000174d29852728ea3e639946a2a3a220e else 0) else (if j = 562 then 0x80001a46154a20e686886c1eb3aa9e9d66d else 0))) else (if j < 564 then (if j = 563 then 0x80001815bf5de49822776f5e247e6a9fa60 else 0) else (if j < 565 then (if j = 564 then 0x8000186a0e422557a2986adee436899ca64 else 0) else (if j = 565 then 0x800018720f5ce4f7623f6e5f142a849e255 else 0)))))) else (if j < 679 then (if j < 572 then (if j < 569 then (if j < 567 then (if j = 566 then 0x800016321a5da4d91a556b1f74ee4d9fe5b else 0) else (if j < 568 then (if j = 567 then 0x80001a3253565da6ca406a1fa3ba959f263 else 0) else (if j = 568 then 0x8000177640676367fa146ce0046e679f252 else 0))) else (if j < 570 then (if j = 569 then 0x800018521961202806506c5f345e65a0263 else 0) else (if j < 571 then (if j = 570 then 0x8000186de25e27e67a7473de740e8b9a65a else 0) else (if j = 571 then 0x80001799e57224e7b636725ef47e5f9e257 else 0)))) else (if j < 672 then (if j < 573 then (if j = 572 then 0x800018f9ea596326d292709e94027d9c26e else 0) else (if j < 574 then (if j = 573 then 0x800019b611692365fe2f725f13aa959ca5a else 0) else (if j = 574 then 0x800019164d5563365e546b5fe41e8e97665 else 0))) else (if j < 676 then (if j = 672 then 0x80001686396b583a86469394e6d9daa9e32 else 0) else (if j < 677 then (if j = 676 then 0x8000168df780159aae5291931725d3aca41 else 0) else (if j = 677 then 0x800018d5b779d709aa478d12978dd7a9649 else 0))))) else (if j < 687 then (if j < 683 then (if j < 680 then (if j = 679 then 0x8000192d8978d909da3a8c530799c8ac246 else 0) else (if j < 682 then (if j = 680 then 0x80001bed0d7a1788ce5f8750d81dc9aba5a else 0) else (if j = 682 then 0x80001749ad8dd7ea2a368c939761cfabe44 else 0))) else (if j < 684 then (if j = 683 then 0x80001835968f55d9b24a8b124799d7aa64f else 0) else (if j < 685 then (if j = 684 then 0x80001eb0876b5b983a5883112869beac25b else 0) else (if j = 685 then 0x800019c1288b16d9c655899127ddc3aee57 else 0)))) else (if j < 716 then (if j < 714 then (if j = 687 then 0x800017d55d9bd5da264c89d1c7a5c9aea55 else 0) else (if j < 715 then (if j = 714 then 0x80078ffc92591f275a467dd408c5c9a1a49 else 0) else (if j = 715 then 0x80001c28b18ed538ea7783cf484dc4af66a else 0))) else (if j < 778 then (if j < 718 then (if j = 716 then 0x80001cc08f879808fa60850fe865baafe5e else 0) else (if j = 718 then 0x80002ffc22731957fe7e7e4f48a9bfafa6e else 0)) else (if j < 780 then (if j = 778 then 0x80001879804d25067b438f2ce62e456957b else 0) else (if j = 780 then 0x800017e177636765ff138dac16364e6698e else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 223 oHint uHint (223+k)) 544 16 := by
  decide +kernel


theorem checked : Rows 223 224 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256))))) (append_segment (append_segment (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400)))) (append_segment (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)) (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))))))

end Row223

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
