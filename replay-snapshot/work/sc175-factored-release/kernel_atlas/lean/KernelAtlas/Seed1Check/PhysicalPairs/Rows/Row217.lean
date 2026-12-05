import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row217

private def oHint (j : Nat) : Nat := (if j < 482 then (if j < 402 then (if j < 399 then (if j < 398 then (if j = 285 then 0x5a2d78da02683ff47d17581af582e2c8995 else 0) else (if j = 398 then 0x4914f598cdaa77a835a639dabffea6431b8 else 0)) else (if j < 400 then (if j = 399 then 0x46555600e29cb9089982341acffebf441b0 else 0) else (if j < 401 then (if j = 400 then 0x4713c648dc99fa18f55a2f5b0ffee23fdaf else 0) else (if j = 401 then 0x49d36668f18d3c18d15a2bdb7ffecf411c2 else 0)))) else (if j < 479 then (if j < 477 then (if j = 402 then 0x48d3e558cbabb798ad97399acffec13f5ae else 0) else (if j < 478 then (if j = 477 then 0x4dd305f8cd9e7a47eda8329c0ffe96419d7 else 0) else (if j = 478 then 0x4a130604bea438b86199345bdffebb3f9b6 else 0))) else (if j < 480 then (if j = 479 then 0x4f52b53cd0a6f9c83da5375b6ffe9b3e9d6 else 0) else (if j < 481 then (if j = 480 then 0x4e9205ecca9ffae8a9702edb9ffec43bdd4 else 0) else (if j = 481 then 0x4d929578aaaff7e7f9c53cdbfffe923fdbb else 0))))) else (if j < 620 then (if j < 484 then (if j < 483 then (if j = 482 then 0x529045f899a5ba9825ad321d2ffea33a1d7 else 0) else (if j = 483 then 0x4d118614c9993ac8a985301c7ffec43c5be else 0)) else (if j < 485 then (if j = 484 then 0x541095b8be9e3ba811a8311d1ffe953ade6 else 0) else (if j < 486 then (if j = 485 then 0x5110c528a3b1b8f871ac389c2ffeb1381c7 else 0) else (if j = 486 then 0x53912538b0abb997c5d33c1ccffe763d1d7 else 0)))) else (if j < 629 then (if j < 624 then (if j = 620 then 0x8bb2055768c1814a618e4a2cb0076ec4990 else 0) else (if j < 627 then (if j = 624 then 0x8c32c4cb44c9407b35874b2d300778c2182 else 0) else (if j = 627 then 0x94f1f3d354c243db6d89456d300797b25bb else 0))) else (if j < 639 then (if j = 629 then 0x8e72c39b23cac26c8d734d2c000792bc58a else 0) else (if j < 710 then (if j = 639 then 0x2b1ca48bb7de8c9b7c15007b9eecf8a5cfa else 0) else (if j = 710 then 0x2d9c02db57e684eb4944007a9f24e9a2d17 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 569 then (if j < 377 then (if j < 365 then (if j < 361 then (if j < 358 then (if j = 356 then 0x8038fd85d765d946d5eaffd347e5728bd34 else 0) else (if j < 360 then (if j = 358 then 0x8039ec262865924ae55effd1279d7c95137 else 0) else (if j = 360 then 0x800018bec59211b5e231965e99a93d61692 else 0))) else (if j < 362 then (if j = 361 then 0x80001a2271938f659261945e89cd3d5e29f else 0) else (if j < 364 then (if j = 362 then 0x800018e25a9b95b5be38901f398d4e63691 else 0) else (if j = 364 then 0x80001a023aa053846a76929f99cd315e2a2 else 0)))) else (if j < 369 then (if j < 367 then (if j = 365 then 0x800018fe8394d474c675951fb999325fe9b else 0) else (if j < 368 then (if j = 367 then 0x800019f2508e15d54650921f497d4862a93 else 0) else (if j = 368 then 0x8000182e6d8ed5765e60915f29595863290 else 0))) else (if j < 370 then (if j = 369 then 0x800019b6358e9495468d925f8981455fa9e else 0) else (if j < 371 then (if j = 370 then 0x800019d9ea9f56d46e9f906069893e5eaa1 else 0) else (if j = 371 then 0x800018820ca319253e698d2059615163a92 else 0))))) else (if j < 562 then (if j < 487 then (if j < 472 then (if j = 377 then 0x800019963e959864327992a0d9793560a95 else 0) else (if j < 474 then (if j = 472 then 0x8037072973e891eb1d3d73d3affd99651cb else 0) else (if j = 474 then 0x803766b9c1ec12fa651776d29ffd87671db else 0))) else (if j < 488 then (if j = 487 then 0x800018c14e9e252721eb585177cebd9f65f else 0) else (if j < 493 then (if j = 488 then 0x800018ada08ba4d6f9f55f11d79abb9fa4c else 0) else (if j = 493 then 0x80001809887a65a822225bd38766b8a1a46 else 0)))) else (if j < 565 then (if j < 563 then (if j = 562 then 0x80001a4e0f45a0d6ba935cdb94be9c9c69d else 0) else (if j < 564 then (if j = 563 then 0x8000181db659a4c84a83605ae5866e9da92 else 0) else (if j = 564 then 0x8000186e053d6587cea55b5bb5428c9ae96 else 0))) else (if j < 567 then (if j < 566 then (if j = 565 then 0x8000187a0758a5078e4a5f9bd536869ca85 else 0) else (if j = 566 then 0x8000163a1259a4f942605cdc65e2549da8a else 0)) else (if j < 568 then (if j = 567 then 0x80001a3e50525d66f6495bdc74ce939e290 else 0) else (if j = 568 then 0x8000177e3b642358261c5f1ce56e6c9d67e else 0)))))) else (if j < 683 then (if j < 672 then (if j < 572 then (if j < 570 then (if j = 569 then 0x8000185e135da0182e595e9c1562689e690 else 0) else (if j < 571 then (if j = 570 then 0x80001871d859e816aa8064db45168d98a8b else 0) else (if j = 571 then 0x8000179ddd6ee4e7e24064dbe576629c684 else 0))) else (if j < 573 then (if j = 572 then 0x80001901e2556337029d621b750a7e9a69e else 0) else (if j < 574 then (if j = 573 then 0x800019be0a65a3462a38645be4ba949ba87 else 0) else (if j = 574 then 0x8000191e485123268e5d5fddd4e68a96a8a else 0)))) else (if j < 679 then (if j < 676 then (if j = 672 then 0x800017120d72974a624c8d507805cfac248 else 0) else (if j < 677 then (if j = 676 then 0x80001739c686949a7a5b8b0e6855c7af25b else 0) else (if j = 677 then 0x800019997e8215e96256868de8bdcaabe64 else 0))) else (if j < 680 then (if j = 679 then 0x800019e54d805839a24685ce88c1bcae260 else 0) else (if j < 682 then (if j = 680 then 0x80001cd8c88256687271808c2949bcade78 else 0) else (if j = 682 then 0x800017f57e929709fa40864f1885c3ae65d else 0))))) else (if j < 714 then (if j < 686 then (if j < 684 then (if j = 683 then 0x800018fd649494c97258848d98c5c9ad26b else 0) else (if j < 685 then (if j = 684 then 0x80001fb036739ad7e26b7c4ca98db2ae678 else 0) else (if j = 685 then 0x80001a94ed9095e9866382cc8905b6b1674 else 0))) else (if j < 687 then (if j = 686 then 0x80001a5100989848f6427fce5905bface6c else 0) else (if j < 713 then (if j = 687 then 0x8000188d309f54d9f659834d18cdbdb1671 else 0) else (if j = 713 then 0x80001fc4567b19570e747acc59a9b9abe7e else 0)))) else (if j < 717 then (if j < 715 then (if j = 714 then 0x8009effc7f605ee7264e79d24969c69fe56 else 0) else (if j < 716 then (if j = 715 then 0x80001d147b9214289e877d0a8975b7b228b else 0) else (if j = 716 then 0x80001da4518c1748b2727e4b5989aeb227c else 0))) else (if j < 719 then (if j < 718 then (if j = 717 then 0x80001dc85f8b59982a5c7b0cf981b4ae27b else 0) else (if j = 718 then 0x8003dffc26761967ba7f784d2991bcac67e else 0)) else (if j < 723 then (if j = 719 then 0x80001d986a9094f866817b4c19c5a7ac68a else 0) else (if j = 723 then 0x80053ffc556b5c978a55778fb995bca6a6d else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 217 oHint uHint (217+k)) 560 6 := by
  decide +kernel


theorem checked : Rows 217 218 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)) (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))))))

end Row217

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
