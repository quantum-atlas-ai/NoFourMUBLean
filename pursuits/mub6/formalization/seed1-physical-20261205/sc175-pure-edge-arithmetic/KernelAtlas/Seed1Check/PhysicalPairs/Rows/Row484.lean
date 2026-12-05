import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row484

private def oHint (j : Nat) : Nat := (if j < 696 then (if j = 691 then 0x251577560086970247ffa5da6f7cdb18290 else 0) else (if j < 702 then (if j = 696 then 0x3212c66a278e99027fca97187ffce220aa4 else 0) else (if j = 702 then 0x435085163f9c9993639089568ffd07296b7 else 0)))

private def uHint (j : Nat) : Nat := (if j < 592 then (if j < 543 then (if j < 532 then (if j < 505 then (if j < 504 then (if j = 503 then 0x8000190d616166e85256835e06363c94df7 else 0) else (if j = 504 then 0x80001945a260e2b89e39879f75ce3097ded else 0)) else (if j < 506 then (if j = 505 then 0x800017f57974655836577d9e561253959fa else 0) else (if j < 531 then (if j = 506 then 0x80001891c569a3a7366888df05b247931f0 else 0) else (if j = 531 then 0x800014fe90616049c6395fa2676db59ae5f else 0)))) else (if j < 537 then (if j < 533 then (if j = 532 then 0x800015e2475fa318be635d62270dd798271 else 0) else (if j = 533 then 0x800014727b5f209a1e5e5da1c799a69ce6d else 0)) else (if j < 540 then (if j = 537 then 0x80001a0591729e47626e751bf899b895e3f else 0) else (if j < 541 then (if j = 540 then 0x80001929ad7e2226ae49779a58a5ba9564b else 0) else (if j = 541 then 0x800018ed3b7663a7ca89795b97d9cc99a3f else 0))))) else (if j < 552 then (if j < 547 then (if j < 545 then (if j = 543 then 0x8000165e28522318ee8c57e1e735db98e7b else 0) else (if j = 545 then 0x800016c1f15d253802965b6166e1ef96a82 else 0)) else (if j < 548 then (if j = 547 then 0x8000174a2f5da1b7ce7b5ba236cdee9627a else 0) else (if j < 550 then (if j = 548 then 0x800017f5ee5be3172aab5ae1969dfb9528e else 0) else (if j = 550 then 0x8000160646601fe90e7b5c61973dc599a7e else 0)))) else (if j < 557 then (if j < 553 then (if j = 552 then 0x800017d60f4fa14806a8566206f1f296e85 else 0) else (if j = 553 then 0x80001816025d1ef7d6a159e1a6f1ec95e87 else 0)) else (if j < 575 then (if j = 557 then 0x800017dde4696157be7f6d9c27e9d197a64 else 0) else (if j < 576 then (if j = 575 then 0x800018625174d3176eb3ac61a7250b7f263 else 0) else (if j = 576 then 0x8000180a617b93381673a961274d127c66f else 0)))))) else (if j < 627 then (if j < 622 then (if j < 619 then (if j < 593 then (if j = 592 then 0x8036c53da2a1401f92a26424165e76a817a else 0) else (if j = 593 then 0x803745bdc6a4c46ffdef60a2b6ce88a118c else 0)) else (if j < 620 then (if j = 619 then 0x803ff8b134749deba1ff9faf24a64e51dd4 else 0) else (if j < 621 then (if j = 620 then 0x803ff8f50a86ddfbfdb1a36f23fe7c531bd else 0) else (if j = 621 then 0x803ff93ceb931dcbfd9198b004c65d505d4 else 0)))) else (if j < 624 then (if j < 623 then (if j = 622 then 0x803ff7aca98661dd95bf9ab02496604c9e4 else 0) else (if j = 623 then 0x803ff7c8d470231c063c9f70c44e4a511da else 0)) else (if j < 625 then (if j = 624 then 0x803ff844f57a1c3dfdc1a2ee948e704c1cf else 0) else (if j < 626 then (if j = 625 then 0x803ff7586a75e4cdd614a270d3fa704ddcd else 0) else (if j = 626 then 0x803ff9006c9320acedae9d313426784f9c1 else 0))))) else (if j < 639 then (if j < 629 then (if j < 628 then (if j = 627 then 0x803ff8d09e991bce91549c2f64ba7b4adcf else 0) else (if j = 628 then 0x803ff8044b7ea35d422498b1f4c2474b5e1 else 0)) else (if j < 636 then (if j = 629 then 0x803ff79c6b851fef51b49eafb49674491d8 else 0) else (if j < 638 then (if j = 636 then 0x800019396c821a6a5dffb25628a5179da1e else 0) else (if j = 638 then 0x80001969b76da03b1971af1588e1369ca0e else 0)))) else (if j < 658 then (if j < 645 then (if j = 639 then 0x800018f9926ba20b1999aad5b8fd2a9ea18 else 0) else (if j = 645 then 0x80001a15757896faaa0cb7d6787d1b9aa17 else 0)) else (if j < 707 then (if j = 658 then 0x800015cdfe738b6ceecaa9a0a7391477287 else 0) else (if j < 710 then (if j = 707 then 0x800018a1509614c9fa64b4d61871099fe27 else 0) else (if j = 710 then 0x8000194925998c296706ba57e87cfe95225 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 484 oHint uHint (484+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 484 oHint uHint (484+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 484 oHint uHint (484+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 484 oHint uHint (484+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 484 oHint uHint (484+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 484 oHint uHint (484+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 484 oHint uHint (484+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 484 oHint uHint (484+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 484 oHint uHint (484+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 484 oHint uHint (484+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 484 oHint uHint (484+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 484 oHint uHint (484+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 484 oHint uHint (484+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 484 oHint uHint (484+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 484 oHint uHint (484+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 484 oHint uHint (484+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 484 oHint uHint (484+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 484 oHint uHint (484+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 484 oHint uHint (484+k)) 288 11 := by
  decide +kernel


theorem checked : Rows 484 485 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288)))))

end Row484

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
