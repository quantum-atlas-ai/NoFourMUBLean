import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row477

private def oHint (j : Nat) : Nat := (if j < 694 then (if j < 689 then (if j < 635 then (if j < 634 then (if j = 633 then 0x20d6581dcb82d692abffad9d3f80c30c288 else 0) else (if j = 634 then 0x241568f9c67b1871dfffb71b5f1cc01467a else 0)) else (if j < 688 then (if j = 635 then 0x2592b8a1e57958e1d3f9ae9aaffc9d102a3 else 0) else (if j = 688 then 0x3892078a03861b3217bca1580ffcd32128e else 0))) else (if j < 691 then (if j < 690 then (if j = 689 then 0x3093c6edee8ad832dfe3a2599ffce614e8e else 0) else (if j = 690 then 0x301316221292d6a363cd991b4ffcf21169c else 0)) else (if j < 692 then (if j = 691 then 0x2452c7da0080964257ffae9bef64ce0d690 else 0) else (if j = 692 then 0x3d11551e299915f433b591590ffd1a142b0 else 0)))) else (if j < 699 then (if j < 697 then (if j < 696 then (if j = 694 then 0x43d0c65a298f9b52e38a94d77ffcea2729e else 0) else (if j = 696 then 0x319036d62f8798427fcda019effcd0152a7 else 0)) else (if j < 698 then (if j = 697 then 0x2ed0d705f78416532bf6a5997ffcd10b2be else 0) else (if j = 698 then 0x3e4fe795fe7adac2bbc5a016cffccf1c2bc else 0))) else (if j < 702 then (if j < 701 then (if j = 699 then 0x3c8f164e2e8758e353b498d8bffcd617aca else 0) else (if j = 701 then 0x4a8f3719f6909c82b38493962ffcd72b6ba else 0)) else (if j < 703 then (if j = 702 then 0x448e45564e9618f373909157cffcf61eabc else 0) else (if j = 703 then 0x518f73ce41ab58f4c35a8216bffd25246cc else 0)))))

private def uHint (j : Nat) : Nat := (if j < 593 then (if j < 537 then (if j < 505 then (if j < 504 then (if j = 503 then 0x80001969635fe728124d899f36a62f8cddc else 0) else (if j = 504 then 0x800019a1a55f22f8662f8d20763a23909d4 else 0)) else (if j < 506 then (if j = 505 then 0x800018517d72e597fa4e845f9682448d1df else 0) else (if j < 533 then (if j = 506 then 0x800018e9c868a3e6f6608de0261a3b8bdd8 else 0) else (if j = 533 then 0x8000146e8560a07a1a546761d8459793e4b else 0)))) else (if j < 543 then (if j < 540 then (if j = 537 then 0x80001a9974781e670a6281dac9b9ac89e12 else 0) else (if j < 541 then (if j = 540 then 0x800019b59583a256563a83d929c1ae89a1f else 0) else (if j = 541 then 0x80001989247be3977679859a68f9c18e212 else 0))) else (if j < 557 then (if j = 543 then 0x800016522c546328f281622257e1cb8ea57 else 0) else (if j < 592 then (if j = 557 then 0x80001869ce6f61576a707b1b2901c38b635 else 0) else (if j = 592 then 0x803725019e9f401f66c66aa746825da3d4d else 0))))) else (if j < 638 then (if j < 631 then (if j < 630 then (if j = 593 then 0x8038b575baa3433ffe2566e6b6fe729a953 else 0) else (if j = 630 then 0x803ff99cb9709e6b26669f72a5367c3f593 else 0)) else (if j < 632 then (if j = 631 then 0x803ff9f0d3649e4c3e27983246265b399b1 else 0) else (if j < 636 then (if j = 632 then 0x803ff81ca6781d7d822ba431b4daa93b98d else 0) else (if j = 636 then 0x800019896a831a7a29f4b69679411195a07 else 0)))) else (if j < 658 then (if j < 639 then (if j = 638 then 0x800019b9b76e206aed61b395e97d30945f7 else 0) else (if j < 645 then (if j = 639 then 0x80001945936ba28ae988af56198d2496e00 else 0) else (if j = 645 then 0x80001a657279d6ea7a02bad689011794606 else 0))) else (if j < 707 then (if j = 658 then 0x800015edf375cbed22adad1f07f5266be7d else 0) else (if j < 710 then (if j = 707 then 0x800018ed4e9794c9be5ab8d6590d0497e11 else 0) else (if j = 710 then 0x8000197d179c4be93b0cb716e861029a232 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 477 oHint uHint (477+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 477 oHint uHint (477+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 477 oHint uHint (477+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 477 oHint uHint (477+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 477 oHint uHint (477+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 477 oHint uHint (477+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 477 oHint uHint (477+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 477 oHint uHint (477+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 477 oHint uHint (477+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 477 oHint uHint (477+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 477 oHint uHint (477+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 477 oHint uHint (477+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 477 oHint uHint (477+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 477 oHint uHint (477+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 477 oHint uHint (477+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 477 oHint uHint (477+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 477 oHint uHint (477+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 477 oHint uHint (477+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 477 oHint uHint (477+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 477 oHint uHint (477+k)) 304 2 := by
  decide +kernel


theorem checked : Rows 477 478 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304)))))

end Row477

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
