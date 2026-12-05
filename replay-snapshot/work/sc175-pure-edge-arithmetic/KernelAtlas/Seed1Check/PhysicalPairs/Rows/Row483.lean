import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row483

private def oHint (j : Nat) : Nat := (if j < 696 then (if j = 691 then 0x2715271de490d502c7ff9e9a2f79040d2b7 else 0) else (if j = 696 then 0x32d2965dfe9916f2ebd192181ffd01166ca else 0))

private def uHint (j : Nat) : Nat := (if j < 552 then (if j < 541 then (if j < 531 then (if j < 505 then (if j < 504 then (if j = 503 then 0x800018e15969e6d8265375e1e592878a9f8 else 0) else (if j = 504 then 0x800019219969a2987a347a23551a7c8ddec else 0)) else (if j < 506 then (if j = 505 then 0x800017cd707ce55812537062356e9c8b9f9 else 0) else (if j = 506 then 0x8000186dc0726396fa657be2e5029388def else 0))) else (if j < 533 then (if j < 532 then (if j = 531 then 0x80001566885d61694a4154e5865e0e93e61 else 0) else (if j = 532 then 0x8000164e445be3f8466952e585fe2f90e6f else 0)) else (if j < 537 then (if j = 533 then 0x800014ea745ae179ae655324e689ff95a6e else 0) else (if j < 540 then (if j = 537 then 0x800019c5af679e677e816360f77a048e251 else 0) else (if j = 540 then 0x800018f5c7732206d25e661f7786048de5c else 0))))) else (if j < 547 then (if j < 545 then (if j < 543 then (if j = 541 then 0x800018ad576a23f7eaa066e106ae1991a4f else 0) else (if j = 543 then 0x800016c6294e23c882924da5362e3291679 else 0)) else (if j < 546 then (if j = 545 then 0x8000172df359a5d7929851e4c5d2468f27d else 0) else (if j = 546 then 0x800016e2455ee2a85a4853a5361e3091e63 else 0))) else (if j < 549 then (if j < 548 then (if j = 547 then 0x800017a22d59e2b75e805165c5c2438f276 else 0) else (if j = 548 then 0x80001851f058a3c6c2ab512535924f8de87 else 0)) else (if j < 550 then (if j = 549 then 0x800016e610676407a27056e4e5d2358fe74 else 0) else (if j < 551 then (if j = 550 then 0x80001672415c20c89e805224f6321b9267c else 0) else (if j = 551 then 0x800017b24b5b1e8802745125561a2f91273 else 0)))))) else (if j < 632 then (if j < 576 then (if j < 557 then (if j < 553 then (if j = 552 then 0x8000182a114be207a2ad4be585ee458fe81 else 0) else (if j = 553 then 0x8000186e01595fd772a450a4d5fa398f684 else 0)) else (if j < 575 then (if j = 557 then 0x800017b5f95e2197e2935c2156d61990272 else 0) else (if j = 575 then 0x800018564676942792a39ee696217975643 else 0))) else (if j < 593 then (if j < 592 then (if j = 576 then 0x80001802537cd3d8366d9be6364d807224f else 0) else (if j = 592 then 0x803585b599a1801e82d05ea7d5caa39e177 else 0)) else (if j < 630 then (if j = 593 then 0x803935f5a9a9401fb24254e7e5fed398974 else 0) else (if j < 631 then (if j = 630 then 0x803ff964a073612ac26d8eb5948ea83d9ac else 0) else (if j = 631 then 0x803ff9d4bc66a0fbe62686f4e58685391cc else 0))))) else (if j < 645 then (if j < 638 then (if j < 636 then (if j = 632 then 0x803ff7c08d7a208d2e3493f4d426d53a5a2 else 0) else (if j = 636 then 0x800019258b7e9bb9f9fba5dc97318491e0a else 0)) else (if j < 639 then (if j = 638 then 0x80001955cc6b211ab178a2dbb76d9d911ff else 0) else (if j = 639 then 0x800018edad68631ab9999f1ba78d9193a09 else 0))) else (if j < 707 then (if j < 658 then (if j = 645 then 0x800019f99075d85a4609ac1c57257f8fe06 else 0) else (if j = 658 then 0x8000161df275cc2c5ed0a32356a55772a6c else 0)) else (if j < 710 then (if j = 707 then 0x800018917291d6698e5aa81cc6f97893a0e else 0) else (if j < 761 then (if j = 710 then 0x800019254a950e48f2f8b59af7a53790616 else 0) else (if j = 761 then 0x8036474fb875964a58aa877ff37e0f62574 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 483 oHint uHint (483+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 483 oHint uHint (483+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 483 oHint uHint (483+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 483 oHint uHint (483+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 483 oHint uHint (483+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 483 oHint uHint (483+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 483 oHint uHint (483+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 483 oHint uHint (483+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 483 oHint uHint (483+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 483 oHint uHint (483+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 483 oHint uHint (483+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 483 oHint uHint (483+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 483 oHint uHint (483+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 483 oHint uHint (483+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 483 oHint uHint (483+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 483 oHint uHint (483+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 483 oHint uHint (483+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 483 oHint uHint (483+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 483 oHint uHint (483+k)) 288 12 := by
  decide +kernel


theorem checked : Rows 483 484 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288)))))

end Row483

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
