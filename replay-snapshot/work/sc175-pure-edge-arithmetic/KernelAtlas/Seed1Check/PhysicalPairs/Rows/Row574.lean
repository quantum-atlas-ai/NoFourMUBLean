import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row574

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 677 then (if j < 644 then (if j < 640 then (if j < 637 then (if j < 636 then (if j = 576 then 0x803ffa91897e14a746bb7f295581d2be143 else 0) else (if j = 636 then 0x803ff32ae8583ae8612ed26c95e86e925b9 else 0)) else (if j < 639 then (if j = 637 then 0x803ff3f6c46cf51924fbd22cc5f0818f9ae else 0) else (if j = 639 then 0x803ff28ec44c7f88b945d16a7678728e9c9 else 0))) else (if j < 642 then (if j < 641 then (if j = 640 then 0x803ff3f6876636498528d229869c9088dc3 else 0) else (if j = 641 then 0x803ff2a6b65c3879fd2fd4ec2608779459d else 0)) else (if j < 643 then (if j = 642 then 0x803ff3e2bf5534993d65d3ac35bc7b975a4 else 0) else (if j = 643 then 0x803ff3d6916af13a7129d46c35f08b93d91 else 0)))) else (if j < 673 then (if j < 658 then (if j < 645 then (if j = 644 then 0x803ff4ce9f65ed59b162d2ac55a09296999 else 0) else (if j = 645 then 0x803ff46abe54f7f81159ceea363480909d1 else 0)) else (if j < 672 then (if j = 658 then 0x803ff8a52079d89a42b18425f59df9bf132 else 0) else (if j = 672 then 0x80001667e542e3e7396b64fac7fde067147 else 0))) else (if j < 675 then (if j < 674 then (if j = 673 then 0x8002b793ff38a78689256179d85dea66543 else 0) else (if j = 674 then 0x80016607ff50a4c6b946613b185de46553c else 0)) else (if j < 676 then (if j = 675 then 0x8000166fbd56661709305fb9981df468d4b else 0) else (if j = 676 then 0x80001523c457e247cd7d61787835ed6bd4c else 0))))) else (if j < 707 then (if j < 681 then (if j < 679 then (if j < 678 then (if j = 677 then 0x800175f7ff4264e769545eb99889ed6853d else 0) else (if j = 678 then 0x800167ffff2b6926d5155c78e889fa68d40 else 0)) else (if j < 680 then (if j = 679 then 0x80001677c746a5e785465d38184dfd6c14b else 0) else (if j = 680 then 0x8000169fc73fe62785535af838a5fd6ad41 else 0))) else (if j < 684 then (if j < 682 then (if j = 681 then 0x800015bfeb5666c7151e587988a5ff6913a else 0) else (if j = 682 then 0x80001533916a246799505cb73852016d551 else 0)) else (if j < 685 then (if j = 684 then 0x800018cb6e342937153f59f6788a0c6cd4e else 0) else (if j = 685 then 0x800015537963e417f9665b35986a0970d56 else 0)))) else (if j < 714 then (if j < 709 then (if j < 708 then (if j = 707 then 0x803ff272f866f6d8c539d82d657471949a7 else 0) else (if j = 708 then 0x803ff3c6a578ea9a315cd92b65909d93994 else 0)) else (if j < 713 then (if j = 709 then 0x803ff236c76632ba1569daecd5707a9898d else 0) else (if j = 713 then 0x80001743455fa7a6c5475736a8ba116c149 else 0))) else (if j < 721 then (if j < 716 then (if j = 714 then 0x80001b8eb438abf6454259345896156e55f else 0) else (if j = 716 then 0x8000162f386a2507dd5157f4887a127295f else 0)) else (if j < 730 then (if j = 721 then 0x80001cd9567ba9e5858c5ab0485e2876d73 else 0) else (if j = 730 then 0x80001d958569eb44f98358f048762c76d70 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 574 oHint uHint (574+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 574 oHint uHint (574+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 574 oHint uHint (574+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 574 oHint uHint (574+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 574 oHint uHint (574+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 574 oHint uHint (574+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 574 oHint uHint (574+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 574 oHint uHint (574+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 574 oHint uHint (574+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 574 oHint uHint (574+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 574 oHint uHint (574+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 574 oHint uHint (574+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 574 oHint uHint (574+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 574 oHint uHint (574+k)) 208 1 := by
  decide +kernel


theorem checked : Rows 574 575 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208))))

end Row574

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
