import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row391

private def oHint (j : Nat) : Nat := (if j < 642 then (if j < 639 then (if j < 637 then (if j = 636 then 0xbdd88d25a796243a44016a45fbbef87f20f else 0) else (if j < 638 then (if j = 637 then 0xbb951e0d81955e9b74017ac43b56cb8fdea else 0) else (if j = 638 then 0xb51bfba5f29727f98001648acae30577624 else 0))) else (if j < 640 then (if j = 639 then 0xb95b6bd5da9728c97c0160897b471076628 else 0) else (if j < 641 then (if j = 640 then 0xb8d98cd9b59be19aa4016d885ae6f781a08 else 0) else (if j = 641 then 0xc1d6ade1659aa16af8016cc40bc6e98a203 else 0)))) else (if j < 645 then (if j < 643 then (if j = 642 then 0xce555f053ca19d2b100d70801c8f1a859df else 0) else (if j < 644 then (if j = 643 then 0xc7521f851b9b199c2c1880001ba6d09e5c2 else 0) else (if j = 644 then 0xcad21fb1109e952bdc6887801bf6e197d98 else 0))) else (if j < 708 then (if j < 707 then (if j = 645 then 0xc0d9cd05b99c6399f00167466bab2776e09 else 0) else (if j = 707 then 0xc3d57e956992df8b3c017501dc1ad2901ef else 0)) else (if j < 709 then (if j = 708 then 0xc7d14ff11c94d34c5c6e8f401b52afac982 else 0) else (if j = 709 then 0xcb93df71089a9abb8c4378001c46cc9adcd else 0)))))

private def uHint (j : Nat) : Nat := (if j < 756 then (if j < 549 then (if j < 401 then (if j < 400 then (if j = 399 then 0x80001b067f522268b920882245726599998 else 0) else (if j = 400 then 0x80001ac2894aa7186d0d87e2354a729a991 else 0)) else (if j < 486 then (if j = 401 then 0x80001b6ab72d65c990f78661f50e58a4d9c else 0) else (if j < 547 then (if j = 486 then 0x80001b05dd7899c8d1ad8360564e6898995 else 0) else (if j = 547 then 0x8000161b049698b8816e5e99da3d80862c4 else 0)))) else (if j < 603 then (if j < 550 then (if j = 549 then 0x8000151aeca21b783d7c5c9a3a5580876bb else 0) else (if j = 550 then 0x800015431c9314d9719d60d8da19768b6cb else 0)) else (if j < 752 then (if j = 603 then 0x80372bb8cb52d8d6bbb55a5887c90c83fff else 0) else (if j < 754 then (if j = 752 then 0x800017c6578ddb8799e389692806194b600 else 0) else (if j = 754 then 0x80001736959098b80dce85e9981a054921d else 0))))) else (if j < 767 then (if j < 759 then (if j < 757 then (if j = 756 then 0x800017b692801767b61e876ab819ff43a22 else 0) else (if j = 757 then 0x8000183693975656ede38aea186def44218 else 0)) else (if j < 761 then (if j = 759 then 0x800018a28b89d4f6763b8ceab845ef42617 else 0) else (if j < 762 then (if j = 761 then 0x8000180eb39059a8755388a85805fb4ea20 else 0) else (if j = 762 then 0x800017aab085d6a8e9ac85e7e7de084f22c else 0)))) else (if j < 780 then (if j < 779 then (if j = 767 then 0x8000178e78841987c60a8fe9f8c9a34a620 else 0) else (if j = 779 then 0x800016deaf885508f5ea8deab9499644a1d else 0)) else (if j < 781 then (if j = 780 then 0x800017f6578d5a8662368fa95895ad4c629 else 0) else (if j < 782 then (if j = 781 then 0x8000185e688616876a26916968cdb745225 else 0) else (if j = 782 then 0x8000184e539399a6c60090e908c5b949a1c else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 391 oHint uHint (391+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 391 oHint uHint (391+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 391 oHint uHint (391+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 391 oHint uHint (391+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 391 oHint uHint (391+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 391 oHint uHint (391+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 391 oHint uHint (391+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 391 oHint uHint (391+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 391 oHint uHint (391+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 391 oHint uHint (391+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 391 oHint uHint (391+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 391 oHint uHint (391+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 391 oHint uHint (391+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 391 oHint uHint (391+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 391 oHint uHint (391+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 391 oHint uHint (391+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 391 oHint uHint (391+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 391 oHint uHint (391+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 391 oHint uHint (391+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 391 oHint uHint (391+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 391 oHint uHint (391+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 391 oHint uHint (391+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 391 oHint uHint (391+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 391 oHint uHint (391+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 391 oHint uHint (391+k)) 384 8 := by
  decide +kernel


theorem checked : Rows 391 392 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)))))

end Row391

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
