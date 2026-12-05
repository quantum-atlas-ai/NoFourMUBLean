import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row485

private def oHint (j : Nat) : Nat := (if j < 698 then (if j < 692 then (if j < 688 then (if j < 635 then (if j = 634 then 0x1c9918cd998a56d237ffa8dc4f150e08a8c else 0) else (if j = 635 then 0x1c566895ac8ad6f217fd9e9bcffcea03eb9 else 0)) else (if j < 691 then (if j = 688 then 0x2f952795c896d92253c493190ffd13176a2 else 0) else (if j = 691 then 0x1c9657cdcc9154829bff9d9caf6d1e02ea4 else 0))) else (if j < 696 then (if j < 694 then (if j = 692 then 0x331445a9e3a754242fbd831a1ffd520c2c1 else 0) else (if j = 694 then 0x3a538699e89f5943079586d88ffd231eab1 else 0)) else (if j < 697 then (if j = 696 then 0x295376fdf098d662b3cf8f5abffd190c6bb else 0) else (if j = 697 then 0x26143705c196548357f6961a7ffd18016cf else 0)))) else (if j < 703 then (if j < 701 then (if j < 699 then (if j = 698 then 0x3552e775c78fd892f3c79097effd10136cf else 0) else (if j = 699 then 0x33920681ef9956e36fb68819bffd180f6dd else 0)) else (if j < 702 then (if j = 701 then 0x4111c701caa0da32ef8a84975ffd1122ecc else 0) else (if j = 702 then 0x3b90f5b60da5d6f3879581989ffd3517ece else 0))) else (if j < 745 then (if j < 705 then (if j = 703 then 0x4691a49dfcb5d6f49f6974d80ffd511dedc else 0) else (if j = 705 then 0x46506591d6ae571427887d56cffd3a1b6eb else 0)) else (if j < 746 then (if j = 745 then 0x53d03485c7c4d8549f5471553ffd4e292ee else 0) else (if j = 746 then 0x62d063cd91db59d50f2f66d2affd64376f7 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 550 then (if j < 540 then (if j < 531 then (if j < 505 then (if j < 504 then (if j = 503 then 0x800018791c6a6a587658591b385a8d89e20 else 0) else (if j = 504 then 0x800018b15e6b2618c6375ddca7de818d214 else 0)) else (if j < 506 then (if j = 505 then 0x80001771347da8a86a55549bb822a08b620 else 0) else (if j = 506 then 0x8000180d817227276666601c57be9688e15 else 0))) else (if j < 533 then (if j < 532 then (if j = 531 then 0x80001556865be10996434a22d7e5ef9127f else 0) else (if j = 532 then 0x8000163a3e59a3b892704762c78e0d8ea8f else 0)) else (if j < 537 then (if j = 533 then 0x800014d66e592159f26a47e2480de292a8e else 0) else (if j = 537 then 0x800019f1be6b5e1752685a1b8981fb87670 else 0)))) else (if j < 546 then (if j < 543 then (if j < 541 then (if j = 540 then 0x80001919d877a2068e445d19d991fa86a7d else 0) else (if j = 541 then 0x800018cd646e63c7ba895e5b68b6108ae6d else 0)) else (if j < 545 then (if j = 543 then 0x800016be1f4aa3b8ca9c412297b6118f69c else 0) else (if j = 545 then 0x8000171de85665c7e2a44522076a218d6a1 else 0))) else (if j < 548 then (if j < 547 then (if j = 546 then 0x800016da415ca238a24d486267aa0e90283 else 0) else (if j = 547 then 0x8000179e29576237a68845a2e7521f8da97 else 0)) else (if j < 549 then (if j = 548 then 0x80001849e85563770ab744a2472a298caac else 0) else (if j = 549 then 0x800016ce0a65a3a7ee774ba1f766118e295 else 0))))) else (if j < 593 then (if j < 557 then (if j < 552 then (if j < 551 then (if j = 550 then 0x8000166a3b59e068e28746a227bdfb9029d else 0) else (if j = 551 then 0x800017ba4a58ddb8467a4662979a0d8f692 else 0)) else (if j < 553 then (if j = 552 then 0x8000182a0a4821b7eab83f62c77a238e6a4 else 0) else (if j = 553 then 0x80001871fc569f47b6ae45e25762178e2a4 else 0))) else (if j < 576 then (if j < 575 then (if j = 557 then 0x800017ca0e61a147b27e539bf8c2108a290 else 0) else (if j = 575 then 0x8000184a487bd5678a7b94603891786ca5b else 0)) else (if j < 592 then (if j = 576 then 0x800017ea5a8214d85a3e911fa8cd7d69269 else 0) else (if j = 592 then 0x80363541a59f409ffe844da4a71e88a4d97 else 0)))) else (if j < 645 then (if j < 638 then (if j < 636 then (if j = 593 then 0x803655edbda1036ffe0a48a3b7aa9b9b5aa else 0) else (if j = 636 then 0x800018f9867d5e3a41d18ed44a6d728da3f else 0)) else (if j < 639 then (if j = 638 then 0x80001915cb69a42add4d8a93aaa58f8ca34 else 0) else (if j = 639 then 0x800018a5ab66a60ae9728713cab5848ee3d else 0))) else (if j < 707 then (if j < 658 then (if j = 645 then 0x800019d18c749aea7de096549a29708c235 else 0) else (if j = 658 then 0x800015cdf4798d4cd6a3a19fa7f15e6b66e else 0)) else (if j < 710 then (if j = 707 then 0x8000187568919869ee3192543a396290244 else 0) else (if j = 710 then 0x80001925299a8dc96ee9acd6293d2990e2d else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 485 oHint uHint (485+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 485 oHint uHint (485+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 485 oHint uHint (485+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 485 oHint uHint (485+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 485 oHint uHint (485+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 485 oHint uHint (485+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 485 oHint uHint (485+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 485 oHint uHint (485+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 485 oHint uHint (485+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 485 oHint uHint (485+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 485 oHint uHint (485+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 485 oHint uHint (485+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 485 oHint uHint (485+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 485 oHint uHint (485+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 485 oHint uHint (485+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 485 oHint uHint (485+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 485 oHint uHint (485+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 485 oHint uHint (485+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 485 oHint uHint (485+k)) 288 10 := by
  decide +kernel


theorem checked : Rows 485 486 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288)))))

end Row485

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
