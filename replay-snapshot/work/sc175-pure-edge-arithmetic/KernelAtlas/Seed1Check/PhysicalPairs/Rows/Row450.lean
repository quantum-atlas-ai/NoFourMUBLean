import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row450

private def oHint (j : Nat) : Nat := (if j < 587 then (if j = 584 then 0x76b0031641d9001b7eac27ea7b364fbf0a8 else 0) else (if j < 724 then (if j = 587 then 0x836c651e1cbe40188f77332b3a0a36bc0df else 0) else (if j = 724 then 0x6eae752740471b4822ad74d9b8cfff62cd4 else 0)))

private def uHint (j : Nat) : Nat := (if j < 623 then (if j < 619 then (if j < 510 then (if j < 497 then (if j = 488 then 0x803756dfff65d754da046df95621c97a17a else 0) else (if j = 497 then 0x803646ffff62d854a6066f781659d47f15b else 0)) else (if j < 519 then (if j = 510 then 0x800015b53c7e5eff79985266c636d27d9f4 else 0) else (if j = 519 then 0x80001c199a5c1ee47ee3aa9a55ea2d7c21b else 0))) else (if j < 621 then (if j < 620 then (if j = 619 then 0x8000196a7553712425d7792a651d6f94271 else 0) else (if j = 620 then 0x800018c27a68eb345df67aa965597993a62 else 0)) else (if j < 622 then (if j = 621 then 0x800019be695fafe42db07ce9a5157192275 else 0) else (if j = 622 then 0x800018ae3155718579e475a925815ea065a else 0)))) else (if j < 671 then (if j < 628 then (if j < 625 then (if j = 623 then 0x80001876314bf524ce0972a9955565a225d else 0) else (if j = 625 then 0x800017861757b075ea3170e845d95ea8249 else 0)) else (if j < 670 then (if j = 628 then 0x800018a9e54a36a5c1f87168d5815ea6e58 else 0) else (if j = 670 then 0x80001a31e56d6ac71d659bd735426f6deab else 0))) else (if j < 681 then (if j < 678 then (if j = 671 then 0x800018e9f14af9b725469c9554ee9b66ad0 else 0) else (if j = 678 then 0x800017834536e726a5dd9c1f45f5c855707 else 0)) else (if j < 685 then (if j = 681 then 0x800014dee07f63a67a099a9e2645cd50718 else 0) else (if j = 685 then 0x800014ea6a8ea207162f9a1dc6a9bc4c727 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 450 oHint uHint (450+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 450 oHint uHint (450+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 450 oHint uHint (450+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 450 oHint uHint (450+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 450 oHint uHint (450+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 450 oHint uHint (450+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 450 oHint uHint (450+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 450 oHint uHint (450+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 450 oHint uHint (450+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 450 oHint uHint (450+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 450 oHint uHint (450+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 450 oHint uHint (450+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 450 oHint uHint (450+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 450 oHint uHint (450+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 450 oHint uHint (450+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 450 oHint uHint (450+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 450 oHint uHint (450+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 450 oHint uHint (450+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 450 oHint uHint (450+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 450 oHint uHint (450+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 450 oHint uHint (450+k)) 320 13 := by
  decide +kernel


theorem checked : Rows 450 451 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320)))))

end Row450

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
