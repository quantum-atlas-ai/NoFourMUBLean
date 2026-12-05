import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row507

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 706 then (if j < 689 then (if j < 587 then (if j = 584 then 0x800da5be4f9bcbbffd1578b1e6d18879de9 else 0) else (if j < 599 then (if j = 587 then 0x800da6422b9f41fffda57c7085dd967de0f else 0) else (if j = 599 then 0x800019e2a07bd4d9a54a77f217f5438a593 else 0))) else (if j < 691 then (if j = 689 then 0x800017760dab5a359660a8e596d1a35ee2e else 0) else (if j < 704 then (if j = 691 then 0x8000177633a61a24c285ad6486c1ac5c633 else 0) else (if j = 704 then 0x80001ab4cad856a436b1aa6ef73d484ba27 else 0)))) else (if j < 745 then (if j < 714 then (if j = 706 then 0x80001c782fd9d8337ee8aa7287353345e21 else 0) else (if j < 723 then (if j = 714 then 0x802a2ffcb5612635b601882a97e1c66c1d5 else 0) else (if j = 723 then 0x802bfffcce60e575b5f696a6483dd2705ab else 0))) else (if j < 747 then (if j < 746 then (if j = 745 then 0x80001d3028d8d7338ad1adb1f7752941a29 else 0) else (if j = 746 then 0x8004febc01c418b37ed4af7107b52a4720b else 0)) else (if j < 751 then (if j = 747 then 0x80068dfc01c4da33e2d0a4f177814049a19 else 0) else (if j = 751 then 0x8006bffc7f7d9e23beb8ba6bd6f56a529f3 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 507 oHint uHint (507+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 507 oHint uHint (507+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 507 oHint uHint (507+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 507 oHint uHint (507+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 507 oHint uHint (507+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 507 oHint uHint (507+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 507 oHint uHint (507+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 507 oHint uHint (507+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 507 oHint uHint (507+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 507 oHint uHint (507+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 507 oHint uHint (507+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 507 oHint uHint (507+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 507 oHint uHint (507+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 507 oHint uHint (507+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 507 oHint uHint (507+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 507 oHint uHint (507+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 507 oHint uHint (507+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 507 oHint uHint (507+k)) 272 4 := by
  decide +kernel


theorem checked : Rows 507 508 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272)))))

end Row507

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
