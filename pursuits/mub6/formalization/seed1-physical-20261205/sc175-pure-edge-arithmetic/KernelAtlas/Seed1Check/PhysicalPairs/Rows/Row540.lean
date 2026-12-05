import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row540

private def oHint (j : Nat) : Nat := (if j < 603 then (if j < 601 then (if j < 600 then (if j = 599 then 0x4915b081f6a6b6a5da4e926b9a99ca0068f else 0) else (if j = 600 then 0x4ed5c00618a934661a5693ab4a8dc80a66c else 0)) else (if j < 602 then (if j = 601 then 0x4d13415dc0aaf68582538aaa5ad9fd00680 else 0) else (if j = 602 then 0x50d2507df1b27785463b8fa71b51fb00682 else 0))) else (if j < 605 then (if j < 604 then (if j = 603 then 0x56d13109afb63785863b84a6eb82320066f else 0) else (if j = 604 then 0x505152599fabf8147e5886e7ab7e000068e else 0)) else (if j < 606 then (if j = 605 then 0x531120edc0b4b6d522578968fb4a1800664 else 0) else (if j < 607 then (if j = 606 then 0x51d17155a5b077a502658769eb6e000066c else 0) else (if j = 607 then 0x5b8e02b980b5f8346a3b7b245c1e5c0066e else 0)))))

private def uHint (j : Nat) : Nat := (if j < 764 then (if j < 711 then (if j < 671 then (if j = 658 then 0x80001675a8a5c75d8648a31979d12e5aed0 else 0) else (if j = 671 then 0x803ff346896df5187d7edc24e7746e851e5 else 0)) else (if j < 712 then (if j = 711 then 0x80001b21638d27c64d8b6670d8ca087095b else 0) else (if j < 763 then (if j = 712 then 0x80001971569f68470d83662f38b21072d6c else 0) else (if j = 763 then 0x80001c2dab70a9561d6461b1f8b60673158 else 0)))) else (if j < 768 then (if j < 765 then (if j = 764 then 0x80001e61b94b27e561a766f248f1f26d55b else 0) else (if j = 765 then 0x80001e06013c6ad58d7562f1d8cdff7195d else 0)) else (if j < 769 then (if j = 768 then 0x800019f5988ee8b7195a603078921176967 else 0) else (if j < 775 then (if j = 769 then 0x80001ce56f74a4d5c5c269b13901f86bd5c else 0) else (if j = 775 then 0x80001b05a785e805e1836330b8ca0e73558 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 540 oHint uHint (540+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 540 oHint uHint (540+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 540 oHint uHint (540+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 540 oHint uHint (540+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 540 oHint uHint (540+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 540 oHint uHint (540+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 540 oHint uHint (540+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 540 oHint uHint (540+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 540 oHint uHint (540+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 540 oHint uHint (540+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 540 oHint uHint (540+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 540 oHint uHint (540+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 540 oHint uHint (540+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 540 oHint uHint (540+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 540 oHint uHint (540+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 540 oHint uHint (540+k)) 240 3 := by
  decide +kernel


theorem checked : Rows 540 541 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240))))

end Row540

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
