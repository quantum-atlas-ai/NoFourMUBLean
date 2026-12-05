import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row554

private def oHint (j : Nat) : Nat := (if j < 603 then (if j < 601 then (if j < 600 then (if j = 599 then 0x4493a005f3acbac54a36892a7a85c0066bb else 0) else (if j = 600 then 0x4e94e0061aabf675ba408b69ba49bd18289 else 0)) else (if j < 602 then (if j = 601 then 0x4690109db3b3fc54b63b7f29cafdf9006af else 0) else (if j = 602 then 0x4e4fd005f1b93bb4aa2084e5ab75f6072a4 else 0))) else (if j < 605 then (if j < 604 then (if j = 603 then 0x530d502da1c0fd84da1d77a5ebee3b0068e else 0) else (if j = 604 then 0x49cdf1d18cb3be037a497a675bc5f4006bf else 0)) else (if j < 606 then (if j = 605 then 0x4dcd8011b7c03cf43a3d7d680b961a0068b else 0) else (if j < 607 then (if j = 606 then 0x4b0e408995b9fdb40a587c2a1b99f100698 else 0) else (if j = 607 then 0x58c9e23d6dbfbe63721c6ae32cba670068e else 0)))))

private def uHint (j : Nat) : Nat := (if j < 764 then (if j < 711 then (if j < 671 then (if j = 658 then 0x800016d1a69ec96d124c9c5af9813266eb4 else 0) else (if j = 671 then 0x803ff3425d74347819b4dade47849b80e35 else 0)) else (if j < 712 then (if j = 711 then 0x80001ac163902926757464f36736078a539 else 0) else (if j < 763 then (if j = 712 then 0x800019115ca169e7356763f2071e0f8c948 else 0) else (if j = 763 then 0x80001bbdac74ea565d4e60745732068c138 else 0)))) else (if j < 768 then (if j < 765 then (if j = 764 then 0x80001e09bc4d68b5999466745771ef8653d else 0) else (if j = 765 then 0x80001d8e083feb85d96261f3d759fe89d3f else 0)) else (if j < 769 then (if j = 768 then 0x800019899e91a9f7513f5e33170e128f545 else 0) else (if j < 775 then (if j = 769 then 0x80001c997175e615edae68f39779f38513c else 0) else (if j = 775 then 0x80001a91a9896936116e61f3274a0e8b937 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 554 oHint uHint (554+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 554 oHint uHint (554+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 554 oHint uHint (554+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 554 oHint uHint (554+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 554 oHint uHint (554+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 554 oHint uHint (554+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 554 oHint uHint (554+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 554 oHint uHint (554+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 554 oHint uHint (554+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 554 oHint uHint (554+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 554 oHint uHint (554+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 554 oHint uHint (554+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 554 oHint uHint (554+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 554 oHint uHint (554+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 554 oHint uHint (554+k)) 224 5 := by
  decide +kernel


theorem checked : Rows 554 555 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224))))

end Row554

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
