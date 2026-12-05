import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row417

private def oHint (j : Nat) : Nat := (if j < 656 then (if j < 452 then (if j < 442 then (if j = 441 then 0xcca98bd54375583ffc72be15e708f8fbcff else 0) else (if j < 450 then (if j = 442 then 0xd16c2ca1546d586ffc49c154e69127ff0e0 else 0) else (if j = 450 then 0xcbeafbe95170d70ffc83c5d4470d1bef904 else 0))) else (if j < 454 then (if j < 453 then (if j = 452 then 0xcaeaeb853b7397fffc98cd15c6f4f1e552b else 0) else (if j = 453 then 0xca6d7b91326d598ffc9ecd9646d8f1e412c else 0)) else (if j < 655 then (if j = 454 then 0xcb6d1bf5536c974ffc8acdd376f530e1d17 else 0) else (if j = 655 then 0x3dded21eaaca801d3e4919302aa5f9b7d22 else 0)))) else (if j < 770 then (if j < 711 then (if j = 656 then 0x2f203006bee0c46e1de305f15bc604c60d3 else 0) else (if j < 712 then (if j = 711 then 0x5615175b412d1db67ec788d9086bff3195f else 0) else (if j = 712 then 0x5f135822c9331d664f079317a7bfff199d9 else 0))) else (if j < 774 then (if j < 771 then (if j = 770 then 0x6252f89b0a1b5d56b6ee959657cbff209c2 else 0) else (if j = 771 then 0x63128976f9159df61efa9a5627b7ff14de5 else 0)) else (if j < 775 then (if j = 774 then 0x6f11aa9a94129e260723a8542727e70065e else 0) else (if j = 775 then 0x581408b37e119f05f2af8ed7e883ff2cd61 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 506 then (if j < 447 then (if j = 440 then 0x803a534d60c84fcacb0053e3e67755df001 else 0) else (if j = 447 then 0x80393787ff58195549d3697ab651876edde else 0)) else (if j < 569 then (if j = 506 then 0x8036e70fff6259e41a0a6e383651b77819f else 0) else (if j < 615 then (if j = 569 then 0x800017d6609d563a0d4b6b2678dd4fcfd2c else 0) else (if j = 615 then 0x8000193a9966e913e1f7736a25d16a876a4 else 0))))

private theorem pass000 :
    segment (fun k => checkPair 417 oHint uHint (417+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 417 oHint uHint (417+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 417 oHint uHint (417+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 417 oHint uHint (417+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 417 oHint uHint (417+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 417 oHint uHint (417+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 417 oHint uHint (417+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 417 oHint uHint (417+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 417 oHint uHint (417+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 417 oHint uHint (417+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 417 oHint uHint (417+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 417 oHint uHint (417+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 417 oHint uHint (417+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 417 oHint uHint (417+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 417 oHint uHint (417+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 417 oHint uHint (417+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 417 oHint uHint (417+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 417 oHint uHint (417+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 417 oHint uHint (417+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 417 oHint uHint (417+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 417 oHint uHint (417+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 417 oHint uHint (417+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 417 oHint uHint (417+k)) 352 14 := by
  decide +kernel


theorem checked : Rows 417 418 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352)))))

end Row417

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
