import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row652

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 683 then (if j < 675 then (if j < 669 then (if j < 663 then (if j = 662 then 0x800019c568989077cec99d53f8ed199ea80 else 0) else (if j = 663 then 0x800018f15f9190b7e31d991398d10da9e7c else 0)) else (if j < 672 then (if j = 669 then 0x800018d15b9593674b13979478e907a7e7c else 0) else (if j < 673 then (if j = 672 then 0x800011d3b96d592a45e669a3185a43396ec else 0) else (if j = 673 then 0x80001373856b9d7989aa6aa2e82e6b3b2c6 else 0)))) else (if j < 679 then (if j < 677 then (if j = 675 then 0x800011cb49931cb9f1a36823584e743aabd else 0) else (if j = 677 then 0x8000130b398319b9b1e26ae1a86a463c6ed else 0)) else (if j < 681 then (if j = 679 then 0x80001366f4889c99c1cb6ba1f83e5f3fec8 else 0) else (if j < 682 then (if j = 681 then 0x8000136ea6a81cb915c36aa1e8566d3dec2 else 0) else (if j = 682 then 0x80001172e1b1dbb9e5b967a288826b3bec4 else 0))))) else (if j < 743 then (if j < 686 then (if j < 685 then (if j = 683 then 0x800011fedbb2192979de6861c89e533b2e2 else 0) else (if j = 685 then 0x8000138a5eae1b9975e76c21186a5540ad1 else 0)) else (if j < 687 then (if j = 686 then 0x80001365f9d21e28e1c269e1d86a873e2a8 else 0) else (if j < 741 then (if j = 687 then 0x800011e26bc91b598dd268a1a8ae663c6c8 else 0) else (if j = 741 then 0x8000198a209be6c4997c9923697570685f4 else 0)))) else (if j < 757 then (if j < 744 then (if j = 743 then 0x800019f6419c6604d13c9e23996d7262df2 else 0) else (if j < 753 then (if j = 744 then 0x80001a321c90a5f3d5c09c63b94190635e5 else 0) else (if j = 753 then 0x800018f66a95a67678fe9a2359796a65e00 else 0))) else (if j < 761 then (if j = 757 then 0x8000192a6f9a2445ad319a24197d6f649f4 else 0) else (if j < 777 then (if j = 761 then 0x800018f6a893a556ccc79be449756a625fa else 0) else (if j = 777 then 0x800017d27f8022659a099d1a56d3181a2b5 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 652 oHint uHint (652+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 652 oHint uHint (652+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 652 oHint uHint (652+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 652 oHint uHint (652+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 652 oHint uHint (652+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 652 oHint uHint (652+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 652 oHint uHint (652+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 652 oHint uHint (652+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 652 oHint uHint (652+k)) 128 3 := by
  decide +kernel


theorem checked : Rows 652 653 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128))))

end Row652

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
