import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row649

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 743 then (if j < 682 then (if j < 672 then (if j < 663 then (if j = 662 then 0x80001979659092981acc9057f8bcd4c1636 else 0) else (if j = 663 then 0x800018a95c8892e82f218d976888b2cba51 else 0)) else (if j < 675 then (if j = 672 then 0x8000111fbd781bbac1a14d29e8b72f774f8 else 0) else (if j = 675 then 0x80001113529b1e8a8d664b29e897437fcd4 else 0))) else (if j < 686 then (if j < 683 then (if j = 682 then 0x800010eaf0b5ddda757a4b2928bf31838da else 0) else (if j = 683 then 0x80001156f7b35b8a1d9c4da888d7177f0ff else 0)) else (if j < 687 then (if j = 686 then 0x800012da18d1dfb98d864ee8088b1f89ce5 else 0) else (if j < 741 then (if j = 687 then 0x800011927bca1daa0d934ca848df1e854e6 else 0) else (if j = 741 then 0x800019922a9ca6e3f9939066c9b5568c95b else 0))))) else (if j < 754 then (if j < 752 then (if j < 744 then (if j = 743 then 0x800019fe499ce5f4355794e729a1688754a else 0) else (if j = 744 then 0x80001a3e2990660339d79327298d6e89d47 else 0)) else (if j < 753 then (if j = 752 then 0x800018e64d8e2585b97b8e2699957a89558 else 0) else (if j = 753 then 0x800018f67097a685e91490a6c9a56a8895a else 0))) else (if j < 758 then (if j < 757 then (if j = 754 then 0x8000183e8791e47679408c2749a1788a151 else 0) else (if j = 757 then 0x8000192a779c247519429027a9b56a89148 else 0)) else (if j < 759 then (if j = 758 then 0x8000199a3490e38491c58fa6f9997689550 else 0) else (if j < 761 then (if j = 759 then 0x8000197a71896335398b93a7497d987dd4e else 0) else (if j = 761 then 0x800018f2ad96a56634db9127e99d7686145 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 649 oHint uHint (649+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 649 oHint uHint (649+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 649 oHint uHint (649+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 649 oHint uHint (649+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 649 oHint uHint (649+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 649 oHint uHint (649+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 649 oHint uHint (649+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 649 oHint uHint (649+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 649 oHint uHint (649+k)) 128 6 := by
  decide +kernel


theorem checked : Rows 649 650 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128))))

end Row649

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
