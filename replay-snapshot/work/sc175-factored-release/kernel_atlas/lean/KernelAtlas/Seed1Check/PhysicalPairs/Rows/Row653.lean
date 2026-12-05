import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row653

private def oHint (j : Nat) : Nat := (if j = 714 then 0x9127effd9e1826a53a5ba09b282cabaae5e else 0)

private def uHint (j : Nat) : Nat := (if j < 741 then (if j < 666 then (if j < 662 then (if j < 661 then (if j = 659 then 0x800018d15087d4285708929568e463d3e73 else 0) else (if j = 661 then 0x8000186537889697df309055f8e849d9675 else 0)) else (if j < 663 then (if j = 662 then 0x800019cd4f968ff7c2f69913e92c47cf28e else 0) else (if j < 664 then (if j = 663 then 0x800018ed478e1097df479493c90838da68c else 0) else (if j = 664 then 0x8000195d588c1387e6f0955529005cd0679 else 0)))) else (if j < 675 then (if j < 669 then (if j = 666 then 0x8000199d87938f07e6dc969429286fcaa80 else 0) else (if j < 672 then (if j = 669 then 0x800018c93f9392e743459394692831d868e else 0) else (if j = 672 then 0x80001247996dd98a5ddf6ee1f851de5debd else 0))) else (if j < 682 then (if j = 675 then 0x800012432b91dcea09a16d22683a155f288 else 0) else (if j < 687 then (if j = 682 then 0x800011f2c8af1c09f9b66ce1b8660760e90 else 0) else (if j = 687 then 0x8000126e56c4dba9a1d06de0f8860160699 else 0))))) else (if j < 754 then (if j < 744 then (if j < 743 then (if j = 741 then 0x8000197e15a227d4457394a3da0c9d945f8 else 0) else (if j = 743 then 0x800019f237a22714892f99a3fa00a48edf4 else 0)) else (if j < 752 then (if j = 744 then 0x80001a3e0f9626e361c1982439ccc98c9e8 else 0) else (if j < 753 then (if j = 752 then 0x800018c640936636115993a3a9e8b890dfd else 0) else (if j = 753 then 0x800018d6689c67665ce49523ba109394201 else 0)))) else (if j < 759 then (if j < 757 then (if j = 754 then 0x800018068295a506f51b91245a00ab93df7 else 0) else (if j < 758 then (if j = 757 then 0x800019066da025358d1c94a48a14a1921ef else 0) else (if j = 758 then 0x800019861f95a424d5b094a419d8ce8cdef else 0))) else (if j < 760 then (if j = 759 then 0x8000195a658d23b59570962509c100849d1 else 0) else (if j < 761 then (if j = 760 then 0x8000186e7f836557c1159423a9d0c78d602 else 0) else (if j = 761 then 0x800018caaa99e636c4a995e4ba1096921f5 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 653 oHint uHint (653+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 653 oHint uHint (653+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 653 oHint uHint (653+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 653 oHint uHint (653+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 653 oHint uHint (653+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 653 oHint uHint (653+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 653 oHint uHint (653+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 653 oHint uHint (653+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 653 oHint uHint (653+k)) 128 2 := by
  decide +kernel


theorem checked : Rows 653 654 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128))))

end Row653

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
