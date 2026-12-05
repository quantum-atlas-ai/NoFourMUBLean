import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row651

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 687 then (if j < 677 then (if j < 669 then (if j < 663 then (if j = 662 then 0x800019d9699ad017cac39ed3895106a2a6a else 0) else (if j < 666 then (if j = 663 then 0x8000190d60931077d7159ad31930f7ad26d else 0) else (if j = 666 then 0x800019ad9d974f87eaa89bd3d951289f65d else 0))) else (if j < 673 then (if j < 672 then (if j = 669 then 0x800018f15a9712f74b0e9953e944eeabe6f else 0) else (if j = 672 then 0x8000118bb671d9da55da692438fe8c3c260 else 0)) else (if j < 675 then (if j = 673 then 0x8000131b886eddd9a9a26aa3d8caad3ea40 else 0) else (if j = 675 then 0x8000117f48965d2a0d9b67e458f2b43f634 else 0)))) else (if j < 682 then (if j < 679 then (if j = 677 then 0x800012b33f85da59d1d66a62b8fe8640a66 else 0) else (if j < 681 then (if j = 679 then 0x8000130efa8c1d09d9c16b62e8d69c44e44 else 0) else (if j = 681 then 0x8000131eada9dd0939bb6a22d8eaa244242 else 0))) else (if j < 685 then (if j < 683 then (if j = 682 then 0x80001136deb51c39fdb06723891aa741a3d else 0) else (if j = 683 then 0x800011c6dbb499b995d467e2d92e8e40a5e else 0)) else (if j < 686 then (if j = 685 then 0x8000134262b11c1989dc6b6218f68c46a52 else 0) else (if j = 686 then 0x80001339f6d45e78f9bc6962b8f6b545a2f else 0))))) else (if j < 754 then (if j < 743 then (if j < 741 then (if j = 687 then 0x800011ba65cc5be99dca67a2a93a9e42647 else 0) else (if j < 742 then (if j = 741 then 0x800019aa249e26e455769c6429f97169db3 else 0) else (if j = 742 then 0x800019a21486651551c59ca3a9b5a1635b6 else 0))) else (if j < 752 then (if j < 744 then (if j = 743 then 0x80001a16449ee6048938a1a469ed77639b0 else 0) else (if j = 744 then 0x80001a522192e60391bb9f6489c19464da0 else 0)) else (if j < 753 then (if j = 752 then 0x80001902488ea58601669ae3f9d58865dbf else 0) else (if j = 753 then 0x800019166c98268638fa9ce409f16a671c6 else 0)))) else (if j < 759 then (if j < 757 then (if j < 756 then (if j = 754 then 0x8000185e81912456bd3098e499e57a671c2 else 0) else (if j = 756 then 0x800018ca787c2386c57e9aa4b9adae5e5b8 else 0)) else (if j < 758 then (if j = 757 then 0x8000194a729ca455692b9ce4e9fd71659b4 else 0) else (if j = 758 then 0x800019b22d922384d5b09c2479d190651ad else 0))) else (if j < 761 then (if j < 760 then (if j = 759 then 0x8000199a6a89a315757b9d6579a1a660da0 else 0) else (if j = 760 then 0x800018b67d7e24d789319b63e9b997611ca else 0)) else (if j < 777 then (if j = 761 then 0x80001916a996654688c49e2519e96c635bf else 0) else (if j = 777 then 0x8000182e6d826185d5f99c19e7eb5021626 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 651 oHint uHint (651+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 651 oHint uHint (651+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 651 oHint uHint (651+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 651 oHint uHint (651+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 651 oHint uHint (651+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 651 oHint uHint (651+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 651 oHint uHint (651+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 651 oHint uHint (651+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 651 oHint uHint (651+k)) 128 4 := by
  decide +kernel


theorem checked : Rows 651 652 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128))))

end Row651

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
