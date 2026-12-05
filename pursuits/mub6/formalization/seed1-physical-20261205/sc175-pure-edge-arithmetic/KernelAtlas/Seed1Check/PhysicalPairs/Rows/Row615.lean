import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row615

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 746 then (if j < 676 then (if j < 672 then (if j < 655 then (if j = 637 then 0x8000194a259d9de6659f82e599b9d972d87 else 0) else (if j < 656 then (if j = 655 then 0x800015366f94c7ab7a986e68d911119660c else 0) else (if j = 656 then 0x800014f25998824c06e06e6839010e9b60b else 0))) else (if j < 674 then (if j = 672 then 0x803ffb85e4286a87422462676d31a56916b else 0) else (if j < 675 then (if j = 674 then 0x803ffc9df74368e5220560e7bcb5bd6f15c else 0) else (if j = 675 then 0x803ffced88406d66a9c25ea7eccd9573d72 else 0)))) else (if j < 742 then (if j < 708 then (if j = 676 then 0x803ffba1be3aa5c74e4361291cb5a66a96c else 0) else (if j < 741 then (if j = 708 then 0x800018b603a692574644792498d5e77b5c6 else 0) else (if j = 741 then 0x80001a01126366985262a2da44565c73e92 else 0))) else (if j < 743 then (if j = 742 then 0x80001a4cde4966494eb0a45933f26e716ac else 0) else (if j < 745 then (if j = 743 then 0x80001a752e63a4c8ce25a41a74664f73a94 else 0) else (if j = 745 then 0x80336c54018e9af5cb8d5722256dc465fcf else 0))))) else (if j < 754 then (if j < 750 then (if j < 747 then (if j = 746 then 0x80314d740180dc958b735b2275bdcd67397 else 0) else (if j < 749 then (if j = 747 then 0x80327d98017c9cc58f755ae28599b5697ae else 0) else (if j = 749 then 0x80316ffc015a9ec4ff6a5c6305ddbd68f8a else 0))) else (if j < 751 then (if j = 750 then 0x802ecffc8f31a1d59f2862638665be6a740 else 0) else (if j < 752 then (if j = 751 then 0x80354ffcdd1722b4df6557e505a58e653c9 else 0) else (if j = 752 then 0x8000196939556539e64aa05aa45654712a8 else 0)))) else (if j < 757 then (if j < 755 then (if j = 754 then 0x8000188d9d5ce1fa760f9a9be4de3870aa5 else 0) else (if j < 756 then (if j = 755 then 0x800019914c4b613b024d9e5ac45245702c0 else 0) else (if j = 756 then 0x800018d99346e1eada469c1af4ba456deb6 else 0))) else (if j < 759 then (if j < 758 then (if j = 757 then 0x800019718967a1595e109c9ba4ea3972e96 else 0) else (if j = 758 then 0x800019f92e5c6278d2859f9a348253732a0 else 0)) else (if j < 761 then (if j = 759 then 0x800019b17b54e129964c9c19b4c64c756a3 else 0) else (if j = 761 then 0x80001945b560e22a4dc19d5c14fa3170e97 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 615 oHint uHint (615+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 615 oHint uHint (615+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 615 oHint uHint (615+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 615 oHint uHint (615+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 615 oHint uHint (615+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 615 oHint uHint (615+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 615 oHint uHint (615+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 615 oHint uHint (615+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 615 oHint uHint (615+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 615 oHint uHint (615+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 615 oHint uHint (615+k)) 160 8 := by
  decide +kernel


theorem checked : Rows 615 616 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160))))

end Row615

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
