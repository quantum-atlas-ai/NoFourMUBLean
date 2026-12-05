import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row655

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 743 then (if j < 675 then (if j < 663 then (if j < 662 then (if j = 659 then 0x80001899518595587304891788e810e8276 else 0) else (if j = 662 then 0x8000198d52935197e2ec8ed6892c06e2680 else 0)) else (if j < 669 then (if j = 663 then 0x8001e8a9548a52d8032e8a56a8f401e7e8c else 0) else (if j < 672 then (if j = 669 then 0x800228854d8f94e76f2c8a57190c01e3a90 else 0) else (if j = 672 then 0x80001177c1721a7ab9b655e7e8da8079592 else 0)))) else (if j < 687 then (if j < 682 then (if j = 675 then 0x8000117353969d8a717953a818be9e80167 else 0) else (if j = 682 then 0x8000112eefb35c9a5d8f53a758ea8384972 else 0)) else (if j < 741 then (if j = 687 then 0x800011c277c95c49fdaa5526890a6c85d83 else 0) else (if j < 742 then (if j = 741 then 0x800019661aa327f3e1868da54a6c5bab1cb else 0) else (if j = 742 then 0x8000196e098b25b4f5d58e24ea1c99a3dc5 else 0))))) else (if j < 756 then (if j < 752 then (if j < 744 then (if j = 743 then 0x800019da3ca32704314392259a5870a55bc else 0) else (if j = 744 then 0x80001a2a169666f305d590e5aa3082a55b8 else 0)) else (if j < 753 then (if j = 752 then 0x800018aa4694a655c9668c253a4084a75c5 else 0) else (if j < 754 then (if j = 753 then 0x800018b66d9de78610f28de54a6069a91c8 else 0) else (if j = 754 then 0x800017de8a97a526b1238965fa5482a9db8 else 0)))) else (if j < 759 then (if j < 757 then (if j = 756 then 0x8000185e81832406bd6e8aa63a10bea21a4 else 0) else (if j < 758 then (if j = 757 then 0x800018ea73a1e545352a8d262a6c74a85b2 else 0) else (if j = 758 then 0x800019722696a43481bd8d659a3c91a45b9 else 0))) else (if j < 760 then (if j = 759 then 0x800019466d8e23c5517a91661a04d895da4 else 0) else (if j < 761 then (if j = 760 then 0x8000184a8684a567951c8be55a1ca6a41ba else 0) else (if j = 761 then 0x800018a6b29be64678b48e266a5878a71b0 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 655 oHint uHint (655+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 655 oHint uHint (655+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 655 oHint uHint (655+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 655 oHint uHint (655+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 655 oHint uHint (655+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 655 oHint uHint (655+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 655 oHint uHint (655+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 655 oHint uHint (655+k)) 112 16 := by
  decide +kernel


theorem checked : Rows 655 656 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112)))

end Row655

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
