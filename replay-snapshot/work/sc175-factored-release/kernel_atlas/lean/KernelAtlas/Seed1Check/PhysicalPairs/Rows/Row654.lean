import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row654

private def oHint (j : Nat) : Nat := (if j = 691 then 0x76ae89647ccdeb758de398a16659851b7ff else 0)

private def uHint (j : Nat) : Nat := (if j < 742 then (if j < 677 then (if j < 672 then (if j < 663 then (if j = 662 then 0x800019a56997d147e2c39555a94cd5b6a4f else 0) else (if j < 669 then (if j = 663 then 0x800018d9608fd1a7f31791951924bac1660 else 0) else (if j = 669 then 0x800018b95a9413f7631190d5a938b3bee66 else 0))) else (if j < 673 then (if j = 672 then 0x80001127c8751a6a99bc5a67c946ea53196 else 0) else (if j < 675 then (if j = 673 then 0x8000128ba4715e2a05855ce739030355982 else 0) else (if j = 675 then 0x800011175c995d7a597e58a7c933055a16d else 0)))) else (if j < 685 then (if j < 682 then (if j = 677 then 0x8000121b60875ada29b85ca6393ed9581a5 else 0) else (if j < 683 then (if j = 682 then 0x800010d6f2b75c9a45935826f95af15dd78 else 0) else (if j = 683 then 0x80001156f4b5da29e5b759a6496ed75b19e else 0))) else (if j < 687 then (if j < 686 then (if j = 685 then 0x800012be81b2dc79d1bf5da56932ce6199a else 0) else (if j = 686 then 0x800012da0cd5deb94da15b25d92ee76417c else 0)) else (if j < 741 then (if j = 687 then 0x8000116e76ce5c49e1ae5926097adf5f987 else 0) else (if j = 741 then 0x8000198e24a06724098394a54a3d3b81188 else 0))))) else (if j < 755 then (if j < 752 then (if j < 743 then (if j = 742 then 0x8000198e1588253515cf94a4e9f96d7bd83 else 0) else (if j < 744 then (if j = 743 then 0x800019fe44a0e634454599a58a2d4a7a97e else 0) else (if j = 744 then 0x80001a3e2294662345c997a5aa055b7d972 else 0))) else (if j < 753 then (if j = 752 then 0x800018e2499125b5c96c93252a155a7d58c else 0) else (if j < 754 then (if j = 753 then 0x800018f26d9ae6b6010195652a2d437d193 else 0) else (if j = 754 then 0x80001836859464968d329125da25527e189 else 0)))) else (if j < 758 then (if j < 756 then (if j = 755 then 0x800018fa538662e6a180942519f57b77d87 else 0) else (if j < 757 then (if j = 756 then 0x800018aa7d7f63a6a17c922619ed8777577 else 0) else (if j = 757 then 0x8000192a749f24952d3295261a3d487c97d else 0))) else (if j < 760 then (if j < 759 then (if j = 758 then 0x8000199e2f9423b499b89465aa155f7cd7c else 0) else (if j = 759 then 0x8000197a6d8be345497f97a659d18174176 else 0)) else (if j < 761 then (if j = 760 then 0x80001892818124f76531932529f5737898d else 0) else (if j = 761 then 0x800018eeac99658650c996264a254b79d84 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 654 oHint uHint (654+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 654 oHint uHint (654+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 654 oHint uHint (654+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 654 oHint uHint (654+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 654 oHint uHint (654+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 654 oHint uHint (654+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 654 oHint uHint (654+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 654 oHint uHint (654+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 654 oHint uHint (654+k)) 128 1 := by
  decide +kernel


theorem checked : Rows 654 655 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128))))

end Row654

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
