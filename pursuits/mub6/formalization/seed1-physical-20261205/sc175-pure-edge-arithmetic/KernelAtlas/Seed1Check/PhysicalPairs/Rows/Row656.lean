import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row656

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 742 then (if j < 672 then (if j < 663 then (if j < 662 then (if j = 659 then 0x8000689d528894c84b078496194c01eda7f else 0) else (if j = 662 then 0x800209815c9611a7b2e78a95598001e3a8f else 0)) else (if j < 666 then (if j = 663 then 0x800358a55a8d52b7d7288595895401eb28c else 0) else (if j < 669 then (if j = 666 then 0x8000196589944fc7d2dd8915098c0ee3e88 else 0) else (if j = 669 then 0x80037889549294b747268555f96801e7e8d else 0)))) else (if j < 683 then (if j < 675 then (if j = 672 then 0x800011e3b67098ba89d45f24293998682bb else 0) else (if j < 682 then (if j = 675 then 0x800011d747959c2a35945d649919cb6a689 else 0) else (if j = 682 then 0x8000117ee2b3db1a29ac5d23c949b46d696 else 0))) else (if j < 687 then (if j = 683 then 0x8000121ed7b418a9b5d25f22e9619b6aeb8 else 0) else (if j < 741 then (if j = 687 then 0x800011f66cca9ab9d1c75ea2e969a96cea3 else 0) else (if j = 741 then 0x8000f92a0fa5a834497985230adc01b6a1e else 0))))) else (if j < 756 then (if j < 752 then (if j < 743 then (if j = 742 then 0x80001945fd8ea61531c887e2da8c37aca20 else 0) else (if j < 744 then (if j = 743 then 0x800049aa32a5e784892f8a233adc01b1e1a else 0) else (if j = 744 then 0x80001a020799e76341c989a38aa425aee10 else 0))) else (if j < 753 then (if j = 752 then 0x800018724097a6b6195384e31ac418b3a1c else 0) else (if j < 754 then (if j = 753 then 0x8001187a669fa7b67ce485e2fad801b6620 else 0) else (if j = 754 then 0x800017a28899e5770d108223cad811b720f else 0)))) else (if j < 759 then (if j < 757 then (if j = 756 then 0x800018267e856437115e85241a8054aae05 else 0) else (if j < 758 then (if j = 757 then 0x800018ae6ea425b591168563eaf402b5e0d else 0) else (if j = 758 then 0x800019421c99a494c9b186638aac33ae210 else 0))) else (if j < 760 then (if j = 759 then 0x8000190a68906405a9698b246a6881a11e7 else 0) else (if j < 761 then (if j = 760 then 0x800018128586e5b7e90685e32aa030afa19 else 0) else (if j = 761 then 0x8000986aad9d66a6e4a186640ae001b5a0e else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 656 oHint uHint (656+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 656 oHint uHint (656+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 656 oHint uHint (656+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 656 oHint uHint (656+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 656 oHint uHint (656+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 656 oHint uHint (656+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 656 oHint uHint (656+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 656 oHint uHint (656+k)) 112 15 := by
  decide +kernel


theorem checked : Rows 656 657 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112)))

end Row656

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
