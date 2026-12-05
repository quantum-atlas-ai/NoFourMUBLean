import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row581

private def oHint (j : Nat) : Nat := (if j < 750 then (if j = 634 then 0x7a3106e0d3dfabe621b98fe545ed6f20fff else 0) else (if j < 751 then (if j = 750 then 0xa727474471ffd5ca4dcb60a67a400be45eb else 0) else (if j = 751 then 0xa46707a83fffd6da21de64e6a9f00fdce06 else 0)))

private def uHint (j : Nat) : Nat := (if j < 685 then (if j < 663 then (if j < 607 then (if j < 605 then (if j < 603 then (if j = 601 then 0x80001812128fd929b9b373a609f526bf532 else 0) else (if j = 603 then 0x8000173e04915819ae046ea6a9f136c1125 else 0)) else (if j < 606 then (if j = 605 then 0x800016fe2d995ad8ddd17126b9fd2cbb139 else 0) else (if j = 606 then 0x800017de11a0d71939bc70662a3d23be930 else 0))) else (if j < 614 then (if j < 613 then (if j = 607 then 0x800018a1ea8f98c88a086d65a9d129bb566 else 0) else (if j = 613 then 0x8000162a8d9ed0397a0a60e789357490a05 else 0)) else (if j < 631 then (if j = 614 then 0x800016da8a94cf399e0f5f2779117b90e0e else 0) else (if j < 662 then (if j = 631 then 0x8000180605409e1b52425265362f1ba4131 else 0) else (if j = 662 then 0x800019b96d93d2081eae9b17b8d93ea3a18 else 0))))) else (if j < 677 then (if j < 673 then (if j < 672 then (if j = 663 then 0x800018ed658c52482703985758a124ada29 else 0) else (if j = 672 then 0x800010efc4749c0aa5b35d67c8f3375a137 else 0)) else (if j < 675 then (if j = 673 then 0x800012479f729f6a197d5f2738b73f5e52f else 0) else (if j = 675 then 0x800010ef52999efa69755ba7b8db4f61911 else 0))) else (if j < 681 then (if j < 679 then (if j = 677 then 0x800011ef5b86dc5a35ae5fe668e7205ed4a else 0) else (if j = 679 then 0x8000124b138f5eca3599602668b72f6592c else 0)) else (if j < 682 then (if j = 681 then 0x8000126ec6aadeb9a9945f6648c32d6612e else 0) else (if j < 683 then (if j = 682 then 0x800010cae7b65e3a4d8a5be6f8ff4164518 else 0) else (if j = 683 then 0x8000114eeab45bd9e1af5d666913266113d else 0)))))) else (if j < 754 then (if j < 742 then (if j < 687 then (if j < 686 then (if j = 685 then 0x800012b277b1de19d1b660e598d31d68139 else 0) else (if j = 686 then 0x800012edffd420494d985ee5e8cb376ad1c else 0)) else (if j < 741 then (if j = 687 then 0x8000117a69cc5e19dda55d26191f3265d22 else 0) else (if j = 741 then 0x800019e637992643fd889ee79991cd6b92b else 0))) else (if j < 744 then (if j < 743 then (if j = 742 then 0x800019d62680e4b511d39d66e969f968d28 else 0) else (if j = 743 then 0x80001a525799e5642d4da3a7e985db65920 else 0)) else (if j < 752 then (if j = 744 then 0x80001a8a378d658341c9a0e7e96de669d16 else 0) else (if j < 753 then (if j = 752 then 0x8000193e5689e515ad789c27397dea68932 else 0) else (if j = 753 then 0x800019527993e5f5d5109f277985d966d37 else 0))))) else (if j < 758 then (if j < 756 then (if j < 755 then (if j = 754 then 0x800018a28d8da3f65d419aa7e985e468132 else 0) else (if j = 755 then 0x800019525d7fa266818c9c67096e0364d30 else 0)) else (if j < 757 then (if j = 756 then 0x8000190685786336758a9a67f9661063d21 else 0) else (if j = 757 then 0x8000198e8098e3d5013d9f285999d966d24 else 0))) else (if j < 760 then (if j < 759 then (if j = 758 then 0x800019f23f8da30485bd9d67b985e669524 else 0) else (if j = 759 then 0x800019da798622b51d889ea81969f66252c else 0)) else (if j < 761 then (if j = 760 then 0x800018ee8879e47739419be729660363d34 else 0) else (if j < 777 then (if j = 761 then 0x8000195ab49324d614daa068997de16312a else 0) else (if j = 777 then 0x80001836797ee21615dd8f1c982b8346d57 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 581 oHint uHint (581+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 581 oHint uHint (581+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 581 oHint uHint (581+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 581 oHint uHint (581+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 581 oHint uHint (581+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 581 oHint uHint (581+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 581 oHint uHint (581+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 581 oHint uHint (581+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 581 oHint uHint (581+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 581 oHint uHint (581+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 581 oHint uHint (581+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 581 oHint uHint (581+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 581 oHint uHint (581+k)) 192 10 := by
  decide +kernel


theorem checked : Rows 581 582 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192))))

end Row581

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
