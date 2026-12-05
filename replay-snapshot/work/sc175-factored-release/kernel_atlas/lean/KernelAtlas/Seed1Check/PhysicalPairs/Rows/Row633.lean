import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row633

private def oHint (j : Nat) : Nat := (if j < 722 then (if j < 721 then (if j = 654 then 0x8aae29d5ec615cf12fff9487fb8eee661cf else 0) else (if j = 721 then 0x7d8d062db4aaf438a0b65c4a3ffed47f528 else 0)) else (if j < 730 then (if j = 722 then 0x7c4d35d1ce9ab468e8df630a8ffec67f116 else 0) else (if j < 731 then (if j = 730 then 0x81cd775a0783764844ad65c86ffed181d1b else 0) else (if j = 731 then 0x834cb7ca445fb718d8b36a882ffecc82d0f else 0))))

private def uHint (j : Nat) : Nat := (if j < 676 then (if j < 671 then (if j < 643 then (if j < 641 then (if j = 640 then 0x803cf855936e4f3ffdb42266f7d1bcfb56b else 0) else (if j = 641 then 0x803d8741417c0fcf7e281e6a3771a5ffd5e else 0)) else (if j < 644 then (if j = 643 then 0x803ea79522828aef9e5f182ad791b2ffd57 else 0) else (if j = 644 then 0x803ec7ed2181c5dfb29c0e2ba7f9beffd4c else 0))) else (if j < 674 then (if j < 672 then (if j = 671 then 0x800018de694e6477fde1ae639415d172671 else 0) else (if j = 672 then 0x800014fae074978bbd93486d577da7b8998 else 0)) else (if j < 675 then (if j = 674 then 0x800015aa9287d7aaf99946eec745adb3da4 else 0) else (if j = 675 then 0x80001546908b19ab5d6f46adf769abb8999 else 0)))) else (if j < 709 then (if j < 687 then (if j < 682 then (if j = 676 then 0x800014f68390957b89ae446ec739abb959d else 0) else (if j = 682 then 0x8000156225a4581b2195432f5721aeb959d else 0)) else (if j < 708 then (if j = 687 then 0x8000160dbab656dab9bb3fb0a6e5b0b9da1 else 0) else (if j = 708 then 0x803fa7154889c3ff9aae12eb27b1c1ffd4f else 0))) else (if j < 781 then (if j < 767 then (if j = 709 then 0x803e064d248a4a8f16b5166cc74daaffd54 else 0) else (if j = 767 then 0x800019056a5ee7e85e469c1766a24486614 else 0)) else (if j < 782 then (if j = 781 then 0x800019d52367e558d240a35646a6368ae03 else 0) else (if j = 782 then 0x800019d90d7727783e1ca795f69a368a5fd else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 633 oHint uHint (633+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 633 oHint uHint (633+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 633 oHint uHint (633+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 633 oHint uHint (633+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 633 oHint uHint (633+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 633 oHint uHint (633+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 633 oHint uHint (633+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 633 oHint uHint (633+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 633 oHint uHint (633+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 633 oHint uHint (633+k)) 144 6 := by
  decide +kernel


theorem checked : Rows 633 634 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144))))

end Row633

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
