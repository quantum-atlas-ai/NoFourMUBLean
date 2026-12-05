import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row617

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 741 then (if j < 665 then (if j < 644 then (if j < 642 then (if j < 637 then (if j = 636 then 0x800018ba1098df1639e38020c8b2397dd97 else 0) else (if j = 637 then 0x80001902039e1c3665ee7e60d89e3b7a5ad else 0)) else (if j < 643 then (if j = 642 then 0x800018c9ea98da46ea287c20681a35835c2 else 0) else (if j = 643 then 0x800018d1d89ad8c73a3478e0382631819d8 else 0))) else (if j < 662 then (if j < 660 then (if j = 644 then 0x80001905dc9d566716487ae067ce37819de else 0) else (if j = 660 then 0x800015015b8e6969663e545258e6888f28f else 0)) else (if j < 664 then (if j = 662 then 0x800015ccffa12319ea5d5210c8f6b19127c else 0) else (if j = 664 then 0x800015a12a9766197e4f5351e8e29d8f685 else 0)))) else (if j < 707 then (if j < 668 then (if j < 666 then (if j = 665 then 0x800015d5379f6559a2185511f8f6a38ce7c else 0) else (if j = 666 then 0x800015a5519b6269b246585188f29c8f674 else 0)) else (if j < 674 then (if j = 668 then 0x800014b95999e839862e53d1b9428091a83 else 0) else (if j = 674 then 0x803ffdc9bf5127e4a5f05b9d3a867b91d62 else 0))) else (if j < 709 then (if j < 708 then (if j = 707 then 0x8000183e11a09ce60a117be0889a4d7d99e else 0) else (if j = 708 then 0x80001885f5a0d4771e5f75a0e7ee33819e6 else 0)) else (if j < 719 then (if j = 709 then 0x800017ede89ed936da5b765fc82245849c9 else 0) else (if j = 719 then 0x8038cffda1376235b1fd5463a986119f189 else 0))))) else (if j < 754 then (if j < 749 then (if j < 743 then (if j < 742 then (if j = 741 then 0x80001a2d0258a6e89a7ba5d3a336d179ead else 0) else (if j = 742 then 0x80001a70d84526b956b4a85282dee5766c3 else 0)) else (if j < 747 then (if j = 743 then 0x80001a5d145965b8de5ba7d3e34ac3792ac else 0) else (if j = 747 then 0x80373bd0517e9aa5afaa56e1f4f5da5c7ff else 0))) else (if j < 752 then (if j < 750 then (if j = 749 then 0x8037df14085d1c54cfc55421e4eded5b7ff else 0) else (if j = 750 then 0x80350ffc762cdff5478a58e1f575f45fbb1 else 0)) else (if j < 753 then (if j = 752 then 0x800019d91d4f25b98e70a454533ec975abe else 0) else (if j = 753 then 0x800019d5385725998e39a4953366b876ab1 else 0)))) else (if j < 758 then (if j < 756 then (if j < 755 then (if j = 754 then 0x800019396c562359e63f9f1613d2a773aba else 0) else (if j = 755 then 0x800019e52a48231a5a73a394d34ab6732d1 else 0)) else (if j < 757 then (if j = 756 then 0x800019716345a34a4a63a15503b2b7706c8 else 0) else (if j = 757 then 0x800019b55d5de3193a3ea0d5b3d6a776ead else 0))) else (if j < 760 then (if j < 759 then (if j = 758 then 0x80001a211953e4490a88a393d36ac577ab9 else 0) else (if j = 759 then 0x800019d9544f63299261a194f3f69d77eb3 else 0)) else (if j < 761 then (if j = 760 then 0x8000199d4644a4aa9a4fa495435ab970ec8 else 0) else (if j < 762 then (if j = 761 then 0x800019917c5a6389ae12a1d633f29f74ea9 else 0) else (if j = 762 then 0x80001941864ea12ab62f9c97844a6e762bf else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 617 oHint uHint (617+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 617 oHint uHint (617+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 617 oHint uHint (617+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 617 oHint uHint (617+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 617 oHint uHint (617+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 617 oHint uHint (617+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 617 oHint uHint (617+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 617 oHint uHint (617+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 617 oHint uHint (617+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 617 oHint uHint (617+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 617 oHint uHint (617+k)) 160 6 := by
  decide +kernel


theorem checked : Rows 617 618 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160))))

end Row617

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
