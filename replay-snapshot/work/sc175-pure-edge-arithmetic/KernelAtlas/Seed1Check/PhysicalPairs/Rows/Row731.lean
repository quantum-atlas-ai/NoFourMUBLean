import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row731

private def oHint (j : Nat) : Nat := (if j < 771 then (if j < 768 then (if j < 764 then (if j = 763 then 0xb46e9f89b520d78b8989ffd6018994bf5b9 else 0) else (if j < 765 then (if j = 764 then 0xae2cff0dea15986b5d9fffd621c9b9b45af else 0) else (if j = 765 then 0xacedbfd1b416d8ab05adffd332799fb51c7 else 0))) else (if j < 769 then (if j = 768 then 0xba700ffdab2495bbc974f69711358cd05a7 else 0) else (if j < 770 then (if j = 769 then 0xb7ecee01ee24986c2573ff5c4005dabed74 else 0) else (if j = 770 then 0xbb6e6eb5e42855fc3564f55c0005d3ced69 else 0)))) else (if j < 774 then (if j < 772 then (if j = 771 then 0xc0317ffdca1d555c3161f3d92095a4da579 else 0) else (if j < 773 then (if j = 772 then 0xb42f2ffdbb1616bb859ff095327597c75a5 else 0) else (if j = 773 then 0xb8300ffdc420548bc184ef163191abd458c else 0))) else (if j < 776 then (if j < 775 then (if j = 774 then 0xbbb0cffdb52a13ebdd70e318416d9ede589 else 0) else (if j = 775 then 0xb8707f35c72716abdd6dffd7c0d1a3c6d9f else 0)) else (if j < 777 then (if j = 776 then 0xb42f7f0dd925550be585ffd670f5c0c5991 else 0) else (if j = 777 then 0xad2f3e819e3c555b8599ffd311f9a3bc9c5 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 762 then (if j = 759 then 0x803336129b81571a4dd9ffd8f2925055a2f else 0) else (if j = 762 then 0x8033c506d277d81bf591ffd9323a5054e45 else 0))

private theorem pass000 :
    segment (fun k => checkPair 731 oHint uHint (731+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 731 oHint uHint (731+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 731 oHint uHint (731+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 731 oHint uHint (731+k)) 48 4 := by
  decide +kernel


theorem checked : Rows 731 732 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048))

end Row731

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
