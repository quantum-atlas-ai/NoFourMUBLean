import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row612

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 705 then (if j < 657 then (if j < 652 then (if j < 649 then (if j < 648 then (if j = 637 then 0x800018ea039c9cf6ddd46c21993dda9a5a4 else 0) else (if j = 648 then 0x800015526c84cedaa6985d6418a530bc600 else 0)) else (if j < 651 then (if j = 649 then 0x80001526768d4dcb126d5d64c90524b9df3 else 0) else (if j = 651 then 0x8000160a4b8f9069a2876063c8fd40b21fd else 0))) else (if j < 654 then (if j < 653 then (if j = 652 then 0x800015c64d878efa0ab25f23389143b9206 else 0) else (if j = 653 then 0x800015aa4c8ac2cc2ee55b22c89941c39f5 else 0)) else (if j < 655 then (if j = 654 then 0x8000155e60938d3aa67f5f24893129b61f0 else 0) else (if j < 656 then (if j = 655 then 0x8000250a6292401cc6df5ae4590520c2de8 else 0) else (if j = 656 then 0x8004f5124193801d12e460a2f8bd44bd5eb else 0))))) else (if j < 674 then (if j < 671 then (if j < 670 then (if j = 657 then 0x8005b59e2d95401cd2de61e2a8ed50b89e7 else 0) else (if j = 670 then 0x800015c53ea56747b65b4212ea1a4aa2a70 else 0)) else (if j < 672 then (if j = 671 then 0x800014855194af283a3b3f933a4239a2a7e else 0) else (if j = 672 then 0x803ffbd1d4302c26f2003a5e3d11d5ac16e else 0))) else (if j < 676 then (if j < 675 then (if j = 674 then 0x803ffd01d94bea64d5e638de9c75f2b1165 else 0) else (if j = 675 then 0x803ffd4175486e765da4381ecc99ccb4976 else 0)) else (if j < 699 then (if j = 676 then 0x803ffc1da540e7c6e621381ffca5d7add6d else 0) else (if j < 702 then (if j = 699 then 0x8036f8a90a7cda56978e45a0c5f57c797ff else 0) else (if j = 702 then 0x8036b8c51b8697e6079a43e0a5d58e78fff else 0)))))) else (if j < 749 then (if j < 742 then (if j < 710 then (if j < 708 then (if j = 705 then 0x8036dac87a8718a607ac422195f58178bff else 0) else (if j = 708 then 0x8000183de5a4d177ba7e64a16859e49d5e6 else 0)) else (if j < 741 then (if j = 710 then 0x80001795fe945846ee916f60f819fb975d3 else 0) else (if j = 741 then 0x800019e11766a6483e63901764ee4c8d68f else 0))) else (if j < 745 then (if j < 743 then (if j = 742 then 0x80001a2ce14d65b936b690d68496588a6ae else 0) else (if j = 743 then 0x80001a5131672468ae2b915795063d8da8f else 0)) else (if j < 746 then (if j = 745 then 0x80360c88018919b57bbd422256098576ff2 else 0) else (if j < 747 then (if j = 746 then 0x80330d94017d5bc54b964922965995773ac else 0) else (if j = 747 then 0x80349e0001749c053b9b476256417d7c3c2 else 0))))) else (if j < 755 then (if j < 751 then (if j < 750 then (if j = 749 then 0x80323ffc0d571e54d37c4be2a6998b7bf88 else 0) else (if j = 750 then 0x802f1ffc933061957f355362c719947e736 else 0)) else (if j < 752 then (if j = 751 then 0x80356ffcee146244b76f472466a1537c7b3 else 0) else (if j < 754 then (if j = 752 then 0x8000194d3b5924b9c2528d17f4f6408aea5 else 0) else (if j = 754 then 0x8000187d9b5fa1aa4e1b8899457a2589ea1 else 0)))) else (if j < 758 then (if j < 756 then (if j = 755 then 0x800019794a4f208ada5d8b1845022a896c1 else 0) else (if j = 756 then 0x800018c5914aa16aaa548958655a2d876b4 else 0)) else (if j < 759 then (if j = 758 then 0x800019e1325f21e8ca898d179516408b2a2 else 0) else (if j < 761 then (if j = 759 then 0x800019917d5820a982548f18355234856a5 else 0) else (if j = 761 then 0x80001921b364220a1dcf8bd955961f8ae8d else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 612 oHint uHint (612+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 612 oHint uHint (612+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 612 oHint uHint (612+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 612 oHint uHint (612+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 612 oHint uHint (612+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 612 oHint uHint (612+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 612 oHint uHint (612+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 612 oHint uHint (612+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 612 oHint uHint (612+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 612 oHint uHint (612+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 612 oHint uHint (612+k)) 160 11 := by
  decide +kernel


theorem checked : Rows 612 613 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160))))

end Row612

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
