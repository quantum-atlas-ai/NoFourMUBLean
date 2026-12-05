import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row610

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 710 then (if j < 676 then (if j < 670 then (if j < 654 then (if j < 649 then (if j = 637 then 0x8000191211a05c86b1bc6ea4b955ea7f1be else 0) else (if j = 649 then 0x800015567e8f127a5e34636799112f99222 else 0)) else (if j < 655 then (if j = 654 then 0x800015b2689512698a50656749493394a1f else 0) else (if j < 656 then (if j = 655 then 0x800015466c9305cbcaa86127491527a1e16 else 0) else (if j = 656 then 0x800014f65597003c82eb6166a8fd27a6a15 else 0)))) else (if j < 672 then (if j < 671 then (if j = 670 then 0x800016014da2e757924c4714d9e63b9c671 else 0) else (if j = 671 then 0x800014d15e93aef80a2f451509f22c9c684 else 0)) else (if j < 674 then (if j = 672 then 0x803ffc11da2b6a374a0442658cd9b78519e else 0) else (if j < 675 then (if j = 674 then 0x803ffd35e846289525e73fe5cc51d38a994 else 0) else (if j = 675 then 0x803ffd7d7e42ed06b1a33ee5fc6dad8f1a5 else 0))))) else (if j < 702 then (if j < 696 then (if j < 691 then (if j = 676 then 0x803ffc45b13c65974a2540674c65b98699f else 0) else (if j = 691 then 0x8035e5c5fe6f58b70784499f75adc66c3ff else 0)) else (if j < 699 then (if j = 696 then 0x8035a709867e19a6b3784960c5a5c069bff else 0) else (if j < 701 then (if j = 699 then 0x8035d8b0ed861aa6c7744921d5bdb367bff else 0) else (if j = 701 then 0x80354ac4618a5c15d38f4922b5a1a469bff else 0)))) else (if j < 705 then (if j < 703 then (if j = 702 then 0x8035a8d4ff8dd8563b824761b5a1c267bff else 0) else (if j = 703 then 0x803579b473949966c3884662c5cdc0627ff else 0)) else (if j < 706 then (if j = 705 then 0x8035bab4619059063b93462295bdb7673ff else 0) else (if j < 708 then (if j = 706 then 0x80339ca4018c5b653f9e49a335d5ae6abdb else 0) else (if j = 708 then 0x8000186df2a8d1078e6365e40871f7865f9 else 0)))))) else (if j < 751 then (if j < 746 then (if j < 742 then (if j < 741 then (if j = 710 then 0x800017ae0b985826be7c6ee1884e08935c3 else 0) else (if j = 741 then 0x800019dd186365e86e678dd9b4b25a76ace else 0)) else (if j < 743 then (if j = 742 then 0x80001a20e449e5a966b78ed8b45a69742eb else 0) else (if j < 745 then (if j = 743 then 0x80001a5135642408da2e8eda04ca4b762cf else 0) else (if j = 745 then 0x80346c4c018fda35c79747e325e1bd663e4 else 0)))) else (if j < 748 then (if j < 747 then (if j = 746 then 0x8031fd6401825bf58b7a4d63562dc767ba8 else 0) else (if j = 747 then 0x80330d90017e9c258f794ca34611b46abbb else 0)) else (if j < 749 then (if j = 748 then 0x80311e2401761d5513824e239641ba6b39b else 0) else (if j < 750 then (if j = 749 then 0x8031cfe0015d5e45076c4e239655bc6a796 else 0) else (if j = 750 then 0x802f0ffc873421759f2c54a3e6d1be6cf4d else 0))))) else (if j < 757 then (if j < 754 then (if j < 752 then (if j = 751 then 0x80358ffcd11b6214e36a47e596398c677d3 else 0) else (if j = 752 then 0x800019493c556479f6578b1a34ba4e742e5 else 0)) else (if j < 755 then (if j = 754 then 0x800018799d5c613a8220861b853e3173ee1 else 0) else (if j < 756 then (if j = 755 then 0x8000196d4f4be06b065e889a74c23b732fe else 0) else (if j = 756 then 0x800018c19346e12ae257871a951e3c716f3 else 0)))) else (if j < 759 then (if j < 758 then (if j = 757 then 0x800019558d676079761c881b55463475ad0 else 0) else (if j = 758 then 0x800019d9355c61b8f28a8ad9c4de5075edc else 0)) else (if j < 761 then (if j = 759 then 0x800019917f556069aa578c19b51e41762d5 else 0) else (if j < 762 then (if j = 761 then 0x80001929b661214a4dd5891bc55e2a742d0 else 0) else (if j = 762 then 0x800018b1bb519e0b9a0e881b254a1f75ee5 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 610 oHint uHint (610+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 610 oHint uHint (610+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 610 oHint uHint (610+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 610 oHint uHint (610+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 610 oHint uHint (610+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 610 oHint uHint (610+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 610 oHint uHint (610+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 610 oHint uHint (610+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 610 oHint uHint (610+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 610 oHint uHint (610+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 610 oHint uHint (610+k)) 160 13 := by
  decide +kernel


theorem checked : Rows 610 611 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160))))

end Row610

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
