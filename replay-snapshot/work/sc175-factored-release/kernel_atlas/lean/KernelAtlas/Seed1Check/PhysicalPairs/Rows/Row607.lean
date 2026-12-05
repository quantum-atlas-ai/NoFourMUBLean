import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row607

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 753 then (if j < 670 then (if j < 654 then (if j < 649 then (if j = 648 then 0x800015e25f94d20bd1c08dde98c98985616 else 0) else (if j < 653 then (if j = 649 then 0x800015b668a28bbdb9768f1d39018086220 else 0) else (if j = 653 then 0x800016c2249fc6dd69e1969c48e99e861fb else 0))) else (if j < 656 then (if j < 655 then (if j = 654 then 0x8000161e41a70bed49898f1d69398685a0d else 0) else (if j = 655 then 0x800195ba4da9801f95b495dbd90d8c8261d else 0)) else (if j < 657 then (if j = 656 then 0x8001457e31a9c01f71e6995bb9159280213 else 0) else (if j = 657 then 0x8008767a08abc01f45d1979b28edac8260c else 0)))) else (if j < 712 then (if j < 671 then (if j = 670 then 0x803ff769a55e54a84ba8555e782a8d43b18 else 0) else (if j < 711 then (if j = 671 then 0x803ff721cc529a1897595720b8be78406ea else 0) else (if j = 711 then 0x800014d13f9266399a7d7193e8ae008e29c else 0))) else (if j < 742 then (if j < 741 then (if j = 712 then 0x800012e101b2a7ba06826f94989dea93ea2 else 0) else (if j = 741 then 0x8000197cc5ae2de45632ce07d9428d31ea7 else 0)) else (if j < 743 then (if j = 742 then 0x800019c8aca52c24a662cd88c8ee95306ad else 0) else (if j = 743 then 0x800019b8dfaa6da535e3d547591e7e33ea0 else 0))))) else (if j < 768 then (if j < 758 then (if j < 754 then (if j = 753 then 0x800018c128a5adc74966d50828927d3c690 else 0) else (if j < 756 then (if j = 754 then 0x800017b169a0ea5789a4ca0a48867242a8e else 0) else (if j = 756 then 0x800018256497e94701e2c70ad86a7941696 else 0))) else (if j < 761 then (if j < 760 then (if j = 758 then 0x80001984dba62a144a79c58a095a8133aa4 else 0) else (if j = 760 then 0x800018316395ab88c555d189d80a7a4228d else 0)) else (if j < 765 then (if j = 761 then 0x800018557e9d2b981d3cd188d87e6d44287 else 0) else (if j = 765 then 0x80001a725809a9882e48830ff902207f693 else 0)))) else (if j < 772 then (if j < 770 then (if j = 768 then 0x800014c59f836559d25e759368a5fb8f294 else 0) else (if j < 771 then (if j = 770 then 0x800014d9618ea419da7a729368a5f5906a2 else 0) else (if j = 771 then 0x8000134d7596e63a127a73936899f090ea7 else 0))) else (if j < 774 then (if j < 773 then (if j = 772 then 0x800015a9e45da5d9ca72789168ae078baa3 else 0) else (if j = 773 then 0x80001479c07ea3ca26687692989df29129f else 0)) else (if j < 775 then (if j = 774 then 0x800012d18d9ba52a6e6a71143899e19729a else 0) else (if j = 775 then 0x8000154da77ba5f95a67761368be008aa98 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 607 oHint uHint (607+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 607 oHint uHint (607+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 607 oHint uHint (607+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 607 oHint uHint (607+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 607 oHint uHint (607+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 607 oHint uHint (607+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 607 oHint uHint (607+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 607 oHint uHint (607+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 607 oHint uHint (607+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 607 oHint uHint (607+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 607 oHint uHint (607+k)) 160 16 := by
  decide +kernel


theorem checked : Rows 607 608 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160))))

end Row607

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
