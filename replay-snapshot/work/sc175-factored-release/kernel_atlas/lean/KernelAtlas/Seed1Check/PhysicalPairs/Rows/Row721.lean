import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row721

private def oHint (j : Nat) : Nat := (if j < 765 then (if j < 764 then (if j = 763 then 0xb7efaff227005acba54bde1963399ece956 else 0) else (if j = 764 then 0xabec6ebe4f005c2b1d7cd55a23edc7b9d68 else 0)) else (if j < 772 then (if j = 765 then 0xa76dbfde0e005b6a9d9edc573431a0b9194 else 0) else (if j < 777 then (if j = 772 then 0xb1ee6f6e2a005aab4581c898a49db3cbd54 else 0) else (if j = 777 then 0xb232cffde217562be569efd6327593d356b else 0))))

private def uHint (j : Nat) : Nat := (if j < 759 then (if j < 758 then (if j = 743 then 0x803a569ec281173921d9ffd883266e3ae5f else 0) else (if j = 758 then 0x803a85de9e7ed3a95a60ffd933a2653a640 else 0)) else (if j < 762 then (if j = 759 then 0x803bd5d6df7612ea5213ffd7e3b65d3b256 else 0) else (if j = 762 then 0x803da42f376a13ecd5a6ffd8b3125e39679 else 0)))

private theorem pass000 :
    segment (fun k => checkPair 721 oHint uHint (721+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 721 oHint uHint (721+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 721 oHint uHint (721+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 721 oHint uHint (721+k)) 48 14 := by
  decide +kernel


theorem checked : Rows 721 722 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048))

end Row721

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
