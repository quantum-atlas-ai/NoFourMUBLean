import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row701

private def oHint (j : Nat) : Nat := (if j < 717 then (if j < 715 then (if j < 714 then (if j = 713 then 0xc71d2af6f80df1e196b0f18816becf00739 else 0) else (if j = 714 then 0xb0dc996365006fa4e227e0c5591a9a1d2d7 else 0)) else (if j < 716 then (if j = 715 then 0xc81e599adb1aed82e6e0ec0b361ec90074a else 0) else (if j = 716 then 0xc61d2ada671cb072d6d2e60bf682df00726 else 0))) else (if j < 719 then (if j < 718 then (if j = 717 then 0xcbe1aa92e8186e51ead2e70e656ebe00760 else 0) else (if j = 718 then 0xbfe0695351006c4422a5e04cd6ca970df30 else 0)) else (if j < 723 then (if j = 719 then 0xcb24959fc92a25f40adbef0d850a9200794 else 0) else (if j = 723 then 0xc62457ffe7006a83c697e54e06068707b64 else 0))))

private def uHint (_ : Nat) : Nat := 0

private theorem pass000 :
    segment (fun k => checkPair 701 oHint uHint (701+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 701 oHint uHint (701+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 701 oHint uHint (701+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 701 oHint uHint (701+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 701 oHint uHint (701+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 701 oHint uHint (701+k)) 80 2 := by
  decide +kernel


theorem checked : Rows 701 702 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080)))

end Row701

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
