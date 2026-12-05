import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row706

private def oHint (j : Nat) : Nat := (if j < 717 then (if j < 715 then (if j < 714 then (if j = 713 then 0xc59e3b0f130c6e41aac8f5d083febb00762 else 0) else (if j = 714 then 0xac9e38b3a9006b557a2df306277e761bf0f else 0)) else (if j < 716 then (if j = 715 then 0xc65eb986f51c2a2306f0ee12f39ec10076c else 0) else (if j = 716 then 0xc4ddcade7f1cad42eee6e8d463e6d300746 else 0))) else (if j < 719 then (if j < 718 then (if j = 717 then 0xcb6239ff2018eb1236dcec94d31eaa0078b else 0) else (if j = 718 then 0xbf2108cb880069046eb0ebcfe4ee860b365 else 0)) else (if j < 723 then (if j = 719 then 0xcb252553e22ee2443af0f0d3c2be86007c7 else 0) else (if j = 723 then 0xbee476ebff112614a68ce910f4aa6410f7b else 0))))

private def uHint (_ : Nat) : Nat := 0

private theorem pass000 :
    segment (fun k => checkPair 706 oHint uHint (706+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 706 oHint uHint (706+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 706 oHint uHint (706+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 706 oHint uHint (706+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 706 oHint uHint (706+k)) 64 13 := by
  decide +kernel


theorem checked : Rows 706 707 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064)))

end Row706

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
