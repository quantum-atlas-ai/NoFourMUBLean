import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row719

private def oHint (j : Nat) : Nat := (if j < 749 then (if j < 747 then (if j = 746 then 0x202749176d0067610b9783f5b1a6451c383 else 0) else (if j < 748 then (if j = 747 then 0x3aa51d26440066924776653693fe0c3f309 else 0) else (if j = 748 then 0x31a58a8f020067f1bb6e7bb40336233072e else 0))) else (if j < 750 then (if j = 749 then 0x3a23d5c7ff14256422e39aa993d2372bb2b else 0) else (if j < 751 then (if j = 750 then 0x4a61d39bff3de305da80a42494c246362dd else 0) else (if j = 751 then 0x4da0f43bff302545aa76a8e205464935ed2 else 0))))

private def uHint (j : Nat) : Nat := (if j = 762 then 0x800617da705a60bb4554ffc5d54e704eab0 else 0)

private theorem pass000 :
    segment (fun k => checkPair 719 oHint uHint (719+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 719 oHint uHint (719+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 719 oHint uHint (719+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 719 oHint uHint (719+k)) 48 16 := by
  decide +kernel


theorem checked : Rows 719 720 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048))

end Row719

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
