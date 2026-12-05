import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row644

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 695 then (if j < 689 then (if j < 671 then (if j = 670 then 0x80001b129e8118b2ce55afec76398b645e7 else 0) else (if j = 671 then 0x800019129c5fa693f639adec56418f629e7 else 0)) else (if j < 690 then (if j = 689 then 0x803e629a998818effd0f7e1167fc6ffca9c else 0) else (if j < 692 then (if j = 690 then 0x803f91862ea659fffd36829217e864fca94 else 0) else (if j = 692 then 0x803ff36e00ab151fe12d80d1b7c084ffa81 else 0)))) else (if j < 750 then (if j < 703 then (if j = 695 then 0x803f44b142c596bf892c869257b479ffe72 else 0) else (if j = 703 then 0x803f96c845d3979ea9968a53d79892ffe3b else 0)) else (if j < 766 then (if j = 750 then 0x802d2ffc19566148be48911bf7fd56b29d6 else 0) else (if j < 779 then (if j = 766 then 0x800014be7d51e4ea1e396b2515ba198fe47 else 0) else (if j = 779 then 0x800014629762265a2dda6a2515c6168ca58 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 644 oHint uHint (644+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 644 oHint uHint (644+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 644 oHint uHint (644+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 644 oHint uHint (644+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 644 oHint uHint (644+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 644 oHint uHint (644+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 644 oHint uHint (644+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 644 oHint uHint (644+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 644 oHint uHint (644+k)) 128 11 := by
  decide +kernel


theorem checked : Rows 644 645 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128))))

end Row644

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
