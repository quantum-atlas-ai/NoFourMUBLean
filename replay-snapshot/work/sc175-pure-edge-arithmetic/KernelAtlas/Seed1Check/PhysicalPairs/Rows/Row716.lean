import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row716

private def oHint (j : Nat) : Nat := (if j < 747 then (if j = 746 then 0x26e0e91b4b146ad0ef39d1e38006dc10779 else 0) else (if j < 748 then (if j = 747 then 0x3ade6beaa0006be21321ba635266ba25711 else 0) else (if j = 748 then 0x2fdf399b72006d114705d460f11ed515347 else 0)))

private def uHint (_ : Nat) : Nat := 0

private theorem pass000 :
    segment (fun k => checkPair 716 oHint uHint (716+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 716 oHint uHint (716+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 716 oHint uHint (716+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 716 oHint uHint (716+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 716 oHint uHint (716+k)) 64 3 := by
  decide +kernel


theorem checked : Rows 716 717 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064)))

end Row716

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
