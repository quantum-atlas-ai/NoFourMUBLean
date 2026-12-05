import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row713

private def oHint (j : Nat) : Nat := (if j < 747 then (if j < 746 then (if j = 745 then 0x305eac320f24eb111b5bceeba02b0200718 else 0) else (if j = 746 then 0x2f61385f6519a7e23b15dde7602ecd0074d else 0)) else (if j < 748 then (if j = 747 then 0x3c1f0c5286006a02672ac269a1dabb116fd else 0) else (if j = 748 then 0x36df78ff7e07aa7266e7e5e3e132ce00725 else 0)))

private def uHint (_ : Nat) : Nat := 0

private theorem pass000 :
    segment (fun k => checkPair 713 oHint uHint (713+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 713 oHint uHint (713+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 713 oHint uHint (713+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 713 oHint uHint (713+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 713 oHint uHint (713+k)) 64 6 := by
  decide +kernel


theorem checked : Rows 713 714 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064)))

end Row713

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
