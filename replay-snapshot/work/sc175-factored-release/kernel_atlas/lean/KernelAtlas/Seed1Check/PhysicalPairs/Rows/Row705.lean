import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row705

private def oHint (j : Nat) : Nat := (if j < 717 then (if j < 714 then (if j = 713 then 0xcf1b2c2ed706b46006dee1503436d809b6d else 0) else (if j = 714 then 0xb15c0a4733006fc44e42cf0da72a8a2b6ec else 0)) else (if j < 718 then (if j = 717 then 0xda9fcb9ad80bb2400f0fdfd482ced5007af else 0) else (if j < 723 then (if j = 718 then 0xc21eda1721006da362bfd053850e961b343 else 0) else (if j = 723 then 0xc863189fbd006bc312b2d494e4427f16379 else 0))))

private def uHint (_ : Nat) : Nat := 0

private theorem pass000 :
    segment (fun k => checkPair 705 oHint uHint (705+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 705 oHint uHint (705+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 705 oHint uHint (705+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 705 oHint uHint (705+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 705 oHint uHint (705+k)) 64 14 := by
  decide +kernel


theorem checked : Rows 705 706 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064)))

end Row705

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
