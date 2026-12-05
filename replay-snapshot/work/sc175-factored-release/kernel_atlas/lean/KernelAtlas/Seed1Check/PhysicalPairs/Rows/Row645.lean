import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row645

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 766 then (if j < 671 then (if j = 670 then 0x80001b2e9c829691e6a4b4f1b465e96299d else 0) else (if j = 671 then 0x800018ca9b5b27133a81b3319481e85f9a1 else 0)) else (if j < 779 then (if j = 766 then 0x800014229548260a9640676b037e99919ff else 0) else (if j = 779 then 0x800013caaa57671aa5ec666ae38a928fe0f else 0)))

private theorem pass000 :
    segment (fun k => checkPair 645 oHint uHint (645+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 645 oHint uHint (645+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 645 oHint uHint (645+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 645 oHint uHint (645+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 645 oHint uHint (645+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 645 oHint uHint (645+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 645 oHint uHint (645+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 645 oHint uHint (645+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 645 oHint uHint (645+k)) 128 10 := by
  decide +kernel


theorem checked : Rows 645 646 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128))))

end Row645

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
