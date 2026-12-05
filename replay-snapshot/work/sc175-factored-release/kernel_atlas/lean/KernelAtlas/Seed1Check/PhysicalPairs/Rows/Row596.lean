import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row596

private def oHint (j : Nat) : Nat := (if j < 750 then (if j < 639 then (if j = 638 then 0x7db33367023f7ff8211446365652c04aa02 else 0) else (if j = 639 then 0x7b33d3231c38bff85d1748f5c63ed14adf4 else 0)) else (if j < 751 then (if j = 750 then 0x4c9e877fff1121171a0d959e680cf5f0505 else 0) else (if j = 751 then 0x57208753ff13e3f709df8d1fd80d71e5cbe else 0)))

private def uHint (j : Nat) : Nat := (if j < 627 then (if j = 624 then 0x800015ca4c8b100c0e135ba51878e9b0279 else 0) else (if j < 629 then (if j = 627 then 0x800015ea30970fac61e55b2498b0e6b366d else 0) else (if j = 629 then 0x8000151a078ed0dd760859247868c4c1275 else 0)))

private theorem pass000 :
    segment (fun k => checkPair 596 oHint uHint (596+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 596 oHint uHint (596+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 596 oHint uHint (596+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 596 oHint uHint (596+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 596 oHint uHint (596+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 596 oHint uHint (596+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 596 oHint uHint (596+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 596 oHint uHint (596+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 596 oHint uHint (596+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 596 oHint uHint (596+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 596 oHint uHint (596+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 596 oHint uHint (596+k)) 176 11 := by
  decide +kernel


theorem checked : Rows 596 597 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176))))

end Row596

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
