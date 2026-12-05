import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row595

private def oHint (j : Nat) : Nat := (if j < 750 then (if j = 749 then 0x4b5eca4f650063a6623a909ce88d0bf40e9 else 0) else (if j < 751 then (if j = 750 then 0x51deb653ff24e11759f7891f68992cedcd6 else 0) else (if j = 751 then 0x5be0c62fff26a3d755cd83a11865b0de49b else 0)))

private def uHint (j : Nat) : Nat := (if j < 629 then (if j < 625 then (if j = 624 then 0x800015823488cf9cea1655a3289080cfa95 else 0) else (if j < 627 then (if j = 625 then 0x800014f1fd8493bd163457a2786c83d2e90 else 0) else (if j = 627 then 0x800015aa14968efd49e554e2b8d07ed1e8a else 0))) else (if j < 644 then (if j = 629 then 0x800014c9ec8e102e620d51a2b89059e128d else 0) else (if j < 708 then (if j = 644 then 0x800019b12fa10c77b72d981279210dc4a12 else 0) else (if j = 708 then 0x800019594aa1cb67bb34961279211dc1a15 else 0))))

private theorem pass000 :
    segment (fun k => checkPair 595 oHint uHint (595+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 595 oHint uHint (595+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 595 oHint uHint (595+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 595 oHint uHint (595+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 595 oHint uHint (595+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 595 oHint uHint (595+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 595 oHint uHint (595+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 595 oHint uHint (595+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 595 oHint uHint (595+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 595 oHint uHint (595+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 595 oHint uHint (595+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 595 oHint uHint (595+k)) 176 12 := by
  decide +kernel


theorem checked : Rows 595 596 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176))))

end Row595

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
