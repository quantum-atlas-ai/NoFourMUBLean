import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row685

private def oHint (j : Nat) : Nat := (if j < 747 then (if j < 706 then (if j = 701 then 0x3b59fe60b7666fd00717a7e113770c2a6de else 0) else (if j = 706 then 0x3d5a3e51533aafe0072ca9a1c38ae12a2f2 else 0)) else (if j < 748 then (if j = 747 then 0x3f1b2b4eb7006df252ffb3def40abe24707 else 0) else (if j = 748 then 0x355bb9ab5c006f616aeac6dd730ed017b33 else 0)))

private def uHint (j : Nat) : Nat := (if j = 710 then 0x800017aa1f750f484313a66d8151fb83a31 else 0)

private theorem pass000 :
    segment (fun k => checkPair 685 oHint uHint (685+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 685 oHint uHint (685+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 685 oHint uHint (685+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 685 oHint uHint (685+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 685 oHint uHint (685+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 685 oHint uHint (685+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 685 oHint uHint (685+k)) 96 2 := by
  decide +kernel


theorem checked : Rows 685 686 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096)))

end Row685

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
