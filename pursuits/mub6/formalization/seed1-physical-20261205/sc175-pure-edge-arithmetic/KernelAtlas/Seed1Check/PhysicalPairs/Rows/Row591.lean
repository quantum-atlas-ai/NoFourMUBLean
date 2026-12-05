import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row591

private def oHint (j : Nat) : Nat := (if j < 751 then (if j = 747 then 0x5e1e3ffd1c36a0a53ab5a5d967e8dc8a2cf else 0) else (if j = 751 then 0x505eeabf6f0064059e3e961ee854a5dc586 else 0))

private def uHint (j : Nat) : Nat := (if j < 690 then (if j < 644 then (if j = 633 then 0x80001167a576ddb9e9c85b67c8b3207e8d4 else 0) else (if j < 689 then (if j = 644 then 0x800019793597ce181b258b5778bd0dd79c0 else 0) else (if j = 689 then 0x800012cb8d7a5c59e1935a6738af0b800f0 else 0))) else (if j < 692 then (if j < 691 then (if j = 690 then 0x8000114b58961d1a259d58a738df1b82cd3 else 0) else (if j = 691 then 0x80001137d6701c19e1da5ba718cf137dce8 else 0)) else (if j < 708 then (if j = 692 then 0x8000125f4f93595a699858a638eaf5864f6 else 0) else (if j = 708 then 0x8000191d51998d281b288ad718c116d09da else 0))))

private theorem pass000 :
    segment (fun k => checkPair 591 oHint uHint (591+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 591 oHint uHint (591+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 591 oHint uHint (591+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 591 oHint uHint (591+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 591 oHint uHint (591+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 591 oHint uHint (591+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 591 oHint uHint (591+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 591 oHint uHint (591+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 591 oHint uHint (591+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 591 oHint uHint (591+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 591 oHint uHint (591+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 591 oHint uHint (591+k)) 176 16 := by
  decide +kernel


theorem checked : Rows 591 592 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176))))

end Row591

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
