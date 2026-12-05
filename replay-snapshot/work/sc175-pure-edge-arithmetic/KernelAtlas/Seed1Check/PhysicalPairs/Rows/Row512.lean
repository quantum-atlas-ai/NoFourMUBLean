import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row512

private def oHint (j : Nat) : Nat := (if j < 639 then (if j = 638 then 0x8eafe4a746523ff694a150f2c6c7d026d77 else 0) else (if j = 639 then 0x8eefa49f6e4bfff6b88c547226d7f624154 else 0))

private def uHint (j : Nat) : Nat := (if j < 689 then (if j < 627 then (if j < 624 then (if j = 620 then 0x8000162a8193d01a5a104ee8d89548b1a05 else 0) else (if j = 624 then 0x800015a6638e4e4c0e124be8e8611abea18 else 0)) else (if j < 629 then (if j = 627 then 0x800015c6469acddc71e04ae868990fc360d else 0) else (if j < 633 then (if j = 629 then 0x800014ee1a92cf4d7e054b285848f6cba19 else 0) else (if j = 633 then 0x8000110bc178de3a01ac44ec08cb4a8bc86 else 0)))) else (if j < 691 then (if j < 690 then (if j = 689 then 0x8000124baf7c5cfa0576442b68c7378dc9f else 0) else (if j = 690 then 0x800010db7c971daa4180426b58f7429247f else 0)) else (if j < 692 then (if j = 691 then 0x800010b7f7711cea0dbc44eb88eb3f8b093 else 0) else (if j < 696 then (if j = 692 then 0x800011cf78945a2a8d77426a88ff1e9689b else 0) else (if j = 696 then 0x8000114f93845ec9e99b472a88cf3590097 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 512 oHint uHint (512+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 512 oHint uHint (512+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 512 oHint uHint (512+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 512 oHint uHint (512+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 512 oHint uHint (512+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 512 oHint uHint (512+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 512 oHint uHint (512+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 512 oHint uHint (512+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 512 oHint uHint (512+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 512 oHint uHint (512+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 512 oHint uHint (512+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 512 oHint uHint (512+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 512 oHint uHint (512+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 512 oHint uHint (512+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 512 oHint uHint (512+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 512 oHint uHint (512+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 512 oHint uHint (512+k)) 256 15 := by
  decide +kernel


theorem checked : Rows 512 513 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256)))))

end Row512

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
