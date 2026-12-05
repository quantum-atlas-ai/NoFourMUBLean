import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row451

private def oHint (j : Nat) : Nat := (if j < 587 then (if j = 584 then 0x7370c2e23ee4801c425e20669bbaa2b4cb9 else 0) else (if j < 724 then (if j = 587 then 0x812c450a19c500196f2c3267ea4a67af50b else 0) else (if j = 724 then 0x62f0a3c39d4cd90866a771d959f3ff5e4b1 else 0)))

private def uHint (j : Nat) : Nat := (if j < 623 then (if j < 519 then (if j = 510 then 0x8000161140811e9f458650e6b6aab675e19 else 0) else (if j < 619 then (if j = 519 then 0x80001bf5955ae0749ad5ae9796ae0a66282 else 0) else (if j = 619 then 0x800019366b54300489e472a7b609888f275 else 0))) else (if j < 670 then (if j = 623 then 0x8000184e2b4d73b51e166d26b63d7d9ba6a else 0) else (if j < 671 then (if j = 670 then 0x80001a1dcf6b2b176972955515e274632e5 else 0) else (if j = 671 then 0x800018e9da4879877d539592e5a6a05b30d else 0))))

private theorem pass000 :
    segment (fun k => checkPair 451 oHint uHint (451+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 451 oHint uHint (451+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 451 oHint uHint (451+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 451 oHint uHint (451+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 451 oHint uHint (451+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 451 oHint uHint (451+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 451 oHint uHint (451+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 451 oHint uHint (451+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 451 oHint uHint (451+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 451 oHint uHint (451+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 451 oHint uHint (451+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 451 oHint uHint (451+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 451 oHint uHint (451+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 451 oHint uHint (451+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 451 oHint uHint (451+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 451 oHint uHint (451+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 451 oHint uHint (451+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 451 oHint uHint (451+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 451 oHint uHint (451+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 451 oHint uHint (451+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 451 oHint uHint (451+k)) 320 12 := by
  decide +kernel


theorem checked : Rows 451 452 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320)))))

end Row451

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
