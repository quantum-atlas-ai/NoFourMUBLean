import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row373

private def oHint (j : Nat) : Nat := (if j < 418 then (if j < 407 then (if j < 404 then (if j = 403 then 0xc6528192a43ebff909b0373906865a66602 else 0) else (if j < 405 then (if j = 404 then 0xc71311d29c43bff8b9aa32fa26924e63216 else 0) else (if j = 405 then 0xc794717ab945fff8ad9b3a7a664e6360dfa else 0))) else (if j < 416 then (if j = 407 then 0xc81341aab2463ff89d9b3638c61e8f695e3 else 0) else (if j < 417 then (if j = 416 then 0x2b2cfc7d4361125f611acd54a6f17effc47 else 0) else (if j = 417 then 0x33ab4c55696a501ed120be14371da4ffc5a else 0)))) else (if j < 585 then (if j < 419 then (if j = 418 then 0x3ce7dbe560750e5d5198aed5578d96ffc79 else 0) else (if j < 584 then (if j = 419 then 0x3829ac1d516e929e3136b7d716f999ffc5b else 0) else (if j = 584 then 0x7cae832e56d0c01c168d28299b2a46b80dc else 0))) else (if j < 587 then (if j = 585 then 0x6af5c0068ff4474d0de1042bdd526dd242c else 0) else (if j < 724 then (if j = 587 then 0x866ba5162cb9c0193b5033aa3a1e28b5512 else 0) else (if j = 724 then 0x69ee551f49471ac862a1775a2927ff6f07d else 0)))))

private def uHint (j : Nat) : Nat := (if j < 670 then (if j < 619 then (if j < 510 then (if j = 425 then 0x803fdff69a1be177c101ffd3266e9231dd5 else 0) else (if j = 510 then 0x800015c12f7d9f8f8d994f66a686f4829b7 else 0)) else (if j < 623 then (if j = 619 then 0x800019427054ef6471e67527f60db98d63c else 0) else (if j = 623 then 0x8000185e324e333502156f671641a89a235 else 0))) else (if j < 681 then (if j < 671 then (if j = 670 then 0x80001a19d46bab875d699715d5d69e632aa else 0) else (if j = 671 then 0x800018d5df48fa676d489753b59adb5aac2 else 0)) else (if j < 682 then (if j = 681 then 0x8000149ead8d6366661c951ae752693eec8 else 0) else (if j = 682 then 0x800012d6d29562674a1d91dbd782683debd else 0))))

private theorem pass000 :
    segment (fun k => checkPair 373 oHint uHint (373+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 373 oHint uHint (373+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 373 oHint uHint (373+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 373 oHint uHint (373+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 373 oHint uHint (373+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 373 oHint uHint (373+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 373 oHint uHint (373+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 373 oHint uHint (373+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 373 oHint uHint (373+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 373 oHint uHint (373+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 373 oHint uHint (373+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 373 oHint uHint (373+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 373 oHint uHint (373+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 373 oHint uHint (373+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 373 oHint uHint (373+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 373 oHint uHint (373+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 373 oHint uHint (373+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 373 oHint uHint (373+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 373 oHint uHint (373+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 373 oHint uHint (373+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 373 oHint uHint (373+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 373 oHint uHint (373+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 373 oHint uHint (373+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 373 oHint uHint (373+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 373 oHint uHint (373+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 373 oHint uHint (373+k)) 400 10 := by
  decide +kernel


theorem checked : Rows 373 374 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment pass256 (append_segment pass272 pass288))) (append_segment (append_segment pass304 (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)))))

end Row373

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
