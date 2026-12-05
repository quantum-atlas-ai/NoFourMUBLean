import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row228

private def oHint (j : Nat) : Nat := (if j < 480 then (if j < 402 then (if j < 400 then (if j < 399 then (if j = 398 then 0x491795b0d6a5b62871b147dbfffe8838db3 else 0) else (if j = 399 then 0x47180610eb98b758c99043dc3ffe9c38dab else 0)) else (if j < 401 then (if j = 400 then 0x4796964ce9957869216d3fdc8ffeb7339ad else 0) else (if j = 401 then 0x4a563668ff897a18f96e3d5cdffea4355bf else 0))) else (if j < 478 then (if j < 477 then (if j = 402 then 0x48d69568d8a63638d9a5479c2ffe9e349ad else 0) else (if j = 477 then 0x4d55a604da99387835b6419cfffe78375d1 else 0)) else (if j < 479 then (if j = 478 then 0x49d5c608cb9eb7289da8435cfffe98349b4 else 0) else (if j = 479 then 0x4ed5454cdea1782871b4455c6ffe7c345d2 else 0)))) else (if j < 484 then (if j < 482 then (if j < 481 then (if j = 480 then 0x4e14c5ecdc9a3928d9843edccffe9d311d2 else 0) else (if j = 481 then 0x4c953588b7a9f66841d149dccffe78361b9 else 0)) else (if j < 483 then (if j = 482 then 0x515315f4ac9eb8c871be411ddffe83301d6 else 0) else (if j = 483 then 0x4cd46610da943908d598401daffe9c311c0 else 0))) else (if j < 486 then (if j < 485 then (if j = 484 then 0x531345bcd19839c851b9405ddffe76309e4 else 0) else (if j = 485 then 0x5013752cb6aab778adbc465d1ffe902e1ca else 0)) else (if j < 627 then (if j = 486 then 0x5253b544bfa577f80de048dd5ffe5f341d6 else 0) else (if j < 710 then (if j = 627 then 0x94f0c43b3ac4448bad614e70a0076eab1a5 else 0) else (if j = 710 then 0x2d1e72df66e9040ae94f087a4ffcca97112 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 368 then (if j < 290 then (if j < 269 then (if j < 266 then (if j < 265 then (if j = 238 then 0x803ffa0594ae2354120198a8c94335364ad else 0) else (if j = 265 then 0x803ff48d74b03828311f99e7698f26358ba else 0)) else (if j < 267 then (if j = 266 then 0x800019060256a557de1674a4d78262799b8 else 0) else (if j < 268 then (if j = 267 then 0x800018b5c95fe6b7863d6e6387da6d77dcc else 0) else (if j = 268 then 0x800017e5c376a467ee2866a387ba7f7b5d4 else 0)))) else (if j < 287 then (if j < 271 then (if j = 269 then 0x80001899d75da4586a2d6ce43792647cdce else 0) else (if j < 286 then (if j = 271 then 0x80001729896fe7a86a5962e117f2897dde6 else 0) else (if j = 286 then 0x80001619b694e2b8be175d22279e9f805e2 else 0))) else (if j < 288 then (if j = 287 then 0x800016b57c846448e2495be1b7d28f809f0 else 0) else (if j < 289 then (if j = 288 then 0x800016a5d87b2448c21e65e2977a8c815d2 else 0) else (if j = 289 then 0x800016a5c68d1fe93613606367628682ddf else 0))))) else (if j < 362 then (if j < 356 then (if j < 354 then (if j = 290 then 0x80001889a6726478b9fb64e3c7e2717d5d3 else 0) else (if j = 354 then 0x80385c4dfb6a16db98f6ffd7e6cd8b7e14b else 0)) else (if j < 360 then (if j = 356 then 0x8037ed99c966d8e68609ffd817158e7a943 else 0) else (if j < 361 then (if j = 360 then 0x800018eec6915085be41a12159cd3e4aa8a else 0) else (if j = 361 then 0x80001a4273934e356e719ee15a093f45e99 else 0)))) else (if j < 365 then (if j < 363 then (if j = 362 then 0x800018fe5b9b94859a489a2219c14e4be89 else 0) else (if j < 364 then (if j = 363 then 0x8000176ea592566672339b61f9655950a7d else 0) else (if j = 364 then 0x80001a1a3aa0526446889c629a093445a9b else 0))) else (if j < 366 then (if j = 365 then 0x8000192683949364a2849f22a9c13548295 else 0) else (if j < 367 then (if j = 366 then 0x800018de838b9306ae3c9ba139955f4e282 else 0) else (if j = 367 then 0x80001a0a538dd4b522619c6239b1494ae8c else 0)))))) else (if j < 490 then (if j < 377 then (if j < 370 then (if j < 369 then (if j = 368 then 0x800018566e8ed456366e9b620981584c28b else 0) else (if j = 369 then 0x800019d6378ed3851e9c9c2299b14647299 else 0)) else (if j < 371 then (if j = 370 then 0x800019f1e99fd5d446b0996379c53f4629c else 0) else (if j < 376 then (if j = 371 then 0x8000189a0aa398351a7996637995524ba8c else 0) else (if j = 376 then 0x8000189e5e9098d5864a99a2d969515127d else 0)))) else (if j < 487 then (if j < 378 then (if j = 377 then 0x800019ae3f9597640a899ba379ad364ae90 else 0) else (if j < 474 then (if j = 378 then 0x8000184e4e915775828398a329953d5028a else 0) else (if j = 474 then 0x8036b6d1b9e9d2fa89187e543ffd8e595d3 else 0))) else (if j < 488 then (if j = 487 then 0x80001881539b260715fa5e5717ceb98a643 else 0) else (if j < 489 then (if j = 488 then 0x80001871a388e5b6ee0364974796b88b234 else 0) else (if j = 489 then 0x800019713789e79779eb5cd76786bd8c64a else 0))))) else (if j < 501 then (if j < 496 then (if j < 493 then (if j = 490 then 0x8000172d648fa74891f85cd977aabb8c621 else 0) else (if j < 495 then (if j = 493 then 0x800017d58c78e688022e6159076ab58c62f else 0) else (if j = 495 then 0x8000175d628be9c71e306117f7b2c587a32 else 0))) else (if j < 497 then (if j = 496 then 0x80001725828e64f75a53619837b6ae8923b else 0) else (if j < 499 then (if j = 497 then 0x800017b5ad746906e64466981762c088e2d else 0) else (if j = 499 then 0x8000175d1c87e84886435a596792b78aa3d else 0)))) else (if j < 778 then (if j < 766 then (if j = 501 then 0x800016696a7a6a98963f5e9a477ec38a21a else 0) else (if j < 767 then (if j = 766 then 0x800018557354e527270f882d66d2714fd9f else 0) else (if j = 767 then 0x800017d97960a8067ef5896cf6d6794c9a7 else 0))) else (if j < 780 then (if j = 778 then 0x8000182d5d512746275c86ee96b67f495a4 else 0) else (if j < 781 then (if j = 780 then 0x80001789526769b5b32c85ade6ba8746db5 else 0) else (if j = 781 then 0x800018a559612486f2fb892d26ce6d4f9a8 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 228 oHint uHint (228+k)) 544 11 := by
  decide +kernel


theorem checked : Rows 228 229 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256))))) (append_segment (append_segment (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400)))) (append_segment (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)) (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))))))

end Row228

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
