import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row384

private def oHint (j : Nat) : Nat := (if j < 613 then (if j < 610 then (if j < 609 then (if j = 608 then 0x64f0da5c9c54a53ffd34d61e5794f0a9d41 else 0) else (if j = 609 then 0x61ef0a647f5f238ffd41d5de37511fa2546 else 0)) else (if j < 611 then (if j = 610 then 0x6531bac8c158227ffd11db5d17b4d8b2130 else 0) else (if j < 612 then (if j = 611 then 0x62709a9cad5c625ffd22da1c877d04ad933 else 0) else (if j = 612 then 0x5fb1bb248d5a641ffd0cd9dcb744f9b5129 else 0)))) else (if j < 616 then (if j < 614 then (if j = 613 then 0x60b2dbecc05e608ffccedfdd1740c9ba128 else 0) else (if j < 615 then (if j = 614 then 0x5e319ba4c4661efffcd6e15ba728f1b6926 else 0) else (if j = 615 then 0x60b0eb10db65df1ffce2e11c6764f1ac935 else 0))) else (if j < 617 then (if j = 616 then 0x60305adcaa61230ffcf8db9e072500a654a else 0) else (if j < 618 then (if j = 617 then 0x60704a78a55d224ffd31de5de790f9a4137 else 0) else (if j = 618 then 0x50350cd0b67896bffcd0f85ce6d0abbf0f0 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 428 then (if j < 409 then (if j < 406 then (if j < 404 then (if j = 403 then 0x80001766728fa8c5b17a7323385e8180d68 else 0) else (if j < 405 then (if j = 404 then 0x8000180eb390e8b54d1e6f23d84a8784561 else 0) else (if j = 405 then 0x800017da849924f569757363587e7e8255b else 0))) else (if j < 407 then (if j = 406 then 0x800018d6b0a0e5145d29736328868d8394b else 0) else (if j < 408 then (if j = 407 then 0x8000180e6da1a724a56d762268a2937e152 else 0) else (if j = 408 then 0x800017da3aa324a4d9c77a6218b28a7c551 else 0)))) else (if j < 413 then (if j < 410 then (if j = 409 then 0x8000187e589124e5e97b7762c86e7f7e965 else 0) else (if j < 411 then (if j = 410 then 0x8000190a9e9264b5991d72239872778455f else 0) else (if j = 411 then 0x8000190e50a26165058e7b2218aa847dd50 else 0))) else (if j < 415 then (if j < 414 then (if j = 413 then 0x8000189e38b160545dc77c2198f28a7c942 else 0) else (if j = 414 then 0x800017fa349c64c5e997766288ca757d564 else 0)) else (if j < 427 then (if j = 415 then 0x800018aa6b9f65e569326fa399125a8455e else 0) else (if j = 427 then 0x8000198d77b557c57a67a25c34970b3de7e else 0))))) else (if j < 439 then (if j < 435 then (if j < 431 then (if j = 428 then 0x800018d1b2b55784b690a05cb44b113e28a else 0) else (if j < 434 then (if j = 431 then 0x8000188d74b419e54e999ddd547f0e3c287 else 0) else (if j = 434 then 0x800019a541bb1685b682a2dbf4970f3b286 else 0))) else (if j < 437 then (if j < 436 then (if j = 435 then 0x800019412ab318a682819fdc64e7043ca7e else 0) else (if j = 436 then 0x800018d96fd0544406bfa31c64172937291 else 0)) else (if j < 438 then (if j = 437 then 0x800018cd74c3d285de98a31ba4931c3ae7e else 0) else (if j = 438 then 0x8000195917d7d314d2b8a4dbe45b2b33e8a else 0)))) else (if j < 594 then (if j < 452 then (if j = 439 then 0x800018854ec85614e6c3a01cc44b2036e95 else 0) else (if j < 453 then (if j = 452 then 0x8000174e2b5d7366b9aa8aa3649f2839e62 else 0) else (if j = 453 then 0x8000169a376174c62dca87a3c44f3e37e6e else 0))) else (if j < 710 then (if j < 672 then (if j = 594 then 0x800017028b96985b210e8ee2e83da85fe57 else 0) else (if j = 672 then 0x803ff5ce0bb5d35a1201c51b94573b6b133 else 0)) else (if j < 745 then (if j = 710 then 0x803ff5eec6b086762f0d8c2c7326fc625b3 else 0) else (if j = 745 then 0x8009bffc016e6215e6b29c9905a2726da57 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 384 oHint uHint (384+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 384 oHint uHint (384+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 384 oHint uHint (384+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 384 oHint uHint (384+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 384 oHint uHint (384+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 384 oHint uHint (384+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 384 oHint uHint (384+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 384 oHint uHint (384+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 384 oHint uHint (384+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 384 oHint uHint (384+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 384 oHint uHint (384+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 384 oHint uHint (384+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 384 oHint uHint (384+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 384 oHint uHint (384+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 384 oHint uHint (384+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 384 oHint uHint (384+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 384 oHint uHint (384+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 384 oHint uHint (384+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 384 oHint uHint (384+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 384 oHint uHint (384+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 384 oHint uHint (384+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 384 oHint uHint (384+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 384 oHint uHint (384+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 384 oHint uHint (384+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 384 oHint uHint (384+k)) 384 15 := by
  decide +kernel


theorem checked : Rows 384 385 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)))))

end Row384

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
