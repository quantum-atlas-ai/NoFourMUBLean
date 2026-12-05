import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row356

private def oHint (j : Nat) : Nat := (if j < 419 then (if j < 407 then (if j < 404 then (if j = 403 then 0xc916f20acc487ff7e58b4ab52666be46e15 else 0) else (if j < 405 then (if j = 404 then 0xc9d7623ebf4dfff7a18946b6366aaf42635 else 0) else (if j = 405 then 0xc898f21ada4efff79d714cf6763ecb461f9 else 0))) else (if j < 417 then (if j < 416 then (if j = 407 then 0xca17f232df4e7ff78d6d4875460af04c1ed else 0) else (if j = 416 then 0x3067db8d3570d02f714ac115d7d929ffc82 else 0)) else (if j < 418 then (if j = 417 then 0x37a6db795b764e8f253eb4d5b7e54affc92 else 0) else (if j = 418 then 0x40a4fb59607a8e5d7da0a8d7580d42ffca6 else 0)))) else (if j < 587 then (if j < 584 then (if j < 512 then (if j = 419 then 0x3be5ab51467a117e6951af5847b53effc97 else 0) else (if j = 512 then 0x98b401bf0eb3001a2f220a790ae8e4cd977 else 0)) else (if j < 585 then (if j = 584 then 0x8b2c338285b6c01c02b6366d59fd96b3d73 else 0) else (if j = 585 then 0x7fb36006dcd4042d762c1031fc0956d1507 else 0))) else (if j < 589 then (if j < 588 then (if j = 587 then 0x8fab451e52a9c018c78535ee4999a2bdd4d else 0) else (if j = 588 then 0x97f0d312c7ae401983521a751a5d1dc6d7d else 0)) else (if j < 593 then (if j = 589 then 0x79743006e9d58fddc54c0fb06cb93bc4d40 else 0) else (if j = 593 then 0xa031e376d3a780173bda1237aa20fdcb991 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 488 then (if j < 423 then (if j < 386 then (if j < 385 then (if j = 384 then 0x800018863542b4d3626c5ea7c5c7b498881 else 0) else (if j = 385 then 0x800018be454f3063ba4e662765df6b948bb else 0)) else (if j < 397 then (if j = 386 then 0x800017f64f4aefe4666460e7f5f78597c9a else 0) else (if j = 397 then 0x800419c286542eb7450186a785ba7ae1401 else 0))) else (if j < 430 then (if j < 425 then (if j = 423 then 0x803fffce8a2b9f97491fef18c5973c78c28 else 0) else (if j = 425 then 0x803fdfee4f282068291de7da35cf3981001 else 0)) else (if j < 434 then (if j = 430 then 0x803b4f39bb47de983573da1c8607118cc01 else 0) else (if j < 466 then (if j = 434 then 0x80396ee173565b184dc6d35d3636fc93c01 else 0) else (if j = 466 then 0x8000180a515430e3327560a7c5cb8099ca6 else 0))))) else (if j < 623 then (if j < 619 then (if j < 497 then (if j = 488 then 0x80370673ff669744c627633b266643a6c48 else 0) else (if j = 497 then 0x8035e6a3ff6398648a266479e69e3ead434 else 0)) else (if j < 621 then (if j = 619 then 0x8000195a7955af2421eb776a957df4985c4 else 0) else (if j = 621 then 0x800019a26b622d9441c47b699585f7955cb else 0))) else (if j < 672 then (if j < 671 then (if j = 623 then 0x8000187a3a4e7344b21570ea05b5dca65bc else 0) else (if j = 671 then 0x800018da074cfb76f919951805174c7bdb0 else 0)) else (if j < 674 then (if j = 672 then 0x800132ffff40225861fe816466cb1692ca3 else 0) else (if j < 779 then (if j = 674 then 0x80001253e060a2d7c1e8826316c72c8f4ab else 0) else (if j = 779 then 0x800016a992816177c2bb64dab9623da7d8b else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 356 oHint uHint (356+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 356 oHint uHint (356+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 356 oHint uHint (356+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 356 oHint uHint (356+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 356 oHint uHint (356+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 356 oHint uHint (356+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 356 oHint uHint (356+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 356 oHint uHint (356+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 356 oHint uHint (356+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 356 oHint uHint (356+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 356 oHint uHint (356+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 356 oHint uHint (356+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 356 oHint uHint (356+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 356 oHint uHint (356+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 356 oHint uHint (356+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 356 oHint uHint (356+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 356 oHint uHint (356+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 356 oHint uHint (356+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 356 oHint uHint (356+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 356 oHint uHint (356+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 356 oHint uHint (356+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 356 oHint uHint (356+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 356 oHint uHint (356+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 356 oHint uHint (356+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 356 oHint uHint (356+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 356 oHint uHint (356+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 356 oHint uHint (356+k)) 416 11 := by
  decide +kernel


theorem checked : Rows 356 357 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)))) (append_segment (append_segment (append_segment pass208 (append_segment pass224 pass240)) (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304))) (append_segment (append_segment pass320 (append_segment pass336 pass352)) (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)))))

end Row356

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
