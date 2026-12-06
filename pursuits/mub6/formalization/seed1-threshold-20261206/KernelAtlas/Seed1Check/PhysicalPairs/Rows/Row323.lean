import KernelAtlas.Seed1Check.PhysicalPairs.CachedBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row323

private def oHint (j : Nat) : Nat := (if j < 374 then (if j < 356 then (if j < 353 then (if j < 352 then (if j = 351 then 0xc3a53c11607f4b8ee931ae1687ccc1ffd39 else 0) else (if j = 352 then 0xbe645b1d74854c5ffceea596a7f0f5f5943 else 0)) else (if j < 354 then (if j = 353 then 0xc5a75c05597a4f7f60f0b11697a8b9ffd3b else 0) else (if j < 355 then (if j = 354 then 0xc3665ba5677e8eff90e4ae5667d4cdffd29 else 0) else (if j = 355 then 0xc4675bb1647b939ffc8baf9627b0defad31 else 0)))) else (if j < 359 then (if j < 357 then (if j = 356 then 0xc8a83bfd5a7950bffcbab9d547a8c0fcd30 else 0) else (if j < 358 then (if j = 357 then 0xc6e8abfd6778128ffc94b5d417c0f7f7d26 else 0) else (if j = 358 then 0xc3e84bed6e774fef68e3af54f7f0e0ffd20 else 0))) else (if j < 372 then (if j = 359 then 0xc2698be54b7414eec8eeb317d794cbffd0d else 0) else (if j < 373 then (if j = 372 then 0xcc2b2c453972525ffccac3d56780abfed1d else 0) else (if j = 373 then 0xcbabcc713970d4fffc9bc315973ce0fecf3 else 0))))) else (if j < 450 then (if j < 441 then (if j < 375 then (if j = 374 then 0xc56acc1d5571522f50eab71527d4d3ffd11 else 0) else (if j = 375 then 0xc8aa7c055774116ffcc4c25347c4e8f1929 else 0)) else (if j < 442 then (if j = 441 then 0xc5e9ac0d4f74d48f60bcb856478ce2ffcfb else 0) else (if j < 449 then (if j = 442 then 0xc56aac6d5f7154ff20acb5d557751cffcdb else 0) else (if j = 449 then 0xc92e0c512c6bd53ffcc0d194a71d1aea8e3 else 0)))) else (if j < 453 then (if j < 451 then (if j = 450 then 0xcaab6c614c71d25ffcb2c21377a4f4ff0e9 else 0) else (if j < 452 then (if j = 451 then 0xca2dfcb92d6a161f90bac795f71109ffcb5 else 0) else (if j = 452 then 0xcb2bcc293471535ffccacad4d770cff550b else 0))) else (if j < 454 then (if j = 453 then 0xca6e2c49266b946ffcd6cad51770d3f6cfd else 0) else (if j < 455 then (if j = 454 then 0xca2d1c6d486ed23ffcc1c7d227ad16f40ed else 0) else (if j = 455 then 0xcbf00d01286593effcc7d293a72137fc488 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 479 then (if j < 406 then (if j < 401 then (if j < 399 then (if j = 398 then 0x803ccffd775f56a829a2f4976636d7664af else 0) else (if j < 400 then (if j = 399 then 0x803ceffddd3eda685d75f4163656d55d4e1 else 0) else (if j = 400 then 0x803ccffde13a5ec80155f456b652cf5c4e4 else 0))) else (if j < 403 then (if j = 401 then 0x803c7ffe0a281d38d95aee16668edc594ef else 0) else (if j < 404 then (if j = 403 then 0x800018ca4b477387e92e95a4c5a230caca3 else 0) else (if j = 404 then 0x80001996734c31d788f299a5b55249c6092 else 0)))) else (if j < 440 then (if j < 409 then (if j = 406 then 0x80001a167f5b2c3744f79a66056a4cb98b1 else 0) else (if j < 410 then (if j = 409 then 0x8000199e4b4b2f3811269964b59e33c30b1 else 0) else (if j = 410 then 0x80001a46794fedd7b8e69d25954a48be8a6 else 0))) else (if j < 477 then (if j < 459 then (if j = 440 then 0x803523a976aed4ab1ad46023c7aab3e9001 else 0) else (if j = 459 then 0x800017f26868aa94be267ca595daed7417f else 0)) else (if j < 478 then (if j = 477 then 0x803c5ffd69545698b9bbecd8167ad1668b5 else 0) else (if j = 478 then 0x803c3ffd894c5a1801aff197966ad5630ba else 0))))) else (if j < 486 then (if j < 482 then (if j < 480 then (if j = 479 then 0x803b9ffd8354151901a7ed57d67af1640a1 else 0) else (if j < 481 then (if j = 480 then 0x803bdffd8d4a9bd8b969edd82666db62cbb else 0) else (if j = 481 then 0x803c1ffd326854f7fde9f098766ae16a886 else 0))) else (if j < 483 then (if j = 482 then 0x803b5ffd2c5a18b86dd1e9d9368eda69497 else 0) else (if j < 484 then (if j = 483 then 0x803b6ffdcf30dab8a9a5ec1726aeea5c4c9 else 0) else (if j = 484 then 0x803afffd794915f91dc8e6d866b6ea640aa else 0)))) else (if j < 577 then (if j < 569 then (if j = 486 then 0x803b5ffd3b641188b1fbe958b69eed69c88 else 0) else (if j < 575 then (if j = 569 then 0x800017c25f9b955a794a78e7593554e2085 else 0) else (if j = 575 then 0x80001b89a764ed74c9e1b0d74672716a609 else 0))) else (if j < 631 then (if j < 582 then (if j = 577 then 0x80001b759656aae63dfdb297a65e7469603 else 0) else (if j = 582 then 0x80001bbd765e25260258b458164e7c6cde0 else 0)) else (if j < 697 then (if j = 631 then 0x8037c9dd7174e0ebe9306a9c089e64ffc05 else 0) else (if j = 697 then 0x800015cb28526356c62f9e5cb6e689342ab else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 0 16 := by
  exact cached_segment 323 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 16 16 := by
  exact cached_segment 323 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 32 16 := by
  exact cached_segment 323 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 48 16 := by
  exact cached_segment 323 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 64 16 := by
  exact cached_segment 323 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 80 16 := by
  exact cached_segment 323 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 96 16 := by
  exact cached_segment 323 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 112 16 := by
  exact cached_segment 323 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 128 16 := by
  exact cached_segment 323 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 144 16 := by
  exact cached_segment 323 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 160 16 := by
  exact cached_segment 323 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 176 16 := by
  exact cached_segment 323 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 192 16 := by
  exact cached_segment 323 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 208 16 := by
  exact cached_segment 323 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 224 16 := by
  exact cached_segment 323 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 240 16 := by
  exact cached_segment 323 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 256 16 := by
  exact cached_segment 323 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 272 16 := by
  exact cached_segment 323 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 288 16 := by
  exact cached_segment 323 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 304 16 := by
  exact cached_segment 323 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 320 16 := by
  exact cached_segment 323 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 336 16 := by
  exact cached_segment 323 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 352 16 := by
  exact cached_segment 323 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 368 16 := by
  exact cached_segment 323 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 384 16 := by
  exact cached_segment 323 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 400 16 := by
  exact cached_segment 323 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 416 16 := by
  exact cached_segment 323 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 432 16 := by
  exact cached_segment 323 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 323 oHint uHint (323+k)) 448 12 := by
  exact cached_segment 323 oHint uHint 448 12 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 323 324 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208)))) (append_segment (append_segment (append_segment pass224 (append_segment pass240 pass256)) (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320))) (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)) (append_segment (append_segment pass400 pass416) (append_segment pass432 pass448)))))

end Row323

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
