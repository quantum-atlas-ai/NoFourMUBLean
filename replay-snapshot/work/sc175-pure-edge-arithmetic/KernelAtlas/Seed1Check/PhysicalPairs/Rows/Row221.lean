import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row221

private def oHint (j : Nat) : Nat := (if j < 482 then (if j < 402 then (if j < 399 then (if j < 398 then (if j = 285 then 0x592c9951f56e7ff438fe4f5bf606febf191 else 0) else (if j = 398 then 0x4896b604c9a3b668a5a1409c8ffe8a3e5af else 0)) else (if j < 400 then (if j = 399 then 0x46d72664e495f798f97f3c1caffe9d3eda9 else 0) else (if j < 401 then (if j = 400 then 0x47d5a6a4e492f8994958371d1ffeba3a1ab else 0) else (if j = 401 then 0x4a5556c4f886ba59295b34dd6ffea63bdbc else 0)))) else (if j < 479 then (if j < 477 then (if j = 402 then 0x4895b5c8cca436690d92405caffea23a5a7 else 0) else (if j < 478 then (if j = 477 then 0x4d54c65ccd96b8d861a6391dcffe793cdcf else 0) else (if j = 478 then 0x49d4c668c19c3778c9963addbffe9c3a5b0 else 0))) else (if j < 480 then (if j = 479 then 0x4e9485b0d09f7858a9a23ddd2ffe7f3a1cc else 0) else (if j < 481 then (if j = 480 then 0x4e140654cf983959116f36dd8ffea0375cb else 0) else (if j = 481 then 0x4c9445e8a6a876a86dc1421daffe7b3b1b4 else 0))))) else (if j < 620 then (if j < 484 then (if j < 483 then (if j = 482 then 0x519226649b9cf9189dac385eeffe8735dce else 0) else (if j = 483 then 0x4d136678d19139490184375e6ffea1371ba else 0)) else (if j < 485 then (if j = 484 then 0x53126628c295ba187da8375eeffe79365de else 0) else (if j < 486 then (if j = 485 then 0x4fd2959ca5a937a8dda83e5dfffe96339bf else 0) else (if j = 486 then 0x5212c5acaca3b84839d140de6ffe6138dd0 else 0)))) else (if j < 629 then (if j < 624 then (if j = 620 then 0x8ab1f59f69c4401a5d7e3a71708388bf95e else 0) else (if j < 627 then (if j = 624 then 0x8bb2351f41c9401b297a3c3180a38bbbd5a else 0) else (if j = 627 then 0x95f2f3db6fc800ebbd692fb30007ccaf58b else 0))) else (if j < 639 then (if j = 629 then 0x8e3363b72dd0001cd9573971902fbcba157 else 0) else (if j < 710 then (if j = 639 then 0x29dd84afc3e08bcb7807007cdf98d99dcf9 else 0) else (if j = 710 then 0x2a9ef2e76de7c3ab5138007aafa8d4a0513 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 392 then (if j < 369 then (if j < 365 then (if j < 363 then (if j < 362 then (if j = 361 then 0x80001a2a67950f457a6985a37a0d48506a9 else 0) else (if j = 362 then 0x800018d64e9e15c5aa3f80a459c55a55e98 else 0)) else (if j < 364 then (if j = 363 then 0x8000173698955796822a81e419796459e8d else 0) else (if j = 364 then 0x800019fe30a25384527e82e4ea053f4fea9 else 0))) else (if j < 367 then (if j < 366 then (if j = 365 then 0x800019067a969464a67d85a4d9c93e522a4 else 0) else (if j = 366 then 0x800018ba748e1436be338363199d6a57a92 else 0)) else (if j < 368 then (if j = 367 then 0x800019f6478f95b52a58836449b5535529b else 0) else (if j = 368 then 0x8000182e6291557646668224298d6355a99 else 0)))) else (if j < 377 then (if j < 371 then (if j < 370 then (if j = 369 then 0x800019be2c90547526948324b9b551516a6 else 0) else (if j = 370 then 0x800019d1e0a1d6d456a68125c9b94d506a6 else 0)) else (if j < 376 then (if j = 371 then 0x8000187200a619452a6f7d25c9956055697 else 0) else (if j = 376 then 0x8000187e529319e592418364b9695c59e8b else 0))) else (if j < 380 then (if j < 379 then (if j = 377 then 0x80001996369758641280852579a1415429c else 0) else (if j = 379 then 0x8000190d368193faf288a49c69796e7d5e2 else 0)) else (if j < 390 then (if j = 380 then 0x800018e57a6d984b3a49a35bf961857f1d9 else 0) else (if j = 390 then 0x80001891436499fc824ea19a69817e859dd else 0))))) else (if j < 487 then (if j < 472 then (if j < 394 then (if j < 393 then (if j = 392 then 0x8000177d5082584b0a879c5b097d7685dee else 0) else (if j = 393 then 0x8000181d606f9d4b12479c9ad99185839e7 else 0)) else (if j < 396 then (if j = 394 then 0x800018fd0a73187c4e55a55a89b56b825df else 0) else (if j = 396 then 0x8000181d727ad6ebbe45a2dac97580839db else 0))) else (if j < 475 then (if j < 474 then (if j = 472 then 0x8036f7656ae6911b593b6f164ffd865d9e5 else 0) else (if j = 474 then 0x803756f5b8ea922aa51371d53ffd755f9f4 else 0)) else (if j < 476 then (if j = 475 then 0x8036d661a7e7144a694574d4fffd72615e9 else 0) else (if j = 476 then 0x803727158ae5120a396c75160ffd6c615dc else 0)))) else (if j < 525 then (if j < 493 then (if j < 488 then (if j = 487 then 0x80001861409ee5d78dea42d9d842d390637 else 0) else (if j = 488 then 0x8000184d958c65975df449da0806d291225 else 0)) else (if j < 522 then (if j = 493 then 0x800017a97b7ba688762445dbb7ded192a1f else 0) else (if j = 522 then 0x8000163a5962e2197e1545e0c7f60e8ea9a else 0))) else (if j < 600 then (if j < 526 then (if j = 525 then 0x800015fe6c5e1fa9864942a217aa0c8d2ae else 0) else (if j = 526 then 0x8000172a2a63e29892344961981a0588e96 else 0)) else (if j < 715 then (if j = 600 then 0x8000176dea7161888a3e52e0a83def89a89 else 0) else (if j < 718 then (if j = 715 then 0x80001c94a58f55e8727c73913969bda5a74 else 0) else (if j = 718 then 0x8001affc3372da379a7b7051c9b1b7a3a72 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 221 oHint uHint (221+k)) 560 2 := by
  decide +kernel


theorem checked : Rows 221 222 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)) (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))))))

end Row221

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
