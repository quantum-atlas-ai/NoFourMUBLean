import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row227

private def oHint (j : Nat) : Nat := (if j < 480 then (if j < 402 then (if j < 400 then (if j < 399 then (if j = 398 then 0x48d755f8b8a7746891ca5460bffe433a570 else 0) else (if j = 399 then 0x4797b660d09ab578d9a951213ffe5039d6a else 0)) else (if j < 401 then (if j = 400 then 0x485666a8ce96767939844ea1affe6635567 else 0) else (if j = 401 then 0x4b5606c4e88a782909854be20ffe5036d7b else 0))) else (if j < 478 then (if j < 477 then (if j = 402 then 0x495625b8bda8b458e1bc54211ffe553556d else 0) else (if j = 477 then 0x4d15764cbe9a36b85dce4ee1dffe2e3998b else 0)) else (if j < 479 then (if j = 478 then 0x49d5765cb0a03568bdbd50a20ffe4d3696f else 0) else (if j = 479 then 0x4ed515a0c4a2f64885cb52a15ffe343618e else 0)))) else (if j < 484 then (if j < 482 then (if j < 481 then (if j = 480 then 0x4e14c654bf9a7729059b4da1bffe5033987 else 0) else (if j = 481 then 0x4c14c5d09aab74c865e556619ffe3338573 else 0)) else (if j < 483 then (if j = 482 then 0x5092e6548f9f36f8a1d24f62cffe3833989 else 0) else (if j = 483 then 0x4dd40668c495b728d9ad4e22dffe4b3297d else 0))) else (if j < 486 then (if j < 485 then (if j = 484 then 0x53131610b99937f869cf4e22effe273319d else 0) else (if j = 485 then 0x4f93158c9babf5b8c5d053a20ffe4730582 else 0)) else (if j < 710 then (if j = 486 then 0x5193458ca4a6f66829f455622ffe1736991 else 0) else (if j = 710 then 0x315ee31360e505ea5d5f213caffc85914e3 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 382 then (if j < 367 then (if j < 362 then (if j < 356 then (if j < 306 then (if j = 278 then 0x8000166a3e7ec8d9fb1c9b68a840e86e653 else 0) else (if j = 306 then 0x8039bd2572745ec79d9effe59589028592c else 0)) else (if j < 357 then (if j = 356 then 0x80378db1ac665845da57ffdca7712783529 else 0) else (if j < 361 then (if j = 357 then 0x80389d51c6738b36cab7ffdd67192e8811a else 0) else (if j = 361 then 0x80001a1676974fc4be7aa5666afcb643284 else 0)))) else (if j < 364 then (if j < 363 then (if j = 362 then 0x8000193a5e9c9474f25ea1672ab8c548674 else 0) else (if j = 363 then 0x8000182a8f9555d59e4ca226aa50d54da6d else 0)) else (if j < 365 then (if j = 364 then 0x80001a0a4ea112d3d28ca3e7db08a442284 else 0) else (if j < 366 then (if j = 365 then 0x800019767e9893641a87a5e7aab4a845a82 else 0) else (if j = 366 then 0x800019067e90d375de4fa1e5aa74e34b271 else 0))))) else (if j < 376 then (if j < 369 then (if j < 368 then (if j = 367 then 0x800019e25e9414948a6ea3e73aacbe47677 else 0) else (if j = 368 then 0x800018c26d93d4557271a1a6da6cd548e79 else 0)) else (if j < 370 then (if j = 369 then 0x800019c64c9553b48293a327baacbc43a83 else 0) else (if j < 371 then (if j = 370 then 0x800019de18a1d553d2a2a168aac4b342285 else 0) else (if j = 371 then 0x800018fa26a2d7248a7d9e68aa94c647675 else 0)))) else (if j < 379 then (if j < 377 then (if j = 376 then 0x800018f260951784e65ca0e70a40d54e26f else 0) else (if j < 378 then (if j = 377 then 0x800019be519a1653ae89a2e7ea8cb447e80 else 0) else (if j = 378 then 0x800018d25c961644e67a9de57a10ea4e28d else 0))) else (if j < 380 then (if j = 379 then 0x8000194d2980125b269bc5df7974dc7f5b7 else 0) else (if j < 381 then (if j = 380 then 0x800019315e7095bb6a65c45f6950f8801a8 else 0) else (if j = 381 then 0x8000191d6c7ed66a4261c1e00970fc7c5ac else 0)))))) else (if j < 469 then (if j < 392 then (if j < 389 then (if j < 383 then (if j = 382 then 0x800018dd677d963b2646c31eb97900805a5 else 0) else (if j = 383 then 0x800018b19a7319eac225be9f19511c805a1 else 0)) else (if j < 390 then (if j = 389 then 0x80001939207f10bb9aaac45f0958d3849bf else 0) else (if j < 391 then (if j = 390 then 0x80001935366a96dc5a58c31e3964ed875aa else 0) else (if j = 391 then 0x800018ad7380d51a8a71bedf994cfc811b5 else 0)))) else (if j < 395 then (if j < 393 then (if j = 392 then 0x8000187d4282550b2e80bd1e8970e5879bf else 0) else (if j < 394 then (if j = 393 then 0x800018cd4c73994b4e50bd9ea980f784db3 else 0) else (if j = 394 then 0x800019590775160c3669c41d9990e7855b3 else 0))) else (if j < 396 then (if j = 395 then 0x800018d9248ad3eaca90bf1e3990e5835c5 else 0) else (if j < 441 then (if j = 396 then 0x800018ad5b7b14dbb65cc21e195cf9859ad else 0) else (if j = 441 then 0x8038fd81806c4d46b6f2ffdd97352c8591c else 0))))) else (if j < 476 then (if j < 472 then (if j < 471 then (if j = 469 then 0x8036b765ade5d129816a829a8ffd27609a4 else 0) else (if j = 471 then 0x803666fdd1ea12b9314b84196ffd2261db1 else 0)) else (if j < 474 then (if j = 472 then 0x8036c73573e4d2faa15281da7ffd3c5c9a3 else 0) else (if j < 475 then (if j = 474 then 0x803736e5b3e693fa0d3284597ffd2b5f1b0 else 0) else (if j = 475 then 0x8036a689a0e595a9e15187195ffd2760da5 else 0)))) else (if j < 493 then (if j < 487 then (if j = 476 then 0x8037270d8be353b9cd72865a0ffd266199b else 0) else (if j < 489 then (if j = 487 then 0x800017c16690e5d7d216649e68f647845f3 else 0) else (if j = 489 then 0x80001849568826e7ee0e635ea8be4a855fb else 0))) else (if j < 495 then (if j = 493 then 0x8000171d8f7e663862366760089e4386ddf else 0) else (if j < 499 then (if j = 495 then 0x800016fd6d87a7f7f638671f38e650825e0 else 0) else (if j = 499 then 0x800016d14786e798be4160e088d243855e9 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 227 oHint uHint (227+k)) 544 12 := by
  decide +kernel


theorem checked : Rows 227 228 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256))))) (append_segment (append_segment (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400)))) (append_segment (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)) (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))))))

end Row227

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
