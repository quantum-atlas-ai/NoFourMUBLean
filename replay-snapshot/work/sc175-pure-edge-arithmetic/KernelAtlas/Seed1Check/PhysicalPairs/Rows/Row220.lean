import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row220

private def oHint (j : Nat) : Nat := (if j < 480 then (if j < 402 then (if j < 400 then (if j < 399 then (if j = 398 then 0x4cd705bcd6a6f50845c456ddcffe593758e else 0) else (if j = 399 then 0x4b976620ee9a76188da5539e4ffe6736987 else 0)) else (if j < 401 then (if j = 400 then 0x4bd65668e696b6f8f584519ecffe813217d else 0) else (if j = 401 then 0x4f15e684ff8a7898d1834f5f2ffe6d32d92 else 0))) else (if j < 478 then (if j < 477 then (if j = 402 then 0x4d560574d8a7b5189dba56de2ffe6a32989 else 0) else (if j = 477 then 0x51554620da9a371819c7525ecffe48355a7 else 0)) else (if j < 479 then (if j = 478 then 0x4e157620ca9fb5d879bb541efffe6533588 else 0) else (if j = 479 then 0x5314e560dfa2b6c851c6559e5ffe4c321ab else 0)))) else (if j < 484 then (if j < 482 then (if j < 481 then (if j = 480 then 0x5194d618d49a7798d598515edffe6b2fd9c else 0) else (if j = 481 then 0x5054e59cb4aaf52825e359de8ffe493518e else 0)) else (if j < 483 then (if j = 482 then 0x5493562ca09f77187dd1545fbffe532fd9c else 0) else (if j = 483 then 0x51943628db94f788b1ad521fcffe662f592 else 0))) else (if j < 486 then (if j < 485 then (if j = 484 then 0x575325e0d098b82845cc525fcffe432e9b7 else 0) else (if j = 485 then 0x53936550b1ab361899cf579f0ffe5f2d599 else 0)) else (if j < 710 then (if j = 486 then 0x5653655cbca67677f9f3591f0ffe30325ad else 0) else (if j = 710 then 0x355df33742e4c54a258b23390ffcba8c8f5 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 365 then (if j < 288 then (if j < 269 then (if j < 265 then (if j < 241 then (if j = 238 then 0x803ff9e98ea523a4521ca46a2a06fc3cc53 else 0) else (if j < 264 then (if j = 241 then 0x803ff690fc8530981641a72a7a630037840 else 0) else (if j = 264 then 0x80001c3aeb4bdfb5199471f7d60a137a93a else 0))) else (if j < 267 then (if j < 266 then (if j = 265 then 0x803ff47575a7f8184540a5a8ca2ef03cc65 else 0) else (if j = 266 then 0x800019d20e4d25e7b5ff83e7b8362c79955 else 0)) else (if j < 268 then (if j = 267 then 0x8000197dd45727574e287e6698923476d68 else 0) else (if j = 268 then 0x800018b9cf6d6527a6127666a8724979172 else 0)))) else (if j < 275 then (if j < 271 then (if j = 269 then 0x80001965e552e51836167ce7384e2c7bd6a else 0) else (if j < 274 then (if j = 271 then 0x800017f1946628682e45736448ae517b983 else 0) else (if j = 274 then 0x80001722368a055a42eda52329095861616 else 0))) else (if j < 286 then (if j < 277 then (if j = 275 then 0x80029606348f001b9f1fa06378bd6663222 else 0) else (if j = 277 then 0x8001078e428a001b0ee9a4a2b8f9645fe1e else 0)) else (if j < 287 then (if j = 286 then 0x800016edc28ba38872016c25885a6b7cd83 else 0) else (if j = 287 then 0x80001781887aa5189a356be4e88e587d591 else 0))))) else (if j < 356 then (if j < 292 then (if j < 289 then (if j = 288 then 0x80001779e670e4f88a0874e5b82e577f172 else 0) else (if j < 290 then (if j = 289 then 0x80001775d68260a8f5fc6fa6981e517fd80 else 0) else (if j = 290 then 0x8000196db367658879e074a6e89e3a7b571 else 0))) else (if j < 351 then (if j < 349 then (if j = 292 then 0x8000196e35aa644670ec9daa28f2a5460ed else 0) else (if j = 349 then 0x80370b0238770dfffc4bfb1a06d19185915 else 0)) else (if j < 354 then (if j = 351 then 0x80367cce05639dc97cfcffd9277d857f90b else 0) else (if j = 354 then 0x80375c35f467d8aafd16ffd8c7558c84900 else 0)))) else (if j < 361 then (if j < 358 then (if j = 356 then 0x80370d55c8659a869202ffd8b7998e820fa else 0) else (if j < 360 then (if j = 358 then 0x80377c6a0166144959b4ffd7a7559888cf6 else 0) else (if j = 360 then 0x8000190acf9190659e37b0e1fa652148641 else 0))) else (if j < 363 then (if j < 362 then (if j = 361 then 0x80001a5a7b940e054e6aaea20aad2042e4f else 0) else (if j = 362 then 0x80001916649c54657640a9e2da6d2e48640 else 0)) else (if j < 364 then (if j = 363 then 0x80001782af9256465a2aaae299fd3c4e635 else 0) else (if j = 364 then 0x80001a3241a212641681ac635ac91141a50 else 0)))))) else (if j < 471 then (if j < 376 then (if j < 368 then (if j < 366 then (if j = 365 then 0x8000193a8b9513647a7daee34a6d1645649 else 0) else (if j < 367 then (if j = 366 then 0x800018f28d8b52c69a34aaa1ca25444ba3e else 0) else (if j = 367 then 0x80001a1a5d8e54a4fe5bac22ea652847641 else 0))) else (if j < 370 then (if j < 369 then (if j = 368 then 0x80001866768e94462268aa62aa213c49642 else 0) else (if j = 369 then 0x800019e63c8ed384fe98aba33a692743e4d else 0)) else (if j < 371 then (if j = 370 then 0x80001a01eaa195e412aea8a43a8d1e42252 else 0) else (if j = 371 then 0x800018a60fa51844ee74a5e43a553047a42 else 0)))) else (if j < 387 then (if j < 377 then (if j = 376 then 0x800018aa6990d8d56243a82349fd354ea3d else 0) else (if j < 378 then (if j = 377 then 0x800019be47969783d684aa23ea511847e4d else 0) else (if j = 378 then 0x8000185255919795667fa322d9dd2c4f267 else 0))) else (if j < 395 then (if j < 389 then (if j = 387 then 0x80367711b6e99369dd2c8e95fffd6f5b18c else 0) else (if j = 389 then 0x8000192d237ed00bc2adc89c198d367e584 else 0)) else (if j < 469 then (if j = 395 then 0x800018d5278fd3ca9a87c2dba9c93c7d991 else 0) else (if j = 469 then 0x8036e765a6e79069c1668dd6cffd6d5c180 else 0))))) else (if j < 489 then (if j < 475 then (if j < 472 then (if j = 471 then 0x8036a6d1d5ebd20965468f558ffd685d58d else 0) else (if j < 474 then (if j = 472 then 0x803737315fe6526b25488c96effd805857e else 0) else (if j = 474 then 0x803796c5aeea136a6d228f55cffd705a98c else 0))) else (if j < 487 then (if j < 476 then (if j = 475 then 0x803716359ce6d57a395292959ffd6e5c57e else 0) else (if j = 476 then 0x803776e17ee5135a117691966ffd695d176 else 0)) else (if j < 488 then (if j = 487 then 0x800017d5689ba60785f5671c689693861cf else 0) else (if j = 488 then 0x800017c1b78925e756016c9c885a93875c1 else 0)))) else (if j < 496 then (if j < 493 then (if j < 490 then (if j = 489 then 0x800018cd4d8aa777d9e9659cb85a96875d6 else 0) else (if j = 490 then 0x8000167d7a90a738edf7659ea87a93891ab else 0)) else (if j < 495 then (if j = 493 then 0x80001729a279e6985e2c699e583e8e889b8 else 0) else (if j = 495 then 0x800016a57a8c69b78e2d695d58829e83db9 else 0))) else (if j < 499 then (if j < 497 then (if j = 496 then 0x80001671968f2507d24d6a1d988687859c3 else 0) else (if j = 497 then 0x80001701c574a92746426e5d68369b855b5 else 0)) else (if j < 501 then (if j = 499 then 0x800016b135896818ea3f635ed8768e869c2 else 0) else (if j = 501 then 0x800015b1837bea68f23d671f985a9a871a0 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 220 oHint uHint (220+k)) 560 3 := by
  decide +kernel


theorem checked : Rows 220 221 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)) (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))))))

end Row220

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
