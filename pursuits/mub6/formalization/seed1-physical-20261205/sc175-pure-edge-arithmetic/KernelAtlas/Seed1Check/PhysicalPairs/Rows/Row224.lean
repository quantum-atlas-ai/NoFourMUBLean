import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row224

private def oHint (j : Nat) : Nat := (if j < 480 then (if j < 402 then (if j < 400 then (if j < 399 then (if j = 398 then 0x45d645d4b3adb55869bc401e6ffe894098a else 0) else (if j = 399 then 0x4396a640cb9e36e8d1953a9e9ffea140d82 else 0)) else (if j < 401 then (if j = 400 then 0x43d4f688c799f8a9296a361edffec03c183 else 0) else (if j = 401 then 0x46d486ace08bfa690d6b325f5ffeac3d998 else 0))) else (if j < 478 then (if j < 477 then (if j = 402 then 0x45951588b4ae3578ddad3fde7ffea33c581 else 0) else (if j = 477 then 0x4a942630b69fb80829c038dfbffe743f9ab else 0)) else (if j < 479 then (if j = 478 then 0x4694263ca4a5f6c895af3adf9ffe993cd89 else 0) else (if j = 479 then 0x4c53c570bda8b7786dbd3d1f0ffe7a3c5ab else 0)))) else (if j < 484 then (if j < 482 then (if j < 481 then (if j = 480 then 0x4b52f61cb7a03948d585349f4ffea138dad else 0) else (if j = 481 then 0x49d3a5ac91b2f5982dde431f8ffe713dd8f else 0)) else (if j < 483 then (if j = 482 then 0x4f51162485a678c84dc63820cffe7d381b1 else 0) else (if j = 483 then 0x49d28648b798f8f8d99c36a04ffe9f39595 else 0))) else (if j < 486 then (if j < 485 then (if j = 484 then 0x509185e8ad9eb98841c23720cffe6f391be else 0) else (if j = 485 then 0x4d91954c8eb3b70899c53e9fbffe8d35da0 else 0)) else (if j < 710 then (if j = 486 then 0x501215649dadb747f1ec41e04ffe533bdae else 0) else (if j = 710 then 0x275d225f7eed841b153d007f8fcca09f4f2 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 472 then (if j < 354 then (if j < 278 then (if j < 269 then (if j < 267 then (if j < 266 then (if j = 264 then 0x80001cb2ae4aa0a5519b78b2e4d60f8dd75 else 0) else (if j = 266 then 0x8000196a044fa46822167fa487a1fb889b4 else 0)) else (if j < 268 then (if j = 267 then 0x8000191dc958e5d7ca3d78a357f205875c9 else 0) else (if j = 268 then 0x80001849c5702378262870a2f7da1e89dd3 else 0))) else (if j < 274 then (if j < 271 then (if j = 269 then 0x800018fdd955e388aa2e7763e7b1ff8bdca else 0) else (if j = 271 then 0x800017958a6826b8ae5a6c20b816278c9e6 else 0)) else (if j < 277 then (if j = 274 then 0x8000167a5d83410acf309b654810ba7be8e else 0) else (if j = 277 then 0x8004b71e5883401b130b9724380cf47a67e else 0)))) else (if j < 288 then (if j < 286 then (if j < 280 then (if j = 278 then 0x80001602467b87fa373c9925c7e8c37ca8f else 0) else (if j = 280 then 0x80001662378e835ae30498641844de77e8e else 0)) else (if j < 287 then (if j = 286 then 0x80001679b98f21c8f216662137ce458dde6 else 0) else (if j = 287 then 0x8000171d7e7d23591a4b64e117fa358e5ef else 0))) else (if j < 290 then (if j < 289 then (if j = 288 then 0x80001709dc73e358fa1f6fa1e7a62d8e9d3 else 0) else (if j = 289 then 0x80001705ca85df19661569e297922b901e0 else 0)) else (if j < 309 then (if j = 290 then 0x800018f5a86ae3b8edfb6ea35802138b9d0 else 0) else (if j = 309 then 0x80001632587ec23a9b5496e597f4c57aa9f else 0))))) else (if j < 366 then (if j < 361 then (if j < 358 then (if j < 356 then (if j = 354 then 0x8038abda076c17ec8cb2ffd7a748f19117d else 0) else (if j = 356 then 0x80380d4dca685986f9eeffd8778cfa8c96c else 0)) else (if j < 360 then (if j = 358 then 0x8038cc161268536a956effd68750fe94d74 else 0) else (if j = 360 then 0x800018ded89490a55e3f9f21da24ae5cebc else 0))) else (if j < 363 then (if j < 362 then (if j = 361 then 0x80001a5281960e250e719d61da54af592c7 else 0) else (if j = 362 then 0x800019026b9e94a536469a226a10be5e2b8 else 0)) else (if j < 365 then (if j = 363 then 0x80001742b995968622309aa239bcce622ae else 0) else (if j = 365 then 0x8000192a9397d38426869ea33a189f5aac4 else 0)))) else (if j < 371 then (if j < 368 then (if j < 367 then (if j = 366 then 0x800018d2928dd30672379a2169e0de5f6b0 else 0) else (if j = 367 then 0x80001a22609094d4b2609be2aa04b95d6bb else 0)) else (if j < 369 then (if j = 368 then 0x800018427e915465e66f9a6249d4cd5deba else 0) else (if j = 369 then 0x800019e643911394b29f9be2fa04b459ec7 else 0))) else (if j < 377 then (if j < 376 then (if j = 371 then 0x800018a21aa65844a67b9823b9e4be5dab9 else 0) else (if j = 376 then 0x8000189e6d9359051a4a99e339b8cf606a8 else 0)) else (if j < 378 then (if j = 377 then 0x800019c24e989783828b9c6419f8ad5b2b9 else 0) else (if j = 378 then 0x800018425c93d7951a8798e3e9c8e3596a6 else 0)))))) else (if j < 677 then (if j < 495 then (if j < 489 then (if j < 487 then (if j < 474 then (if j = 472 then 0x8036972d7ae8529ab14473583ffd4d655cf else 0) else (if j = 474 then 0x8036f6bdc5ebd3aa052076173ffd3c675dd else 0)) else (if j < 488 then (if j = 487 then 0x800018a5569c23d73a0163d50832499866d else 0) else (if j = 488 then 0x80001891a68a639712096a5557fe4998e5c else 0))) else (if j < 492 then (if j < 490 then (if j = 489 then 0x80001999378ae567a1f362d527ea4d9aa75 else 0) else (if j = 490 then 0x8000174d67906528b9ff6357580e4d9aa46 else 0)) else (if j < 493 then (if j = 492 then 0x800019cd6a7a662666366a1417ba4b98681 else 0) else (if j = 493 then 0x800017fd8c7a24582e3567d6e7d2449aa56 else 0)))) else (if j < 501 then (if j < 497 then (if j < 496 then (if j = 495 then 0x80001781668d279742356755d8165096a5a else 0) else (if j = 496 then 0x8000174d848f62b77e596796281e3c97e62 else 0)) else (if j < 499 then (if j = 497 then 0x800017d9b075e6d70e496d55f7ce4b97a55 else 0) else (if j = 499 then 0x800017891e88e608b24960d727fa449a264 else 0))) else (if j < 672 then (if j < 502 then (if j = 501 then 0x8000168d6d7b6868c644661807e2509963f else 0) else (if j = 502 then 0x800017f15b75e7276e7a68d637be4297a6f else 0)) else (if j < 676 then (if j = 672 then 0x80001715fe72980a6e4b8f92e84186a8a62 else 0) else (if j = 676 then 0x80001739b886956a865b8c9108917dab675 else 0))))) else (if j < 687 then (if j < 683 then (if j < 680 then (if j < 679 then (if j = 677 then 0x800019bd6982d6a95a568710991182a7a7c else 0) else (if j = 679 then 0x80001a09368158e9a2458691191973aa678 else 0)) else (if j < 682 then (if j = 680 then 0x80001d0caf8397386271800ed9b175a968f else 0) else (if j = 682 then 0x800018096d9297ba0640879188d179aaa76 else 0))) else (if j < 685 then (if j < 684 then (if j = 683 then 0x800019195294958972598510391582a8e83 else 0) else (if j = 684 then 0x80001ff017761b87d26a7b8f3a056aa9e8e else 0)) else (if j < 686 then (if j = 685 then 0x80001ab4d99116b98662828f395d6ead68d else 0) else (if j = 686 then 0x80001a84ed9818e8fa428050d96976a8e82 else 0)))) else (if j < 716 then (if j < 714 then (if j < 713 then (if j = 687 then 0x8000189d1f9f559a025983cfa91d73ada8b else 0) else (if j = 713 then 0x80005ffc427b9a16fe7279cf1a2174a7292 else 0)) else (if j < 715 then (if j = 714 then 0x800a5ffc74629f671e4b78d449c19a9be61 else 0) else (if j = 715 then 0x80001d3c689215089a877bcd59e170ad6a2 else 0))) else (if j < 718 then (if j < 717 then (if j = 716 then 0x80001dd83a8c5818aa707d4e09f566ade93 else 0) else (if j = 717 then 0x80001e044d8a5a482a5a7a8f99f96ba9e90 else 0)) else (if j < 719 then (if j = 718 then 0x80046ffc20761a37b67a770ff9f57fa728e else 0) else (if j < 723 then (if j = 719 then 0x80001dcc569055b85e80774dda3182a8e98 else 0) else (if j = 723 then 0x8005cffc546a9d378e4f765229fd86a227a else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 224 oHint uHint (224+k)) 544 15 := by
  decide +kernel


theorem checked : Rows 224 225 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256))))) (append_segment (append_segment (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400)))) (append_segment (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)) (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))))))

end Row224

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
