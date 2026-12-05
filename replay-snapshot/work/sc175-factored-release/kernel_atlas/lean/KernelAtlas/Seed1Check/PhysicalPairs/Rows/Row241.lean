import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row241

private def oHint (j : Nat) : Nat := (if j < 430 then (if j < 429 then (if j = 425 then 0x49730c349b48a55ffcf1ad8d199254b58ea else 0) else (if j = 429 then 0x4d345c644a4ca6cffd109dcdda5a79b20d4 else 0)) else (if j < 432 then (if j = 430 then 0x4c735c88015c65bffd21a150f9fa6dab0d4 else 0) else (if j < 435 then (if j = 432 then 0x5d72eb48016d29ae715284141b168498d01 else 0) else (if j = 435 then 0x62af0b08017b272d4d9683183a827090d1e else 0))))

private def uHint (j : Nat) : Nat := (if j < 444 then (if j < 366 then (if j < 356 then (if j < 306 then (if j < 285 then (if j < 284 then (if j = 283 then 0x803bee119671f4b5089cffd746d51e77dd8 else 0) else (if j = 284 then 0x803d0ead9b7bb894802effd746c907771f4 else 0)) else (if j < 291 then (if j = 285 then 0x803e0e597d86b773e86effda06a90f725dc else 0) else (if j = 291 then 0x803c9e3976787534e899ffd8f6ad1d749d4 else 0))) else (if j < 349 then (if j < 331 then (if j = 306 then 0x800dc6721f90401c8ee86ba135d9f3882bb else 0) else (if j = 331 then 0x803f5e019d654b04937effdab7417b6e950 else 0)) else (if j < 352 then (if j = 349 then 0x8029c5ca47918eaffd19459898328e98268 else 0) else (if j < 353 then (if j = 352 then 0x802ab576448bd4effce249578852759ce69 else 0) else (if j = 353 then 0x8034a54a2d8a50dffd4d3157a7e2b9a6a76 else 0))))) else (if j < 361 then (if j < 358 then (if j < 357 then (if j = 356 then 0x803bd59a2084c8bffdde2a5b075ed3b2e32 else 0) else (if j = 357 then 0x803815862c81cc5ffda83c1a87469fb362b else 0)) else (if j < 359 then (if j = 358 then 0x8035b56635844d9ffd883d98e7e2a2aaa39 else 0) else (if j < 360 then (if j = 359 then 0x803de4a9f889c88ffe31295ca746d6b5614 else 0) else (if j = 360 then 0x803ff679b4821a4d1dbb3de026fe0cc1a35 else 0)))) else (if j < 363 then (if j < 362 then (if j = 361 then 0x803ff79d6483d88ca1f74063571612b960c else 0) else (if j = 362 then 0x803ff69d6789dc8cadd8416356de00b9e26 else 0)) else (if j < 364 then (if j = 363 then 0x803ff571b1839e0d35b83fa026e1f7c3a41 else 0) else (if j < 365 then (if j = 364 then 0x803ff79d23889b9c5a0547e606be07b31fd else 0) else (if j = 365 then 0x803ff6cd647fdc8cb5f5456386ca05bae0f else 0)))))) else (if j < 375 then (if j < 370 then (if j < 368 then (if j < 367 then (if j = 366 then 0x803ff6719982daecddda3a61474e03bf62e else 0) else (if j = 367 then 0x803ff6e15884db5c8e053ba4b759fbb661c else 0)) else (if j < 369 then (if j = 368 then 0x803ff6696a801d0cd1f8422286f600be617 else 0) else (if j = 369 then 0x803ff765257f9c0c6e2a44a5e71601b59f3 else 0))) else (if j < 372 then (if j < 371 then (if j = 370 then 0x803ff7acd6879ddc2a394ca8d6d1f7ae5dc else 0) else (if j = 371 then 0x803ff695118c5fac6e0549e646a5f1b420a else 0)) else (if j < 373 then (if j = 372 then 0x803ff586097a88fe8a7a2d1ee702ccb75f3 else 0) else (if j < 374 then (if j = 373 then 0x803d44e6197e4b1ffe03311d26d2acbf20f else 0) else (if j = 374 then 0x803ff5061e7e871fb24b2f9c272ed6b7600 else 0))))) else (if j < 412 then (if j < 377 then (if j < 376 then (if j = 375 then 0x803ff5e23d7246df1e4e325d56e6c0bd9f2 else 0) else (if j = 376 then 0x803ff5d970851e8cc5eb41241731e5ba220 else 0)) else (if j < 378 then (if j = 377 then 0x803ff6d52b845dfc521c47a7270dedb25f6 else 0) else (if j < 409 then (if j = 378 then 0x803ff67d39801edc961450a69711e2b8dca else 0) else (if j = 409 then 0x800018d1577c193b5a1991967945918da3d else 0)))) else (if j < 441 then (if j < 414 then (if j = 412 then 0x800019294c85941b42439855d9216891251 else 0) else (if j = 414 then 0x800018cd4883591b5a0f915659917e90235 else 0)) else (if j < 442 then (if j = 441 then 0x803b35321d8449fffde8315ba742b2b861e else 0) else (if j < 443 then (if j = 442 then 0x8039052628800e8ffda73f1a671688b9a2b else 0) else (if j = 443 then 0x8000196d328e64a66e4b62d2687e947beaa else 0))))))) else (if j < 556 then (if j < 454 then (if j < 449 then (if j < 446 then (if j < 445 then (if j = 444 then 0x80001989408de466623f5e92f8ba8c7d6a6 else 0) else (if j = 445 then 0x800019b5459023a5e251629258828b7b6b6 else 0)) else (if j < 447 then (if j = 446 then 0x80001935278ca606ae465bd368b6887d6af else 0) else (if j = 447 then 0x8000192d518ba3f6be3e6213988a877e69a else 0))) else (if j < 451 then (if j < 450 then (if j = 449 then 0x803ff51a3f6b4c1fa621315dc6828eccdfc else 0) else (if j = 450 then 0x803e35863c77085ffe02335b970eaac0a0b else 0)) else (if j < 452 then (if j = 451 then 0x803e14ae22784cdffe05345ce6b293c6209 else 0) else (if j < 453 then (if j = 452 then 0x803ff5aa2a70499efe542d9e7706afc11ee else 0) else (if j = 453 then 0x803ff4ea22710bee8680361fc6cea2bfdd7 else 0))))) else (if j < 504 then (if j < 457 then (if j < 455 then (if j = 454 then 0x803ff576506cc8cf663b391ce6a69fc59ee else 0) else (if j = 455 then 0x803ff516486a4bbfce1a371c868a84cddfd else 0)) else (if j < 461 then (if j = 457 then 0x800019694b8ce4062a546112c8c2867b6ab else 0) else (if j < 503 then (if j = 461 then 0x8037a705f3ec12e8d93a63d69ffd8c631f1 else 0) else (if j = 503 then 0x80001921198b6686ba5160d2d87e8e7bab2 else 0)))) else (if j < 506 then (if j < 505 then (if j = 504 then 0x800018d93d89a596fe465fd40886827eaa1 else 0) else (if j = 505 then 0x800018f52b89e5f6de515f1338c6897c2a5 else 0)) else (if j < 541 then (if j = 506 then 0x800019553d8d64663e5a661258828c7a2ac else 0) else (if j < 542 then (if j = 541 then 0x8000172e0059a2e81a9d52e2e6ae21856a2 else 0) else (if j = 542 then 0x80001765fd5ce397c68e576326762a84297 else 0)))))) else (if j < 657 then (if j < 581 then (if j < 559 then (if j < 557 then (if j = 556 then 0x800016f60757a32832a24fe366ca2a85a96 else 0) else (if j = 557 then 0x800016fe0b5962287a92516466a61686a9c else 0)) else (if j < 576 then (if j = 559 then 0x8000165e085ca308ca8f50a3f6f21386e93 else 0) else (if j = 576 then 0x8000160df29adf7d24de771658e25f8bdfa else 0))) else (if j < 649 then (if j < 647 then (if j = 581 then 0x80001642029e9d6de4a4739528de6c8b212 else 0) else (if j = 647 then 0x80001582029f5ebdccc273d4491a698ce0d else 0)) else (if j < 654 then (if j = 649 then 0x8000156216a0189fb49b6c13290a778be38 else 0) else (if j < 655 then (if j = 654 then 0x800015d5f89fde3ea4866e14790a838a615 else 0) else (if j = 655 then 0x800305862a9d15affca66753b8d27c89a56 else 0))))) else (if j < 778 then (if j < 750 then (if j < 719 then (if j = 657 then 0x800365be1ea5d71ffc6a62d318de948a254 else 0) else (if j = 719 then 0x803f4962c574e1c3d5fa0068a8b68e69314 else 0)) else (if j < 766 then (if j = 750 then 0x80062ffcfc43da381a4e4f146ae5f694280 else 0) else (if j < 767 then (if j = 766 then 0x8037f6dd255c217667ff561268f1d972f9f else 0) else (if j = 767 then 0x8038063d345fe2e63bff575348a9cb733aa else 0)))) else (if j < 780 then (if j < 779 then (if j = 778 then 0x8038d6914057a1b687ff581398c9c273ba2 else 0) else (if j = 779 then 0x8038165d2366a24613ff555198bde0723b7 else 0)) else (if j < 781 then (if j = 780 then 0x8039b5e5366062e687ff58d3f86db8733bb else 0) else (if j < 782 then (if j = 781 then 0x8037f6c5195f6046cbff5853b881d172ba6 else 0) else (if j = 782 then 0x803896310d662186d7ff59542829c6727bc else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 241 oHint uHint (241+k)) 528 14 := by
  decide +kernel


theorem checked : Rows 241 242 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256))))) (append_segment (append_segment (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384))) (append_segment (append_segment (append_segment pass400 pass416) (append_segment pass432 pass448)) (append_segment (append_segment pass464 pass480) (append_segment pass496 (append_segment pass512 pass528))))))

end Row241

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
