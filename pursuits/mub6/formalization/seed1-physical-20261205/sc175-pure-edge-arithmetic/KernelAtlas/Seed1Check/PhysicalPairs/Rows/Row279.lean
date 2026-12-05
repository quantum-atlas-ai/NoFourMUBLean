import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row279

private def oHint (j : Nat) : Nat := (if j < 588 then (if j < 513 then (if j < 464 then (if j < 460 then (if j < 459 then (if j = 458 then 0x76b4252c71a217fffe3574c9cea61a7f5d5 else 0) else (if j = 459 then 0x7e337548b1a0570ffe067c086eaa3f7b9b5 else 0)) else (if j < 461 then (if j = 460 then 0x7bf41518929d98affe228187cec64c719bd else 0) else (if j < 463 then (if j = 461 then 0x75b4257c5da4d8dffe1d79494efe2c759c8 else 0) else (if j = 463 then 0x7c7395b897a2d5effe0b7d084eda60725ab else 0)))) else (if j < 509 then (if j < 465 then (if j = 464 then 0x79f3c4c8939d588ffe387f08fe8237759ca else 0) else (if j < 508 then (if j = 465 then 0x77b3c53c75a0179ffe3b8048eeae596b5c3 else 0) else (if j = 508 then 0x7c73f588879dd77ffe247b086e9a4376dcc else 0))) else (if j < 510 then (if j = 509 then 0x77f4051c669a993ffe4e7e495e563c705e4 else 0) else (if j < 511 then (if j = 510 then 0x6f77c6b850b2556ffdde78055fc20071617 else 0) else (if j = 511 then 0xca2d2cbd8d69cb5ffce6ba93a69c8eff9a5 else 0))))) else (if j < 518 then (if j < 515 then (if j < 514 then (if j = 513 then 0xcc2ccc9991628def9cf8be946698afffd68 else 0) else (if j = 514 then 0xd3ae6ce1845c8e5ffceccad3b65cd2ff134 else 0)) else (if j < 516 then (if j = 515 then 0xd0ef4ccd725f8d2ffd0ad092e694a9f6d64 else 0) else (if j < 517 then (if j = 516 then 0xc8aeace16f60ceceed2cbf9436e46fffd94 else 0) else (if j = 517 then 0xcdaf1ccd6d644e5ffce7cd14664074fc58e else 0)))) else (if j < 585 then (if j < 519 then (if j = 518 then 0xcdf03d4964674c5fe0edc7d2c6705bffdba else 0) else (if j < 584 then (if j = 519 then 0xd12f6c7d6f5bcefffd13d8538684edea130 else 0) else (if j = 584 then 0xb6a91b21b17a8c3ffcd6a2d696ece0ea1c8 else 0))) else (if j < 586 then (if j = 585 then 0xc0aa9bd9ac6a900f58dba95676c0b4ffd90 else 0) else (if j < 587 then (if j = 586 then 0xc32b9c3d95704bbfece0b21556ac85ffdb2 else 0) else (if j = 587 then 0xb4290b499b8206bffd1aa256e6f0d4e69dc else 0)))))) else (if j < 633 then (if j < 593 then (if j < 590 then (if j < 589 then (if j = 588 then 0xbf6ceca577738b2f6902ae94370856ffde7 else 0) else (if j = 589 then 0xc5eb1c31a967921f58b5b1167658caffd75 else 0)) else (if j < 591 then (if j = 590 then 0xc5ec3c3d916a115f88beb957062896ffd8a else 0) else (if j < 592 then (if j = 591 then 0xc56decb9726c8e5f78e8bb95167c5cffdc3 else 0) else (if j = 592 then 0xc0eacc39ab6694ee30d1aa986624b0ffd96 else 0)))) else (if j < 596 then (if j < 594 then (if j = 593 then 0xbf6c7c9987770e1f60b9abd5068c69ffdf1 else 0) else (if j < 595 then (if j = 594 then 0xc26c0c41946012de311fb117a69ca4ffd76 else 0) else (if j = 595 then 0xc8ac6c55916252ff20d7bd177618b5ffd5b else 0))) else (if j < 597 then (if j = 596 then 0xcdae1ca986640f7ffcc7c455460ca5fe977 else 0) else (if j < 598 then (if j = 597 then 0xc6eebc9d775e926e9d19bc56d6688dffd79 else 0) else (if j = 598 then 0xcf6f5cc57154914f292eca55e684c0ffd19 else 0))))) else (if j < 642 then (if j < 636 then (if j < 634 then (if j = 633 then 0x50e3f70c7ee358a87e986c140b08b2633ff else 0) else (if j = 634 then 0x4ee21690ace9d69806ae6b143b24916a3ff else 0)) else (if j < 637 then (if j = 636 then 0x3f0e51a4e9c2d4f8f3ff34559f29c06e6a8 else 0) else (if j < 641 then (if j = 637 then 0x414ea1dcefbb5588efff32d6df45dc70271 else 0) else (if j = 641 then 0x40cc6124cbbf97797fff34d6cf51d973e5d else 0)))) else (if j < 707 then (if j < 643 then (if j = 642 then 0x42cc31d4cfba96594fff2dd6eefdc87868a else 0) else (if j < 644 then (if j = 643 then 0x430c3194cab797897fff2f580f59ee7763a else 0) else (if j = 644 then 0x458c223cd2b2169947ff29184ef9e17b264 else 0))) else (if j < 708 then (if j = 707 then 0x44cb305503c058e8f7ff3614bf75ad79a84 else 0) else (if j < 709 then (if j = 708 then 0x494910e8ebb658996bff2a16afb5f180a27 else 0) else (if j = 709 then 0x4748e004e4bcdac98bfe33d61f7dc67f647 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 535 then (if j < 367 then (if j < 360 then (if j < 296 then (if j < 294 then (if j = 293 then 0x80001b4154686636264eb018270a8057a1d else 0) else (if j < 295 then (if j = 294 then 0x80001b71956c6b348a06ae97d716645ba33 else 0) else (if j = 295 then 0x80001b81766c6f753daead1767165f5da40 else 0))) else (if j < 332 then (if j < 303 then (if j = 296 then 0x80001b39b37330d4498faa57272e585ee4b else 0) else (if j = 303 then 0x80001ba18755e9b59a38b197a6e27a56e33 else 0)) else (if j < 345 then (if j = 332 then 0x80001af59e672ae665bfad1807265e5ee2b else 0) else (if j = 345 then 0x8000165a979f160a814c6ba639c138b3577 else 0)))) else (if j < 363 then (if j < 361 then (if j = 360 then 0x803ff7773751596be509889198e15575358 else 0) else (if j < 362 then (if j = 361 then 0x803ff87aee48d91b595e8211f8cd6a6d37b else 0) else (if j = 362 then 0x803ff71add5cdefb5917839338b13877372 else 0))) else (if j < 365 then (if j < 364 then (if j = 363 then 0x803ff59f17561eec95098c92b8f92975b5a else 0) else (if j = 364 then 0x803ff80e9f5cddca696a8112e8cd4678369 else 0)) else (if j < 366 then (if j = 365 then 0x803ff79ac64f9c4b597289d1b9313f78348 else 0) else (if j = 366 then 0x803ff7630740dcdc552e84d2b8d5556a782 else 0))))) else (if j < 378 then (if j < 370 then (if j < 368 then (if j = 367 then 0x803ff91ea83f9f3b35478052291d4578366 else 0) else (if j < 369 then (if j = 368 then 0x803ff682c8451dac5d878a9299153f6b770 else 0) else (if j = 369 then 0x803ff85e743b9e0b81be8492593d4b6e36b else 0))) else (if j < 376 then (if j < 371 then (if j = 370 then 0x803ff8061e53a1aa95cc8053c919327536d else 0) else (if j = 371 then 0x803ff6725e64a30b197484d448e1147a36a else 0)) else (if j < 377 then (if j = 376 then 0x803ff792a24c62bbad278652c9290f80f54 else 0) else (if j = 377 then 0x803ff88e674c21aaa17c8392894d1e81f49 else 0)))) else (if j < 477 then (if j < 474 then (if j < 440 then (if j = 378 then 0x803ff656654be29bc5b38a930918fd7e361 else 0) else (if j = 440 then 0x80001789149f9fea91e96cdf79be6bbbc8f else 0)) else (if j < 475 then (if j = 474 then 0x8000163e3892145b59d5562698e9489b651 else 0) else (if j = 475 then 0x8000157a338796eb5a0d57a6a89d3c9c264 else 0))) else (if j < 531 then (if j < 482 then (if j = 477 then 0x803d7ffd03899427f9a0f8575621f42f26e else 0) else (if j = 482 then 0x803d4ffcb88d97a7a5b8f7988629e82ae79 else 0)) else (if j < 533 then (if j = 531 then 0x803b71f208dcaa88ad3a9059bd0bc700522 else 0) else (if j = 533 then 0x803a8211b3dc6b28a97f905a1ccfc60052a else 0)))))) else (if j < 567 then (if j < 553 then (if j < 544 then (if j < 536 then (if j = 535 then 0x803da3a9a5e52947497a8a590dc3b20052a else 0) else (if j < 539 then (if j = 536 then 0x803f81595af2eee809968f595d5bc100518 else 0) else (if j = 539 then 0x803916e944ffe1b53d9766997ed1e3625b5 else 0))) else (if j < 548 then (if j < 546 then (if j = 544 then 0x803ae38930dcee586d7c8fdafc83c000533 else 0) else (if j = 546 then 0x803b446d61dbabe809588b5a6d0fb20053a else 0)) else (if j < 551 then (if j = 548 then 0x803d368091e0ec35722b891a0d43bb0052c else 0) else (if j = 551 then 0x803cf59534e0a7b711a785d94dc7aa0053d else 0)))) else (if j < 563 then (if j < 558 then (if j = 553 then 0x803df7387ee368461a1d8499adafab0053b else 0) else (if j < 562 then (if j = 558 then 0x8038b525c8ffe25599626918eeb1d35c5e5 else 0) else (if j = 562 then 0x803ffb81f0481bc4bb234f6a28215ad9551 else 0))) else (if j < 565 then (if j < 564 then (if j = 563 then 0x803ff9755a5ba1e6173654aab86d4ad6942 else 0) else (if j = 564 then 0x803ff925eb38e375a7475029689d5bd8545 else 0)) else (if j < 566 then (if j = 565 then 0x803ff99de95661554eec4ee9787141d856c else 0) else (if j = 566 then 0x803ff7f5e44c6316eeff52e868956fd713f else 0))))) else (if j < 574 then (if j < 570 then (if j < 568 then (if j = 567 then 0x803ffc2e5a509594e2c24a6967f567d8d6f else 0) else (if j < 569 then (if j = 568 then 0x803ff992305a1ee5bea44ea7f84160d956e else 0) else (if j = 569 then 0x803ffaade0581ac5fee75169780d6fd8d49 else 0))) else (if j < 572 then (if j < 571 then (if j = 570 then 0x803ff8fd895d6744573754a9586529de95a else 0) else (if j = 571 then 0x803ff96d836ea21596de55e9581542dc15a else 0)) else (if j < 573 then (if j = 572 then 0x803ffa858e5560c4df375669a7fd5aded34 else 0) else (if j = 573 then 0x803ffb41db695e33f6cb512997e137dd178 else 0)))) else (if j < 766 then (if j < 744 then (if j < 632 then (if j = 574 then 0x803ffa82434cdf6442df4de8380149e3569 else 0) else (if j = 632 then 0x800016323cb1c6c85aef8e6969c54195d2b else 0)) else (if j < 758 then (if j = 744 then 0x80001954f08420836fc16c561a6a8d9cd64 else 0) else (if j = 758 then 0x80001940f48aded417996e56aa76889c159 else 0))) else (if j < 779 then (if j < 767 then (if j = 766 then 0x8000153a127ee27d2536575ed9665ebc90a else 0) else (if j = 767 then 0x800015adfd87645c252e591ef96a68b1d23 else 0)) else (if j < 782 then (if j = 779 then 0x8000154e2187e17d4905551f398259bb911 else 0) else (if j = 782 then 0x8000166ddd97649b191b5a1f499a6fa8531 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 279 oHint uHint (279+k)) 496 8 := by
  decide +kernel


theorem checked : Rows 279 280 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240)))) (append_segment (append_segment (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304)) (append_segment (append_segment pass320 pass336) (append_segment pass352 pass368))) (append_segment (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)) (append_segment (append_segment pass448 pass464) (append_segment pass480 pass496)))))

end Row279

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
