import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row013

private def oHint (j : Nat) : Nat := (if j < 400 then (if j < 222 then (if j < 218 then (if j < 216 then (if j < 215 then (if j = 40 then 0x51ae727eaebe497ffd14307382837891d8b else 0) else (if j = 215 then 0x436b73cbff839982f6a453a953799e85388 else 0)) else (if j < 217 then (if j = 216 then 0x43ab3313ff79dc2346bb576763a18387b9d else 0) else (if j = 217 then 0x3fab92c7ff735c0376e1526943618786fa2 else 0))) else (if j < 220 then (if j < 219 then (if j = 218 then 0x43a9f3bfff761c22f2b5512803b99a86794 else 0) else (if j = 219 then 0x4729d487ff8599e2728656e743cda188777 else 0)) else (if j < 221 then (if j = 220 then 0x432ab457ff8b5981dea74f2a33a1a586f75 else 0) else (if j = 221 then 0x406ae2c7ff7d9c72a6e456a913a97089790 else 0)))) else (if j < 226 then (if j < 224 then (if j < 223 then (if j = 222 then 0x3aeb5263ff749c92e710506b3355708939c else 0) else (if j = 223 then 0x3babf2efff74db9336e54c2c53598d7f3a5 else 0)) else (if j < 225 then (if j = 224 then 0x40aad3a7ff789aa346b25269a3959380f9c else 0) else (if j = 225 then 0x3c2b1237ff6adee3570051e9a3896984fb9 else 0))) else (if j < 228 then (if j < 227 then (if j = 226 then 0x3eabb383ff829a7286c64f2bf3918d80f8b else 0) else (if j = 227 then 0x436a849bff8898925a8e532a03c99f82f74 else 0)) else (if j < 398 then (if j = 228 then 0x4029d373ff7a5cb236dc4f29d3b98a8738c else 0) else (if j < 399 then (if j = 398 then 0x69be5e9d672fdccffc71f68b25fc0ce7649 else 0) else (if j = 399 then 0x6c7cfef1b618215f1c5aef09f73001e3649 else 0)))))) else (if j < 483 then (if j < 478 then (if j < 402 then (if j < 401 then (if j = 400 then 0x64b9ce35d70e640ed47adf0f474c01d665f else 0) else (if j = 401 then 0x65bb8f59d905e59ebc3ee6cae77401e663d else 0)) else (if j < 477 then (if j = 402 then 0x643dcead672d5f5f5c75ec0a968801eda4c else 0) else (if j = 477 then 0x67fe1f39701e9ecffc68fccb85a423eb618 else 0))) else (if j < 480 then (if j < 479 then (if j = 478 then 0x647daee18514a0bfb086f50cf63001e5e35 else 0) else (if j = 479 then 0x607faf6d3c335e6ffc41f74875a40cfee28 else 0)) else (if j < 481 then (if j = 480 then 0x5efc6ee5751f62ffd440ea0d362001ec247 else 0) else (if j < 482 then (if j = 481 then 0x61fdde693d2fdc4ffcb1f98e54f834e9a1a else 0) else (if j = 482 then 0x5b7c4ec13e1f203ffca1f41064f42eea611 else 0))))) else (if j < 711 then (if j < 485 then (if j < 484 then (if j = 483 then 0x5ebd1f81920a241efc71ed8b26b401f1a20 else 0) else (if j = 484 then 0x5b3efff1421a608ffc5dfaca656414ff202 else 0)) else (if j < 486 then (if j = 485 then 0x583e4eb91f2f5fdffc85f14d552c0ef8a27 else 0) else (if j = 486 then 0x5cbe8efd1d33db6ffca8fdccd48045f85f3 else 0))) else (if j < 763 then (if j < 762 then (if j = 711 then 0xaa792a323353fff1e963b1fc27c289050f9 else 0) else (if j = 762 then 0xb558e665f5e26743859458953ffdbd392b9 else 0)) else (if j < 768 then (if j = 763 then 0x9d38884674617e929159993ff6f2b408916 else 0) else (if j < 775 then (if j = 768 then 0xa2f9185a685f7ff2e93ba07e47a69700925 else 0) else (if j = 775 then 0xa1fb39c2605cbff1495aa7ff379e91040f4 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 344 then (if j < 297 then (if j < 199 then (if j < 79 then (if j < 51 then (if j = 32 then 0x80001a75b555b303127092d35bc5446dea8 else 0) else (if j < 56 then (if j = 51 then 0x8036d6c9a9ee4d1b0947868f4ffd326761e else 0) else (if j = 56 then 0x8036772de3ef8d99f12d854f0ffd2d67a2c else 0))) else (if j < 80 then (if j = 79 then 0x800017e99180e5086e08571d88b62a8d23f else 0) else (if j < 81 then (if j = 80 then 0x80001671777f2738b653561b28be368f253 else 0) else (if j = 81 then 0x800017d9d66c223842515f1db846178ea43 else 0)))) else (if j < 281 then (if j < 204 then (if j = 199 then 0x8000172d7d7d2b5596ae7a68c8822f4f5fc else 0) else (if j < 270 then (if j = 204 then 0x800018d117676885c32f7a2998be264c1f8 else 0) else (if j = 270 then 0x803ffc69a2332baae109545bcbc8ffa965a else 0))) else (if j < 285 then (if j < 282 then (if j = 281 then 0x803ff6dd6c84f52c5c5e4f991ab8f8bd29b else 0) else (if j = 282 then 0x803ff52dbb7feecd04c943d35c9cbbc76c4 else 0)) else (if j < 294 then (if j = 285 then 0x803ff59dad92326ccc474750bca0add22c3 else 0) else (if j = 294 then 0x803ff5521a72443d3f3934f167f2689f539 else 0))))) else (if j < 337 then (if j < 304 then (if j < 301 then (if j = 297 then 0x803ff4a606894bbc56de37b1f806679494c else 0) else (if j < 303 then (if j = 301 then 0x803ff389e77987fd73793db0c82a619b52c else 0) else (if j = 303 then 0x803ff54e005f863d7b703a6f186a609f533 else 0))) else (if j < 332 then (if j < 311 then (if j = 304 then 0x803ff57e376ec75c2f323d6f981a729893b else 0) else (if j = 311 then 0x803c07122a70271f74014f194a3d3db429c else 0)) else (if j < 334 then (if j = 332 then 0x803ff5c5ee72c2bdd33b372f684a7998547 else 0) else (if j = 334 then 0x803ff42db97b875da7753eee58a66d94540 else 0)))) else (if j < 340 then (if j < 338 then (if j = 337 then 0x803ff4d9fc87c15d574941b0679e9c9312a else 0) else (if j < 339 then (if j = 338 then 0x800018ddc178a45781fe7255c971b18da99 else 0) else (if j = 339 then 0x80001971cb70633712207196e979a989aa1 else 0))) else (if j < 342 then (if j < 341 then (if j = 340 then 0x80001955fc6c61c75e086c96e9a5aa8aaa4 else 0) else (if j = 341 then 0x8000180dc56ae6979e3a6a575901c98cea7 else 0)) else (if j < 343 then (if j = 342 then 0x80001881ec59645802466398b921c78c2aa else 0) else (if j = 343 then 0x8000180a11622287de436398a921bd8beb6 else 0)))))) else (if j < 370 then (if j < 363 then (if j < 360 then (if j < 345 then (if j = 344 then 0x800019b1a76ee1a80a147196e975a98da91 else 0) else (if j < 346 then (if j = 345 then 0x80001889fe6d21982e046956f975b48eea0 else 0) else (if j = 346 then 0x80001919e65c601826566659a91db38b2aa else 0))) else (if j < 361 then (if j = 360 then 0x80001842775821d7263149a1d71640842a5 else 0) else (if j < 362 then (if j = 361 then 0x8000196e3f575fa70a4d4c61071640842a8 else 0) else (if j = 362 then 0x80001862376463c6f6264fe1670a4383299 else 0)))) else (if j < 366 then (if j < 364 then (if j = 363 then 0x800016ce725b24c7ca2e4c21773a3585aa1 else 0) else (if j < 365 then (if j = 364 then 0x800019662263e375fa42512136ce4f80aa2 else 0) else (if j = 365 then 0x800018925754a4364e5d4ae186e24a822b1 else 0))) else (if j < 368 then (if j < 367 then (if j = 366 then 0x800018125553a178023e4b20d75633876a2 else 0) else (if j = 367 then 0x800019863a5164065e494aa126ee58826a6 else 0)) else (if j < 369 then (if j = 368 then 0x800017964e5122f7d2634b20874a2e86ab2 else 0) else (if j = 369 then 0x800019122b4c2316da7a4ba0370a4583eb8 else 0))))) else (if j < 532 then (if j < 377 then (if j < 371 then (if j = 370 then 0x80001935f95ee5260e6a52e026d25080aac else 0) else (if j < 376 then (if j = 371 then 0x800018120e6826469a4552e0c6f64581ea0 else 0) else (if j = 376 then 0x8000182a4c5626e69e3c4ca1c6d25a8229b else 0))) else (if j < 422 then (if j < 378 then (if j = 377 then 0x8000193a3955a6f56e5a4e61868e677fea5 else 0) else (if j = 378 then 0x80001792465065d72e6d51a216825683a96 else 0)) else (if j < 517 then (if j = 422 then 0x80001911926464a7fa516e18c8d9c48c294 else 0) else (if j = 517 then 0x803fdee9895c36c5c074ffdb8551557ed9f else 0)))) else (if j < 632 then (if j < 551 then (if j = 532 then 0x800018563c9459e56e628c9eda2d1d64aa8 else 0) else (if j < 617 then (if j = 551 then 0x800019ee728f11450a7e965c2a8508602ba else 0) else (if j = 617 then 0x803556d97c50bff5a22553a285df8c735bc else 0))) else (if j < 749 then (if j < 746 then (if j = 632 then 0x803ff1c63faa9e66db08a24eda923894d5b else 0) else (if j = 746 then 0x8009ad1001d0d8673629838ffc95358e665 else 0)) else (if j < 750 then (if j = 749 then 0x800c2e6401addac6e24c8352ab65668ea57 else 0) else (if j = 750 then 0x8008ff4c0194dc07364c86116b6d5e92e59 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 752 16 := by
  decide +kernel


private theorem pass768 :
    segment (fun k => checkPair 13 oHint uHint (13+k)) 768 2 := by
  decide +kernel


theorem checked : Rows 13 14 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment (append_segment pass720 pass736) (append_segment pass752 pass768))))))

end Row013

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
