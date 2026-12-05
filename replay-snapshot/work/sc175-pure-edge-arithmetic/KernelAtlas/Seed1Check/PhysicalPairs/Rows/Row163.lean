import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row163

private def oHint (j : Nat) : Nat := (if j < 206 then (if j < 200 then (if j < 197 then (if j = 196 then 0x3edccbd03d66df5bd66dac5bfc1e3e94001 else 0) else (if j < 199 then (if j = 197 then 0x40dcead82d67a34b7e8faa5d5bc63d96401 else 0) else (if j = 199 then 0x449a8aec216d262a8a8fa01c6c366493401 else 0))) else (if j < 204 then (if j < 201 then (if j = 200 then 0x449b2a94066765ab6aa8a65d9bba4e95c01 else 0) else (if j = 201 then 0x43595bc04561a3ea928ba15aec6e6d92c01 else 0)) else (if j < 205 then (if j = 204 then 0x469a3b340165e56b369da05c5c1a6494803 else 0) else (if j = 205 then 0x40da4bf03863603bae78a95b6c4a5292001 else 0)))) else (if j < 779 then (if j < 767 then (if j < 766 then (if j = 206 then 0x441a2b101673a38b5a6ba6dd0c165191001 else 0) else (if j = 766 then 0xb02771e6776365d976d27263ec1a7a0067e else 0)) else (if j < 778 then (if j = 767 then 0xb0a751e26e62a559b6d673e57bde7000679 else 0) else (if j = 778 then 0xaea821ae7e69e59992bb72e36c3e870066e else 0))) else (if j < 781 then (if j < 780 then (if j = 779 then 0xb067d1e26e6564f93af073a5ebea620067d else 0) else (if j = 780 then 0xae67e17a716ea5299ac774a50c127600669 else 0)) else (if j < 782 then (if j = 781 then 0xaea802467e6624d962bb70a45c2e770067b else 0) else (if j = 782 then 0xaf6782226f68e3d976d273265bf26100677 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 464 then (if j < 309 then (if j < 291 then (if j < 281 then (if j < 279 then (if j < 278 then (if j = 277 then 0x800016c55c95538627d48d49c8c674287ef else 0) else (if j = 278 then 0x8002e5d545959a05dbd388c978b27f28bff else 0)) else (if j < 280 then (if j = 279 then 0x80001619559b1e651789898928fe80263f6 else 0) else (if j = 280 then 0x80001629549dda358b9f8c0979067b25fed else 0))) else (if j < 283 then (if j < 282 then (if j = 281 then 0x80001704b8ace2b44f9188cb88e670297d8 else 0) else (if j = 282 then 0x8000a6595a939de50f9a884918d27f287ff else 0)) else (if j < 284 then (if j = 283 then 0x80001721808d5d44d3748cca88d2752bbd1 else 0) else (if j < 285 then (if j = 284 then 0x8000167d5f992454cf24894ae90a7e297c9 else 0) else (if j = 285 then 0x800017657e9465f44ae589cce8fa7531f91 else 0))))) else (if j < 296 then (if j < 294 then (if j < 292 then (if j = 291 then 0x8000176d5a8fa0953f318ccbb8e6732bbbb else 0) else (if j = 292 then 0x803ffc11ca61d19c0992a516995a0aa1925 else 0)) else (if j < 295 then (if j = 294 then 0x80001a8a5799e9d2895ca422073e3f4f1ff else 0) else (if j = 295 then 0x80001a3a3f9b6f13090ca4e0f6e6444ee1c else 0))) else (if j < 298 then (if j < 297 then (if j = 296 then 0x80001a2e63a3b2d1c4dea461e6b6454e21b else 0) else (if j = 297 then 0x80001a0a75a56fb2e4b7a3220736404ce0b else 0)) else (if j < 299 then (if j = 298 then 0x800019b6519de79451399ee177824451601 else 0) else (if j < 304 then (if j = 299 then 0x800019ee5b972014e9919ee237be43515e9 else 0) else (if j = 304 then 0x80001a167e98ab139500a2a30736404ddfc else 0)))))) else (if j < 400 then (if j < 315 then (if j < 312 then (if j < 310 then (if j = 309 then 0x800016495e97da151bc58d88c8de81233ff else 0) else (if j = 310 then 0x800016e98a9261c4cf218d0ba8f2752cfb1 else 0)) else (if j < 313 then (if j = 312 then 0x800016a9629a22950f1f8b0bc912762b3b4 else 0) else (if j = 313 then 0x8009e4e6478fe28ffc25809388924c5a6f9 else 0))) else (if j < 332 then (if j < 318 then (if j = 315 then 0x800e64b2618b1e0ffc727e56286e4164ac4 else 0) else (if j = 318 then 0x800014b20e95a9af300e86cef90a6043f52 else 0)) else (if j < 398 then (if j = 332 then 0x80001a0661942704b92ba262276a414f5f8 else 0) else (if j < 399 then (if j = 398 then 0x8000198ed563e755d542a74d46d28535f84 else 0) else (if j = 399 then 0x800019bf364d2ab57d0fa9cc56c2892f3a3 else 0))))) else (if j < 458 then (if j < 402 then (if j < 401 then (if j = 400 then 0x800018db564c2f94ad15a6cb36fa9d2c3aa else 0) else (if j = 401 then 0x800019e75237ec4644f5aa8d06a6872c7a9 else 0)) else (if j < 415 then (if j = 402 then 0x8000186aeb5fead5a95aa4ccc70a8832791 else 0) else (if j = 415 then 0x803ffcb1828b9e753dfbd4d876960e615ef else 0))) else (if j < 461 then (if j < 460 then (if j = 458 then 0x80001a1d8846a6f7768ea30f85ce42876b0 else 0) else (if j = 460 then 0x800017e5b75d2057aeec9b1135e2148f6b6 else 0)) else (if j < 462 then (if j = 461 then 0x80001901905e62779aac9e5175d2258aaae else 0) else (if j < 463 then (if j = 462 then 0x80001919ba4663e6daf49fcf65be2b8dabe else 0) else (if j = 463 then 0x80001875ba5a1fa717049cd135aa12926b4 else 0))))))) else (if j < 499 then (if j < 484 then (if j < 479 then (if j < 477 then (if j < 465 then (if j = 464 then 0x800018e9a24de47786c69ecfd5ea2f89abc else 0) else (if j = 465 then 0x800018a99c5161f7370a9f4f759e1d8ded0 else 0)) else (if j < 478 then (if j = 477 then 0x80001a76bb532526a556a84e86ae8036777 else 0) else (if j = 478 then 0x8000195ee5536ad52d75a50c7716933138c else 0))) else (if j < 481 then (if j < 480 then (if j = 479 then 0x80001982b15d65173551a64f46b67538f72 else 0) else (if j = 480 then 0x80001936e955aae67920a68d76be8d32f8b else 0)) else (if j < 482 then (if j = 481 then 0x8000196a7e63e625f9afa18e8722823a761 else 0) else (if j < 483 then (if j = 482 then 0x800019a27a5867966da1a24eb70a8938365 else 0) else (if j = 483 then 0x8000193af4406b263574a58d8706872f78f else 0))))) else (if j < 492 then (if j < 489 then (if j < 485 then (if j = 484 then 0x80001a02984ea4e75d80a58ff6ca7538b65 else 0) else (if j = 485 then 0x800018568d62a94651a4a08e3732863776e else 0)) else (if j < 491 then (if j = 489 then 0x803f28b5f5d3dfa87c82a0d063e267483ff else 0) else (if j = 491 then 0x803f977635caa4d7e08a9bcfd3f6674dfff else 0))) else (if j < 495 then (if j < 494 then (if j = 492 then 0x803f38424abb220710e09d4f44367745fff else 0) else (if j = 494 then 0x803ff731f2d12297acf49e5033b26d50feb else 0)) else (if j < 497 then (if j = 495 then 0x803ff67a19d8e55744cba20f03ce7f4d3e7 else 0) else (if j < 498 then (if j = 497 then 0x803f974a5bbb26a6c0d7a28d24528d41fff else 0) else (if j = 498 then 0x803fc7b9b6c3e56938b3a2cf23f2614b3ff else 0)))))) else (if j < 549 then (if j < 508 then (if j < 501 then (if j < 500 then (if j = 499 then 0x803ff7858fd6a2c8dcdfa88f13ba7448fed else 0) else (if j = 500 then 0x803ff6220ac26847b4fb9ccf33ee69547e7 else 0)) else (if j < 502 then (if j = 501 then 0x803ff6bde8c5683850c7a84d04128144ffc else 0) else (if j = 502 then 0x803ff72df0bda557692aa58dd4168546bec else 0))) else (if j < 532 then (if j < 509 then (if j = 508 then 0x8000191da2516147c2d09f5045ca228eab2 else 0) else (if j = 509 then 0x8000195977466447fed8a20e95c62d89acd else 0)) else (if j < 547 then (if j = 532 then 0x8000148a67a1ea48b91c585e6a829a709c3 else 0) else (if j < 548 then (if j = 547 then 0x8000168e099e6837e95b5e5dba767f705d3 else 0) else (if j = 548 then 0x8000180182a127871db7675caa5e756f9d2 else 0))))) else (if j < 630 then (if j < 551 then (if j < 550 then (if j = 549 then 0x800015a5dfaeaa780d515d1deaba8872db2 else 0) else (if j = 550 then 0x8000159213a06688c96a5e9dba868171dc6 else 0)) else (if j < 553 then (if j = 551 then 0x80001746049ba438695e5e9dea7e6b73dd1 else 0) else (if j = 553 then 0x800018e96a9e2377a9c066dd6a6660741c7 else 0))) else (if j < 632 then (if j < 631 then (if j = 630 then 0x803ff596528b658223397a12195e9910fcf else 0) else (if j = 631 then 0x803ff7e62c5dad9456766fd3c9ce9c14faf else 0)) else (if j < 758 then (if j = 632 then 0x803e720274a5dbd5cf378891490e7705fff else 0) else (if j < 762 then (if j = 758 then 0x8000167a95aa96662e3465a59a31b25ca68 else 0) else (if j = 762 then 0x800013f7619ad36b5d3068e51a659f50695 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 163 oHint uHint (163+k)) 608 12 := by
  decide +kernel


theorem checked : Rows 163 164 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288))))) (append_segment (append_segment (append_segment (append_segment pass304 pass320) (append_segment pass336 (append_segment pass352 pass368))) (append_segment (append_segment pass384 pass400) (append_segment pass416 (append_segment pass432 pass448)))) (append_segment (append_segment (append_segment pass464 pass480) (append_segment pass496 (append_segment pass512 pass528))) (append_segment (append_segment pass544 pass560) (append_segment pass576 (append_segment pass592 pass608))))))

end Row163

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
