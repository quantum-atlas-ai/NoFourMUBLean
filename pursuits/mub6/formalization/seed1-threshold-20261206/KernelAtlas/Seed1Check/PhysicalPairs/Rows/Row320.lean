import KernelAtlas.Seed1Check.PhysicalPairs.CachedBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row320

private def oHint (j : Nat) : Nat := (if j < 374 then (if j < 356 then (if j < 353 then (if j < 352 then (if j = 351 then 0xc365ab7d6886cabffcf9ae15d788c8efd8f else 0) else (if j = 352 then 0xb6e42a3d8a8a4e6ffcdda05727c514da9a6 else 0)) else (if j < 354 then (if j = 353 then 0xc367bb6560810f7ffcd0b056176cc6ed992 else 0) else (if j < 355 then (if j = 354 then 0xbfa67af973854f7ffcc8ac16379cdeec181 else 0) else (if j = 355 then 0xbee75b016f81146ffc89ac164780f3e518a else 0)))) else (if j < 359 then (if j < 357 then (if j = 356 then 0xc2e84b496580116ffcb6b6956778dae6d85 else 0) else (if j < 358 then (if j = 357 then 0xc1288b496e7e137ffc93b214579d08e2d7c else 0) else (if j = 358 then 0xc1285b3d737e106ffcc2add477cce8ed978 else 0))) else (if j < 372 then (if j = 359 then 0xc82b1bc9367a134ffcbfb8962744affed47 else 0) else (if j < 373 then (if j = 372 then 0xc72b2b993e7a129ffccdc2152750c1e9d71 else 0) else (if j = 373 then 0xc66babc13e78152ffca2bfd56710f0ea550 else 0))))) else (if j < 450 then (if j < 441 then (if j < 375 then (if j = 374 then 0xc56b6ba14f7891affcd0b81427a8d0f355c else 0) else (if j = 375 then 0xc3aa7b695a7b51cffcc7c05347a0f8df173 else 0)) else (if j < 442 then (if j = 441 then 0xc62a6bb1487b53dffca5b995574cddf5d42 else 0) else (if j < 449 then (if j = 442 then 0xc7ab9c294f76d49ffc84b6d417390df8926 else 0) else (if j = 449 then 0xc4adcbad2c73d53ffccacf14770123d8537 else 0)))) else (if j < 453 then (if j < 451 then (if j = 450 then 0xc56b5bb94f7952affcb6bed3877d02ec53d else 0) else (if j < 452 then (if j = 451 then 0xc8ae6c39247195bffcb0c71526dd07f190d else 0) else (if j = 452 then 0xc6abdb913679134ffcd1c9d49748dee3956 else 0))) else (if j < 454 then (if j = 453 then 0xc5adfb9d2774546ffcdec914b754e2e3152 else 0) else (if j < 455 then (if j = 454 then 0xc4ecdbc14976929ffcc6c452479120e193f else 0) else (if j = 455 then 0xc66f9c45276ed41ffccfcdd387013ce90ec else 0))))))

private def uHint (j : Nat) : Nat := (if j < 456 then (if j < 410 then (if j < 404 then (if j < 403 then (if j = 401 then 0x803bfffe0726dd591151ea5955c6fc558f1 else 0) else (if j = 403 then 0x800018a6564b7307d1298e6634f641c34e2 else 0)) else (if j < 406 then (if j = 404 then 0x800019727e5031876ceb92e714a258bf0cf else 0) else (if j < 409 then (if j = 406 then 0x800019f6895eebc72cf2942734ce5cb20eb else 0) else (if j = 409 then 0x80001976564faeb7f12392a604fe44bb0ef else 0)))) else (if j < 444 then (if j < 440 then (if j = 410 then 0x80001a1e84542d779ce097a6a4b255b78df else 0) else (if j < 443 then (if j = 440 then 0x8038a2f955b792dbceed4725a6f6c1ffc0b else 0) else (if j = 443 then 0x80385717ff609b4441f1707a1556297f129 else 0))) else (if j < 445 then (if j = 444 then 0x803966b3ff69d924cde86ebb750e3776940 else 0) else (if j < 447 then (if j = 445 then 0x80386753ff62989442086dba654a2a7f930 else 0) else (if j = 447 then 0x803916f3ff5e196529ea6efaa55e2b7893c else 0))))) else (if j < 482 then (if j < 460 then (if j < 457 then (if j = 456 then 0x803856cfff64d5157e0a6cba656a337a538 else 0) else (if j < 459 then (if j = 457 then 0x8037d60fff6e9804921e7039953e487d521 else 0) else (if j = 459 then 0x800017a271636d046e356c6824f72d76188 else 0))) else (if j < 461 then (if j = 460 then 0x8000167a56622d151e706827851f4379d75 else 0) else (if j < 477 then (if j = 461 then 0x800017a64265ad94b63f6ca72503407757b else 0) else (if j = 477 then 0x803baffd5f53d698f5b6e89b05a6ee650b4 else 0)))) else (if j < 569 then (if j < 484 then (if j = 482 then 0x803abffd1f5a18b8adcee51c25c2f669094 else 0) else (if j < 506 then (if j = 484 then 0x803a6ffd6e48960959c6e21b55ef06634a6 else 0) else (if j = 506 then 0x8036d68fff679a23fa1c71b8557e3a8550c else 0))) else (if j < 615 then (if j = 569 then 0x8000179e639a54da496866e9a87189d48db else 0) else (if j < 697 then (if j = 615 then 0x8000197eae68e7b359fb836ab4d20270261 else 0) else (if j = 697 then 0x8000157b4c4c23f6d22b9b1ec682ae272bf else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 0 16 := by
  exact cached_segment 320 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 16 16 := by
  exact cached_segment 320 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 32 16 := by
  exact cached_segment 320 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 48 16 := by
  exact cached_segment 320 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 64 16 := by
  exact cached_segment 320 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 80 16 := by
  exact cached_segment 320 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 96 16 := by
  exact cached_segment 320 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 112 16 := by
  exact cached_segment 320 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 128 16 := by
  exact cached_segment 320 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 144 16 := by
  exact cached_segment 320 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 160 16 := by
  exact cached_segment 320 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 176 16 := by
  exact cached_segment 320 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 192 16 := by
  exact cached_segment 320 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 208 16 := by
  exact cached_segment 320 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 224 16 := by
  exact cached_segment 320 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 240 16 := by
  exact cached_segment 320 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 256 16 := by
  exact cached_segment 320 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 272 16 := by
  exact cached_segment 320 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 288 16 := by
  exact cached_segment 320 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 304 16 := by
  exact cached_segment 320 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 320 16 := by
  exact cached_segment 320 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 336 16 := by
  exact cached_segment 320 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 352 16 := by
  exact cached_segment 320 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 368 16 := by
  exact cached_segment 320 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 384 16 := by
  exact cached_segment 320 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 400 16 := by
  exact cached_segment 320 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 416 16 := by
  exact cached_segment 320 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 432 16 := by
  exact cached_segment 320 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 320 oHint uHint (320+k)) 448 15 := by
  exact cached_segment 320 oHint uHint 448 15 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 320 321 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208)))) (append_segment (append_segment (append_segment pass224 (append_segment pass240 pass256)) (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320))) (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)) (append_segment (append_segment pass400 pass416) (append_segment pass432 pass448)))))

end Row320

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
