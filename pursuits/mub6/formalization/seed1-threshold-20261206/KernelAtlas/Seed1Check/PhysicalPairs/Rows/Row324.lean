import KernelAtlas.Seed1Check.PhysicalPairs.CachedBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row324

private def oHint (j : Nat) : Nat := (if j < 441 then (if j < 357 then (if j < 354 then (if j < 352 then (if j = 351 then 0xc3656b6970818a3f8131a89597b4edffd37 else 0) else (if j < 353 then (if j = 352 then 0xb9642a3d8d874ceffcfc9cd667e531eb956 else 0) else (if j = 353 then 0xc2273b05777ccf9ffce0abd5d798f0f4d53 else 0))) else (if j < 355 then (if j = 354 then 0xbf25faad86818f9ffcd4a7d5b7d105f4543 else 0) else (if j < 356 then (if j = 355 then 0xbb667a6d8f7e15dffc82a79617b521e3968 else 0) else (if j = 356 then 0xbfa76ac1867c12affcb3b29547a107e655f else 0)))) else (if j < 372 then (if j < 358 then (if j = 357 then 0xbe27cac58f7a550ffc89afd437b535df95f else 0) else (if j < 359 then (if j = 358 then 0xc0a7eaed8a79d09ffccdabd407e115f2d3e else 0) else (if j = 359 then 0xc429fb116275950ffcb6b3d64774e8fb91e else 0))) else (if j < 374 then (if j < 373 then (if j = 372 then 0xc26a1aed6c75144ffcc2bdd57768f5e5951 else 0) else (if j = 373 then 0xc22acb216a73575ffc8ebdd5c72122e4133 else 0)) else (if j < 375 then (if j = 374 then 0xc22a7b097573531ffccdb59447b905f0d34 else 0) else (if j = 375 then 0xbfe98ad5817613affcbabe5387a526d995c else 0))))) else (if j < 454 then (if j < 450 then (if j < 442 then (if j = 441 then 0xc2696b11717695cffc96b615677512f0d21 else 0) else (if j < 449 then (if j = 442 then 0xc46adb8d7972165ffc79b5d4374944f2d02 else 0) else (if j = 449 then 0xc0ed5b395a6c578ffcb1d0d536d550d151c else 0))) else (if j < 452 then (if j < 451 then (if j = 450 then 0xc22a7b2d777394bffca7bdd3a78535e6121 else 0) else (if j = 451 then 0xc4edbba1546ad80ffc9bc755c6cd3dea8e9 else 0)) else (if j < 453 then (if j = 452 then 0xc26aeaf96473555ffcbec794f74d0fdd93d else 0) else (if j = 453 then 0xc0ecfaf15a6dd6affcccc795674116dbd38 else 0)))) else (if j < 654 then (if j < 455 then (if j = 454 then 0xc1ac2b39746fd4cffcb6c5d2a77551da127 else 0) else (if j < 649 then (if j = 455 then 0xc36f4bd15965563ffcbdd1d466c573e10c6 else 0) else (if j = 649 then 0x3e18422edbae801c3ec50df69a3d85b6182 else 0))) else (if j < 656 then (if j < 655 then (if j = 654 then 0x38179146ebbb00bd26770077cabd84bf965 else 0) else (if j = 655 then 0x499a62eeb2b3c01ce2801eb0ea1db9ae98b else 0)) else (if j < 657 then (if j = 656 then 0x391a3066e2cb407e66280073eb51a4c5945 else 0) else (if j = 657 then 0x49d9f2caadbf001db62a1b2fba65c8ad593 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 459 then (if j < 440 then (if j = 404 then 0x8000191e644fb1e7a50c846575b633d6ca4 else 0) else (if j = 440 then 0x8035f3f570b612baaee65825d6db10df001 else 0)) else (if j < 569 then (if j = 459 then 0x800017a26662ec449a416c6625d3187418e else 0) else (if j = 569 then 0x800017ca51a0152a51505768194d58fac93 else 0)))

private theorem pass000 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 0 16 := by
  exact cached_segment 324 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 16 16 := by
  exact cached_segment 324 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 32 16 := by
  exact cached_segment 324 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 48 16 := by
  exact cached_segment 324 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 64 16 := by
  exact cached_segment 324 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 80 16 := by
  exact cached_segment 324 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 96 16 := by
  exact cached_segment 324 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 112 16 := by
  exact cached_segment 324 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 128 16 := by
  exact cached_segment 324 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 144 16 := by
  exact cached_segment 324 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 160 16 := by
  exact cached_segment 324 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 176 16 := by
  exact cached_segment 324 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 192 16 := by
  exact cached_segment 324 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 208 16 := by
  exact cached_segment 324 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 224 16 := by
  exact cached_segment 324 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 240 16 := by
  exact cached_segment 324 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 256 16 := by
  exact cached_segment 324 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 272 16 := by
  exact cached_segment 324 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 288 16 := by
  exact cached_segment 324 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 304 16 := by
  exact cached_segment 324 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 320 16 := by
  exact cached_segment 324 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 336 16 := by
  exact cached_segment 324 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 352 16 := by
  exact cached_segment 324 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 368 16 := by
  exact cached_segment 324 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 384 16 := by
  exact cached_segment 324 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 400 16 := by
  exact cached_segment 324 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 416 16 := by
  exact cached_segment 324 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 432 16 := by
  exact cached_segment 324 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 324 oHint uHint (324+k)) 448 11 := by
  exact cached_segment 324 oHint uHint 448 11 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 324 325 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208)))) (append_segment (append_segment (append_segment pass224 (append_segment pass240 pass256)) (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320))) (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)) (append_segment (append_segment pass400 pass416) (append_segment pass432 pass448)))))

end Row324

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
