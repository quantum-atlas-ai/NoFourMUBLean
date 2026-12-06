import KernelAtlas.Seed1Check.PhysicalPairs.CachedBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row330

private def oHint (j : Nat) : Nat := (if j < 450 then (if j < 359 then (if j < 355 then (if j < 353 then (if j < 352 then (if j = 351 then 0xb7a30ac56b824e4d99949d5997f50dffcf0 else 0) else (if j = 352 then 0xb962ba0176894d3fe11c9958682911ffd02 else 0)) else (if j < 354 then (if j = 353 then 0xbf655a8d6c7e50ffd0f8a7d7f7e8d7ffd1a else 0) else (if j = 354 then 0xbd243a3d7a83112fece1a3579828e4ffd13 else 0))) else (if j < 357 then (if j < 356 then (if j = 355 then 0xb764a9d1907f988ffc77a357a81cf6e4170 else 0) else (if j = 356 then 0xbc659a41837d54affcb1ae9707f4e6ea54e else 0)) else (if j < 358 then (if j = 357 then 0xba65da318f7b97effc7cab95d81505df96d else 0) else (if j = 358 then 0xbe25ea59867b52cffccda855e834f5f7129 else 0)))) else (if j < 375 then (if j < 373 then (if j < 372 then (if j = 359 then 0xc0a7ba695e78575ffcb4af17f7dcc4fe514 else 0) else (if j = 372 then 0xbee81a5d6c76966ffcc0b95747b8d4e7d48 else 0)) else (if j < 374 then (if j = 373 then 0xbea89a8d66759a0ffc84b8d74790ede4545 else 0) else (if j = 374 then 0xbee83a617575159ffcc9b1962808e4f192f else 0))) else (if j < 442 then (if j < 441 then (if j = 375 then 0xbca79a4d8077561ffcb2ba1547f0ffda562 else 0) else (if j = 441 then 0xbf273a796d79188ffc8cb156f7dce3f212a else 0)) else (if j < 449 then (if j = 442 then 0xc1285ad97474d9bffc6bb095d7cd00f391e else 0) else (if j = 449 then 0xbe6b2ab9536e9a2ffca6cb56b73d0fd2d3b else 0))))) else (if j < 648 then (if j < 454 then (if j < 452 then (if j < 451 then (if j = 450 then 0xbf683a9d7375979ffc9ab95547e101e6933 else 0) else (if j = 451 then 0xc22b2b014b6e5aeffc90c197474cf8eb908 else 0)) else (if j < 453 then (if j = 452 then 0xbf68da796175179ffcb6c296a79ce6ded44 else 0) else (if j = 453 then 0xbdaaba59596f991ffcc4c2971794e9dbd47 else 0))) else (if j < 579 then (if j < 455 then (if j = 454 then 0xbee9eaa96f7157bffca9c0d477cd17da940 else 0) else (if j = 455 then 0xc1acbb414c68d95ffcafcbd5f73d25e30ed else 0)) else (if j < 583 then (if j = 579 then 0x335b214f06a7c72b26c0007c1aa53ee20df else 0) else (if j = 583 then 0x36db61f2f7b382cc167f0078ead566dbcf7 else 0)))) else (if j < 656 then (if j < 654 then (if j < 649 then (if j = 648 then 0x3619c102fdab064b6eca007b4aad30e4cef else 0) else (if j = 649 then 0x3c585232d4a8001baf080db9da0566cc124 else 0)) else (if j < 655 then (if j = 654 then 0x3658313ae0b7013c92b1007aaa9d66d80fa else 0) else (if j = 655 then 0x481ad2eeaab0401c66b31db359fda7c2d30 else 0))) else (if j < 747 then (if j < 657 then (if j = 656 then 0x381b4076d2c8014db26000762b418bdf8d5 else 0) else (if j = 657 then 0x46dac2b29fbe801d5a5518320a6db6c452e else 0)) else (if j < 748 then (if j = 747 then 0x7e689a569d295fe9ddb64dec386d5dffc95 else 0) else (if j < 749 then (if j = 748 then 0x7ce8998aeb2ca0d9cd854becb85971ffc86 else 0) else (if j = 749 then 0x7d27d68766391f9a8d7d4ded281583ffc71 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 440 then (if j < 404 then (if j = 403 then 0x8002d8463649b448194a76a6460a27ffc23 else 0) else (if j < 410 then (if j = 404 then 0x800129025a4df327ad127a2775ba2fffc0d else 0) else (if j = 410 then 0x800019b663502fc7cd0080a745a62df6422 else 0))) else (if j < 537 then (if j = 440 then 0x8031049969b294ca02de65e6c69f1dcdc01 else 0) else (if j < 762 then (if j = 537 then 0x803ff864a8fc653555a5509b3f25b16c9e3 else 0) else (if j = 762 then 0x80001531ba7a61898e922fd89b2847d9346 else 0))))

private theorem pass000 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 0 16 := by
  exact cached_segment 330 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 16 16 := by
  exact cached_segment 330 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 32 16 := by
  exact cached_segment 330 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 48 16 := by
  exact cached_segment 330 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 64 16 := by
  exact cached_segment 330 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 80 16 := by
  exact cached_segment 330 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 96 16 := by
  exact cached_segment 330 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 112 16 := by
  exact cached_segment 330 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 128 16 := by
  exact cached_segment 330 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 144 16 := by
  exact cached_segment 330 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 160 16 := by
  exact cached_segment 330 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 176 16 := by
  exact cached_segment 330 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 192 16 := by
  exact cached_segment 330 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 208 16 := by
  exact cached_segment 330 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 224 16 := by
  exact cached_segment 330 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 240 16 := by
  exact cached_segment 330 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 256 16 := by
  exact cached_segment 330 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 272 16 := by
  exact cached_segment 330 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 288 16 := by
  exact cached_segment 330 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 304 16 := by
  exact cached_segment 330 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 320 16 := by
  exact cached_segment 330 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 336 16 := by
  exact cached_segment 330 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 352 16 := by
  exact cached_segment 330 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 368 16 := by
  exact cached_segment 330 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 384 16 := by
  exact cached_segment 330 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 400 16 := by
  exact cached_segment 330 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 416 16 := by
  exact cached_segment 330 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 432 16 := by
  exact cached_segment 330 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 330 oHint uHint (330+k)) 448 5 := by
  exact cached_segment 330 oHint uHint 448 5 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 330 331 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment pass112 (append_segment pass128 pass144)) (append_segment (append_segment pass160 pass176) (append_segment pass192 pass208)))) (append_segment (append_segment (append_segment pass224 (append_segment pass240 pass256)) (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320))) (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)) (append_segment (append_segment pass400 pass416) (append_segment pass432 pass448)))))

end Row330

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
