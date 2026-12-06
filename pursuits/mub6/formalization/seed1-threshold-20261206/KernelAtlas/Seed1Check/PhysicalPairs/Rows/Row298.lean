import KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row298

private def oHint (j : Nat) : Nat := (if j < 476 then (if j < 468 then (if j < 388 then (if j < 386 then (if j < 385 then (if j = 384 then 0x37b693a00a9b207e93055d87effd5b7c2d0 else 0) else (if j = 385 then 0x3835f3fc1f9c1f8e7eea56471ffd797bedc else 0)) else (if j < 387 then (if j = 386 then 0x2ff532f04e93de6f170e6304effd617d2e0 else 0) else (if j = 387 then 0x337453dc4a991e0eb2e05f863ffd6d7fac3 else 0))) else (if j < 466 then (if j < 421 then (if j = 388 then 0x303633940197e0eeb71061474fdd57782e8 else 0) else (if j = 421 then 0x7071c967022cd4c8c66c9fa75468c84b7ff else 0)) else (if j < 467 then (if j = 466 then 0x33f2d36c509d1e1e6ef56046dffd87746c7 else 0) else (if j = 467 then 0x2f34a3700b9d60ae57145c872ffd756d303 else 0)))) else (if j < 472 then (if j < 470 then (if j < 469 then (if j = 468 then 0x32b3b41009a0606dfefc5fc8fffd6672ed0 else 0) else (if j = 469 then 0x30b2f3e83c9d5ebe32ee5bc6dffd84722e6 else 0)) else (if j < 471 then (if j = 470 then 0x2b3292b86c951daee71262440ffd8a70af9 else 0) else (if j = 471 then 0x2cb0c30488965c9edaf168046ffd8a772c3 else 0))) else (if j < 474 then (if j < 473 then (if j = 472 then 0x2af4b3c81199a01e6f0a5e868ffd5f73303 else 0) else (if j = 473 then 0x2b7392ac3299df9ebf2569c69ffd5571ae4 else 0)) else (if j < 475 then (if j = 474 then 0x2b71c394529a5e4e4efa67469ffd5e762d4 else 0) else (if j = 475 then 0x2730d23876961e3eab296d04dffd5f712eb else 0))))) else (if j < 662 then (if j < 657 then (if j < 650 then (if j < 582 then (if j = 476 then 0x2a714318439f9f1def1e6386effd6b69f01 else 0) else (if j = 582 then 0x7d43cdd95751c2dffdb3e411f5f86af8193 else 0)) else (if j < 653 then (if j = 650 then 0x81449e112056c8bea5c1d752563c2bffdcf else 0) else (if j = 653 then 0x8ac70d757b54c38f45c2cd54262c7effd8a else 0))) else (if j < 660 then (if j < 659 then (if j = 657 then 0x94c9ed0d8f6103ef6189c05625b07fffdbc else 0) else (if j = 659 then 0x813ba0c8d099e1bc237e21568ffd93ae5c4 else 0)) else (if j < 661 then (if j = 660 then 0x7b3c7058e49d209b93ae20949ffd81a5e1a else 0) else (if j = 661 then 0x7abc903ce39ba15be39c2416effd69a5dff else 0)))) else (if j < 666 then (if j < 664 then (if j < 663 then (if j = 662 then 0x817ae19cca94a08bdb8a1c980ffd98a8dd0 else 0) else (if j = 663 then 0x853d00e8c492a2fca36a1d56cffd79bd5ae else 0)) else (if j < 665 then (if j = 664 then 0x7dfba138d0975fab9baf1c16effd8ba4204 else 0) else (if j = 665 then 0x78793144f79e9f8b138c2516fffdaa99de9 else 0))) else (if j < 668 then (if j < 667 then (if j = 666 then 0x7c7b60e0fa99a12b5f891fd51ffda4aaddd else 0) else (if j = 667 then 0x76fb1101019e5ecac7b21f14cffd959e227 else 0)) else (if j < 669 then (if j = 668 then 0x75baa01916a3a16b437a2a54affd92a15f3 else 0) else (if j = 669 then 0x7afc606cf898a22bf37624d75ffd67ac1df else 0))))))

private def uHint (j : Nat) : Nat := (if j < 561 then (if j < 463 then (if j < 361 then (if j < 344 then (if j < 342 then (if j = 340 then 0x803ff876c2549c1b29378d5348dd4f7b726 else 0) else (if j < 343 then (if j = 342 then 0x803ff7de563f216c5181901409513774f28 else 0) else (if j = 343 then 0x803ff6d69c559c7c09839653e9114274318 else 0))) else (if j < 346 then (if j < 345 then (if j = 344 then 0x803ff81a6a4adffb7d7c87d508d55770b48 else 0) else (if j = 345 then 0x803ff706e3559cec0d26915478a14374b39 else 0)) else (if j < 360 then (if j = 346 then 0x803ff80e7c431b8bd5bd8f93e915726af28 else 0) else (if j = 360 then 0x80001602c09ad2da818069659a354ca9180 else 0)))) else (if j < 366 then (if j < 362 then (if j = 361 then 0x800016f68398523a21af6664fa2554ab18b else 0) else (if j < 363 then (if j = 362 then 0x800016027fa0166a4d8169e4ba493ead186 else 0) else (if j = 363 then 0x800014d2b89e96bae1706ca54a4141ab975 else 0))) else (if j < 459 then (if j < 368 then (if j = 366 then 0x8000165a9796947add746ba49a2d45ae57c else 0) else (if j = 368 then 0x8000159a8498959a79b869a53a1d53ac17b else 0)) else (if j < 460 then (if j = 459 then 0x800016de75a19348a9f062a639ddb97dde6 else 0) else (if j = 460 then 0x8000162e589e13d97e09616639bda5821f9 else 0))))) else (if j < 542 then (if j < 538 then (if j < 536 then (if j = 463 then 0x800016e679a390e82e2862a609f9d1785e2 else 0) else (if j < 537 then (if j = 536 then 0x8000161262c111b801fa99da59ccbe736f7 else 0) else (if j = 537 then 0x803ffbe6294f93f5530f4668691576cb57d else 0))) else (if j < 540 then (if j < 539 then (if j = 538 then 0x803ffa81f7431c75673d4b27f95159cfd6e else 0) else (if j = 539 then 0x803ffaf5b9609bb4e3164de868f941cfd8a else 0)) else (if j < 541 then (if j = 540 then 0x803ffb622159da047ae54b6678d15fd458d else 0) else (if j = 541 then 0x803ff9c584521ed60f5450e8c95148ced60 else 0)))) else (if j < 557 then (if j < 555 then (if j < 554 then (if j = 542 then 0x803ff95de85561f4ef134ee6893d32d518e else 0) else (if j = 554 then 0x803ffa725a421855fb004527396d7acb17c else 0)) else (if j < 556 then (if j = 555 then 0x803ffaca6754584566bb46a5c9117ccf192 else 0) else (if j = 556 then 0x803ff899fe4061662f3a4be779b943cdd79 else 0))) else (if j < 559 then (if j < 558 then (if j = 557 then 0x803ffa1e19441bf6170d4d65d91d81d4957 else 0) else (if j = 558 then 0x803ff98a1d589fb54ad54e25090956d618c else 0)) else (if j < 560 then (if j = 559 then 0x803ff825f348a2869b15516579615ed4961 else 0) else (if j = 560 then 0x803ff8ca5d3dddc6c2f048a5c9a575cbd7a else 0)))))) else (if j < 752 then (if j < 569 then (if j < 565 then (if j < 562 then (if j = 561 then 0x803ff9b9f04f1af68f144b67f96d6bc996c else 0) else (if j < 563 then (if j = 562 then 0x8038d7d979ffdd74c18f69986ef62060574 else 0) else (if j = 563 then 0x803777456affded5c56b6b9a0e71fd63d88 else 0))) else (if j < 567 then (if j < 566 then (if j = 565 then 0x803746ed9effe075754769d95e69f964d9b else 0) else (if j = 566 then 0x803745e9c5ffdef62d4a6c59be71fc5ed9d else 0)) else (if j < 568 then (if j = 567 then 0x8039e785a2ffdcd545636697df3a375b973 else 0) else (if j = 568 then 0x8037f611d0ffe055ed2f6998fe82095f5a1 else 0)))) else (if j < 573 then (if j < 571 then (if j < 570 then (if j = 569 then 0x8038e6cd95ffddc5e5676a191ece215c580 else 0) else (if j = 570 then 0x8036571597ffe13495706cd99e0ddd6a1ab else 0)) else (if j < 572 then (if j = 571 then 0x803786ad8bffe0c5a9586b59be31fb6499c else 0) else (if j = 572 then 0x8038173d7dffde94c99e6cd90e8a0a61d87 else 0))) else (if j < 631 then (if j < 630 then (if j = 573 then 0x8038577580ffe0e4c1696918ce7a0b64d90 else 0) else (if j = 630 then 0x800016c1e65ef15592795ae2b673228758d else 0)) else (if j < 632 then (if j = 631 then 0x80001859d43836e791e85922d6832b8957e else 0) else (if j = 632 then 0x80001475fa6deb67da855ba346873184d77 else 0))))) else (if j < 761 then (if j < 755 then (if j < 753 then (if j = 752 then 0x800014fe048ce52ca911589b39be3ebfd40 else 0) else (if j < 754 then (if j = 753 then 0x80001552108ea4ed34c9551b29c638c2949 else 0) else (if j = 754 then 0x80001442318b62dd9104579b79c629c4542 else 0))) else (if j < 757 then (if j < 756 then (if j = 755 then 0x800014ee2186634d650156daf9ca32c693a else 0) else (if j = 756 then 0x800014763680a2dd692759db99a62dc2942 else 0)) else (if j < 760 then (if j = 757 then 0x8000159a2895224bc9095a9d19c639b494b else 0) else (if j = 760 then 0x800014762c7b249eeccc52d9f9be27d0d41 else 0)))) else (if j < 778 then (if j < 766 then (if j < 762 then (if j = 761 then 0x800015723e8ca27d54ba559c29be2abfd53 else 0) else (if j = 762 then 0x8000148e407f20eeacec541b097e02d255a else 0)) else (if j < 767 then (if j = 766 then 0x80001805447d5fa6a72369d59a8e50a317d else 0) else (if j = 767 then 0x800017ad6186e2360ef36a55ca72549f989 else 0))) else (if j < 781 then (if j < 780 then (if j = 778 then 0x800018152d7ba015b37468143aaa50a5589 else 0) else (if j = 780 then 0x800017e13c8c61851b3d69142ac2579f193 else 0)) else (if j < 782 then (if j = 781 then 0x800018d5288a9d7607206bd48ad2609a588 else 0) else (if j = 782 then 0x800018b936971f1572f16cd45af26494d93 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 0 16 := by
  exact threshold_segment 298 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 16 16 := by
  exact threshold_segment 298 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 32 16 := by
  exact threshold_segment 298 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 48 16 := by
  exact threshold_segment 298 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 64 16 := by
  exact threshold_segment 298 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 80 16 := by
  exact threshold_segment 298 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 96 16 := by
  exact threshold_segment 298 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 112 16 := by
  exact threshold_segment 298 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 128 16 := by
  exact threshold_segment 298 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 144 16 := by
  exact threshold_segment 298 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 160 16 := by
  exact threshold_segment 298 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 176 16 := by
  exact threshold_segment 298 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 192 16 := by
  exact threshold_segment 298 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 208 16 := by
  exact threshold_segment 298 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 224 16 := by
  exact threshold_segment 298 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 240 16 := by
  exact threshold_segment 298 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 256 16 := by
  exact threshold_segment 298 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 272 16 := by
  exact threshold_segment 298 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 288 16 := by
  exact threshold_segment 298 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 304 16 := by
  exact threshold_segment 298 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 320 16 := by
  exact threshold_segment 298 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 336 16 := by
  exact threshold_segment 298 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 352 16 := by
  exact threshold_segment 298 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 368 16 := by
  exact threshold_segment 298 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 384 16 := by
  exact threshold_segment 298 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 400 16 := by
  exact threshold_segment 298 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 416 16 := by
  exact threshold_segment 298 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 432 16 := by
  exact threshold_segment 298 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 448 16 := by
  exact threshold_segment 298 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 464 16 := by
  exact threshold_segment 298 oHint uHint 464 16 (by decide) (by decide) (by decide +kernel)


private theorem pass480 :
    segment (fun k => checkPair 298 oHint uHint (298+k)) 480 5 := by
  exact threshold_segment 298 oHint uHint 480 5 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 298 299 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment (append_segment pass240 pass256) (append_segment pass272 pass288)) (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352))) (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)) (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)))))

end Row298

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
