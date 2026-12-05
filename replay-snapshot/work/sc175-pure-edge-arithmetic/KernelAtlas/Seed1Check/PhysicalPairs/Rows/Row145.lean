import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row145

private def oHint (j : Nat) : Nat := (if j < 452 then (if j < 372 then (if j < 193 then (if j < 191 then (if j < 190 then (if j = 189 then 0xa72e1aed851e526ffe2fd61d77e151a84ff else 0) else (if j = 190 then 0xa9efbb957f2e4ddffe16dc1d17ad50b24d2 else 0)) else (if j < 192 then (if j = 191 then 0xa32fba794727945ffe47d3df379945b18e6 else 0) else (if j = 192 then 0xa8ae7afd732691effe25d81e87ed4fad0d2 else 0))) else (if j < 356 then (if j < 194 then (if j = 193 then 0xa8310ae1513090cffe3ada1f07c947b6cab else 0) else (if j = 194 then 0xa3307b89881f90effe1ada1dd79536b5ce2 else 0)) else (if j < 357 then (if j = 356 then 0x399847578835e96984cf49ede21235ffd36 else 0) else (if j < 358 then (if j = 357 then 0x33d4168fa439e328c568482d50da4effd77 else 0) else (if j = 358 then 0x3956662ba034e82b38ab4a6f02022dffd31 else 0))))) else (if j < 441 then (if j < 374 then (if j < 373 then (if j = 372 then 0x3a1687ef852ce8b7316f49ecf1ae4effd40 else 0) else (if j = 373 then 0x3893f70b9c362207a9b94a6b20e261ffd7a else 0)) else (if j < 375 then (if j = 374 then 0x3792e6c7af2928f86d4a46adc13e60ffd4d else 0) else (if j = 375 then 0x3551973fb424aa37556b3e2cd0d284ffd73 else 0))) else (if j < 449 then (if j < 442 then (if j = 441 then 0x3a54f71f74316118f9ab4b2a81b244ffd6c else 0) else (if j = 442 then 0x3591d637a23d9a186e174ceb306e4fffd9b else 0)) else (if j < 450 then (if j = 449 then 0x3a8df6e3dd2526a70d9e3de92006bbfedac else 0) else (if j < 451 then (if j = 450 then 0x379076eba12563c815c6422a50e276ffd92 else 0) else (if j = 451 then 0x3ad0869bb9316027c9de4929606a7fffd9a else 0)))))) else (if j < 753 then (if j < 741 then (if j < 454 then (if j < 453 then (if j = 452 then 0x3b1337c38f21a837858f422a616a7bffd6c else 0) else (if j = 453 then 0x3ad11763c126a6f681b444eb50a291ffd6c else 0)) else (if j < 455 then (if j = 454 then 0x390cb68bd925e666ddc63e2ab006b0f8db5 else 0) else (if j = 455 then 0x3f0b8653dc2523b7a9cb41a7b006b8f95ce else 0))) else (if j < 743 then (if j < 742 then (if j = 741 then 0xfca41285d7fd7ff6041e8401df8be50f9f2 else 0) else (if j = 742 then 0xff24531da2fffed6601d8c002ecbff0aa16 else 0)) else (if j < 744 then (if j = 743 then 0xf026a36a07e77e768c017dc43f2fb015614 else 0) else (if j < 752 then (if j = 744 then 0xfae5a399a9fffdb55c4881833f07ee1f1b9 else 0) else (if j = 752 then 0xec6332d606e83bb7d0018e426dfba513e50 else 0))))) else (if j < 758 then (if j < 755 then (if j < 754 then (if j = 753 then 0xd8a343c636ce3888800188071d275424a5c else 0) else (if j = 754 then 0xe022d27e48dab878c8019582bd5b5a1f274 else 0)) else (if j < 756 then (if j = 755 then 0xece4a30a0ee03be7ec0193c0ae0f900ca83 else 0) else (if j < 757 then (if j = 756 then 0xdee3134a27ddf678d0019bc1fc8f5e27a73 else 0) else (if j = 757 then 0xf0e5e23638e93dc714018b013f479110a3f else 0)))) else (if j < 760 then (if j < 759 then (if j = 758 then 0xffa59281c5fdfeb57c648d001fc7d20cdf8 else 0) else (if j = 759 then 0xf3e722de0bedfc56d4188e801ee7af1462e else 0)) else (if j < 761 then (if j = 760 then 0xcee2344a40c1b489a00192070bd72f2e685 else 0) else (if j < 762 then (if j = 761 then 0xce63e4265ac2f58904018b87dc931d32664 else 0) else (if j = 762 then 0xd022e3e662bdb3b9f00195c50c4b182e693 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 388 then (if j < 283 then (if j < 272 then (if j < 238 then (if j < 164 then (if j < 156 then (if j = 155 then 0x80001aed7ba81af6fdc7b11829bd9f6aa16 else 0) else (if j = 156 then 0x80001ba9579d9825e65ab0d8c981996ea12 else 0)) else (if j < 172 then (if j = 164 then 0x80001b716aa59ae629fab0d899d1996f200 else 0) else (if j = 172 then 0x803ffaab991baa752956b893d7fd4376acb else 0))) else (if j < 251 then (if j < 241 then (if j = 238 then 0x803fc6ce50e91f0006697fa3314de7dbe29 else 0) else (if j = 241 then 0x803ff505c7d0e522caad81629165ddd0e54 else 0)) else (if j < 265 then (if j = 251 then 0x803ab187ff9fddb685a79c502bd17d48eff else 0) else (if j = 265 then 0x803ff4a9d3e4a6d30a4089e00171cfcc27e else 0)))) else (if j < 276 then (if j < 274 then (if j < 273 then (if j = 272 then 0x800017825dad42fa763d9823281a436359d else 0) else (if j = 273 then 0x8008d6da6ea4401c4e348f62582a3a69db7 else 0)) else (if j < 275 then (if j = 274 then 0x800019a66298d595be079ea4c79e2f615a2 else 0) else (if j = 275 then 0x8000184e6a9c8ea8660a992437ee3d605a3 else 0))) else (if j < 279 then (if j < 277 then (if j = 276 then 0x8000177266ac838b320497e3283a465f1a4 else 0) else (if j = 277 then 0x8000198e7b97108769df9de4d7e2365e997 else 0)) else (if j < 280 then (if j = 279 then 0x800019c65d992004b9a09fe4e7722e5d9b4 else 0) else (if j < 282 then (if j = 280 then 0x80001922709d96d71d9d9ce487ea375b9a9 else 0) else (if j = 282 then 0x80001a524e93a19381d7a265271627611b5 else 0)))))) else (if j < 307 then (if j < 293 then (if j < 285 then (if j < 284 then (if j = 283 then 0x80001a567a8e9f3489a2a265f75a2b5c5a6 else 0) else (if j = 284 then 0x80001a125f982853dd46a2a4f7162b5bdc5 else 0)) else (if j < 291 then (if j = 285 then 0x80001ad6669aec721134a765d6be255b5c0 else 0) else (if j = 291 then 0x80001a7e59916354457da525073e285bdb5 else 0))) else (if j < 302 then (if j < 300 then (if j = 293 then 0x800017815d8d1e8653108e5488c65439f21 else 0) else (if j = 300 then 0x800016a5579555c74b7d8d5338d25935747 else 0)) else (if j < 305 then (if j = 302 then 0x800017317a88196677638e5348a65837745 else 0) else (if j < 306 then (if j = 305 then 0x8000166d78915c664f4d8c1338d2603633f else 0) else (if j = 306 then 0x80001651459b4b588fe38dd298ba5e32f5d else 0))))) else (if j < 312 then (if j < 309 then (if j < 308 then (if j = 307 then 0x800fd4e600a00d8ffd6e86188826335caba else 0) else (if j = 308 then 0x8000164e7ba981ac860e9463483a4d5edaa else 0)) else (if j < 310 then (if j = 309 then 0x800018d27d9196f7a5af9a6507d23a5d5a7 else 0) else (if j = 310 then 0x800019ba8d9021b5c53a9f65f78631599ad else 0))) else (if j < 384 then (if j < 348 then (if j = 312 then 0x800019a27198a215b9389e2517b2335b1ad else 0) else (if j = 348 then 0x800ab4c606a00abffd9d8897183a3f526e3 else 0)) else (if j < 385 then (if j = 384 then 0x80001a4d754a68877660a713c596457d695 else 0) else (if j < 386 then (if j = 385 then 0x80001a49954ee5871e76a913b5763082298 else 0) else (if j = 386 then 0x800019b1a35064d7ca68a3d425ba3282e8d else 0))))))) else (if j < 667 then (if j < 523 then (if j < 467 then (if j < 420 then (if j < 397 then (if j = 388 then 0x800019ed69516658724fa51475b63d7fe86 else 0) else (if j = 397 then 0x803ffc2dcb659f35d62dd59ce6a5e5679b4 else 0)) else (if j < 466 then (if j = 420 then 0x803ff9b12f980ca7477fa19b22310cb3756 else 0) else (if j = 466 then 0x800019a9ae582396ae9ca61425721f842a4 else 0))) else (if j < 470 then (if j < 469 then (if j = 467 then 0x800019d17a55a3779a98a813c56a2082aaa else 0) else (if j = 469 then 0x80001991a860e0076691a614d56a1188299 else 0)) else (if j < 516 then (if j = 470 then 0x8000194dba58601762b2a513e57e0d88ea7 else 0) else (if j = 516 then 0x800013d22e93e95e58655dde56e213d2992 else 0)))) else (if j < 662 then (if j < 594 then (if j < 592 then (if j = 523 then 0x8000141a7996e8c97d3a65a108d24e8a9b4 else 0) else (if j = 592 then 0x8002b349fbac633ffc4f579ed7420fd9572 else 0)) else (if j < 618 then (if j = 594 then 0x800013261b9b290ea8775b1e96fa13d797e else 0) else (if j = 618 then 0x803ff5ea35a160c3b2d77858e96e820b791 else 0))) else (if j < 664 then (if j < 663 then (if j = 662 then 0x800018ae4da5d345b64f7462d8b56481e6a else 0) else (if j = 663 then 0x8000178a47a6d2f5ee946f2288d17182e6a else 0)) else (if j < 665 then (if j = 664 then 0x8000188e6a91994592347aa37879607ca6f else 0) else (if j < 666 then (if j = 665 then 0x800018de749f56a59e0577e398955a80e65 else 0) else (if j = 666 then 0x8000189281a292a58a437423e8955e8066d else 0)))))) else (if j < 768 then (if j < 711 then (if j < 669 then (if j < 668 then (if j = 667 then 0x800018faa491d914de0e7ae4c865517d66b else 0) else (if j = 668 then 0x800017ce86949ac5ae1f76644899607fe5d else 0)) else (if j < 710 then (if j = 669 then 0x8000178255a79654e69071a288c96182e71 else 0) else (if j = 710 then 0x803ff6adcadc1bd5162093d15d11ab3d6c7 else 0))) else (if j < 763 then (if j < 712 then (if j = 711 then 0x80001b295d4e68566e76af5984826758ecf else 0) else (if j = 712 then 0x800019353f6ea7e70673ac99e4b2565a6cd else 0)) else (if j < 764 then (if j = 763 then 0x80001d75d318a9663e3daf5854be6d5e2bc else 0) else (if j < 765 then (if j = 764 then 0x80072e1a1e0067f63e45a5d9f56e5366294 else 0) else (if j = 765 then 0x800a9e223700689642209f1a25e24d6d279 else 0))))) else (if j < 772 then (if j < 770 then (if j < 769 then (if j = 768 then 0x80001aad994d27372643ad58d4ea5d5e2bc else 0) else (if j = 769 then 0x80001ce5952a6716168ab059a47a6558ed1 else 0)) else (if j < 771 then (if j = 770 then 0x80001aad8451e4d6f677ad59d4c6525c2c9 else 0) else (if j = 771 then 0x800019858c5fa676ce72a9d9e4c2585cacc else 0))) else (if j < 775 then (if j < 773 then (if j = 772 then 0x80001bc5cd2b6716e661ac1864e6655d2c8 else 0) else (if j = 773 then 0x80001a15c04f24378653aad925224d606ba else 0)) else (if j < 776 then (if j = 775 then 0x80001b79b34427a5ca69aa99d492675e2c4 else 0) else (if j < 777 then (if j = 776 then 0x80001bb5d63724b6a265ab19a4f255612b4 else 0) else (if j = 777 then 0x80001c32082a2726ba1ea8d8e54e5f6728f else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 145 oHint uHint (145+k)) 624 14 := by
  decide +kernel


theorem checked : Rows 145 146 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304))))) (append_segment (append_segment (append_segment (append_segment pass320 pass336) (append_segment pass352 (append_segment pass368 pass384))) (append_segment (append_segment pass400 pass416) (append_segment pass432 (append_segment pass448 pass464)))) (append_segment (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))) (append_segment (append_segment pass560 pass576) (append_segment pass592 (append_segment pass608 pass624))))))

end Row145

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
