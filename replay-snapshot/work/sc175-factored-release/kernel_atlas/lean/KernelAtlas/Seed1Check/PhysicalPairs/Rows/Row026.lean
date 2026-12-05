import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row026

private def oHint (j : Nat) : Nat := (if j < 620 then (if j < 509 then (if j < 462 then (if j < 459 then (if j < 458 then (if j = 440 then 0xb9a3821324a05b14e2f168fda8619f006c7 else 0) else (if j = 458 then 0xb5e34b498417a74bd1f3a369281401aea24 else 0)) else (if j < 460 then (if j = 459 then 0xb7623b419b1d260bc5dfa468883c01b1612 else 0) else (if j < 461 then (if j = 460 then 0xb323eaa1ab18276ad2309b29285801b1629 else 0) else (if j = 461 then 0xb3a4db5d8b2126bad6099d29f80001af232 else 0)))) else (if j < 464 then (if j < 463 then (if j = 462 then 0xb622ba95931427fbfe08a5e7987801b120f else 0) else (if j = 463 then 0xb6a38b018f2026db7df5a428185801b2210 else 0)) else (if j < 465 then (if j = 464 then 0xb3a35aad9e12a7fb462a9e68d84c01b0a26 else 0) else (if j < 508 then (if j = 465 then 0xb2a48a75901668eb0a389e68586801b1226 else 0) else (if j = 508 then 0xb5e2fb299a17673b85fba168c84001afe20 else 0))))) else (if j < 579 then (if j < 576 then (if j < 575 then (if j = 509 then 0xb2e3bab9950d292b3e369d28c85401afa2f else 0) else (if j = 575 then 0x2810c6b088f79907568933815b2993ffed3 else 0)) else (if j < 577 then (if j = 576 then 0x2d9035d8cdf4dc7826193dc0ab25adffe99 else 0) else (if j < 578 then (if j = 577 then 0x3b90c7049ee55b584a453cc5faf174ffe8f else 0) else (if j = 578 then 0x390fa748a1edd966ee8736c38ba16cffeab else 0)))) else (if j < 582 then (if j < 580 then (if j = 579 then 0x3e4f9664e9ecdce7e2084242bb857bffe7f else 0) else (if j < 581 then (if j = 580 then 0x4b90478cbcde1b97e63b42478b5946ffe71 else 0) else (if j = 581 then 0x394f1668c8e91da836143bc3ab5d96ffe79 else 0))) else (if j < 583 then (if j = 582 then 0x41cf47ac83e11857be9c35072b855effe8d else 0) else (if j < 619 then (if j = 583 then 0x480ec6e8e1e39bb81a1a40053bb567ffe67 else 0) else (if j = 619 then 0xb6ad8039f0a7aca7ce82553a39a1e5006ba else 0)))))) else (if j < 646 then (if j < 625 then (if j < 622 then (if j < 621 then (if j = 620 then 0xb96d6025cfadef17b66956b8ea21f40069c else 0) else (if j = 621 then 0xb6ef60c9cdb3ad174267507bc95dee006bb else 0)) else (if j < 623 then (if j = 622 then 0xaf6e8061dba22be7f6a85ab998c60a006c2 else 0) else (if j < 624 then (if j = 623 then 0xadeee006049da98826c15a3998cde902ada else 0) else (if j = 624 then 0xb2acf061c69eadd85a925ab799b211006a1 else 0)))) else (if j < 628 then (if j < 626 then (if j = 625 then 0xabee2005cf9b2b78b6bf5eb718fe1300ec1 else 0) else (if j < 627 then (if j = 626 then 0xb0f020b9afae2b87e6925579c92608006be else 0) else (if j = 627 then 0xb1aeb101a5a9ad47da865738d94a21006a3 else 0))) else (if j < 629 then (if j = 628 then 0xa770a0d1d49e27f846ce58f9c83207006ee else 0) else (if j < 632 then (if j = 629 then 0xabedf0a5b59c6c1876b35db728f22e006af else 0) else (if j = 632 then 0xb32dd06619a0264756f458b74a2e040069a else 0))))) else (if j < 651 then (if j < 648 then (if j < 647 then (if j = 646 then 0x2d4db6b854f19ad7b29d31435b4588ffec1 else 0) else (if j = 647 then 0x3d4fd618d2e6de7911e34544eae585ffe6c else 0)) else (if j < 649 then (if j = 648 then 0x4b0f7678ebe09e98e9d548464b455cffe5a else 0) else (if j < 650 then (if j = 649 then 0x4a0e95e10ce02099a18e48856b6978ffe3f else 0) else (if j = 650 then 0x40cdc7087ce41bd85a603986ab5167ffe85 else 0)))) else (if j < 654 then (if j < 652 then (if j = 651 then 0x3dcc77387ced58271ab932841c115fffea5 else 0) else (if j < 653 then (if j = 652 then 0x4a4e37c48be699b702933d065bd931ffe91 else 0) else (if j = 653 then 0x534e8798b4dc1798825f3fc8abc138ffe5e else 0))) else (if j < 655 then (if j = 654 then 0x408bc64cc7ec5cf7fa293ac2ec057effe78 else 0) else (if j < 657 then (if j = 655 then 0x544e063915dcdd99dd9d48069bcd59ffe35 else 0) else (if j = 657 then 0x55ccd6ccccdf561a0a223ec84c1547ffe43 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 417 then (if j < 204 then (if j < 122 then (if j < 78 then (if j < 72 then (if j < 70 then (if j = 67 then 0x80001a1e6e581c27ae0066e2f855719aa48 else 0) else (if j = 70 then 0x8000153a61a05149825c57a428c95a98275 else 0)) else (if j < 75 then (if j = 72 then 0x80001afa6f3c9f57521a6ae2c841629ce45 else 0) else (if j < 76 then (if j = 75 then 0x800019b28d595c267246672418815799e45 else 0) else (if j = 76 then 0x800016ea647399881a775fe438b14c98a64 else 0)))) else (if j < 115 then (if j < 113 then (if j = 78 then 0x80001436c47d52e9be9c52e6f94cffa226a else 0) else (if j < 114 then (if j = 113 then 0x80001749908e5d9762b2861e98a1b78a9f0 else 0) else (if j = 114 then 0x800017adc198e446062c8a1ea901e3805c7 else 0))) else (if j < 117 then (if j = 115 then 0x80001929acae1dc59615911f68b2076e5d6 else 0) else (if j < 118 then (if j = 117 then 0x800017e1b9a11a26b67b8a9f8885e17a1ee else 0) else (if j = 118 then 0x80001831bb93dc0692848c5f6861d6801e6 else 0))))) else (if j < 151 then (if j < 127 then (if j < 124 then (if j = 122 then 0x800018157c7fa0d7ba84881e58c5a78e1e7 else 0) else (if j < 126 then (if j = 124 then 0x800017d5cd949f67222e895f68d9d37e9de else 0) else (if j = 126 then 0x800018d9ac9063f6560a8e5eb8edd97f1ca else 0))) else (if j < 142 then (if j = 127 then 0x800017f9f390611652288b9fc8b1df7edcd else 0) else (if j < 143 then (if j = 142 then 0x800019bd4f6ceaa6863a9f9414aa9a91239 else 0) else (if j = 143 then 0x800019b5446169573a609f94948aa38ba45 else 0)))) else (if j < 199 then (if j < 196 then (if j = 151 then 0x80001a75076568f72e66a294545a958ea49 else 0) else (if j < 197 then (if j = 196 then 0x800019318071289762049c54d502859462c else 0) else (if j = 197 then 0x8000187574762ed6c1eb9c1444caa79621d else 0))) else (if j < 200 then (if j = 199 then 0x80001865866a2c07e1f59bd4d4cea692623 else 0) else (if j < 201 then (if j = 200 then 0x800019493569edf712259f54445eb690231 else 0) else (if j = 201 then 0x80001979865c6847e6269f1454e2988e636 else 0)))))) else (if j < 324 then (if j < 259 then (if j < 231 then (if j < 205 then (if j = 204 then 0x800019dd2f56a7786a6c9fd5347e9a89e4d else 0) else (if j = 205 then 0x80001a0d5e642707a230a05464ca879063d else 0)) else (if j < 232 then (if j = 231 then 0x803525aa083977f8e9ee851b843bff3a63a else 0) else (if j < 240 then (if j = 232 then 0x8035760e014537186ddb829c6413ff39645 else 0) else (if j = 240 then 0x8035c569864636d9c22b875ce3efff36243 else 0)))) else (if j < 314 then (if j < 292 then (if j = 259 then 0x80001d60f160a38536a69c15164e5474a86 else 0) else (if j < 313 then (if j = 292 then 0x80001989cd6d5cc8e6177f232631758de9b else 0) else (if j = 313 then 0x800403e6bc7d4ffffd5f539b48793adf629 else 0))) else (if j < 317 then (if j = 314 then 0x80001486bb744dbf15b94fdb984135e5a2e else 0) else (if j < 320 then (if j = 317 then 0x8000148a757dd09d361f549bf83540dde2f else 0) else (if j = 320 then 0x800014e28c6d50ec626553dc27e946df636 else 0))))) else (if j < 359 then (if j < 328 then (if j < 325 then (if j = 324 then 0x800013127f7e4b0f3e464f1b082d24ede33 else 0) else (if j < 327 then (if j = 325 then 0x8000154e8f6b8becd681519be7cd4be2e36 else 0) else (if j = 327 then 0x8000148a44810f1caa7b55dbb80149dd236 else 0))) else (if j < 347 then (if j = 328 then 0x800014ae7c7c07de9e464f9b580d3ee8630 else 0) else (if j < 357 then (if j = 347 then 0x803566623d43db8e11df5c5347cd7affdf0 else 0) else (if j = 357 then 0x800018c693999e3920a8949eb95d7e63a58 else 0)))) else (if j < 374 then (if j < 372 then (if j = 359 then 0x800017d68c90624a348a8fde9939756c25c else 0) else (if j < 373 then (if j = 372 then 0x800019267493a2f798db955d7959766ba53 else 0) else (if j = 373 then 0x800019a24f9a9d263181991ce9799163a50 else 0))) else (if j < 375 then (if j = 374 then 0x80001822998d2188ecd5921e79357d6a259 else 0) else (if j < 416 then (if j = 375 then 0x800019c27394de86115c9a5d49498c6524e else 0) else (if j = 416 then 0x800014d66b70cf7c06a8551bd7b14fdee3e else 0))))))) else (if j < 569 then (if j < 455 then (if j < 449 then (if j < 419 then (if j < 418 then (if j = 417 then 0x80001402897508fe627f4fdb57c13deb638 else 0) else (if j = 418 then 0x8002b3aea66f86dffe484b5bc81d22f222b else 0)) else (if j < 441 then (if j = 419 then 0x8000136a6b7e07af8e664cdaa80d25f3634 else 0) else (if j < 442 then (if j = 441 then 0x800018d664945e18b50694de393d8765e57 else 0) else (if j = 442 then 0x8000191a649d56075dab971e19619b5f253 else 0)))) else (if j < 452 then (if j < 450 then (if j = 449 then 0x80001ac2419a1792a286a29a3971b75f648 else 0) else (if j < 451 then (if j = 450 then 0x800019aa5994d9066dbf9add59359f61250 else 0) else (if j = 451 then 0x800019ea379b1734ce3d9c9b9971ac60a4d else 0))) else (if j < 453 then (if j = 452 then 0x80001a263d929f354da89c5c39519565e4b else 0) else (if j < 454 then (if j = 453 then 0x80001a0e48945e93f9fc9b1b6965a266a4a else 0) else (if j = 454 then 0x80001a4a67991563be609f5bf945b35e64a else 0))))) else (if j < 563 then (if j < 537 then (if j < 513 then (if j = 455 then 0x80001a5e4e9a502376d2a2da4945ca5ca4b else 0) else (if j < 515 then (if j = 513 then 0x800016b25e55737629dc87a343eb5c3627d else 0) else (if j = 515 then 0x800017124e5733f595e88722e3e75f3867b else 0))) else (if j < 539 then (if j = 537 then 0x8035dffd3e87d585a9e0dd1c169e354edb2 else 0) else (if j < 562 then (if j = 539 then 0x8036fffd339018457da9e39b268e1d565a6 else 0) else (if j = 562 then 0x803ff84b5976cae74239a20af55b8057297 else 0)))) else (if j < 566 then (if j < 564 then (if j = 563 then 0x803ff812f76f0d67ae85ac4d049b8448ab7 else 0) else (if j < 565 then (if j = 564 then 0x803ff72f5e5a90a7c270a94ac53b5b5a6a0 else 0) else (if j = 565 then 0x803ff873656acd970237accb84fb6f4c6b9 else 0))) else (if j < 567 then (if j = 566 then 0x803ff77b6a598c280e8ab38b64a76f4aabe else 0) else (if j < 568 then (if j = 567 then 0x803ff967c27783e751f1a5cab5678450a9d else 0) else (if j = 568 then 0x803ff8eba96b4866f22ab1cb04d37746ec4 else 0)))))) else (if j < 671 then (if j < 574 then (if j < 571 then (if j < 570 then (if j = 569 then 0x803ff8db74734527924fac4c04cb8e47ab2 else 0) else (if j = 570 then 0x803ff74b1a76d3860a7da80c84e35b52ebf else 0)) else (if j < 572 then (if j = 571 then 0x803ff873247e4b26ae65ae4d246f87416d0 else 0) else (if j < 573 then (if j = 572 then 0x803ff77f21800d06b67fa40c74eb7c52eab else 0) else (if j = 573 then 0x803ff8ef5c890b55d618a58c6503804a2bd else 0)))) else (if j < 598 then (if j < 593 then (if j = 574 then 0x803ff7f3a3748ca65e2ba58b557b57572a3 else 0) else (if j < 596 then (if j = 593 then 0x8005940e9c76704df4017f6194373c49a6e else 0) else (if j = 596 then 0x800016c24c6435f5cd9d8722c3e35b3a679 else 0))) else (if j < 637 then (if j = 598 then 0x8000171a3452f1554651872344135436283 else 0) else (if j < 670 then (if j = 637 then 0x8000190e2aa363c51d877da0c95e5c74579 else 0) else (if j = 670 then 0x803ffcfa2573628391c2cdd88779717fdf8 else 0))))) else (if j < 706 then (if j < 703 then (if j < 700 then (if j = 671 then 0x803ffb623251eee451acc198583d2091207 else 0) else (if j < 701 then (if j = 700 then 0x803ff3ced1619797536b63a2f71cf768be4 else 0) else (if j = 701 then 0x803ff48a65621e25c7a064e1e72cdb71fe2 else 0))) else (if j < 704 then (if j = 703 then 0x803ff201fdaa95e7c78866a136ed0b6f3ce else 0) else (if j < 705 then (if j = 704 then 0x803ff471d1a295d64f9961a0c6fcf375be2 else 0) else (if j = 705 then 0x803ff549d7835596f7b36320c7150b6dfdd else 0)))) else (if j < 746 then (if j < 707 then (if j = 706 then 0x803efa34908d59346fff5d1f0734e87d7e6 else 0) else (if j < 745 then (if j = 707 then 0x8000183232a2e544bdb57d20f9625b75d73 else 0) else (if j = 745 then 0x803ff75885ba55b5b3f35e9ea714f57d3e2 else 0))) else (if j < 747 then (if j = 746 then 0x803bf92801c2d7b507e85e5db750f98afa6 else 0) else (if j < 749 then (if j = 747 then 0x8036ebec019b1a4523aa641df7813083366 else 0) else (if j = 749 then 0x80350c28019a5b54db9c62dd77ad268e747 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 26 oHint uHint (26+k)) 752 5 := by
  decide +kernel


theorem checked : Rows 26 27 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment pass720 (append_segment pass736 pass752))))))

end Row026

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
