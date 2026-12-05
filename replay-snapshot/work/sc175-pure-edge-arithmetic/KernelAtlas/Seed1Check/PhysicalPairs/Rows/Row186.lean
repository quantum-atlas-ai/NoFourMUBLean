import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row186

private def oHint (j : Nat) : Nat := (if j < 456 then (if j < 433 then (if j < 428 then (if j < 425 then (if j < 424 then (if j = 423 then 0xc188ca0bff6f2d5098bf876456e3d029d66 else 0) else (if j = 424 then 0xc1093977ff6e2db058f284a596b7e22a953 else 0)) else (if j < 426 then (if j = 425 then 0xc38aea07ff68ac615cb78261c777e12617c else 0) else (if j < 427 then (if j = 426 then 0xc4cbe9a3ff63add164cc80a7b6bfc629960 else 0) else (if j = 427 then 0xc68c29d7ff682f30a4c77c24e6f7dd30d5d else 0)))) else (if j < 430 then (if j < 429 then (if j = 428 then 0xc44b398be670ef1004fb84273697c234d3b else 0) else (if j = 429 then 0xc3ccf957ff612cc1cce07de67713ce2796b else 0)) else (if j < 431 then (if j = 430 then 0xc5cd3997ff64ae2118d97a23e73be72dd66 else 0) else (if j < 432 then (if j = 431 then 0xc58d192fff65afb088fb7aa80683df32d44 else 0) else (if j = 432 then 0xc750996fff556df294c772275763bd2b579 else 0))))) else (if j < 444 then (if j < 436 then (if j < 434 then (if j = 433 then 0xca0f3933ff5a6ed17cfa7b284733c72c546 else 0) else (if j = 434 then 0xcc50b987ff576f8178e672e577b3d230d57 else 0)) else (if j < 437 then (if j = 436 then 0xcb0d696fff65313018f178e9269bd835131 else 0) else (if j < 443 then (if j = 437 then 0xc98f3957ff57b041c0d373ab26abc32e953 else 0) else (if j = 443 then 0xc8159ffe2d66688584436d9cb8e3d57b48c else 0)))) else (if j < 446 then (if j < 445 then (if j = 444 then 0xc514effe4f6928251434701e2877bb79ca6 else 0) else (if j = 445 then 0xc6558ffe41666654fc7272dd98bfb37dc8b else 0)) else (if j < 447 then (if j = 446 then 0xc514dffe386367c528637cddd843b97509a else 0) else (if j < 448 then (if j = 447 then 0xc8969ffe4363e85590356c5dc8f3c278c99 else 0) else (if j = 448 then 0xc8161ffe4d60e8a50850791de85fbc730a7 else 0)))))) else (if j < 678 then (if j < 672 then (if j < 503 then (if j < 457 then (if j = 456 then 0xc7968ffe506026551473779e78a7a677896 else 0) else (if j = 457 then 0xc7d78ffe3e60a7a4c88271dca8dfb67c898 else 0)) else (if j < 504 then (if j = 503 then 0xc655effe06602845bc7a789c48c3c878088 else 0) else (if j < 506 then (if j = 504 then 0xc7d6affe275e27d5ac69781d78c3bb74c91 else 0) else (if j = 506 then 0xca185ffe165f2805548b70db493bca7d882 else 0)))) else (if j < 675 then (if j < 673 then (if j = 672 then 0x4d37fffd0438964d2975f79123cd89d7133 else 0) else (if j = 673 then 0x4ff37e410c4e96ccd193ffd3638980ba97a else 0)) else (if j < 676 then (if j = 675 then 0x44b69fdcde44568d316fffd2e30d63d355b else 0) else (if j < 677 then (if j = 676 then 0x4a777ffd1f30575d2d69f3143349a5d751a else 0) else (if j = 677 then 0x4eb46ec12c3bd76d0985ffd4c329a6bd94a else 0))))) else (if j < 685 then (if j < 680 then (if j < 679 then (if j = 678 then 0x51b19eb4d84b995c81a2ffd6f33585b1d73 else 0) else (if j = 679 then 0x4ab48fd0d13b58dcf98bffd5f2f97cc614a else 0)) else (if j < 682 then (if j = 680 then 0x4ff27f39043519bcc597ffd7f2e5a6b5149 else 0) else (if j < 684 then (if j = 682 then 0x41366ffcf93a577d495efcd5b2797dd4d3f else 0) else (if j = 684 then 0x52f0bffcb5369c9c3da5f9da230995b0158 else 0)))) else (if j < 717 then (if j < 714 then (if j = 685 then 0x4634cffcee2e995d4d7aff98226591c912d else 0) else (if j < 716 then (if j = 714 then 0x53ee8ffcc6311ecbd9a0f51b830d9ca9168 else 0) else (if j = 716 then 0x4671dfc4df325b0cf184ffd9f23190be548 else 0))) else (if j < 718 then (if j = 717 then 0x4470ff04e83edb8d096bffdc31d588b6d60 else 0) else (if j < 723 then (if j = 718 then 0x49f10ffce723dd0cfd87fc1c9235a2b513c else 0) else (if j = 723 then 0x46702f9cd82f1e5d1964ffde81ad93b1150 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 502 then (if j < 360 then (if j < 316 then (if j < 222 then (if j < 192 then (if j < 190 then (if j = 189 then 0x803ff5f6f864536b21ffc29496c5ff552a6 else 0) else (if j < 191 then (if j = 190 then 0x803ff5cb49851179a9adc11406421a57eae else 0) else (if j = 191 then 0x803ff46acb7558eb31eec5d785f5f4566a5 else 0))) else (if j < 194 then (if j < 193 then (if j = 192 then 0x803ff5e307801459d9c4c912d6c5fa5be90 else 0) else (if j = 193 then 0x803ff427188b14ba39d8d29565b5f658e95 else 0)) else (if j < 217 then (if j = 194 then 0x803ff5972a7715dad583c9139641f55baae else 0) else (if j = 217 then 0x8000189dd84fa6aa7dbd6c21176a699cd8f else 0)))) else (if j < 241 then (if j < 226 then (if j < 223 then (if j = 222 then 0x800018623b3d29da897c77e3365a719b57e else 0) else (if j = 223 then 0x800018fe2b38e73ab597752266c665a0176 else 0)) else (if j < 238 then (if j = 226 then 0x8000188a6a4466aa09787da2f65a599c57e else 0) else (if j = 238 then 0x800019bb057855166dc05e2a3b218091556 else 0))) else (if j < 313 then (if j < 265 then (if j = 241 then 0x800017cea55d5d88b1ec6aa86a699a93d51 else 0) else (if j = 265 then 0x80001507157ae6d8c11e64e92ac59495944 else 0)) else (if j < 314 then (if j = 313 then 0x800896169c7f70bb58013c218bba229658c else 0) else (if j = 314 then 0x8000160690843569203b22633cfa2b9a574 else 0))))) else (if j < 323 then (if j < 319 then (if j < 317 then (if j = 316 then 0x800016c63d88766620f922a20d223897580 else 0) else (if j < 318 then (if j = 317 then 0x80001662428ff285b5491ee2fd521f98589 else 0) else (if j = 318 then 0x800015667d8dedb914d01ca38d52129bd83 else 0))) else (if j < 321 then (if j < 320 then (if j = 319 then 0x800015da7d872b38751d1fa42cf2179a189 else 0) else (if j = 320 then 0x80001652428bb01495cf1e23fd2e249658a else 0)) else (if j < 322 then (if j = 321 then 0x800016ee0d8d7223c9e51da27d523394994 else 0) else (if j = 322 then 0x8000166a1296ed03524d1a233d8e179619d else 0)))) else (if j < 327 then (if j < 325 then (if j < 324 then (if j = 323 then 0x800017161d8d6ca531cb20a27d1a1f9719e else 0) else (if j = 324 then 0x800015d62497a7c502491b238d7e069919b else 0)) else (if j < 326 then (if j = 325 then 0x800016c63291a493d2971a23dd421396da7 else 0) else (if j = 326 then 0x800016d21597a8526ab414a34d9e1a949b1 else 0))) else (if j < 330 then (if j < 328 then (if j = 327 then 0x80001605fd9ee2538afc15235dc1fc981b6 else 0) else (if j = 328 then 0x8000167a1f9a1e04d6c418631d79ff999b3 else 0)) else (if j < 331 then (if j = 330 then 0x8000151a3b9f596806691b637d65ef9d1a3 else 0) else (if j = 331 then 0x800017060493e1d3eed118a2fd520b971be else 0)))))) else (if j < 397 then (if j < 367 then (if j < 363 then (if j < 361 then (if j = 360 then 0x80001649b68cdd999e443f99b8b2669de5e else 0) else (if j < 362 then (if j = 361 then 0x800017596b8c5bb996703b5aa88e619fe68 else 0) else (if j = 362 then 0x8000164554952179665843d9b832699ea69 else 0))) else (if j < 365 then (if j < 364 then (if j = 363 then 0x800014e1969162b9e247431858726ba0269 else 0) else (if j = 364 then 0x8000172d2894e0f8ce7a455aa7f2669b674 else 0)) else (if j < 366 then (if j = 365 then 0x8000165d6d8da149027343995846689c675 else 0) else (if j = 366 then 0x8000164d7b8ade5a0e5f3a9978a265a4663 else 0)))) else (if j < 371 then (if j < 369 then (if j < 368 then (if j = 367 then 0x800017394a8a6149066c43da98026b9de6a else 0) else (if j = 368 then 0x800015b9558c60f9ee823b58788665a3e78 else 0)) else (if j < 370 then (if j = 369 then 0x800017091a8921094e9e3d99c82665a0e7f else 0) else (if j = 370 then 0x80001724bd95e4b8baae465a4792679ce88 else 0))) else (if j < 377 then (if j < 376 then (if j = 371 then 0x800015d0ec9ce6690e854858f7c26d9da80 else 0) else (if j = 376 then 0x800015e552906569165b4c5947b26f9ca6f else 0)) else (if j < 378 then (if j = 377 then 0x800016d9268fe5284e824e1a077a6d99e7a else 0) else (if j = 378 then 0x800015852f8f24d96e8b50d8e75e5e9e681 else 0))))) else (if j < 492 then (if j < 419 then (if j < 416 then (if j = 397 then 0x803988a1cf33db1ffd8a3c8bad11ede2d9a else 0) else (if j < 417 then (if j = 416 then 0x800016261c9b20a2e72c12a49d9602969b6 else 0) else (if j = 417 then 0x800015d633a35843b35c10e47dc1f29a1b6 else 0))) else (if j < 489 then (if j < 420 then (if j = 419 then 0x800015c9f69e1a1573221ba3ad49ea9a9ba else 0) else (if j = 420 then 0x8000156e35a35a956ee01f64acfde796dbe else 0)) else (if j < 491 then (if j = 489 then 0x800016fe08d39227c9dc5c57ae0da16be40 else 0) else (if j = 491 then 0x800016522bca979709df5f182ddd9b6ce3b else 0)))) else (if j < 498 then (if j < 495 then (if j < 494 then (if j = 492 then 0x800016e636bb9596e6145e991d4da76d246 else 0) else (if j = 494 then 0x8000162604cf5557261b5d97cded996ba4a else 0)) else (if j < 497 then (if j = 495 then 0x8000154e27db5666d20260982e0d9269240 else 0) else (if j = 497 then 0x800015fa4abb9806d218619a2d0da06ca41 else 0))) else (if j < 500 then (if j < 499 then (if j = 498 then 0x80001659debbd7387e0d5d598d119f72a44 else 0) else (if j = 499 then 0x800015e9d0d153687e215d98ad859b6da4a else 0)) else (if j < 501 then (if j = 500 then 0x800015860cbf5a672a2660594d45966fa46 else 0) else (if j = 501 then 0x8000155207c058281e1d601a6cf19970242 else 0))))))) else (if j < 574 then (if j < 534 then (if j < 525 then (if j < 521 then (if j < 510 then (if j = 502 then 0x800015ea06b856c7a64a5f1a3cc99f6ee52 else 0) else (if j < 520 then (if j = 510 then 0x803f9711685e97ab631300626c2deb79f05 else 0) else (if j = 520 then 0x8004621bff94603970d44cf448365b69977 else 0))) else (if j < 523 then (if j < 522 then (if j = 521 then 0x8000126fac93e38930ed49b31872606dd74 else 0) else (if j = 522 then 0x8000130fd597a2c918a145352862646a173 else 0)) else (if j < 524 then (if j = 523 then 0x8000124baf93a3c920f44774785e686b56d else 0) else (if j = 524 then 0x80001237dea223d86cbc46f678626a64967 else 0)))) else (if j < 530 then (if j < 527 then (if j < 526 then (if j = 525 then 0x800012a3aa99e138ed00477458765f6b971 else 0) else (if j = 526 then 0x800013ab799d647830d94674d86a6768d74 else 0)) else (if j < 529 then (if j = 527 then 0x800013cf2893e488c91f4b7078925a72982 else 0) else (if j = 529 then 0x800013a74c9a664830f449b2c87a686b579 else 0))) else (if j < 532 then (if j < 531 then (if j = 530 then 0x8000133b149925e835504e309896606fd7a else 0) else (if j = 531 then 0x800013ffd87e60e964ce90564a6e9d6e963 else 0)) else (if j < 533 then (if j = 532 then 0x8000145b4c84e408c91e8dd6aa3a9270975 else 0) else (if j = 533 then 0x800013977a7be2a9912a89579a5e9473962 else 0))))) else (if j < 563 then (if j < 539 then (if j < 535 then (if j = 534 then 0x80001493947bdf89610e8e965a5a8d71572 else 0) else (if j < 537 then (if j = 535 then 0x80001547968f5e1830f499d51a36826a589 else 0) else (if j = 537 then 0x80001d1121891f95921bb211f9ae57599f4 else 0))) else (if j < 544 then (if j < 541 then (if j = 539 then 0x80001c3d108da315ba0da81319c65e5a5f8 else 0) else (if j = 541 then 0x80001b28fa8765266e329ad469be605ca11 else 0)) else (if j < 546 then (if j = 544 then 0x800014b3117e25e929288d57b9fe937296d else 0) else (if j = 546 then 0x8000155f66836298e4d89015da52916e17f else 0)))) else (if j < 568 then (if j < 565 then (if j < 564 then (if j = 563 then 0x80001bf9217023e6e62d5ce8399a99525c5 else 0) else (if j = 564 then 0x80001c09655964b65658576829aaab535c4 else 0)) else (if j < 566 then (if j = 565 then 0x80001c257d7462d649ed59aa294a9a569b6 else 0) else (if j = 566 then 0x80001a557d77a44749fd5828e96e8e5a1c5 else 0))) else (if j < 570 then (if j < 569 then (if j = 568 then 0x80001b61be8560e681a9582be906855cdae else 0) else (if j = 569 then 0x80001c69997b5d8689e75bab792e87571b2 else 0)) else (if j < 571 then (if j = 570 then 0x80001bb9416ce685e2425c2759a6ac535bc else 0) else (if j = 571 then 0x80001b6d6786a29695d85e29f94688581b4 else 0)))))) else (if j < 741 then (if j < 664 then (if j < 660 then (if j < 600 then (if j = 574 then 0x80001c95cf70a01545fa61ebd8c293561a6 else 0) else (if j < 659 then (if j = 600 then 0x8000136f5da123e7fd0c49f368965e6a577 else 0) else (if j = 659 then 0x803ffce62437eb56ed50ddc8dbc639419c6 else 0))) else (if j < 662 then (if j < 661 then (if j = 660 then 0x803ffc769518f2e61533d1471c8a2b481d6 else 0) else (if j = 661 then 0x803ffc264430ef458998d7c98bfa1d475cb else 0)) else (if j < 663 then (if j = 662 then 0x803ffd861f4ee4062d74e4084b3a37479c4 else 0) else (if j = 663 then 0x803ffd51fb48652605b7ec09cb0a3d401b0 else 0)))) else (if j < 668 then (if j < 666 then (if j < 665 then (if j = 664 then 0x803ffd0a58346ad5e969d9c7bbea2b495cf else 0) else (if j = 665 then 0x803ffd2e744de8363cf2db068b9a344b5e1 else 0)) else (if j < 667 then (if j = 666 then 0x803ffd9e6d47e555d13ee806db3643449cc else 0) else (if j = 667 then 0x803ffd36b137eb451525de860baa2d4b5dd else 0))) else (if j < 671 then (if j < 669 then (if j = 668 then 0x803ffc5a953b2f95f4eddcc6fbc230465df else 0) else (if j = 669 then 0x803ffcb2234f683491c9e90a1aee24461be else 0)) else (if j < 712 then (if j = 671 then 0x803ffc266b50ac6315bdf389ba5e01479db else 0) else (if j = 712 then 0x800015497fbd9e5adda6586349add5ab189 else 0))))) else (if j < 758 then (if j < 744 then (if j < 742 then (if j = 741 then 0x8039c82186b235c35d770053eea3298edb8 else 0) else (if j < 743 then (if j = 742 then 0x803a584958a7b5c399b700544e73478b1ae else 0) else (if j = 743 then 0x8038886d93b234d4452e0054de9f198d1c1 else 0))) else (if j < 754 then (if j < 753 then (if j = 744 then 0x8039f8b569aab5d239d30053ceab328edae else 0) else (if j = 753 then 0x803a3761d6b135c5ecba00550e7730899c2 else 0)) else (if j < 756 then (if j = 754 then 0x803a760e01b0354604ea00542ea33d8a5b4 else 0) else (if j = 756 then 0x803ab65de9a775e555320053fe9756891a6 else 0)))) else (if j < 767 then (if j < 760 then (if j < 759 then (if j = 758 then 0x8038d80d80acb45359b000539ec72d8edb0 else 0) else (if j = 759 then 0x8039e791bbaeb573f1560053aec73b8c9ab else 0)) else (if j < 762 then (if j = 760 then 0x803b56a1f3a5761710ae00556e4b54851b6 else 0) else (if j = 762 then 0x803bb60a18ac35174c9600553e874a861b1 else 0))) else (if j < 774 then (if j < 773 then (if j = 767 then 0x803a05ad8182bff6218150dbb823c868592 else 0) else (if j = 773 then 0x800015f2569ad71b817e4ce20a59bdb5d8e else 0)) else (if j < 780 then (if j = 774 then 0x800014e220add91bc97c50635a11bab4986 else 0) else (if j = 780 then 0x803935cd5887fff509d3509de7c3b66a191 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 186 oHint uHint (186+k)) 592 5 := by
  decide +kernel


theorem checked : Rows 186 187 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288))))) (append_segment (append_segment (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352)) (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432)))) (append_segment (append_segment (append_segment pass448 pass464) (append_segment pass480 (append_segment pass496 pass512))) (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))))))

end Row186

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
