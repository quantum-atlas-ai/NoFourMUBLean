import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row034

private def oHint (j : Nat) : Nat := (if j < 619 then (if j < 465 then (if j < 459 then (if j < 85 then (if j < 84 then (if j = 83 then 0xb46f3203ff017c7899711daf0c4cadeed0c else 0) else (if j = 84 then 0xaf70428397007c99997a1c6dfc38adf211d else 0)) else (if j < 440 then (if j = 85 then 0xb272c1b3fd017ff8ad460ab12c5490ff111 else 0) else (if j < 458 then (if j = 440 then 0xc32111b744a71b842af562be989992006ce else 0) else (if j = 458 then 0xbae29b697a11e7ac51e7a4e9a84801ae209 else 0)))) else (if j < 462 then (if j < 460 then (if j = 459 then 0xbc618b5d9317e62c45d4a569187801b1df3 else 0) else (if j < 461 then (if j = 460 then 0xb8a32abda212a7bb4a269ba9989801b220b else 0) else (if j = 461 then 0xb9a42b89821be70b55fa9e2a883801af215 else 0))) else (if j < 463 then (if j = 462 then 0xbae21aa58b0e284c7e00a72818b801b15f0 else 0) else (if j < 464 then (if j = 463 then 0xbc22db1d861b26fc01e8a5a8a89c01b25ee else 0) else (if j = 464 then 0xb8a2aac5930ca86bc6219f69488c01b0e09 else 0))))) else (if j < 578 then (if j < 575 then (if j < 508 then (if j = 465 then 0xb823da898210a96b962e9fe8b8ac01b1a05 else 0) else (if j < 509 then (if j = 508 then 0xbb622b498f11e79c09eea2e9388001b0600 else 0) else (if j = 509 then 0xb8e2aad9810729dbda299fa9089401b060d else 0))) else (if j < 576 then (if j = 575 then 0x2a5247287af1d8780a6b2ac78ac575ffeca else 0) else (if j < 577 then (if j = 576 then 0x2f51965cbbef5b78ce0635c6bac98cffe91 else 0) else (if j = 577 then 0x3bd1e75890e29a98e230338b2aa162ffe87 else 0)))) else (if j < 581 then (if j < 579 then (if j = 578 then 0x3950e79c92ea18e7a66a2d094b4959ffea1 else 0) else (if j < 580 then (if j = 579 then 0x3e50b6c4d6e91c0889f538c85b3566ffe74 else 0) else (if j = 580 then 0x4a1127c0acdd1b187a2637cc7b153effe66 else 0))) else (if j < 582 then (if j = 581 then 0x3a1076d0b7e4dc58e20433893b097cffe71 else 0) else (if j < 583 then (if j = 582 then 0x411077e876ded7b86e802acc4b3151ffe85 else 0) else (if j = 583 then 0x46cfd730cee0dac8c609360a8b6959ffe5d else 0)))))) else (if j < 632 then (if j < 625 then (if j < 622 then (if j < 620 then (if j = 619 then 0xb92f30061ea92b074a92493b898db5132bc else 0) else (if j < 621 then (if j = 620 then 0xbbaea005f9afad8746744c39aa15c813e96 else 0) else (if j = 621 then 0xbef25005fcb9ac96a27b3fbf1971b90bac9 else 0))) else (if j < 623 then (if j = 622 then 0xb3f0300604a42b178ab44fbab8c1de0f2ca else 0) else (if j < 624 then (if j = 623 then 0xafb00006339d67e7bac750b9c8b9b9172dd else 0) else (if j = 624 then 0xb62e8005e8a12cf7f6a24fb8e9b1ec0e2a3 else 0)))) else (if j < 628 then (if j < 626 then (if j = 625 then 0xae2ed005f09b6a9866be56b6c90deb136bf else 0) else (if j < 627 then (if j = 626 then 0xb872b005d5b32b3772a046fc2949d70baca else 0) else (if j = 627 then 0xbab1d005c2b02dd75a9f473c6971fa04eb1 else 0))) else (if j < 629 then (if j = 628 then 0xaeb3900601a12797dae54a3c7831d308f0c else 0) else (if j < 630 then (if j = 629 then 0xb1afe005d19f6c2822c55278e9060b08eba else 0) else (if j = 630 then 0xbf74a1969695a682ff63383ffa598002afb else 0))))) else (if j < 651 then (if j < 648 then (if j < 646 then (if j = 632 then 0xb76fb006419ee656b70d4f381a41de0b6a5 else 0) else (if j < 647 then (if j = 646 then 0x2fcf77304aeb9a08767d29895add6bffeb7 else 0) else (if j = 647 then 0x3d90f684c0e35d59a1d63d0a0a996fffe64 else 0))) else (if j < 649 then (if j = 648 then 0x49d056c8d7dedda975c83e8b3b014fffe50 else 0) else (if j < 650 then (if j = 649 then 0x490f9644f5dddf2a298a404a4b2566ffe36 else 0) else (if j = 650 then 0x40cf175c70e0dad9064830cbeaf955ffe7d else 0)))) else (if j < 654 then (if j < 652 then (if j = 651 then 0x3e0df7906fe8d787ee9728c9fbad4cffe9a else 0) else (if j < 653 then (if j = 652 then 0x490f38047ce41987ae74320bbb8d28ffe84 else 0) else (if j = 653 then 0x510f57c4a4db17391a48348d8b7534ffe54 else 0))) else (if j < 655 then (if j = 654 then 0x40cd56bcb5e75ba8c6153208dba565ffe6d else 0) else (if j < 657 then (if j = 655 then 0x520ed684fedb5c5a65973e0b7b894fffe2b else 0) else (if j = 657 then 0x530db710b9dd558a9214340d2bc140ffe3b else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 358 then (if j < 205 then (if j < 127 then (if j < 115 then (if j < 78 then (if j < 75 then (if j = 70 then 0x8000154677a0cff99a4e4767e8e140a5a57 else 0) else (if j < 76 then (if j = 75 then 0x800019c2a159daf68a3859e728953da6e2a else 0) else (if j = 76 then 0x800016fe757398982a6a546688bd38a3e50 else 0))) else (if j < 113 then (if j = 78 then 0x80001436da7c91c9de954ba73958f6a9e68 else 0) else (if j < 114 then (if j = 113 then 0x80001715a28e5e2732ad7ba2e89dc388dd0 else 0) else (if j = 114 then 0x80001779d29924d5d2288062f909ea7f5a2 else 0)))) else (if j < 122 then (if j < 117 then (if j = 115 then 0x80001901c0ae9e355e0e87a3a8ae0b6e5b5 else 0) else (if j < 118 then (if j = 117 then 0x800017b5cba15ab6827580a3c87de9795cf else 0) else (if j = 118 then 0x80001809cd941c965a7f82a3a859df7f5c5 else 0))) else (if j < 124 then (if j = 122 then 0x800017e58d7fa1578a807de2a8c1b48c1c6 else 0) else (if j < 126 then (if j = 124 then 0x800017a9dd951ff6ee2a7fa398ddda7ddbc else 0) else (if j = 126 then 0x800018adbd90a4861e068562f8f1e07e1a6 else 0))))) else (if j < 172 then (if j < 151 then (if j < 142 then (if j = 127 then 0x800017d2029161961a2582e3d8b9e57e5aa else 0) else (if j < 143 then (if j = 142 then 0x8000195d5a716b06a627979814f28095e0d else 0) else (if j = 143 then 0x800019554f66a9c75a4b979864ce889121a else 0))) else (if j < 165 then (if j = 151 then 0x80001a19126a297752509a98149a7d93621 else 0) else (if j < 168 then (if j = 165 then 0x80001cd8ce671e47829496dae57e3182e58 else 0) else (if j = 168 then 0x80001939b655e477c26698d965f26a75252 else 0)))) else (if j < 199 then (if j < 197 then (if j = 172 then 0x80397ffe3c1d2982aa094c9fda69d7b658e else 0) else (if j < 198 then (if j = 197 then 0x800018197d7a6f36e1dc949835128c9b5ef else 0) else (if j = 198 then 0x80001805b574ae179da39457e55a879d9e2 else 0))) else (if j < 201 then (if j < 200 then (if j = 199 then 0x8000180d8e6eac7801e4945895128d981f7 else 0) else (if j = 200 then 0x800018ed3e6eae673a10979814a29b96205 else 0)) else (if j < 204 then (if j = 201 then 0x800019218f6128a80a1397183522809360c else 0) else (if j = 204 then 0x80001981395be8088a559818c4ba828f625 else 0)))))) else (if j < 314 then (if j < 244 then (if j < 232 then (if j < 206 then (if j = 205 then 0x800019b56868a767c21d9898350a7194a15 else 0) else (if j < 231 then (if j = 206 then 0x800018f5566eec4811e29858050a79991ff else 0) else (if j = 231 then 0x803765b9fc307a98e5f17cde83a7ff42231 else 0))) else (if j < 242 then (if j = 232 then 0x8037b625f33d79985dde795f737bff4163e else 0) else (if j < 243 then (if j = 242 then 0x80001df0a46ddfe6169e919a95c62b85a5b else 0) else (if j = 243 then 0x80001b6d3970e0572a5396da65e63b81248 else 0)))) else (if j < 254 then (if j < 247 then (if j = 244 then 0x80001aed3e6fa346a2669299c6064f7da55 else 0) else (if j < 252 then (if j = 247 then 0x80001abd6e64a5e662529419063e5d79e4f else 0) else (if j = 252 then 0x80001c84b66e62a77a6095dac5ae4080a4e else 0))) else (if j < 259 then (if j = 254 then 0x80001e286c5e2276eea8939a759a3f80662 else 0) else (if j < 313 then (if j = 259 then 0x80001d60e965233562969499364a2e7e660 else 0) else (if j = 313 then 0x800483d6c27e4eaffd6b479f68953edf60c else 0))))) else (if j < 325 then (if j < 322 then (if j < 317 then (if j = 314 then 0x80001462c7754bef3dc3419fe86532e8211 else 0) else (if j < 320 then (if j = 317 then 0x80001466827e4f2d6e21479fd8513de1213 else 0) else (if j = 320 then 0x800014c2986dcf9c926546e0180142e221d else 0))) else (if j < 323 then (if j = 322 then 0x800014de627b91bbca6d4bdff8154cda61c else 0) else (if j < 324 then (if j = 323 then 0x8000159e7d768d8c9646481fc82150de217 else 0) else (if j = 324 then 0x800012f68b7ec9cf7646421f184127ef618 else 0)))) else (if j < 331 then (if j < 327 then (if j = 325 then 0x800015369c6bca9d0a80449fe7dd49e5e1d else 0) else (if j < 328 then (if j = 327 then 0x8000147250810e1cde7749df680d48e061c else 0) else (if j = 328 then 0x80001496897c467eda4442df481d3feae15 else 0))) else (if j < 356 then (if j < 347 then (if j = 331 then 0x800015fa6476ccdbf67a49dfa7f15ddb61d else 0) else (if j = 347 then 0x8036f66a2a445b3e5de152d5e7998effde5 else 0)) else (if j < 357 then (if j = 356 then 0x800547caac92e24bb00181e3190d6674a40 else 0) else (if j = 357 then 0x8000188aa0991e49a08b87a389496868646 else 0))))))) else (if j < 585 then (if j < 449 then (if j < 387 then (if j < 374 then (if j < 372 then (if j = 358 then 0x8001d6cade8ba02ce0017f24890d597064f else 0) else (if j < 373 then (if j = 372 then 0x800018da839362d844b888e24945626fe40 else 0) else (if j = 373 then 0x800019625b9a1d86c55b8d21a965796863c else 0))) else (if j < 375 then (if j = 374 then 0x800017d2a88c61698cb585632921686e247 else 0) else (if j < 385 then (if j = 375 then 0x8000198281949e96ad368e22293d7169e3a else 0) else (if j = 385 then 0x80001b0e925f5df649aca5a805f1d57b9a6 else 0)))) else (if j < 418 then (if j < 416 then (if j = 387 then 0x80001ace9c6b9b471978a52865d1db795ab else 0) else (if j < 417 then (if j = 416 then 0x800014c67670ce8c36a4491fb7b54de1a26 else 0) else (if j = 417 then 0x800013ee957507ee927b42df77c93eeda1d else 0))) else (if j < 419 then (if j = 418 then 0x800313b2ad70060ffe4a431e682130ef21d else 0) else (if j < 442 then (if j = 419 then 0x80001356777e069fc263411e48152df3e1d else 0) else (if j = 442 then 0x800018e66f9c16d7c5898b22b9518364240 else 0))))) else (if j < 455 then (if j < 452 then (if j < 450 then (if j = 449 then 0x80001a8e499a58332e5d979f5969986422f else 0) else (if j < 451 then (if j = 450 then 0x8000196e659419a6f9988ee20929846663c else 0) else (if j = 451 then 0x800019b2419a98055214916079619265636 else 0))) else (if j < 453 then (if j = 452 then 0x800019e64a925f55ed8290e0f9417c6aa36 else 0) else (if j < 454 then (if j = 453 then 0x800019ca53945ed49dd590204955886aa35 else 0) else (if j = 454 then 0x80001a1270989624463593e0f93d9363634 else 0)))) else (if j < 515 then (if j < 511 then (if j = 455 then 0x80001a32549a5153f2a597df6941a961a32 else 0) else (if j < 513 then (if j = 511 then 0x8000151ea05b79b8ace37d25d37b5240a72 else 0) else (if j = 513 then 0x800016ae665672f629da812603fb2f3fe6d else 0))) else (if j < 574 then (if j < 517 then (if j = 515 then 0x800017065957f3a59de38065c3ef344166b else 0) else (if j = 517 then 0x80001686565d793721347f2513b34d41a6c else 0)) else (if j < 584 then (if j = 574 then 0x803ff85793718be62a46a29174d735542a4 else 0) else (if j = 584 then 0x80001412b66b704c78747be573cf2c47a70 else 0)))))) else (if j < 644 then (if j < 636 then (if j < 596 then (if j < 593 then (if j = 585 then 0x8000157a8758f3b7ed808025f3cf373f273 else 0) else (if j < 594 then (if j = 593 then 0x8004c40aa476302de4017aa4241b1e4de69 else 0) else (if j = 594 then 0x8000158a784eb997018f7fa5c38b5839e7e else 0))) else (if j < 597 then (if j = 596 then 0x800016ba5664f575d59a80a583ef2f43a6b else 0) else (if j < 598 then (if j = 597 then 0x8000156e6e57fb96857a7da5a35f663b67f else 0) else (if j = 598 then 0x800017123e53f0e54e4b80e5b41f293fa75 else 0)))) else (if j < 640 then (if j < 637 then (if j = 636 then 0x800018626298e7b4d1786f24996a5180551 else 0) else (if j < 638 then (if j = 637 then 0x800018f648a3e464e9726f6419aa4e7e950 else 0) else (if j = 638 then 0x8000187aa48d29c57d1467a5b92e4785d65 else 0))) else (if j < 642 then (if j = 640 then 0x800018da559524c6354f6ce4a95a4080d6b else 0) else (if j < 643 then (if j = 642 then 0x800018ae199ce3c521c77523d96e4d7c954 else 0) else (if j = 643 then 0x800018c1f9a2a235a5c6742369a6477a55e else 0))))) else (if j < 703 then (if j < 670 then (if j < 645 then (if j = 644 then 0x80001939f6a7e00501e377e3499a487a951 else 0) else (if j < 663 then (if j = 645 then 0x800019026894e5e5096b7024b94e4a81557 else 0) else (if j = 663 then 0x803ffb75db51a356d618bf5b57fd6384dda else 0))) else (if j < 671 then (if j = 670 then 0x803ffcd2137523a33ddbcd9a37b57276df1 else 0) else (if j < 701 then (if j = 671 then 0x803ffb322153701401c5bfda28852687201 else 0) else (if j = 701 then 0x803ff46a77611e95cf915026f73cce7b3c8 else 0)))) else (if j < 708 then (if j < 705 then (if j = 703 then 0x803ff1ca04aed5d7e779526616fcfa79bb3 else 0) else (if j < 707 then (if j = 705 then 0x803ff549d98515670fa94e65b720fc777c6 else 0) else (if j = 707 then 0x800018164ea3260481a46fa449ae4e7f548 else 0))) else (if j < 745 then (if j < 709 then (if j = 708 then 0x800018d20bab5ee53ddc742359da3c7c155 else 0) else (if j = 709 then 0x800017ce05a3238549f473e399aa487b957 else 0)) else (if j < 747 then (if j = 745 then 0x803ff7886bc09585afec4a237714ea857cf else 0) else (if j = 747 then 0x80352c10019cdaa53f8d58a137853b86f44 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 34 oHint uHint (34+k)) 736 13 := by
  decide +kernel


theorem checked : Rows 34 35 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 (append_segment pass384 pass400)) (append_segment pass416 (append_segment pass432 pass448))) (append_segment (append_segment pass464 (append_segment pass480 pass496)) (append_segment pass512 (append_segment pass528 pass544)))) (append_segment (append_segment (append_segment pass560 (append_segment pass576 pass592)) (append_segment pass608 (append_segment pass624 pass640))) (append_segment (append_segment pass656 (append_segment pass672 pass688)) (append_segment pass704 (append_segment pass720 pass736))))))

end Row034

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
