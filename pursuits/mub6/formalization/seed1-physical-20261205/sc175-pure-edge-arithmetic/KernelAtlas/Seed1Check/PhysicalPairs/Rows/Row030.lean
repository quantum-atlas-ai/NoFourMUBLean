import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row030

private def oHint (j : Nat) : Nat := (if j < 621 then (if j < 575 then (if j < 462 then (if j < 440 then (if j < 85 then (if j = 83 then 0xb1afd19ffb007e28159820f01bc8cbe890a else 0) else (if j = 85 then 0xac3241b7da06fff8217815311b90c4f1d19 else 0)) else (if j < 458 then (if j = 440 then 0xbbe1c227239f5bd4c2ee65fd9851af006c7 else 0) else (if j < 459 then (if j = 458 then 0xb922fb898d0f275bbe039baac83001b1217 else 0) else (if j = 459 then 0xba620b71a614a5dbadf59baa785801b3e04 else 0)))) else (if j < 465 then (if j < 464 then (if j = 462 then 0xb9625ac59b0ba7fbf21b9e69389001b45fe else 0) else (if j = 464 then 0xb6e30adda50a67fb3e3b96ea686c01b3e17 else 0)) else (if j < 508 then (if j = 465 then 0xb6642aa5960ee8db0a489769d88401b4a14 else 0) else (if j < 509 then (if j = 508 then 0xb962bb5da40ee71b7a0d996a886001b2612 else 0) else (if j = 509 then 0xb6a33aed9805294b4a4396aa287401b321d else 0))))) else (if j < 580 then (if j < 577 then (if j < 576 then (if j = 575 then 0x239266ac92fd96c7c66e37c01b519eff2c4 else 0) else (if j = 576 then 0x2a51f5dcd9f859f89a0943401b3db6fd687 else 0)) else (if j < 578 then (if j = 577 then 0x369216e8a7ec5908b2333f04eb1584ffe7d else 0) else (if j < 579 then (if j = 578 then 0x3350f728a7f457177a7138c26bc17effe9a else 0) else (if j = 579 then 0x3890d648ecf2da4869fc4481cba18cffe6d else 0)))) else (if j < 583 then (if j < 581 then (if j = 580 then 0x4591575cc1e599585e2b42c6ab795fffe5c else 0) else (if j < 582 then (if j = 581 then 0x34108654ceeedac8ae0b3f02ab7da3ffe67 else 0) else (if j = 582 then 0x3c1097808ce7d6283e8636862ba173ffe7a else 0))) else (if j < 619 then (if j = 583 then 0x41cff6bce4e99918a21041846bcd7dffe52 else 0) else (if j < 620 then (if j = 619 then 0xb52ef00621a8e8a78aaa50fbc905dc046d2 else 0) else (if j = 620 then 0xb72e4005fcafaac7928c52fa1975ee062af else 0)))))) else (if j < 647 then (if j < 626 then (if j < 623 then (if j < 622 then (if j = 621 then 0xb771704a04b6691702974b3e48bde4006db else 0) else (if j = 622 then 0xafb000060ba4a877cac9573b084204006e0 else 0)) else (if j < 624 then (if j = 623 then 0xac6fe006379de5c7f2d8577a0851dc086f1 else 0) else (if j < 625 then (if j = 624 then 0xb1ee3009eda2aa282eb75679691a10006bb else 0) else (if j = 625 then 0xaaeea005f79d28189ecc5c7748920d05ad5 else 0)))) else (if j < 629 then (if j < 627 then (if j = 626 then 0xb1f1c045e0b1a7b7cab350bb989dff006dd else 0) else (if j < 628 then (if j = 627 then 0xb17010a1cfad6967baac537a98ae21006bc else 0) else (if j = 628 then 0xa7b260820c9f246816ec55baf7b9fb00713 else 0))) else (if j < 632 then (if j = 629 then 0xabaef059daa028b862cd5af8486e2d006c8 else 0) else (if j < 646 then (if j = 632 then 0xb2ef20263ca1a3673f1053f92975ff006c0 else 0) else (if j = 646 then 0x294f56b064f718982e7e36021b6990ffeae else 0))))) else (if j < 652 then (if j < 649 then (if j < 648 then (if j = 647 then 0x38912608d9ecdbc975da4843fb0592ffe5a else 0) else (if j = 648 then 0x45508654eee75be959ce49857b5d71ffe46 else 0)) else (if j < 650 then (if j = 649 then 0x444fb5cd0de5dd7a01944b04bb798affe2c else 0) else (if j < 651 then (if j = 650 then 0x3bcf16e88aea1968d24b3c85bb6d77ffe71 else 0) else (if j = 651 then 0x384dd71487f2d5f7be9c35431c2971ffe91 else 0)))) else (if j < 655 then (if j < 653 then (if j = 652 then 0x440f479491ed57b796793dc56bf94bffe7b else 0) else (if j < 654 then (if j = 653 then 0x4d0f775cbbe2d5a8fe4c4007ebd955ffe46 else 0) else (if j = 654 then 0x3b0d2634cdf11a28921c3e020c198dffe63 else 0))) else (if j < 656 then (if j = 655 then 0x4dcef61914e2daca3da24905fbd972ffe1e else 0) else (if j < 657 then (if j = 656 then 0x520e06a4ece75469a62144c65c4552ffe32 else 0) else (if j = 657 then 0x4f0db6a0d2e4946a561a3fc78c2162ffe2b else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 441 then (if j < 200 then (if j < 117 then (if j < 78 then (if j < 72 then (if j < 70 then (if j = 67 then 0x80001a52705a9c2791ed67e29915849c201 else 0) else (if j = 70 then 0x8000158265a05179624a57a3b95d6e99a3c else 0)) else (if j < 75 then (if j = 72 then 0x80001b366e3fdf573a066c6228f1779e203 else 0) else (if j < 76 then (if j = 75 then 0x800019ee8d5c1c1662316863690d699c20e else 0) else (if j = 76 then 0x8000172e647519a7fe6460a379115e9ae39 else 0)))) else (if j < 113 then (if j < 109 then (if j = 78 then 0x8000145ac67f9309a68f52a5e9510fa5e5c else 0) else (if j = 109 then 0x8038da3115ffd426299264549f0546b514e else 0)) else (if j < 114 then (if j = 113 then 0x8000173da3959fc6b28d8a5f395dff7bd9a else 0) else (if j < 115 then (if j = 114 then 0x800017a9d8a026354a098e9fa9be2471d70 else 0) else (if j = 115 then 0x80001939c3b5df84e5ec966069624a5e184 else 0))))) else (if j < 127 then (if j < 122 then (if j < 118 then (if j = 117 then 0x800017f1cca8dc260a528f60493e286a59b else 0) else (if j = 118 then 0x80001835d09bde35d25c912019161d70d90 else 0)) else (if j < 124 then (if j = 122 then 0x8000180191876306fe618c1f0979ee7fd91 else 0) else (if j < 126 then (if j = 124 then 0x800017d9e09ca1566a098da0498e166fd8a else 0) else (if j = 126 then 0x800018d5c498e5c591e7931fb99e1b70575 else 0)))) else (if j < 151 then (if j < 142 then (if j = 127 then 0x800017fa0798a3358a049060a9622070978 else 0) else (if j < 143 then (if j = 142 then 0x8000196d686f2b367a259d14d5a693931f6 else 0) else (if j = 143 then 0x800019695e63e9e72e499d1535829d8de04 else 0))) else (if j < 197 then (if j = 151 then 0x80001a2d22676987264e9f94e5529090a0b else 0) else (if j < 199 then (if j = 197 then 0x800018298d782f56b9d899d505ca9f985d7 else 0) else (if j = 199 then 0x8000181d9d6c2c97d9e099d575c2a194ddf else 0)))))) else (if j < 328 then (if j < 232 then (if j < 204 then (if j < 201 then (if j = 200 then 0x800019014f6bee770e0d9cd4d55eae92dee else 0) else (if j = 201 then 0x800019319b5ea8e7e2109c9505ca95909f6 else 0)) else (if j < 205 then (if j = 204 then 0x800019994958e8185e539d55b566978be10 else 0) else (if j < 231 then (if j = 205 then 0x800019c5756627a79a1a9d9515b68492600 else 0) else (if j = 231 then 0x803595a2153238c8e9f388dab4dbff36e1d else 0)))) else (if j < 259 then (if j < 240 then (if j = 232 then 0x8035d6060f3e37d869e0861b74b7ff36228 else 0) else (if j = 240 then 0x80362565913f3789c6308b1c0497ff32a26 else 0)) else (if j < 324 then (if j = 259 then 0x80001d150b61a4752a8f96d537165575663 else 0) else (if j < 325 then (if j = 324 then 0x800013527d818bdeda374fdc58d53ce4dfc else 0) else (if j = 325 then 0x8000157e8c6f8ccc7a7152dcf87562d9e01 else 0))))) else (if j < 374 then (if j < 357 then (if j < 347 then (if j = 328 then 0x800014e27a7f88be323a509c88b954df5fb else 0) else (if j = 347 then 0x8034e65238439bbe09ea5b5358158dffdcd else 0)) else (if j < 372 then (if j = 357 then 0x800018e28f9c9d18c0c295df19d18c60230 else 0) else (if j < 373 then (if j = 372 then 0x800019427096228744eb969dd9c98767e2a else 0) else (if j = 373 then 0x800019b64d9d1c75f18e9a5d69e59c6022a else 0)))) else (if j < 417 then (if j < 375 then (if j = 374 then 0x80001842948fe0d894e6931ec9a18c66a32 else 0) else (if j < 416 then (if j = 375 then 0x800019da7197ddd5c16a9bddb9b99961626 else 0) else (if j = 416 then 0x800015166774d04ba69756dcd85967d520b else 0))) else (if j < 418 then (if j = 417 then 0x8000143e867909adf67350dc787953e2200 else 0) else (if j < 419 then (if j = 418 then 0x800133aaab72862ffe42495c789529f0a07 else 0) else (if j = 419 then 0x800013aa6881887f225a4ddbc8ad3dea602 else 0))))))) else (if j < 571 then (if j < 537 then (if j < 452 then (if j < 449 then (if j < 442 then (if j = 441 then 0x800018ea60969d48791895de99a99562e31 else 0) else (if j = 442 then 0x8000192e63a054f725ba989e89d1a35c22e else 0)) else (if j < 450 then (if j = 449 then 0x80001ad2439d17026e88a49b09e5bd5ae20 else 0) else (if j < 451 then (if j = 450 then 0x800019ba5797983639ca9c5dd9a1a95da2a else 0) else (if j = 451 then 0x800019fa389dd684a2429e1c49ddb45ce28 else 0)))) else (if j < 454 then (if j < 453 then (if j = 452 then 0x80001a3a3b951ec515b09ddcc9b5a162226 else 0) else (if j = 453 then 0x80001a2248971e23c2029cdbf9cdad62a25 else 0)) else (if j < 455 then (if j = 454 then 0x80001a5e689c54a38267a15ca9b9ba5a623 else 0) else (if j < 515 then (if j = 455 then 0x80001a6e509d8f9352d2a49b29b9ce58625 else 0) else (if j = 515 then 0x8000173a5056b345a5e689e334bf463525c else 0))))) else (if j < 565 then (if j < 562 then (if j < 539 then (if j = 537 then 0x8035fffd3d859505b1f0dd9d86fa374a992 else 0) else (if j = 539 then 0x80371ffd318dd7c585bae41c96f22052182 else 0)) else (if j < 563 then (if j = 562 then 0x803ff8ef5f6e49473e46ad4c35f78344e75 else 0) else (if j < 564 then (if j = 563 then 0x803ff8b2f3664c07c293b78e054b8835e94 else 0) else (if j = 564 then 0x803ff7cf60508f77c681b44be5db5f4827e else 0)))) else (if j < 568 then (if j < 566 then (if j = 565 then 0x803ff91766628c370642b80c859f7439a98 else 0) else (if j < 567 then (if j = 566 then 0x803ff8076b514ae82297becc4557743829a else 0) else (if j = 567 then 0x803ffa17c870420741fdb10bf5f3873ea7e else 0))) else (if j < 569 then (if j = 568 then 0x803ff98fae6486c6ea32bd0be5777e346a3 else 0) else (if j < 570 then (if j = 569 then 0x803ff987786c0337925bb7ccf5679235693 else 0) else (if j = 570 then 0x803ff7df1a6dd2660a8cb30d657b61406a2 else 0)))))) else (if j < 642 then (if j < 636 then (if j < 573 then (if j < 572 then (if j = 571 then 0x803ff90b247809a6b66eb9cde5138d2eab2 else 0) else (if j = 572 then 0x803ff81b2677cb66b28faf4d657b8040e8e else 0)) else (if j < 574 then (if j = 573 then 0x803ff9976381c995ca21b0cd55938537aa1 else 0) else (if j < 593 then (if j = 574 then 0x803ff897aa6ccb164238b0cc35df5a45e93 else 0) else (if j = 593 then 0x800454329e74b08dd00182a1e4c72e4425b else 0)))) else (if j < 639 then (if j < 637 then (if j = 636 then 0x80001882459ea75491897ee1b9e2777412d else 0) else (if j < 638 then (if j = 637 then 0x8000190e2ba8e424a9867f613a1e737252c else 0) else (if j = 638 then 0x800018a68592e91545287862b9a66b79540 else 0))) else (if j < 640 then (if j = 639 then 0x80001812588e29d5956a7b62399e6a76d46 else 0) else (if j < 641 then (if j = 640 then 0x800018fe3799e42601657ce1c9ca657414a else 0) else (if j = 641 then 0x8000182e049de5b589bd802149ea6f70540 else 0))))) else (if j < 671 then (if j < 644 then (if j < 643 then (if j = 642 then 0x800018c9fda22384e9d7842129de7270132 else 0) else (if j = 643 then 0x800018dddda7220569d88320ba126d6dd3d else 0)) else (if j < 645 then (if j = 644 then 0x8000194ddbac5ff4c9f386e08a026d6e931 else 0) else (if j < 670 then (if j = 645 then 0x800019224b9a6574d17d7f6219b26b75935 else 0) else (if j = 670 then 0x803ffd06246f627399cfce98f7f1767d9d2 else 0)))) else (if j < 707 then (if j < 703 then (if j = 671 then 0x803ffb76344d2ef45db5c198c8bd28901dd else 0) else (if j < 705 then (if j = 703 then 0x803ff17e12acd52803885f21f7952a667b9 else 0) else (if j = 705 then 0x803ff511e88214b727b85b2177bd2a64fcb else 0))) else (if j < 708 then (if j = 707 then 0x8000182e33a8a5c43db67f217a227473523 else 0) else (if j < 709 then (if j = 708 then 0x800018e5f3af9ed501ee8260da365f70d36 else 0) else (if j = 709 then 0x800017e5eba7e3550a048220fa166e6f534 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 30 oHint uHint (30+k)) 752 1 := by
  decide +kernel


theorem checked : Rows 30 31 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment pass720 (append_segment pass736 pass752))))))

end Row030

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
