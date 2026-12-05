import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row005

private def oHint (j : Nat) : Nat := (if j < 289 then (if j < 266 then (if j < 123 then (if j < 116 then (if j = 115 then 0xc6a1fbb567e3c0146302ad5841530a4d74b else 0) else (if j < 117 then (if j = 116 then 0xca234c3964e84013d2f5ae97407f2352f5d else 0) else (if j = 117 then 0xbde39b1978d280156b19acd681db0857322 else 0))) else (if j < 202 then (if j < 195 then (if j = 123 then 0xc5628af57de2c0149312af586152f94ab5c else 0) else (if j = 195 then 0xbb12c02ee86fe43577a4786deab6690063e else 0)) else (if j < 203 then (if j = 202 then 0xab122006a085e5162f6485e81baa7e0a5e8 else 0) else (if j = 203 then 0xa49570069b9023a71b1e8866baee611d9ef else 0)))) else (if j < 271 then (if j < 268 then (if j < 267 then (if j = 266 then 0xc092e1a2e05fe5347bc06e70ea726c00644 else 0) else (if j = 267 then 0xc6d35296da5ce3e41bc267b159ea7700670 else 0)) else (if j < 269 then (if j = 268 then 0xbd12815ec271a4d4a7a679ed4aa68d00621 else 0) else (if j = 269 then 0xb8922196b565659537a2756c1b368c00624 else 0))) else (if j < 287 then (if j < 286 then (if j = 271 then 0xc2547176da66a3253ba9712e7a267c00662 else 0) else (if j = 286 then 0xaf53c006a88ce415f76088a8fafe860dde2 else 0)) else (if j < 288 then (if j = 287 then 0xb71290aaa47b2465af8d7fa99b4a9d0060c else 0) else (if j = 288 then 0xb2146006c08064060b7481eb1ad2710c204 else 0))))) else (if j < 448 then (if j < 444 then (if j < 290 then (if j = 289 then 0xa55270067791a4d68f4b8ae5bc068e0fdba else 0) else (if j < 443 then (if j = 290 then 0xb95281ba96712555039c7bea9b36ae00601 else 0) else (if j = 443 then 0xa0333710e1e0216cc0a9950f5873ff66514 else 0))) else (if j < 446 then (if j < 445 then (if j = 444 then 0x9d34a77cd7eb1e1d946ba64c980bff6b103 else 0) else (if j = 445 then 0xa07387bccde51d6cd4b999cf1803ff6a910 else 0)) else (if j < 447 then (if j = 446 then 0xa0f287e094e89e7cf8c193d00823ff69517 else 0) else (if j = 447 then 0x9bb3b6e0f6ec5fcc9c92940d6857ff6cd22 else 0)))) else (if j < 504 then (if j < 457 then (if j < 456 then (if j = 448 then 0x9af43768bcf3dd4d60849a8d187bff6c109 else 0) else (if j = 456 then 0x9c7397bcc7f21b5ca4b7934e2817ff7011f else 0)) else (if j < 503 then (if j = 457 then 0x9bb4f744e1e91d4d48999d8d38bfff698f4 else 0) else (if j = 503 then 0xa470f75ca1e021dc34f383924873ff6592d else 0))) else (if j < 506 then (if j < 505 then (if j = 504 then 0x9ff1b73cb8eb200c14dc8390885fff6b137 else 0) else (if j = 505 then 0x9f32f704c0e520fcc8c08c4fd8ffff6590e else 0)) else (if j < 507 then (if j = 506 then 0x9f3376e0e8dfa0ec7ccb8c0fe913ff65509 else 0) else (if j = 507 then 0xa032148da0cf2409e1557b9028f7ff6993b else 0))))))

private def uHint (j : Nat) : Nat := (if j < 438 then (if j < 248 then (if j < 83 then (if j < 16 then (if j < 13 then (if j < 11 then (if j = 10 then 0x80001692546ae288421f8e1da722376c643 else 0) else (if j < 12 then (if j = 11 then 0x800016ca3668634939f18a9e47123a6ee3e else 0) else (if j = 12 then 0x800016c9dc7861594625895c76f64b7224a else 0))) else (if j < 14 then (if j = 13 then 0x800015b9de8a22188e438ada475a5871a41 else 0) else (if j < 15 then (if j = 14 then 0x8000174e8c6a60d825dc94df56ea2f68634 else 0) else (if j = 15 then 0x800016922284a0d86dfa911c0726506da32 else 0)))) else (if j < 20 then (if j < 18 then (if j = 16 then 0x800017be26751dc86a1a92de06963c6c248 else 0) else (if j < 19 then (if j = 18 then 0x800014a157796ba9e26d7c96181e9174e45 else 0) else (if j = 19 then 0x80001439ca7febb9e1f671d6583a9280e34 else 0))) else (if j < 23 then (if j = 20 then 0x8000145dd8752be93a2f76961806977ba43 else 0) else (if j < 25 then (if j = 23 then 0x800014560290a8c895f26e95f86e9381638 else 0) else (if j = 25 then 0x80001576097fe6e925e16e9728268782a3e else 0))))) else (if j < 104 then (if j < 86 then (if j < 84 then (if j = 83 then 0x80001646775d66186a03899ef76e316ae3a else 0) else (if j < 85 then (if j = 84 then 0x800016421062e7b92e0b815de776486fa3f else 0) else (if j = 85 then 0x8000171a4764e5e909bb885f973a406ba2f else 0))) else (if j < 87 then (if j = 86 then 0x800017fe3f6220c8a6008f1fb69e346ae49 else 0) else (if j < 88 then (if j = 87 then 0x800018da2a759e2935998da0769a4070223 else 0) else (if j = 88 then 0x800016321d83a4b801fa881d07725471a1e else 0)))) else (if j < 110 then (if j < 106 then (if j = 104 then 0x8038c7f9dbf7563475d960a1effd116a1a1 else 0) else (if j < 108 then (if j = 106 then 0x800015a98781ac58b6177516f7daaa7da2b else 0) else (if j = 108 then 0x800014aa0c82ab690dc56cd6d8329e81a34 else 0))) else (if j < 172 then (if j < 111 then (if j = 110 then 0x8000161da481e788b628745798228e78a41 else 0) else (if j = 111 then 0x800015c21f8826e811db6c57883a908023d else 0)) else (if j < 206 then (if j = 172 then 0x8007fc3673006bc4da845ea854a63d7b2a2 else 0) else (if j = 206 then 0x8037f6255a5f5f9ffdad53d66715caeba0f else 0)))))) else (if j < 424 then (if j < 336 then (if j < 300 then (if j < 262 then (if j = 248 then 0x803ffdcc72b96797a0dcd543aa667496d18 else 0) else (if j < 264 then (if j = 262 then 0x803fff4ca48de986b90fd1042b066296906 else 0) else (if j = 264 then 0x8038dffd695a2553a5eec54c2a4a4c8d516 else 0))) else (if j < 333 then (if j = 300 then 0x800016ea0794c29e56368864a85564961ba else 0) else (if j < 335 then (if j = 333 then 0x8000175df58c088dce108a24f84152955c9 else 0) else (if j = 335 then 0x8000b7be2d84c01ede208b6518194b989c7 else 0)))) else (if j < 374 then (if j < 372 then (if j = 336 then 0x800656be0893001eba5587e4781176919d1 else 0) else (if j < 373 then (if j = 372 then 0x803b94c62d97ddbffc65a217d7f6c346a2d else 0) else (if j = 373 then 0x803f948a0da95b5ffc78a3d5e7f6fc44a15 else 0))) else (if j < 415 then (if j < 375 then (if j = 374 then 0x8037b3fe608bdc8ffca79b57d82eae51a22 else 0) else (if j = 375 then 0x803ff53a5f9718efd0709ed577fefe44e2d else 0)) else (if j < 420 then (if j = 415 then 0x803ff46db9a2dc192e9ed91b979a09854e8 else 0) else (if j = 420 then 0x80001a6228945cc4c5e89a65d6aaba6414e else 0))))) else (if j < 431 then (if j < 428 then (if j < 426 then (if j = 424 then 0x80001886c5836c05210ca0a768469042166 else 0) else (if j < 427 then (if j = 426 then 0x800018de8f9267f599129de7b83a8542578 else 0) else (if j = 427 then 0x8000198685a028d480f1a0e7d8269b3cd6d else 0))) else (if j < 429 then (if j = 428 then 0x800018d696a0277405409ea817ee9043571 else 0) else (if j < 430 then (if j = 429 then 0x800018be78822a16611e9c66e8668144d7b else 0) else (if j = 430 then 0x8000197e658faaa580fa9f67085e983f16e else 0)))) else (if j < 434 then (if j < 432 then (if j = 431 then 0x8000186649a0a835195699e7980a8c4597f else 0) else (if j < 433 then (if j = 432 then 0x800019463f93a6c6791d9a67085e7e43989 else 0) else (if j = 433 then 0x800018ce428ae676197798a6982e784b588 else 0))) else (if j < 436 then (if j < 435 then (if j = 434 then 0x800019ca29966695754a9c66983e8c4497d else 0) else (if j = 435 then 0x80001935f29427267d64976648527f4898f else 0)) else (if j < 437 then (if j = 436 then 0x800018b242b324843172996827ca8c45985 else 0) else (if j = 437 then 0x8000185e36aa6385b566966817fa7847194 else 0))))))) else (if j < 639 then (if j < 537 then (if j < 452 then (if j < 449 then (if j < 439 then (if j = 438 then 0x80001911f0b223b5397a962757fa8646d94 else 0) else (if j < 442 then (if j = 439 then 0x8000187e09a4a47579a2952707ee7c4cd93 else 0) else (if j = 442 then 0x803c143e46a556cffcab9b55c812f54f20d else 0))) else (if j < 450 then (if j = 449 then 0x803ff61201ab186bd5549b95f837114adf5 else 0) else (if j < 451 then (if j = 450 then 0x803ff4c661a1179fbc8097d5d86b1944210 else 0) else (if j = 451 then 0x803ff4ae00add94df10f9e55685711481f6 else 0)))) else (if j < 455 then (if j < 453 then (if j = 452 then 0x803ff58a19a15d0e788f9c17784afb4061a else 0) else (if j < 454 then (if j = 453 then 0x803ff4ba079e1cfd8522a3157856e946e10 else 0) else (if j = 454 then 0x803ff57e5a9e944d114498d4284b164d208 else 0))) else (if j < 512 then (if j = 455 then 0x803ff58635acd39be586949508a32b4d1df else 0) else (if j < 536 then (if j = 512 then 0x8038f4d7c769df1bfc6e5efff67d6e4fa3e else 0) else (if j = 536 then 0x803ff10e6daedac8fea8c3d3378e0157683 else 0))))) else (if j < 556 then (if j < 540 then (if j < 538 then (if j = 537 then 0x80001ade658f0f09b54b89a749712199d80 else 0) else (if j < 539 then (if j = 538 then 0x8000199a278996c9598a8be5e919459618d else 0) else (if j = 539 then 0x8000196a05a2d7191d5d906519553497d84 else 0))) else (if j < 541 then (if j = 540 then 0x8000195e6da093e8f13f8de5f999299797b else 0) else (if j < 542 then (if j = 541 then 0x800018d9de98993995928fe489114c97588 else 0) else (if j = 542 then 0x8000182e2a9fdb18f55c91e499354395987 else 0)))) else (if j < 618 then (if j < 557 then (if j = 556 then 0x800018862c8a9ad9f55f8fe55905439618b else 0) else (if j < 559 then (if j = 557 then 0x8000186279959419b9698ce5b9793b98575 else 0) else (if j = 559 then 0x8000170a569d59f9e95a91a4a9494497977 else 0))) else (if j < 636 then (if j < 634 then (if j = 618 then 0x8000192e136959f7a2759aac9461e356e76 else 0) else (if j = 634 then 0x800018deb45217b6f68c591f8b65608524d else 0)) else (if j < 638 then (if j = 636 then 0x8034b6322a4b7ff7ad3685d5747b8379a05 else 0) else (if j = 638 then 0x8033965a2c49bff7d1278215c50f6e77209 else 0)))))) else (if j < 692 then (if j < 674 then (if j < 645 then (if j < 640 then (if j = 639 then 0x8033a5fe28443ff82542841625076277e04 else 0) else (if j < 641 then (if j = 640 then 0x803586b9f24b7ff8cd07815504b39e76a04 else 0) else (if j = 641 then 0x8035f601f94e7ff8b9258755445396785ff else 0))) else (if j < 671 then (if j = 645 then 0x803546fa16407ff7b5457fd574939679607 else 0) else (if j < 673 then (if j = 671 then 0x803ff8c588977306ecfd492aab01ef41e73 else 0) else (if j = 673 then 0x80001c76a725e2651e3ac521846e1f58638 else 0)))) else (if j < 680 then (if j < 677 then (if j = 674 then 0x80001a62b43f1fd5ae4cbb62649a145ba44 else 0) else (if j < 679 then (if j = 677 then 0x80001be6aa2b1fc54e62c462045e1657246 else 0) else (if j = 679 then 0x80001b72862e6195fe4dbc6144ae2559e43 else 0))) else (if j < 684 then (if j < 683 then (if j = 680 then 0x80001dbe7e17a1a4c66ec8e1642a2554a46 else 0) else (if j = 683 then 0x80001a1e92495f45aa62b8a234861b5be51 else 0)) else (if j < 691 then (if j = 684 then 0x80002fda42006544725ecaa08426385423b else 0) else (if j = 691 then 0x800017aab96194c76ea7529ecb615f8a260 else 0))))) else (if j < 705 then (if j < 698 then (if j < 696 then (if j = 692 then 0x8000178a7d7252784e984e1e6b51718de5f else 0) else (if j < 697 then (if j = 696 then 0x800018667b68d6a71e93541f4b59608865c else 0) else (if j = 697 then 0x800018aa885994c7caa2525ebb85628a656 else 0))) else (if j < 699 then (if j = 698 then 0x80001b46374c58d6a28d595fabad5b82e46 else 0) else (if j < 702 then (if j = 699 then 0x8000197a21661767569b555f4b51638765c else 0) else (if j = 702 then 0x8000193a3c715536e6a2515f8b795f8865f else 0)))) else (if j < 714 then (if j < 707 then (if j = 705 then 0x80001b19ca689586f6b7535f9b856486a56 else 0) else (if j < 713 then (if j = 707 then 0x803535b62855fff7a52e89d4d413937b603 else 0) else (if j = 713 then 0x80001ee2491ae483a269c82103ea3a55e46 else 0))) else (if j < 718 then (if j < 715 then (if j = 714 then 0x80082ffe140826b49e44bd2034ee355d622 else 0) else (if j = 715 then 0x80001b6e4542a035627cba61846e2959658 else 0)) else (if j < 747 then (if j = 718 then 0x80001df5fb2a6364b283bf60d43e3b57251 else 0) else (if j = 747 then 0x80001ffcaf5f98f55eeb5c60ab49687f24b else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 752 16 := by
  decide +kernel


private theorem pass768 :
    segment (fun k => checkPair 5 oHint uHint (5+k)) 768 10 := by
  decide +kernel


theorem checked : Rows 5 6 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment (append_segment pass720 pass736) (append_segment pass752 pass768))))))

end Row005

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
