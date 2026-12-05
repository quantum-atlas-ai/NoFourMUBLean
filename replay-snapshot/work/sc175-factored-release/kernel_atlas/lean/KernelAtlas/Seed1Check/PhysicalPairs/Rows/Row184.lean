import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row184

private def oHint (j : Nat) : Nat := (if j < 672 then (if j < 444 then (if j < 428 then (if j < 425 then (if j < 424 then (if j = 423 then 0xbf0c29afff652dc0a4f5762656bbcb3955c else 0) else (if j = 424 then 0xbe8c792bff646e0071227567a683dd39148 else 0)) else (if j < 426 then (if j = 425 then 0xc10e2997ff5f2cc168f17163d753da35d70 else 0) else (if j < 427 then (if j = 426 then 0xc28ee94fff5a2e8174fa6fa946bfc338952 else 0) else (if j = 427 then 0xc3cf597bff5eaf90c4f86ba67703d33fd50 else 0)))) else (if j < 431 then (if j < 429 then (if j = 428 then 0xc20e194ff1656fc0052373a91687c341d2e else 0) else (if j < 430 then (if j = 429 then 0xc18fd907ff582d61dd0d6e6816ffca3655c else 0) else (if j = 430 then 0xc350493bff5b6e713d096ae59737de3c559 else 0))) else (if j < 436 then (if j = 431 then 0xc30ff8ebff5c7010b1236ba98693d840536 else 0) else (if j < 443 then (if j = 436 then 0xc850692fff5b71b0391b68ea76bfd243521 else 0) else (if j = 443 then 0xc4d5bffe2568266560707b5d8907ad81c4f else 0))))) else (if j < 456 then (if j < 446 then (if j < 445 then (if j = 444 then 0xc1d4fffe476aa5f4ec637d9f1897938006a else 0) else (if j = 445 then 0xc3159ffe3b686424d89d805e78df8c8404f else 0)) else (if j < 447 then (if j = 446 then 0xc1d4dffe3265a585048e88def857947b860 else 0) else (if j < 448 then (if j = 447 then 0xc5969ffe3965e6156c637a1ea917997f85c else 0) else (if j = 448 then 0xc495fffe48632654e07c865f0867967986b else 0)))) else (if j < 504 then (if j < 457 then (if j = 456 then 0xc4966ffe4b62e3f4ec9e84df98b7807dc5a else 0) else (if j < 503 then (if j = 457 then 0xc4976ffe3b62e554a4ab801d98e7908285d else 0) else (if j = 503 then 0xc315effe0162663594a284dd48d7a37e84e else 0))) else (if j < 505 then (if j = 504 then 0xc4968ffe2060e5a58492845e98db967b856 else 0) else (if j < 506 then (if j = 505 then 0xc4574ffe196066b528a1839d18cba37d85f else 0) else (if j = 506 then 0xc6983ffe1361a5d52cb27e9c2947a583c47 else 0)))))) else (if j < 683 then (if j < 677 then (if j < 674 then (if j < 673 then (if j = 672 then 0x5036bffcff34170d3d7df6d1a40194d3126 else 0) else (if j = 673 then 0x51332eb0fd47175cf593ffd343958bbb16c else 0)) else (if j < 675 then (if j = 674 then 0x4bb5cf252a3d55cd596fffd1d3599ec8549 else 0) else (if j < 676 then (if j = 675 then 0x47f5affcdc3d972d4d75fed2f3496fd094f else 0) else (if j = 676 then 0x4d364ffd192c17ad4575f3d4837dabd390c else 0)))) else (if j < 680 then (if j < 678 then (if j = 677 then 0x5033df151f3597bd298bffd4d339afbd53b else 0) else (if j < 679 then (if j = 678 then 0x52f18f4cc94259fc9da0ffd6d33591b3162 else 0) else (if j = 679 then 0x4db3affcd035197d0590fd96232989c413d else 0))) else (if j < 681 then (if j = 680 then 0x51720fa4fb2d1a1cdd9cffd802f1b0b5938 else 0) else (if j < 682 then (if j = 681 then 0x4c31eeb90d41588cf186ffd6d2d596b7d64 else 0) else (if j = 682 then 0x44b52ffcfa34d7dd5d6afc15c2c586d1133 else 0))))) else (if j < 714 then (if j < 686 then (if j < 684 then (if j = 683 then 0x48b47ef93934976d816affd6329db2c4d2d else 0) else (if j < 685 then (if j = 684 then 0x572f7ffcc4319d6c05abf21a7365a7ae150 else 0) else (if j = 685 then 0x49739ffcf229d9ad4985fd9852a99bc6522 else 0))) else (if j < 687 then (if j = 686 then 0x4431feed0a3ed92d4568ffd9222d89bf158 else 0) else (if j < 713 then (if j = 687 then 0x3f35fff1152a980df54fffd871f19dd6104 else 0) else (if j = 713 then 0x4f2fff60f4349b5c9593ffda2299a6ad556 else 0)))) else (if j < 717 then (if j < 715 then (if j = 714 then 0x586d6ffcd92c1f9b99a6ecdbc371ada7d5f else 0) else (if j < 716 then (if j = 715 then 0x49726f5118261a3d897effdae22db8bd913 else 0) else (if j = 716 then 0x48713ffce22adb4d098affd9e25598bd938 else 0))) else (if j < 718 then (if j = 717 then 0x46b04f34f2365b9d2170ffdbc2098eb7550 else 0) else (if j < 723 then (if j = 718 then 0x4d300ffcf61ddd2cf18ffadc6279a9b492e else 0) else (if j = 723 then 0x492f6faceb271e6d2569ffde01e999b1d3e else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 498 then (if j < 327 then (if j < 228 then (if j < 218 then (if j < 193 then (if j < 191 then (if j < 190 then (if j = 189 then 0x803ff5a70f5f556a721bca554582135aaa1 else 0) else (if j = 190 then 0x803ff56b67849348f1baca5494fe2d5daa7 else 0)) else (if j < 192 then (if j = 191 then 0x803ff3dade73dbca8e00ce1854ae075c29e else 0) else (if j = 192 then 0x803ff57f237dd708e5ddd193b5720f6168a else 0))) else (if j < 215 then (if j < 194 then (if j = 193 then 0x803ff37f368b177975ead5d6c46a115be9d else 0) else (if j = 194 then 0x803ff51f4a74988a258bcf1484f60d5f6b1 else 0)) else (if j < 217 then (if j = 215 then 0x800018e22c4fa44a35918661669e4ba3556 else 0) else (if j = 217 then 0x800018d1f544667ad5ae83a1a69a5ba454c else 0)))) else (if j < 223 then (if j < 221 then (if j < 220 then (if j = 218 then 0x80001911d155e33a29da7e5fc77652a155b else 0) else (if j = 220 then 0x800018fe644de589ad668b21b65e4da0956 else 0)) else (if j < 222 then (if j = 221 then 0x800017f6564726fa35978b22f612579f551 else 0) else (if j = 222 then 0x800018765f31aa0ad56d8da4059665a213e else 0))) else (if j < 225 then (if j < 224 then (if j = 223 then 0x8000193a4b2ce6bb0d8a8ba3060257a7532 else 0) else (if j = 224 then 0x800018fe254561fa91c786a166c649a4947 else 0)) else (if j < 226 then (if j = 225 then 0x8000187a1d3f253aa9d08923362a5a9e550 else 0) else (if j = 226 then 0x800018b6903a264a496691a3c59e4ea2144 else 0))))) else (if j < 318 then (if j < 314 then (if j < 241 then (if j < 238 then (if j = 228 then 0x800018e63a42a65a119e8861e6825b9fd4b else 0) else (if j = 238 then 0x800019c7137bd495f5c76b2a4b39689b10f else 0)) else (if j < 313 then (if j = 241 then 0x8000178a9c595e88d5fc78a7ea79869d50b else 0) else (if j = 313 then 0x800ad5fe9a7e6f8bdc01515edbb2139a964 else 0))) else (if j < 316 then (if j < 315 then (if j = 314 then 0x8000b5c29d8235ea2c013b9f5d4616a352b else 0) else (if j = 315 then 0x800bf566b97caa1d7c01515ffb6e0699d70 else 0)) else (if j < 317 then (if j = 316 then 0x8000168e4586b7b6f8bd3c1dcd7e25a1930 else 0) else (if j = 317 then 0x8000161a4a8ef3f6910b395efdae08a2d36 else 0)))) else (if j < 322 then (if j < 320 then (if j < 319 then (if j = 318 then 0x800015068c8c6f1a0c8c371fddadf8a612f else 0) else (if j = 319 then 0x8000158a8c84ac8958e03960ad41fea3538 else 0)) else (if j < 321 then (if j = 320 then 0x800016064c88f1855d9b38e01d760ea0538 else 0) else (if j = 321 then 0x800016c60e8bb3b461b7395e3d9a1f9ed42 else 0))) else (if j < 324 then (if j < 323 then (if j = 322 then 0x8000162e13962ea3ee1e361f4dd1ffa054a else 0) else (if j = 323 then 0x800016ee238c2e15e9903b1e9d6609a094f else 0)) else (if j < 325 then (if j = 324 then 0x800015822b966965ba14369ffdc1eda3146 else 0) else (if j = 325 then 0x80001696398f25f46e6a35e05d75fb9fd56 else 0)))))) else (if j < 377 then (if j < 365 then (if j < 361 then (if j < 330 then (if j < 328 then (if j = 327 then 0x800015d1f99f23c406d6315fbdf9e2a1965 else 0) else (if j = 328 then 0x8000164e23999f65729133dfcdade6a2964 else 0)) else (if j < 331 then (if j = 330 then 0x800014ce459e5ad8b6343460ada1d7a5157 else 0) else (if j = 331 then 0x800016fa019363045eaa345f5d85f49fd71 else 0))) else (if j < 363 then (if j < 362 then (if j = 361 then 0x8000176d738c5b99aa5e5159b86a45a0643 else 0) else (if j = 362 then 0x800016395d96619982435918c80a4e9f645 else 0)) else (if j < 364 then (if j = 363 then 0x800014b1a79222da12315757784a51a0e46 else 0) else (if j = 364 then 0x8000173d2d962108ce6b5bd9a7c64a9c64e else 0)))) else (if j < 369 then (if j < 367 then (if j < 366 then (if j = 365 then 0x80001659798de16906645998781a4b9d24f else 0) else (if j = 366 then 0x80001641868ade5a42494f5898824aa4640 else 0)) else (if j < 368 then (if j = 367 then 0x800017555289e1690e5a5a19a7d24e9e644 else 0) else (if j = 368 then 0x8000159d608ca10a16715117986249a4253 else 0))) else (if j < 371 then (if j < 370 then (if j = 369 then 0x8000171d1e88a1195a935518d7fa48a1658 else 0) else (if j = 370 then 0x8000173cba9724e8b2a45d99475e4b9da62 else 0)) else (if j < 376 then (if j = 371 then 0x800015bcef9f26b91e755e97f792529e65a else 0) else (if j = 376 then 0x800015dd5d9065b926475f989786579ca4f else 0))))) else (if j < 412 then (if j < 404 then (if j < 397 then (if j < 378 then (if j = 377 then 0x800016f12d8fe5783a74629947465399e58 else 0) else (if j = 378 then 0x80001569388f652982805d98e73a509b673 else 0)) else (if j < 403 then (if j = 397 then 0x803ad87dd0335b9ffd8c538a8cedd3e3971 else 0) else (if j = 403 then 0x803e96bdb741699f91083d2469354fffd32 else 0))) else (if j < 409 then (if j < 405 then (if j = 404 then 0x803f6721c44228ffd4d83a6578ed4fffd3d else 0) else (if j = 405 then 0x803e16f5c04e61cff924402458a161ffd3a else 0)) else (if j < 410 then (if j = 409 then 0x803de7ed9642641ffd193f6558bd5cfb53d else 0) else (if j = 410 then 0x803d7825a744638ffcfb4026984d62f5553 else 0)))) else (if j < 418 then (if j < 416 then (if j < 414 then (if j = 412 then 0x803cc7bd8f525ccffd6645e4785d6bfad3a else 0) else (if j = 414 then 0x803dc7597c58a33ffd104024d8a557fd544 else 0)) else (if j < 417 then (if j = 416 then 0x800015ee1c99a1f3530f2f611dc1e99f965 else 0) else (if j = 417 then 0x8000159638a2597437382d216de1d7a2967 else 0))) else (if j < 420 then (if j < 419 then (if j = 418 then 0x8000158e3f90de075a6539223cdde49ed69 else 0) else (if j = 419 then 0x8000158df79ddb65f6fc3420cd7dd4a2171 else 0)) else (if j < 492 then (if j = 420 then 0x8000156e29a59af57ed92e628d25e399197 else 0) else (if j < 497 then (if j = 492 then 0x800016fe32bb1676e60572965d399075a1c else 0) else (if j = 497 then 0x800015e24cbb9906d20a75177cfd8975217 else 0)))))))) else (if j < 564 then (if j < 534 then (if j < 523 then (if j < 510 then (if j < 501 then (if j < 500 then (if j = 498 then 0x80001659cfbcd828b1fd7116ed05847b21a else 0) else (if j = 500 then 0x8000157203c01ba7361a74568d357c7821c else 0)) else (if j < 502 then (if j = 501 then 0x8000152601c19918460f73d7cce57e78e18 else 0) else (if j = 502 then 0x800015d5feb817b7be4272979cb98777628 else 0))) else (if j < 521 then (if j < 520 then (if j = 510 then 0x803ff6f1355dd80c4b110d20bca9b080eef else 0) else (if j = 520 then 0x8003f1bfff942029b0dc5d329832427593b else 0)) else (if j < 522 then (if j = 521 then 0x80001233979363a975005b309872467ad3b else 0) else (if j = 522 then 0x800012f7c196a2894cb457b2b8624777139 else 0)))) else (if j < 529 then (if j < 525 then (if j < 524 then (if j = 523 then 0x800012239c9223d9550859f2085a4c78532 else 0) else (if j = 524 then 0x8000120bcea1a3b8a0cf58f408664e7212a else 0)) else (if j < 526 then (if j = 525 then 0x80001297969920e9151459b208724278138 else 0) else (if j = 526 then 0x800013bf639ba4184cf058b2586e4a7513d else 0))) else (if j < 532 then (if j < 531 then (if j = 529 then 0x8000139b3398e648610b5ab028864f77944 else 0) else (if j = 531 then 0x800023abff7c5ff98ccaa1d37a729c7592a else 0)) else (if j < 533 then (if j = 532 then 0x8000140b6983a398dd1c9e53ca4a9477141 else 0) else (if j = 533 then 0x8000132b9c79e1e9c5299a14fa6e957a529 else 0))))) else (if j < 543 then (if j < 539 then (if j < 537 then (if j < 535 then (if j = 534 then 0x8000144fbc795e698d0aa0d35a668d78539 else 0) else (if j = 535 then 0x8000151fbb8f1cb834edab91ea3e8371555 else 0)) else (if j < 538 then (if j = 537 then 0x80001df91e8a9dd53612c74e49ba515edc8 else 0) else (if j = 538 then 0x80001cad258262058628b94fd9a653629da else 0))) else (if j < 541 then (if j < 540 then (if j = 539 then 0x80001d1d118f61a559fcbf4f99ce545fdc7 else 0) else (if j = 540 then 0x80001ccd4e90e0b4edf7bd0f49d651631c8 else 0)) else (if j < 542 then (if j = 541 then 0x80001bf8fa87a3a62e26b21129be52625de else 0) else (if j = 542 then 0x80001b693b8da4e58a05ae90d9d658659d7 else 0)))) else (if j < 549 then (if j < 546 then (if j < 544 then (if j = 543 then 0x800014bf0776a4e951539614da428f7bd46 else 0) else (if j = 544 then 0x80001467247ca5b9512798559a129b77144 else 0)) else (if j < 547 then (if j = 546 then 0x8000153b838221d8fccfa0d2ea5e9274d4b else 0) else (if j = 547 then 0x800015732b89a1a80d39a352ba32817595f else 0))) else (if j < 551 then (if j < 550 then (if j = 549 then 0x800014a30592a3a7d55ca053ca2a7c75162 else 0) else (if j = 550 then 0x800014873385e0b8c55e9e943a3a7d78551 else 0)) else (if j < 563 then (if j = 551 then 0x8000163f56875c786922a7123a3e7a74163 else 0) else (if j = 563 then 0x80001bed23772376d21e70a8893e6762d79 else 0)))))) else (if j < 744 then (if j < 600 then (if j < 569 then (if j < 566 then (if j < 565 then (if j = 564 then 0x80001bf1715e24563e4b6be849567763976 else 0) else (if j = 565 then 0x80001c15867b229629da6dea68fa6766969 else 0)) else (if j < 568 then (if j = 566 then 0x80001a218c7d23c749ec6b28f9225d6957f else 0) else (if j = 568 then 0x80001b39cb8ba0966d966b2c08c6536bd65 else 0))) else (if j < 571 then (if j < 570 then (if j = 569 then 0x80001c55a181dcd679d96f2ba8e65467565 else 0) else (if j = 570 then 0x80001bad4774e6759a326fa7f9467b62d71 else 0)) else (if j < 574 then (if j = 571 then 0x80001b556c8ee25671c7702a78f6576756c else 0) else (if j = 574 then 0x80001c81dc76dfd50dec6faca87e6963967 else 0)))) else (if j < 712 then (if j < 671 then (if j < 670 then (if j = 600 then 0x8000137344a0a37825225ab0f89e4376942 else 0) else (if j = 670 then 0x803f8d46647120b1edfcffc8c91a15531cb else 0)) else (if j < 711 then (if j = 671 then 0x803ffc3e6d53ebe28dd2f58869fa06531ce else 0) else (if j = 711 then 0x800016a591ab5d9a69af68e0ba35b6b314c else 0))) else (if j < 742 then (if j < 741 then (if j = 712 then 0x800014fd68c41dcb49a56862ba11a6b713a else 0) else (if j = 741 then 0x803e28056fbdba01f97b0b4d6fff3b9d950 else 0)) else (if j < 743 then (if j = 742 then 0x803fa8392cb03a9225d208cd5fff699a53a else 0) else (if j = 743 then 0x803c787180bdf8a3191e0a4eafff289b55e else 0))))) else (if j < 763 then (if j < 758 then (if j < 754 then (if j < 753 then (if j = 744 then 0x803e28cd4eb339c08df20b8d5fff449d147 else 0) else (if j = 753 then 0x803f2705d3be7ab5288108ce7fff4998955 else 0)) else (if j < 756 then (if j = 754 then 0x803ec5560dbb792558cb0d8dcfff4f99943 else 0) else (if j = 756 then 0x803f65bdeeafba1479280d4d5fff6f9852e else 0))) else (if j < 760 then (if j < 759 then (if j = 758 then 0x803c77f16cb5373219c90e4d7fff379d149 else 0) else (if j = 759 then 0x803d8755b8b73872d55b0b4dffff4b9914a else 0)) else (if j < 762 then (if j = 760 then 0x803ff609f9ad3a86b87d0c8f1fa76f93941 else 0) else (if j = 762 then 0x803ff54e2eb5b8670c63090fafdb639254c else 0)))) else (if j < 772 then (if j < 770 then (if j < 768 then (if j = 763 then 0x8000188255739cca2571605e5af5acb8d56 else 0) else (if j = 768 then 0x8000165a1b9d1adb416961e08aad9cbc145 else 0)) else (if j < 771 then (if j = 770 then 0x80001689ceabd77b45a464616a7999bc13f else 0) else (if j = 771 then 0x8000150df2aa5bcb21a964218a71a2b8d43 else 0))) else (if j < 774 then (if j < 773 then (if j = 772 then 0x800016ce7878db0acd9a601f6ad5a1bbd50 else 0) else (if j = 773 then 0x800015ce629a95abfd755ee0fadd88c2d3b else 0)) else (if j < 776 then (if j = 774 then 0x8000149222b0d7ec4d7660e2aa8d87c0936 else 0) else (if j < 777 then (if j = 776 then 0x800017965088969aed9060603ac997bc14d else 0) else (if j = 777 then 0x80001942cd5ada3a5d4a5adf3b2995bc959 else 0)))))))))

private theorem pass000 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 184 oHint uHint (184+k)) 592 7 := by
  decide +kernel


theorem checked : Rows 184 185 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288))))) (append_segment (append_segment (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352)) (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432)))) (append_segment (append_segment (append_segment pass448 pass464) (append_segment pass480 (append_segment pass496 pass512))) (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))))))

end Row184

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
