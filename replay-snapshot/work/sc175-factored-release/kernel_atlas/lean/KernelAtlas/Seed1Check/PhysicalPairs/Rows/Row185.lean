import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row185

private def oHint (j : Nat) : Nat := (if j < 505 then (if j < 436 then (if j < 429 then (if j < 426 then (if j < 424 then (if j = 423 then 0xc58c38ebff69ef30e4ed6ce8078ba83b551 else 0) else (if j < 425 then (if j = 424 then 0xc44d1853ff686f50c91e6ca96747b53ad42 else 0) else (if j = 425 then 0xc68e88dfff636df1a8ec6665c823b338969 else 0))) else (if j < 427 then (if j = 426 then 0xc78f5897ff5dafd1b8f668ab573f9f39d4f else 0) else (if j < 428 then (if j = 427 then 0xc90f98cfff6230d104f262e8f777b141d4c else 0) else (if j = 428 then 0xca4dc893ff6931b00d156beb470baf41521 else 0)))) else (if j < 432 then (if j < 430 then (if j = 429 then 0xc610884bff5b2e92210b66aa278ba43795b else 0) else (if j < 431 then (if j = 430 then 0xc7d0c88fff5eaf81810661a7f7bbb83e957 else 0) else (if j = 431 then 0xc7509833ff5ef131052065ebc6e3b341d37 else 0))) else (if j < 433 then (if j = 432 then 0xc913a87fff4f2fd2d4f05b6b47bf973b16a else 0) else (if j < 434 then (if j = 433 then 0xcb52b84bff52f0a1d92063ec07939f3c13a else 0) else (if j = 434 then 0xcd5408a3ff4ff131d10f5969c817a741949 else 0))))) else (if j < 446 then (if j < 443 then (if j < 437 then (if j = 436 then 0xccd0e877ff5d73109115622d46f3af44d22 else 0) else (if j < 439 then (if j = 437 then 0xcb52885fff5072621cf85def26ef9d3d944 else 0) else (if j = 439 then 0xcd54583bff4d72c1912b5cade747a74292a else 0))) else (if j < 444 then (if j = 443 then 0xc9d73ffe226029555c6268a13897b48446a else 0) else (if j < 445 then (if j = 444 then 0xc6d67ffe4362a924e4546aa2d8179e82c84 else 0) else (if j = 445 then 0xc8171ffe37602744d08f6d62186f9686869 else 0)))) else (if j < 456 then (if j < 447 then (if j = 446 then 0xc6d68ffe2c5ca8d504817721c8039f7e478 else 0) else (if j < 448 then (if j = 447 then 0xca582ffe3a5ca925705466a2689ba482476 else 0) else (if j = 448 then 0xca17cffe425969b4e86e72621817a67d480 else 0))) else (if j < 503 then (if j < 457 then (if j = 456 then 0xc9582ffe4858a754f4907162b85b8d81472 else 0) else (if j = 457 then 0xc9d90ffe3559e894a09e6b2118939c86473 else 0)) else (if j < 504 then (if j = 503 then 0xc817bffdfa59e915a496735ff89ba981068 else 0) else (if j = 504 then 0xc9586ffe1e56e8c5948672a1488f9f7e870 else 0)))))) else (if j < 682 then (if j < 676 then (if j < 673 then (if j < 506 then (if j = 505 then 0xc9591ffe125769c530977060088fac81076 else 0) else (if j < 672 then (if j = 506 then 0xcbd9effe0d58e8c534a66a5f790bac87060 else 0) else (if j = 672 then 0x4af62ffcd846559ce588f88ff3cd8dd4947 else 0))) else (if j < 674 then (if j = 673 then 0x4fb1ee44ea5956ac7da2ffd1e39991b7d87 else 0) else (if j < 675 then (if j = 674 then 0x48b45eed0a51d4bcb984ffd073499cc5970 else 0) else (if j = 675 then 0x44746fc8b551d64cd585ffd1831972ce572 else 0)))) else (if j < 679 then (if j < 677 then (if j = 676 then 0x49b4effcf04096aca586f4532351a7d1138 else 0) else (if j < 678 then (if j = 677 then 0x4ef22ead094a96ec7d9fffd35345b1b8562 else 0) else (if j = 678 then 0x52f00eacbf55597c19b0ffd563459fad97e else 0))) else (if j < 680 then (if j = 679 then 0x4bb26fbcaf4898cc859fffd4830d91c015d else 0) else (if j < 681 then (if j = 680 then 0x51b02eecf343595c31afffd6430db7ae562 else 0) else (if j = 681 then 0x4c700e4cf75557fc3d9dffd562e5a0b1187 else 0))))) else (if j < 713 then (if j < 685 then (if j < 683 then (if j = 682 then 0x41b3affccc4916fcb980fe94428d87cd15e else 0) else (if j < 684 then (if j = 683 then 0x47724ec9194a169ca187ffd4b29db1bd961 else 0) else (if j = 684 then 0x53af6ffca13edc7be5b2fe5832f9afab560 else 0))) else (if j < 686 then (if j = 685 then 0x4831efd0d03e190c999affd69291a1bfd4d else 0) else (if j < 687 then (if j = 686 then 0x44afaeb0ea5258ac6189ffd7923594b6187 else 0) else (if j = 687 then 0x3df34ff0ea40d73ced73ffd6d1dd9dccd47 else 0)))) else (if j < 716 then (if j < 714 then (if j = 713 then 0x50adfe94f5495aabe9a9ffd862bdb4a457f else 0) else (if j < 715 then (if j = 714 then 0x54ad9ffcc0359e9b9da7fc1962e9b7a496c else 0) else (if j = 715 then 0x4a2fbedd0a3c597c919cffd90241bcb2d53 else 0))) else (if j < 718 then (if j < 717 then (if j = 716 then 0x49ef3f78d13fdacc41a2ffd83269a7b4963 else 0) else (if j = 717 then 0x486e0ed8df495b2c4190ffda021d9facd80 else 0)) else (if j < 723 then (if j = 718 then 0x4cee6f8cec301c4c55a2ffda5255b5ab55b else 0) else (if j = 723 then 0x4bad0f08ee3a5d9c4988ffdbe20dada5d74 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 419 then (if j < 323 then (if j < 226 then (if j < 215 then (if j < 208 then (if j < 193 then (if j = 190 then 0x803ff57f398e51a9ada6e1d6f3fe3f52e79 else 0) else (if j < 194 then (if j = 193 then 0x803ff38b089455ca31d9f096b3e61953e6b else 0) else (if j = 194 then 0x803ff5331e7f16aae177e7d5b43e1956a7f else 0))) else (if j < 212 then (if j = 208 then 0x80001a96035324a5fa459ce7a4564258a5a else 0) else (if j < 214 then (if j = 212 then 0x80001b71f858e3760610a5a8240e3c55e52 else 0) else (if j = 214 then 0x80001c4df45860262e0aae2963a6295165a else 0)))) else (if j < 222 then (if j < 217 then (if j = 215 then 0x8000186a374d663a318f88e6352a649c55f else 0) else (if j < 220 then (if j = 217 then 0x8000184e0141687ae1ac8726d502749cd55 else 0) else (if j = 220 then 0x8000188a714b6759a5648e6654ea679955e else 0))) else (if j < 224 then (if j < 223 then (if j = 222 then 0x800017ee6c2dac3ae9699568d3da7f99d46 else 0) else (if j = 223 then 0x800018b65429a8fb15899128045e729f53c else 0)) else (if j < 225 then (if j = 224 then 0x8000188e2e4363ea89c588a6355a619d952 else 0) else (if j = 225 then 0x80001802283c673ab1cd8e66351a6699d55 else 0))))) else (if j < 316 then (if j < 241 then (if j < 228 then (if j = 226 then 0x8000183a9b37686a49649827a42e669b14b else 0) else (if j < 238 then (if j = 228 then 0x80001872473fa82a199b8be6a50a7398d53 else 0) else (if j = 238 then 0x800019af197894d5f5d061ed4a3d8997131 else 0))) else (if j < 313 then (if j = 241 then 0x8000178ea856de78b20372ab1955a897d2f else 0) else (if j < 314 then (if j = 313 then 0x8009960aa07cf03ba00140a58aae1b9897b else 0) else (if j = 314 then 0x800015e69f7fb619b81727a9bb66269dd53 else 0)))) else (if j < 319 then (if j < 317 then (if j = 316 then 0x800016ba488377467ce029a8fb5e339ad5d else 0) else (if j < 318 then (if j = 317 then 0x8000164e4d8bb376292927ea2b661c9b165 else 0) else (if j = 318 then 0x800015428c896ea9b8a525aa8b7a0f9e55f else 0))) else (if j < 321 then (if j < 320 then (if j = 319 then 0x800015b28e81ac3928f027eafb2a139c966 else 0) else (if j = 320 then 0x800016365085b114fdb7276b1b422099166 else 0)) else (if j < 322 then (if j = 321 then 0x800016ee1687f323fdd52729eb522f97570 else 0) else (if j = 322 then 0x8000165e1a922e03a23924eabb7a1498579 else 0)))))) else (if j < 369 then (if j < 331 then (if j < 326 then (if j < 324 then (if j = 323 then 0x8000171226892d6599af2aa9ab221c9917c else 0) else (if j < 325 then (if j = 324 then 0x800015b62f92e8b5862a262aeb76049b176 else 0) else (if j = 325 then 0x800016b63d8be5643a8025ab3b360f98983 else 0))) else (if j < 327 then (if j = 326 then 0x800016de1b92a91292a920aafb72169698e else 0) else (if j < 328 then (if j = 327 then 0x800015fe009b22e3e2eb212acba1f999993 else 0) else (if j = 328 then 0x8000167627961ea55aa3242a7b6dfc9ad91 else 0)))) else (if j < 362 then (if j < 360 then (if j = 331 then 0x80001716088fa2443ec0256a5b32089819d else 0) else (if j < 361 then (if j = 360 then 0x8000167db48e1ec96e2d5d1f761a7994647 else 0) else (if j = 361 then 0x800017dd598d5c495e605b20a5c2769564f else 0))) else (if j < 365 then (if j < 364 then (if j = 362 then 0x800016854398e2f92e3d659f855a8392e50 else 0) else (if j = 364 then 0x800017a90f98a228666a696064fa828ee5b else 0)) else (if j < 367 then (if j = 365 then 0x800016a5648f62a8a664645f058a809125b else 0) else (if j = 367 then 0x800017b1388ba288b65965a0452a8592250 else 0))))) else (if j < 403 then (if j < 377 then (if j < 370 then (if j = 369 then 0x800017850389a21906955fdfc54a7f94a63 else 0) else (if j < 371 then (if j = 370 then 0x800017a8969a26284aa66cdff486878ee6d else 0) else (if j = 371 then 0x80001600d0a32878ba716dde94c28d8fe64 else 0))) else (if j < 378 then (if j = 377 then 0x800017451492e6f7ca7370dee4c2898d263 else 0) else (if j < 397 then (if j = 378 then 0x800015a52591a6692a7c6c5c35627292e76 else 0) else (if j = 397 then 0x80384865c5361afffd9b3a929c11e4e5d72 else 0)))) else (if j < 410 then (if j < 404 then (if j = 403 then 0x803ff71db041a89fc0f6322fa61992fa545 else 0) else (if j < 409 then (if j = 404 then 0x803ff799c34427bfc0c833f085ad98f4d5a else 0) else (if j = 409 then 0x803e88619244a27ffd0f396fd59da2f1d55 else 0))) else (if j < 416 then (if j < 414 then (if j = 410 then 0x803e68a1a64621fffcec3cb06545a4eb96b else 0) else (if j = 414 then 0x803e47c1725ca15ffd0c39aed5ad99f555a else 0)) else (if j < 417 then (if j = 416 then 0x80001616239561432b251f2c0b79fe98194 else 0) else (if j = 417 then 0x800015ba3d9e58b42b481cebdbb1ee9b594 else 0))))))) else (if j < 546 then (if j < 528 then (if j < 499 then (if j < 494 then (if j < 489 then (if j = 419 then 0x800015b5fc9a1a85ef0c25aa3b7de69bd9d else 0) else (if j < 491 then (if j = 489 then 0x800016ea0dc913380de25a1ccc99ac76a1f else 0) else (if j = 491 then 0x8000164630c018b749e45e1d0c65a876e1c else 0))) else (if j < 495 then (if j = 494 then 0x8000161208c5168762225c5cdc6da675e29 else 0) else (if j < 497 then (if j = 495 then 0x8000150e34d25747120b5e5cccb59d73a21 else 0) else (if j = 497 then 0x800015ce56b0d8e7122261decb99ac75a25 else 0)))) else (if j < 502 then (if j < 500 then (if j = 499 then 0x800015b5d9c79428ca2a5c1dac11a777e2a else 0) else (if j < 501 then (if j = 500 then 0x8000157a11b49b97662d60de1bbda478627 else 0) else (if j = 501 then 0x8000151e14b658e86226605f1b75a679225 else 0))) else (if j < 526 then (if j < 510 then (if j = 502 then 0x800015ca10ad97b7ea52601f1b41ad77a34 else 0) else (if j = 510 then 0x803f16fd7c69941b5b11006bba11da7def9 else 0)) else (if j < 527 then (if j = 526 then 0x80001387ab9e643808be5e3c4626805dd42 else 0) else (if j = 527 then 0x8000136f55936488dd0a5ff736967268951 else 0))))) else (if j < 534 then (if j < 531 then (if j < 529 then (if j = 528 then 0x8000137b5d90e4b895185f78b66a786614b else 0) else (if j < 530 then (if j = 529 then 0x80001357799ae6b81cda5fb9a6668061148 else 0) else (if j = 530 then 0x800012bf3d99a658294461f726ae7766549 else 0))) else (if j < 532 then (if j = 531 then 0x80001367f07d6189a4c68f1989ceb37452f else 0) else (if j < 533 then (if j = 532 then 0x800013d75c8364d901198cd9e99aa975d43 else 0) else (if j = 533 then 0x800012ff8c7ae369d52587dae9bea97952f else 0)))) else (if j < 539 then (if j < 535 then (if j = 534 then 0x80001417aa7a2009a1088dd9a9b2a276d40 else 0) else (if j < 537 then (if j = 535 then 0x800014dbae8e5e5864eb99d8397e9b6f558 else 0) else (if j = 537 then 0x80001d551c889f55761eb752d932655a5de else 0))) else (if j < 543 then (if j < 541 then (if j = 539 then 0x80001c81048e2345920daf14293e6c5a1e1 else 0) else (if j = 541 then 0x80001b68ec86e5565a35a2d5c91e6b5bdfa else 0)) else (if j < 544 then (if j = 543 then 0x80001496f9772609655184dad9929f7b14b else 0) else (if j = 544 then 0x80001437197ce6d9692487d9f9c2a478945 else 0)))))) else (if j < 744 then (if j < 605 then (if j < 600 then (if j < 547 then (if j = 546 then 0x800014ff748223391ccf8e9919aea673d4f else 0) else (if j < 599 then (if j = 547 then 0x8000153b1f8862f841379298f9769673961 else 0) else (if j = 599 then 0x800014773a9522887d145f77d6826e67957 else 0))) else (if j < 601 then (if j = 600 then 0x8000132f8ba3a367d4f7607a766e755f946 else 0) else (if j < 602 then (if j = 601 then 0x800014bafa9425c8012f603636aa736895c else 0) else (if j = 602 then 0x800013cf3d9aa2d7e1466138a67a7064d4f else 0)))) else (if j < 671 then (if j < 606 then (if j = 605 then 0x800013fb109ee7271d4061b776a67963551 else 0) else (if j < 670 then (if j = 606 then 0x800014caf1a0656745386136a6c26f6555d else 0) else (if j = 670 then 0x803ffcb28668e321f9f6f2460a91ff56dd6 else 0))) else (if j < 741 then (if j < 712 then (if j = 671 then 0x803ffb7e8f4c6de2e1c8e3c63b79ef569e0 else 0) else (if j = 712 then 0x800014d952c75f2b05af6b69f7a1e7a5959 else 0)) else (if j < 742 then (if j = 741 then 0x803a87fd76af37a34186005c8d232c9217f else 0) else (if j = 742 then 0x803b682943a1f7c381ce005d2ce74e8e171 else 0))))) else (if j < 768 then (if j < 758 then (if j < 754 then (if j = 744 then 0x803a48ad5ca5b7520dea005c2d3b2f92979 else 0) else (if j < 756 then (if j = 754 then 0x803c358dffacf7963ce7005ddceb4c8cd71 else 0) else (if j = 756 then 0x803c85f5e5a07855753d005dccdb668b561 else 0))) else (if j < 762 then (if j < 759 then (if j = 758 then 0x803947ed72a835a345c7005c6d472c92977 else 0) else (if j = 759 then 0x803a1771b5a77663f56f005c3d5f3290178 else 0)) else (if j < 767 then (if j = 762 then 0x803cd5a21ba43677cc98005e5cff4d88179 else 0) else (if j = 767 then 0x803a25857f877ff5e5895ce1569bba69973 else 0)))) else (if j < 774 then (if j < 770 then (if j = 768 then 0x80001605f7a55c0b097a62e8483ddcaad65 else 0) else (if j < 773 then (if j = 770 then 0x80001661b5afd8eaf5b164691805daaad62 else 0) else (if j = 773 then 0x800015a640a0d72bb1835e696841ccb0d5e else 0))) else (if j < 780 then (if j < 778 then (if j = 774 then 0x8000147204b5598bfd81626a6801cbaf157 else 0) else (if j = 778 then 0x803a85d954807ff4edf955e3369fc669963 else 0)) else (if j < 782 then (if j = 780 then 0x803975a5568cbff4c9dd5d63463fa86ad73 else 0) else (if j = 782 then 0x80385611398ebff5c1986462061b9d68989 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 185 oHint uHint (185+k)) 592 6 := by
  decide +kernel


theorem checked : Rows 185 186 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288))))) (append_segment (append_segment (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352)) (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432)))) (append_segment (append_segment (append_segment pass448 pass464) (append_segment pass480 (append_segment pass496 pass512))) (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))))))

end Row185

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
