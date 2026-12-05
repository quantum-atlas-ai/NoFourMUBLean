import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row132

private def oHint (j : Nat) : Nat := (if j < 675 then (if j < 445 then (if j < 427 then (if j < 425 then (if j < 424 then (if j = 423 then 0xc08dc95fff6b6c9108ea78a6e69baf3956e else 0) else (if j = 424 then 0xc08db8dfff6b2ce0c91578e7f657c338d5c else 0)) else (if j < 426 then (if j = 425 then 0xc24fa94bff656ba1c0e773a4a723c135d81 else 0) else (if j = 426 then 0xc350690bff5fed61ccf07269b683a839169 else 0))) else (if j < 430 then (if j < 428 then (if j = 427 then 0xc3d1292fff636e6134f06d2746cbb740168 else 0) else (if j = 428 then 0xc50f390fff6a2f10391175a9b64bb43fd43 else 0)) else (if j < 443 then (if j = 430 then 0xc391d8f3ff60ad5199016ca656fbc53c96e else 0) else (if j < 444 then (if j = 443 then 0xc697cffe1e6826f58c63775cb89fbd7ec80 else 0) else (if j = 444 then 0xc3574ffe3b6a66a5285778ddd8539e7e49d else 0))))) else (if j < 504 then (if j < 447 then (if j < 446 then (if j = 445 then 0xc497cffe316824d50c907bdd688b9a81481 else 0) else (if j = 446 then 0xc396fffe2a6526553083841dd807a079c92 else 0)) else (if j < 456 then (if j = 447 then 0xc698effe3164e6b5a857761d78b7a77d48f else 0) else (if j < 503 then (if j = 456 then 0xc598cffe416164c528927fde286f8b7c88e else 0) else (if j = 503 then 0xc517bffdfd6226d5b096811cc863b47b87d else 0)))) else (if j < 672 then (if j < 506 then (if j = 504 then 0xc6189ffe1c5fa655ac87805da86fa479487 else 0) else (if j = 506 then 0xc81a4ffe0b61267558a67a5b68e7b680877 else 0)) else (if j < 673 then (if j = 672 then 0x49378ff8f635d7adc954ffd2533585d5131 else 0) else (if j < 674 then (if j = 673 then 0x4ef26e1d074d986d2178ffd4a33d81b8980 else 0) else (if j = 674 then 0x49352e993143975d894dffd3b2dd99c595b else 0)))))) else (if j < 685 then (if j < 680 then (if j < 677 then (if j < 676 then (if j = 675 then 0x44b4ff6ce344d85d7d55ffd482d166cd964 else 0) else (if j = 676 then 0x46b73ffd102c58cdd547fc558291a2d6913 else 0)) else (if j < 678 then (if j = 677 then 0x4e335ea1243ad93d516cffd662c1a9bbd4e else 0) else (if j < 679 then (if j = 678 then 0x50f0deb0d2499adcc589ffd7e2e185b197a else 0) else (if j = 679 then 0x4a733f88d33b5a7d3d73ffd752ad7dc2d53 else 0)))) else (if j < 682 then (if j < 681 then (if j = 680 then 0x4ff1bf44f9329b7d0180ffd95275a7b514d else 0) else (if j = 681 then 0x4a716e391047d9ed1d67ffd842658fb6975 else 0)) else (if j < 683 then (if j = 682 then 0x40753fa8f73a193db541ffd7520d7dd1143 else 0) else (if j < 684 then (if j = 683 then 0x46b43e8d393a593db144ffd821fdafc3d3f else 0) else (if j = 684 then 0x52affffcb0349dfc6d90f99b12ad94b0561 else 0))))) else (if j < 715 then (if j < 687 then (if j < 686 then (if j = 685 then 0x46738faced2edb1d8d63ffd9b20192c6535 else 0) else (if j = 686 then 0x4231ae7508465abd7145ffdae19d83be96b else 0)) else (if j < 713 then (if j = 687 then 0x3cb5cf7d14315a1e2d24ffda91299bd551a else 0) else (if j < 714 then (if j = 713 then 0x4dafdf10ec3b1cacb977ffdb82159cadd6a else 0) else (if j = 714 then 0x546ddffcc230201bf58df3dc62b999aa572 else 0)))) else (if j < 717 then (if j < 716 then (if j = 715 then 0x47b28f1d0d2adc0db55cffdca171b2bed28 else 0) else (if j = 716 then 0x46b0ef9cde319c9d2d6cffdb31d18ebd950 else 0)) else (if j < 718 then (if j = 717 then 0x44f02ed4e93e1d0d4d51ffdd517185b7d67 else 0) else (if j < 723 then (if j = 718 then 0x4a707ffce0219e8d3170fd5dd1b19db7142 else 0) else (if j = 723 then 0x476f6f68db2f1fbd4d4cffdf81398eb3559 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 411 then (if j < 323 then (if j < 222 then (if j < 189 then (if j < 136 then (if j < 134 then (if j = 133 then 0x803ff566c1711649f643c5986581c1646ad else 0) else (if j < 135 then (if j = 134 then 0x803ff67b118a16580dbdc116b52ddf696bc else 0) else (if j = 135 then 0x803ff553267dd0b9a61ac616d555d464abc else 0))) else (if j < 138 then (if j < 137 then (if j = 136 then 0x803ff422d960159bda54c9d86581ae62eb9 else 0) else (if j = 137 then 0x803ff49acd8619897200c41a34a1cc662be else 0)) else (if j < 146 then (if j = 138 then 0x803ff51f449c95d7e5a7c717349ddf6aabc else 0) else (if j = 146 then 0x803ffbfd8d82112786816eb424edfda2143 else 0)))) else (if j < 192 then (if j < 190 then (if j = 189 then 0x803ff5ab026115bb05f7c197457dc3646d0 else 0) else (if j < 191 then (if j = 190 then 0x803ff5735684139989a1c116e4e5de672d8 else 0) else (if j = 191 then 0x803ff3fed2745bab11e2c49a34adb5666d0 else 0))) else (if j < 194 then (if j < 193 then (if j = 192 then 0x803ff58b127e96f999bcc895b575be6aeba else 0) else (if j = 193 then 0x803ff3ab258a973a0dcfd057e481c7656c1 else 0)) else (if j < 217 then (if j = 194 then 0x803ff53f3775185ab574c7563509c168ed8 else 0) else (if j = 217 then 0x800018b1e64be63ac9af7622c6be49a317e else 0))))) else (if j < 314 then (if j < 226 then (if j < 223 then (if j = 222 then 0x800018664f38e9bacd6b8024a5c650a2172 else 0) else (if j < 224 then (if j = 223 then 0x8000191e3c34668b05877e23e62a44a6967 else 0) else (if j = 224 then 0x800018da174ce1ca81c8796286ea37a357a else 0))) else (if j < 241 then (if j < 238 then (if j = 226 then 0x800018a68041260a456585a425d23da1d73 else 0) else (if j = 238 then 0x800019cb187d13e615c064ac0b095b9513c else 0)) else (if j < 313 then (if j = 241 then 0x80001792a25c5da8d9f77129ba5d779793a else 0) else (if j = 313 then 0x800965f29d80ef9bac0143e2db5a0199985 else 0)))) else (if j < 319 then (if j < 317 then (if j < 316 then (if j = 314 then 0x800015ca9985b479bc252a254c8df8a1167 else 0) else (if j = 316 then 0x800016a63e89b5d67ced2b641c9e029e974 else 0)) else (if j < 318 then (if j = 317 then 0x80001626439231a6293f28653cc9e4a057d else 0) else (if j = 318 then 0x8000150683906c89c8be2625fcc5d5a3d75 else 0))) else (if j < 321 then (if j < 320 then (if j = 319 then 0x8000158a878869b939092826ac65dda1d7c else 0) else (if j = 320 then 0x8000161a468c6f24fdcb27e65c8de99e57f else 0)) else (if j < 322 then (if j = 321 then 0x800016da0a8e7193fde527a4dca9f89c98a else 0) else (if j = 322 then 0x800016360e98ec23aa4f24e5ccddd99e592 else 0)))))) else (if j < 368 then (if j < 360 then (if j < 327 then (if j < 324 then (if j = 323 then 0x800016f61d8eeb8595c629e4ec81e59ed93 else 0) else (if j < 325 then (if j = 324 then 0x800015822399e6758e4725e64ccdc7a158f else 0) else (if j = 325 then 0x8000169e35922314369a24a6ac85d79ed9c else 0))) else (if j < 330 then (if j < 328 then (if j = 327 then 0x800015c9f5a160f3f70420a64cf9bc9fdac else 0) else (if j = 328 then 0x800016461e9c5c455ec323260cbdc2a15a7 else 0)) else (if j < 331 then (if j = 330 then 0x800014ba3ea1d7b8ce5d25667cb9b6a3996 else 0) else (if j = 331 then 0x800016f1ff95603442d92325cc91ce9edb5 else 0)))) else (if j < 364 then (if j < 362 then (if j < 361 then (if j = 360 then 0x80001639ba8c1d09d242441ab85e40a4a5e else 0) else (if j = 361 then 0x80001775638b9ae9c673401ba82e39a6e68 else 0)) else (if j < 363 then (if j = 362 then 0x8000163d4d9560f99e58481ab7d63fa626c else 0) else (if j = 363 then 0x800014a99a91226a2a454719581a43a726a else 0))) else (if j < 366 then (if j < 365 then (if j = 364 then 0x800017411d952058f27f49dba78e3aa3a77 else 0) else (if j = 365 then 0x800016596a8ca0d92677481a67ea3ea3e76 else 0)) else (if j < 367 then (if j = 366 then 0x800016457689ddda565f3eda784a3faae64 else 0) else (if j = 367 then 0x800017554388e0d92e6e485b97a241a526c else 0))))) else (if j < 397 then (if j < 371 then (if j < 369 then (if j = 368 then 0x800015a14f8ba08a32873fd9882a3caae79 else 0) else (if j < 370 then (if j = 369 then 0x8000171d0e87a0897ea7429ad7c23aa8681 else 0) else (if j = 370 then 0x80001738aa95a438e2b84b1b472a39a528d else 0))) else (if j < 377 then (if j < 376 then (if j = 371 then 0x800015c0df9da619428b4cda075a3fa5e84 else 0) else (if j = 376 then 0x800015d94f8f2539465c4f9a27624aa3671 else 0)) else (if j < 378 then (if j = 377 then 0x800016e91f8ea4e86688519ae72645a0e7d else 0) else (if j = 378 then 0x80001569288de4a9a6945199873a4ba1a85 else 0)))) else (if j < 406 then (if j < 404 then (if j < 403 then (if j = 397 then 0x803a5871c934dbdffd8d49ce3c95cddfd88 else 0) else (if j = 403 then 0x803ee6e9b543ea2f7cf129e808c53fffd71 else 0)) else (if j < 405 then (if j = 404 then 0x803fb74dc345298fb8bf26a938793effd80 else 0) else (if j = 405 then 0x803e5725be51224fe10e2ce7c83d51ffd7a else 0))) else (if j < 409 then (if j < 407 then (if j = 406 then 0x803e87a1ba5263cff4cf24e9f8094effd87 else 0) else (if j = 407 then 0x803df729a055a84fa4c724a9488942ffd7f else 0)) else (if j < 410 then (if j = 409 then 0x803e78199344e49ffd012be8c8514afcd7b else 0) else (if j = 410 then 0x803e2851a546e40ffce12de9c7ed52f6d8d else 0))))))) else (if j < 535 then (if j < 501 then (if j < 419 then (if j < 415 then (if j < 412 then (if j = 411 then 0x803c88458655deaffd222de977d55cf8d85 else 0) else (if j < 414 then (if j = 412 then 0x803d37e58b54dd1ffd52332798055afc576 else 0) else (if j = 414 then 0x803e6785785b23affcfa2de8084949fe17c else 0))) else (if j < 417 then (if j < 416 then (if j = 415 then 0x803e07c5725ca5bffcc92f6a07d550f618c else 0) else (if j = 416 then 0x800015f2189c1f233b3b1ea79cb9c39e9ae else 0)) else (if j < 418 then (if j = 417 then 0x8000159233a5166437631ce7bce1b3a15ab else 0) else (if j = 418 then 0x800015863a93db4766872d674c0dc89d59c else 0)))) else (if j < 492 then (if j < 420 then (if j = 419 then 0x80001581f1a09855ff2925e6ac8db1a0db1 else 0) else (if j < 421 then (if j = 420 then 0x8000157629a41a958adf27e72c5dd1961b8 else 0) else (if j = 421 then 0x800014e652a04fc83aec24e89c31bb99dbb else 0))) else (if j < 498 then (if j < 497 then (if j = 492 then 0x800016ee2cb496f7161566db6c4d7278249 else 0) else (if j = 497 then 0x800015ca48b45967061e69dc8c056878646 else 0)) else (if j < 500 then (if j = 498 then 0x80001649cdb5d8a8ca1165dbbc15677e248 else 0) else (if j = 500 then 0x80001561fcb99c175e2e695b9c415b7aa4a else 0))))) else (if j < 524 then (if j < 520 then (if j < 502 then (if j = 501 then 0x8000150e00ba19886a2568dcbbe55e7c248 else 0) else (if j < 510 then (if j = 502 then 0x800015b9fbb11847ee55671c8bc5677aa58 else 0) else (if j = 510 then 0x803ff6ed6562176b730f0e258b6db87daf1 else 0))) else (if j < 522 then (if j < 521 then (if j = 520 then 0x8003f1f7ff935fb9b4d752b437be2a77d78 else 0) else (if j = 521 then 0x800012739792e31978f9503268062d7c978 else 0)) else (if j < 523 then (if j = 522 then 0x8000132fc196220954ad4c7487ea2e79177 else 0) else (if j = 523 then 0x8000125f9d91235959024ef3d7e2337a171 else 0)))) else (if j < 531 then (if j < 526 then (if j < 525 then (if j = 524 then 0x80001243cea0e338a0c84df5d7e6347456c else 0) else (if j = 525 then 0x800012cf969860691d0f4f33b7fe2a7a176 else 0)) else (if j < 529 then (if j = 526 then 0x800013ef649b23a854ea4e3417f2337757a else 0) else (if j = 529 then 0x800013cf349865c865045071e812387957f else 0))) else (if j < 533 then (if j < 532 then (if j = 531 then 0x800013e7d87de05974dc92d729d67478971 else 0) else (if j = 532 then 0x8000146343846398bd30905769b26b79d84 else 0)) else (if j < 534 then (if j = 533 then 0x8000138b737b6209a13a8c5889c26e7c96f else 0) else (if j = 534 then 0x8000149f8e7a9ed9652091d749c2647ad7f else 0)))))) else (if j < 741 then (if j < 569 then (if j < 564 then (if j < 546 then (if j = 535 then 0x8000155b8e8f1d6821069b55b9ba5874d98 else 0) else (if j < 563 then (if j = 546 then 0x800015775982e208e4e99256c9be6977d8d else 0) else (if j = 563 then 0x80001bcd2e7663270a1663eb289644689b9 else 0))) else (if j < 566 then (if j < 565 then (if j = 564 then 0x80001bd5795da3f672445f6af89a5768db8 else 0) else (if j = 565 then 0x80001bf58e7aa24661d160ace856446c5ab else 0)) else (if j < 568 then (if j = 566 then 0x80001a11947d237771e45eeb78863e6e9ba else 0) else (if j = 568 then 0x80001b21d18ba056a18d5e2e483631719a4 else 0)))) else (if j < 600 then (if j < 571 then (if j < 570 then (if j = 569 then 0x80001c31a9819cb6add0622df84a316d1a7 else 0) else (if j = 570 then 0x80001b855073e625de2b632a689a59689b0 else 0)) else (if j < 574 then (if j = 571 then 0x80001b31768e2216a9be63aca866366d5aa else 0) else (if j = 574 then 0x80001c59e2769f954de4666e07fa4e68d9d else 0))) else (if j < 711 then (if j < 671 then (if j = 600 then 0x800013a744a022f8291b50b2982a2c7897c else 0) else (if j = 671 then 0x803ffc8669562d6221bdff8a4959f24c1e0 else 0)) else (if j < 712 then (if j = 711 then 0x8000168d9caa9d1a89ac58e389f599b5d81 else 0) else (if j = 712 then 0x800014e173c41d6b6da0566579e186ba973 else 0))))) else (if j < 768 then (if j < 758 then (if j < 742 then (if j = 741 then 0x803b681d72bbf7f28d7500546ee32695d87 else 0) else (if j < 744 then (if j = 742 then 0x803bb8553bae77a2d9c50054fea3459297c else 0) else (if j = 744 then 0x803b68d953b277d135e200543ee33195d7e else 0))) else (if j < 762 then (if j < 759 then (if j = 758 then 0x803a58116db535d289bb00541f0b299617d else 0) else (if j = 759 then 0x803b4785b6b636d3455400542f073f92179 else 0)) else (if j < 763 then (if j = 762 then 0x803d25aa25b3762758710055dec74f8b57f else 0) else (if j = 763 then 0x8000186e5d735c5a457052218a9993ba587 else 0)))) else (if j < 773 then (if j < 771 then (if j < 770 then (if j = 768 then 0x80001646239d1a7b616551a3aa6180be57b else 0) else (if j = 770 then 0x8000167dd6ab96fb5da253246a317dbe577 else 0)) else (if j < 772 then (if j = 771 then 0x800014f5fca9db6b3da753e46a2d85bad7b else 0) else (if j = 772 then 0x800016b67f785abae99951a27a7987bcd84 else 0))) else (if j < 776 then (if j < 774 then (if j = 773 then 0x800015c2679ad56c15724e242a896dc4173 else 0) else (if j = 774 then 0x8000147e29b117ac697150257a516cc296d else 0)) else (if j < 777 then (if j = 776 then 0x8000178a5588963b059052233a7580bd17e else 0) else (if j = 777 then 0x8000192acf5b99da754950e1cad586bc57d else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 132 oHint uHint (132+k)) 640 11 := by
  decide +kernel


theorem checked : Rows 132 133 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304))))) (append_segment (append_segment (append_segment (append_segment pass320 pass336) (append_segment pass352 (append_segment pass368 pass384))) (append_segment (append_segment pass400 pass416) (append_segment pass432 (append_segment pass448 pass464)))) (append_segment (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))) (append_segment (append_segment pass560 (append_segment pass576 pass592)) (append_segment pass608 (append_segment pass624 pass640))))))

end Row132

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
