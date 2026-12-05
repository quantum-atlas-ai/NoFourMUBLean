import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row085

private def oHint (j : Nat) : Nat := (if j < 478 then (if j < 225 then (if j < 220 then (if j < 217 then (if j < 216 then (if j = 215 then 0x49ae044bff895c52fe3c4beaf2e20373f95 else 0) else (if j = 216 then 0x49ae335fff825f631e5d4f68f2f5e974bb6 else 0)) else (if j < 218 then (if j = 217 then 0x472e2353ff7c9ec35e714a2b02d1ee733b4 else 0) else (if j < 219 then (if j = 218 then 0x4a2cd417ff7b5f62e25948e97335fb74ba7 else 0) else (if j = 219 then 0x4c2c94cfff899ce27a324f68a3260379385 else 0)))) else (if j < 222 then (if j < 221 then (if j = 220 then 0x486cd4dbff8e1ba22249482bd2f60977f79 else 0) else (if j = 221 then 0x452d336bff851e3296834faae2ddd978b9e else 0)) else (if j < 223 then (if j = 222 then 0x412da337ff7f5e02ce9f486d62a9dd75fa5 else 0) else (if j < 224 then (if j = 223 then 0x426e33bbff7e5dc3226e446dd2d9f06cbb3 else 0) else (if j = 224 then 0x466da42bff7f9d93224f4a2b3301f56efb0 else 0))))) else (if j < 399 then (if j < 227 then (if j < 226 then (if j = 225 then 0x40ad92bfff74e0a326a6492b02e9c5727dd else 0) else (if j = 226 then 0x432db447ff899bd2925f482d82ddf071b96 else 0)) else (if j < 228 then (if j = 227 then 0x46ac9537ff8d19e27a3a4c6b430df975f85 else 0) else (if j < 398 then (if j = 228 then 0x45ac040bff801e92467e47ab6319ec77797 else 0) else (if j = 398 then 0x697caf1ce441d6cffcebed1024d08ce6dee else 0)))) else (if j < 401 then (if j < 400 then (if j = 399 then 0x68bd6ffd251e5aeffcc0efce55b461e95e7 else 0) else (if j = 400 then 0x5cba8f8151071edffcd3e09385f040dbe17 else 0)) else (if j < 402 then (if j = 401 then 0x647a6ffd51125fef20ace1d0061c7ce65da else 0) else (if j < 477 then (if j = 402 then 0x5ffd9fb4dd35187ffce6e84f553460f0df8 else 0) else (if j = 477 then 0x6a7cdf9cea3559cffcc9f3cff490a4ec1b6 else 0)))))) else (if j < 712 then (if j < 483 then (if j < 480 then (if j < 479 then (if j = 478 then 0x63fcaf90f625dafffceced51851473e71dc else 0) else (if j = 479 then 0x627ddffcbc46985fd8baed0e147895fc5c4 else 0)) else (if j < 481 then (if j = 480 then 0x5dfaffa0ed2b5d7ffcb5e19254f07dea9ee else 0) else (if j < 482 then (if j = 481 then 0x63bcdef8bf44d72ffd08ef1254289dea1cc else 0) else (if j = 482 then 0x5dfbaf5cbe349b8ffcedea5404249beb9c1 else 0)))) else (if j < 485 then (if j < 484 then (if j = 483 then 0x603b4ffd0d211e0f04d9e390859c86ee5c1 else 0) else (if j = 484 then 0x5ffc4ffcd2381b8f64c8eb106488a9f75a3 else 0)) else (if j < 486 then (if j = 485 then 0x58bcff8c9b40d9cffcefe61234407ff6dd8 else 0) else (if j < 711 then (if j = 486 then 0x5efe4fa4aa47d71ffce6f510e3b4a4fa1a1 else 0) else (if j = 711 then 0xaeb7cb59b3547ff1ada8c5f7481e62188b9 else 0))))) else (if j < 769 then (if j < 764 then (if j < 763 then (if j = 712 then 0xbf780c5199437ff2898de03089023c190a9 else 0) else (if j = 763 then 0x9eb838a9e4703ff20da1a57d276688140f3 else 0)) else (if j < 765 then (if j = 764 then 0x90f6b7ea0b723dd1f9ca94fff6ce8b1dd02 else 0) else (if j < 768 then (if j = 765 then 0x8f37268234817c62adad8bfff6de9b1b91a else 0) else (if j = 768 then 0xa7376939dc64fff2bd84b3b8382a65150fa else 0)))) else (if j < 772 then (if j < 770 then (if j = 769 then 0x9f77ca81d658fff111d1b1bd476e711a8bf else 0) else (if j < 771 then (if j = 770 then 0xa5f78a39dd53bff20db1bab9581e50194d3 else 0) else (if j = 771 then 0xb179bb6dbd537ff1f989c9f568fe4c164b0 else 0))) else (if j < 775 then (if j = 772 then 0x9eb9488df26ffff23990a43d281a81110df else 0) else (if j < 777 then (if j = 775 then 0xa4f9baa1d2643ff0f9a4b9fa380a66174bf else 0) else (if j = 777 then 0x8b7725de66803cf2e9918cbff6f68218536 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 575 then (if j < 362 then (if j < 291 then (if j < 284 then (if j < 206 then (if j < 198 then (if j = 99 then 0x8000181998885568c6beb31f8749ab86da4 else 0) else (if j < 202 then (if j = 198 then 0x800017f1d178aa15326589eee6c26a57d71 else 0) else (if j = 202 then 0x803ff5ddff6dd8bd4df46bd94851d1ce5a2 else 0))) else (if j < 279 then (if j = 206 then 0x80001865677ae9e5ba8d88eec7425150d8e else 0) else (if j < 283 then (if j = 279 then 0x803ff475c78aa8bf808b5d1a286194d51f1 else 0) else (if j = 283 then 0x803cf50dfe78e1cffcc65899e895b1d21e9 else 0)))) else (if j < 287 then (if j < 285 then (if j = 284 then 0x803ff43dab8eebaf5c7f6019587587da5e5 else 0) else (if j < 286 then (if j = 285 then 0x803ff50985942b7e8c945dd7d8d57ee19d8 else 0) else (if j = 286 then 0x803ff689e47c5a1d59926d9897f1c7d0dbf else 0))) else (if j < 288 then (if j = 287 then 0x803ff6a1a864de1d41e966dbd879c4cb19b else 0) else (if j < 289 then (if j = 288 then 0x803ff6b60a58de3d2db770d84875afcd9b7 else 0) else (if j = 289 then 0x803ff675f781158ded966599580ddad01bb else 0))))) else (if j < 303 then (if j < 296 then (if j < 294 then (if j = 291 then 0x803ff5a5a487a61ff07c559a2871a0dbde5 else 0) else (if j < 295 then (if j = 294 then 0x803ea4f24974001d23604d360556ddaa893 else 0) else (if j = 295 then 0x803ff48a0173c86d0b4449b705c6cda6c93 else 0))) else (if j < 297 then (if j = 296 then 0x803ff44248708b7bbb3f4ef7b5a6c3a5489 else 0) else (if j < 301 then (if j = 297 then 0x803ff442308644dc6f3d4cf7b54ae3a2498 else 0) else (if j = 301 then 0x803ff34e197b82bd63a252b5e592d7a887f else 0)))) else (if j < 332 then (if j < 304 then (if j = 303 then 0x803ff4e23465416d3b994fb485c6daac481 else 0) else (if j < 311 then (if j = 304 then 0x803ff5265771c24bfb7551b54586e5a4c8d else 0) else (if j = 311 then 0x803ad6a20f771ebffc84569bd88598baa4e else 0))) else (if j < 337 then (if j < 334 then (if j = 332 then 0x803d95861c76801d0b66507325d2dca38b3 else 0) else (if j = 334 then 0x803ff3ede87f420d3fb254b3b5eee4a2c8c else 0)) else (if j < 361 then (if j = 337 then 0x803d14ea1e88401c736c55f21606cc9bcd1 else 0) else (if j = 361 then 0x80001a32275e22a61a2c5ba78446d680a2c else 0)))))) else (if j < 420 then (if j < 368 then (if j < 365 then (if j < 363 then (if j = 362 then 0x80001926226a66b602075d67e446d87f623 else 0) else (if j < 364 then (if j = 363 then 0x800017965b6267d6c60e5a27c46ece82229 else 0) else (if j = 364 then 0x80001a261569a665021f5f2803eee77d228 else 0))) else (if j < 366 then (if j = 365 then 0x80001962465be745363a5a2833eee77ee34 else 0) else (if j < 367 then (if j = 366 then 0x800018d63a5b6447221d5a26c4aac483a2c else 0) else (if j = 367 then 0x80001a462a5926d55e255a2803f6f47f227 else 0)))) else (if j < 371 then (if j < 369 then (if j = 368 then 0x800018663858e5a6e23f5b26947ac883236 else 0) else (if j < 370 then (if j = 369 then 0x800019de1c53e5a5de535ca6b416e280a37 else 0) else (if j = 370 then 0x800019f9f56527a51a416226d3e6ea7d22f else 0))) else (if j < 377 then (if j < 376 then (if j = 371 then 0x800018e2046da8d59e2060e7641ade7e227 else 0) else (if j = 376 then 0x800018f63e5da9a58e1959e80416ea7e22e else 0)) else (if j < 378 then (if j = 377 then 0x80001a02315ce9a45e345be803bef97be35 else 0) else (if j = 378 then 0x800018623956e85636465b664486bf7da57 else 0))))) else (if j < 513 then (if j < 452 then (if j < 421 then (if j = 420 then 0x800018fd8db962c595c5b361b8a2616d8d7 else 0) else (if j < 428 then (if j = 421 then 0x80001889dbb0d477f608afe3084671694ef else 0) else (if j = 428 then 0x8000169e187bd719129e6d5f357dfda6662 else 0))) else (if j < 511 then (if j = 452 then 0x8000183e1d78d39a0e37a15fb785a07e20a else 0) else (if j < 512 then (if j = 511 then 0x803ffd29e86130c8283afc6273c9da86cfe else 0) else (if j = 512 then 0x803619e62e6d2aabf001cfe07509f18c557 else 0)))) else (if j < 516 then (if j < 514 then (if j = 513 then 0x803f9ed190572a050184ffe453f1cf7e4f1 else 0) else (if j < 515 then (if j = 514 then 0x803fcfa57060e412e22effe5e3b9cc7acf6 else 0) else (if j = 515 then 0x803ffeb97a5cad64298bf8a54415bf7d909 else 0))) else (if j < 518 then (if j < 517 then (if j = 516 then 0x803ffd39c04ff3977c9ff764041dcb840fd else 0) else (if j = 517 then 0x803ffe057f63732628bdf6249405c381512 else 0)) else (if j < 519 then (if j = 518 then 0x803f9cd5d66bf527dc01f1e353ddcf8891a else 0) else (if j = 519 then 0x803fff7d4c5fa672ce40f866d40dba7890c else 0))))))) else (if j < 617 then (if j < 594 then (if j < 583 then (if j < 580 then (if j < 577 then (if j = 575 then 0x80393f05d456a0d3223fffd785b5ee82d1d else 0) else (if j < 578 then (if j = 577 then 0x80395ef5b54c1dd49e5effd8b5b9eb81115 else 0) else (if j = 578 then 0x8039cf15cc58d9f3529dffd83569f885112 else 0))) else (if j < 581 then (if j = 580 then 0x8039ef35af4d15c4b6cbffd8e575f984d06 else 0) else (if j < 582 then (if j = 581 then 0x8038feb5cf5b1d14b21dffd95571ef7fd1d else 0) else (if j = 582 then 0x803a7ed9a257555506b7ffd9c54df382512 else 0)))) else (if j < 588 then (if j < 586 then (if j = 583 then 0x80398ef1c35bd3b4caa7ffd9b52dfc83d0d else 0) else (if j < 587 then (if j = 586 then 0x803c0bddfb64eb6b2001eee16445e887917 else 0) else (if j = 587 then 0x8030e8ae2688154ffc3cc19f6542138dd71 else 0))) else (if j < 591 then (if j < 590 then (if j = 588 then 0x8033a9223c73641dbc01c81fd545fe8c966 else 0) else (if j = 590 then 0x803fce7575642e76b0d0ffe433a9d180cfb else 0)) else (if j < 593 then (if j = 591 then 0x80397b79eb6e2f6a3001dd6204a9e087542 else 0) else (if j = 593 then 0x8035ba3e05829efdcc01d15fc4c9f48dd66 else 0))))) else (if j < 609 then (if j < 597 then (if j < 595 then (if j = 594 then 0x803f9e5d8c502de63d35ffe4d3ddcd808e8 else 0) else (if j < 596 then (if j = 595 then 0x803f1f513c5f67e4adcfffe593b5ce7c4f4 else 0) else (if j = 596 then 0x803ffed18468aeb42537fda4f395cb80503 else 0))) else (if j < 598 then (if j = 597 then 0x803ffe49855bf2c50d10fa65d3b1c581cfa else 0) else (if j < 608 then (if j = 598 then 0x803fffc1325228038a39fd67b3e9bf788ec else 0) else (if j = 608 then 0x803865d99a4dfff5a24f57a644cbab7598b else 0)))) else (if j < 612 then (if j < 610 then (if j = 609 then 0x803687017647fff62e1e58a5c4f39178196 else 0) else (if j < 611 then (if j = 610 then 0x80387569ae54fff54253566604c7c17557f else 0) else (if j = 611 then 0x8037a621a447fff5ee38576594cfb576589 else 0))) else (if j < 615 then (if j < 613 then (if j = 612 then 0x8038d56dab4cfff5c6535627047bc871d8a else 0) else (if j = 613 then 0x8038b561b35bfff50e405427546fd373180 else 0)) else (if j < 616 then (if j = 615 then 0x8037a69dae55bff526095525a4c3bc79183 else 0) else (if j = 616 then 0x803786f5964efff5a607566674aba677595 else 0)))))) else (if j < 727 then (if j < 653 then (if j < 650 then (if j < 632 then (if j = 617 then 0x803736d17f527ff5921f56e53533897819d else 0) else (if j < 646 then (if j = 632 then 0x803ff13e239c21f73b35b519a8969491893 else 0) else (if j = 646 then 0x8038ded9a25b1e84663fffd90591e580921 else 0))) else (if j < 651 then (if j = 650 then 0x80391ec9895918657680ffda1565ea81116 else 0) else (if j < 652 then (if j = 651 then 0x8039aed1a063d3848ac4ffd9b511f685115 else 0) else (if j = 652 then 0x8039df1d975b51f47ef8ffd8d535fd88507 else 0)))) else (if j < 721 then (if j < 697 then (if j = 653 then 0x803a3ee18b5e49d66b0bffdaa4fdfe85504 else 0) else (if j < 710 then (if j = 697 then 0x80001652f4845699ad939cd4da9daa94d9b else 0) else (if j = 710 then 0x8000186a0b5f5a5a262e946c253e058e162 else 0))) else (if j < 725 then (if j < 722 then (if j = 721 then 0x80001c2e642d64e9014d7dae646a619714f else 0) else (if j = 722 then 0x80001bb24d31a3492d827ded74ba5e9694e else 0)) else (if j < 726 then (if j = 725 then 0x800019b23c54250971597deba4667198962 else 0) else (if j = 726 then 0x800018761e612489f5787fea24866f9bd5f else 0))))) else (if j < 735 then (if j < 730 then (if j < 728 then (if j = 727 then 0x80001c0a7c2525f93d4079ae4436789994d else 0) else (if j < 729 then (if j = 728 then 0x80001b26593de3996d537e2df4625f98951 else 0) else (if j = 729 then 0x80001a3e4b42a369dd6d7d6cc472689b94d else 0))) else (if j < 731 then (if j = 730 then 0x8003ae6eae0067383537792f54926494553 else 0) else (if j < 734 then (if j = 731 then 0x8006fdc298006648e15c77ad64d66396960 else 0) else (if j = 734 then 0x800019665e4c64a9cd597b6c4456799a958 else 0)))) else (if j < 738 then (if j < 736 then (if j = 735 then 0x80001a566946e2e98d557c6db4626698953 else 0) else (if j < 737 then (if j = 736 then 0x80001d66930fe608dd3e77f0343e7298142 else 0) else (if j = 737 then 0x800018b2525d634a15527eeb944e6b9bd5c else 0))) else (if j < 740 then (if j < 739 then (if j = 738 then 0x800019066f48e40a59547aac9432799e94c else 0) else (if j = 739 then 0x80001b02853565b9d114792eb3de7b9cd4d else 0)) else (if j < 745 then (if j = 740 then 0x80001ac29032a5a9cd26766ec3fe839bd4c else 0) else (if j = 745 then 0x80001b748cd0561819f199930a69b9989b7 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 85 oHint uHint (85+k)) 688 10 := by
  decide +kernel


theorem checked : Rows 85 86 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))) (append_segment (append_segment pass608 (append_segment pass624 pass640)) (append_segment pass656 (append_segment pass672 pass688))))))

end Row085

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
