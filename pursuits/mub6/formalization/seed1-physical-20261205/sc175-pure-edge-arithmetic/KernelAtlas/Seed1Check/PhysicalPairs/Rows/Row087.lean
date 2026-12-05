import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row087

private def oHint (j : Nat) : Nat := (if j < 402 then (if j < 227 then (if j < 220 then (if j < 219 then (if j = 216 then 0x4eaf32a3ff812322fe5d6667d401e76ff3f else 0) else (if j = 219 then 0x516e23e3ff8721c24e3662e754360b75310 else 0)) else (if j < 221 then (if j = 220 then 0x4cee23dbff8ddf11fa5d5a6c13fe126f705 else 0) else (if j < 226 then (if j = 221 then 0x48ee62abff8661226e8c62eb23ddd86fb31 else 0) else (if j = 226 then 0x46af6337ff8c1fb232745a6e13c1fa68b26 else 0)))) else (if j < 399 then (if j < 228 then (if j = 227 then 0x49ee841bff8e5ed20a4a5beb73e20e6ef17 else 0) else (if j < 398 then (if j = 228 then 0x496cf343ff8121223a875beb7425e86f329 else 0) else (if j = 398 then 0x66ba2ec0fc3317dfd91dffd5e4889fe4d4c else 0))) else (if j < 400 then (if j = 399 then 0x673a6f592a1c9b2f90feffd4a57088e613a else 0) else (if j < 401 then (if j = 400 then 0x5c795f6d4407dd3ffcf9fe97859453e3546 else 0) else (if j = 401 then 0x6039fffd490d1f0f28d3fa9505dc79ea12b else 0))))) else (if j < 481 then (if j < 478 then (if j < 477 then (if j = 402 then 0x5ebbbfd0e52ad88fe101ffd524c477f0d43 else 0) else (if j = 477 then 0x6579fef90e295a5fa509ffd6449cade4935 else 0)) else (if j < 479 then (if j = 478 then 0x613a4f3d101d1a9fed10ffd6f4e882e4941 else 0) else (if j < 480 then (if j = 479 then 0x5d7bffe4d735d90f9ce8ffd4b45095f6930 else 0) else (if j = 480 then 0x59fa3fb0fe1f9c6ffcdcff5724b871ee137 else 0)))) else (if j < 484 then (if j < 482 then (if j = 481 then 0x5ffa9ed8e73357affd24ff17b40ca1e5d4c else 0) else (if j < 483 then (if j = 482 then 0x58b9df44ec251acffd0efe1924248ce813e else 0) else (if j = 483 then 0x5bb9effd1c199d3ef4f6f616357885eb533 else 0))) else (if j < 485 then (if j = 484 then 0x587adffcee271b2f64f3fd16a47494f2525 else 0) else (if j < 486 then (if j = 485 then 0x54bb7fe0c12fd93ffcfdfd97c41476f3d42 else 0) else (if j = 486 then 0x59bb8f6cd63697bfbd12ffd753c4a3ef937 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 435 then (if j < 273 then (if j < 160 then (if j < 143 then (if j < 130 then (if j < 128 then (if j < 103 then (if j = 99 then 0x800018418078d6d9ceafc858c815409a9a6 else 0) else (if j = 103 then 0x8000187d7b721609eec6cd58a7e54298da6 else 0)) else (if j < 129 then (if j = 128 then 0x803ff427279adfa679cebcf7d57d257f112 else 0) else (if j = 129 then 0x803ff3cb0b9f22363dd6bcb665552a82522 else 0))) else (if j < 135 then (if j < 134 then (if j = 130 then 0x803ff42721a4df25a5eabdf84569257e510 else 0) else (if j = 134 then 0x803cc7abf68bd785e0f691bff6915179ce5 else 0)) else (if j < 138 then (if j = 135 then 0x803b0717e58493d7253591bff67169728f1 else 0) else (if j < 142 then (if j = 138 then 0x803ca737ff90966628f693bfb65958794ea else 0) else (if j = 142 then 0x80001919716ae9149eefa1a7f7dded6f55b else 0))))) else (if j < 155 then (if j < 152 then (if j < 151 then (if j = 143 then 0x800019355f68ea4472fba128680ded6dd51 else 0) else (if j = 151 then 0x800019614e68a814e707a227f7f1f06e955 else 0)) else (if j < 153 then (if j = 152 then 0x803ff4fef2a0a0750608b7f665293685d27 else 0) else (if j < 154 then (if j = 153 then 0x803ff482e09fa1351a2ab63535014287539 else 0) else (if j = 154 then 0x803ff5b2ca9b5f642660aeb524e94f8b542 else 0)))) else (if j < 157 then (if j < 156 then (if j = 155 then 0x803ff57ebca32193d24fb2f454e5458c545 else 0) else (if j = 156 then 0x803ff706919a5dc266d3a872f4c95c9315c else 0)) else (if j < 158 then (if j = 157 then 0x803ff64ac99e9e53267faef5a505488c136 else 0) else (if j < 159 then (if j = 158 then 0x803ff53ae3a81fe4162fb8f625193786d27 else 0) else (if j = 159 then 0x803ff557019e5e34ce1ea7f85551437c158 else 0)))))) else (if j < 194 then (if j < 164 then (if j < 162 then (if j < 161 then (if j = 160 then 0x803ff4a6fe9ca0154a15b3b725413b8312c else 0) else (if j = 161 then 0x803ff5ded2a121536648af35b5153e8b93d else 0)) else (if j < 163 then (if j = 162 then 0x803ff596cda160238e67b0353505488a140 else 0) else (if j = 163 then 0x803ff61ab5a66002ca7fae7474fd468b153 else 0))) else (if j < 190 then (if j < 172 then (if j = 164 then 0x803ff65aa49ce0f2de91a073d4e9568bd88 else 0) else (if j = 172 then 0x801b9da2b2006bd3c632a563f4f65da2517 else 0)) else (if j < 192 then (if j = 190 then 0x803bc71ff487157764ef90fff68561728f8 else 0) else (if j < 193 then (if j = 192 then 0x803c074bdf85d786d10492bff6a950764e9 else 0) else (if j = 193 then 0x803af6c7e3835577951a8b7ff68d676f510 else 0))))) else (if j < 238 then (if j < 200 then (if j < 195 then (if j = 194 then 0x803b9727de7f9797f0dd8dbff6c9586fd06 else 0) else (if j = 195 then 0x803ff71e014362bc61e687dad9f14ac7d51 else 0)) else (if j < 202 then (if j = 200 then 0x8000187d51716b649af6a067c815f768568 else 0) else (if j < 204 then (if j = 202 then 0x803ff6a1fe599efcc5d2809a893177cf159 else 0) else (if j = 204 then 0x800019415569e974e2eca068382df06d54e else 0)))) else (if j < 267 then (if j < 266 then (if j = 238 then 0x803ff9b279bd0920eb60e39a34a963abd99 else 0) else (if j = 266 then 0x803ff8a60a35a47c25a6899afa5d29c0d68 else 0)) else (if j < 269 then (if j = 267 then 0x803ff81dfa39663bf5b785dcfa8d27be956 else 0) else (if j < 271 then (if j = 269 then 0x803ff7920e42e3dc3db57edcca1150c4954 else 0) else (if j = 271 then 0x803ff73dea42254c35dc831d0a1d3dc4d4e else 0))))))) else (if j < 310 then (if j < 292 then (if j < 286 then (if j < 280 then (if j < 276 then (if j = 273 then 0x803a64c64574248ffc7a6e9c784586c41e2 else 0) else (if j = 276 then 0x803c653a217d668ffc3a6c9cc83d73c69f0 else 0)) else (if j < 284 then (if j = 280 then 0x803c74ddfd82249ffc806e5b984d74ccddc else 0) else (if j = 284 then 0x803ff3edb18a26aff8c6739ac8a545dc9ad else 0))) else (if j < 288 then (if j < 287 then (if j = 286 then 0x803ff76de65c5f0ccdaa8459a8f562d0976 else 0) else (if j = 287 then 0x803ff6b9e757a1bc99c97b1cc9656acbd57 else 0)) else (if j < 289 then (if j = 288 then 0x803ff79df94b210c8dc08699a9794ecc570 else 0) else (if j < 290 then (if j = 289 then 0x803ff701fd635d7cd9a67ada88c986d1572 else 0) else (if j = 290 then 0x803ff7cdfa51e2bc5d8979dd299d5ac716c else 0))))) else (if j < 302 then (if j < 299 then (if j < 293 then (if j = 292 then 0x8000129995bda17bc5cf8e13b9969295d49 else 0) else (if j = 293 then 0x803b142e087c801e8357653415b2afad064 else 0)) else (if j < 300 then (if j = 299 then 0x80373516117f401d4f596bf1b5cea8a149c else 0) else (if j < 301 then (if j = 300 then 0x8033f4cdf68a401dd7376f6f25a6a6a1cc2 else 0) else (if j = 301 then 0x803ff3320b78c0ce3faa667805c2b0ab022 else 0)))) else (if j < 306 then (if j < 305 then (if j = 302 then 0x803894d2217d801dc3436a70d5faa4a848f else 0) else (if j = 305 then 0x803a73f5e788801d779c6e3395c6b1a186e else 0)) else (if j < 308 then (if j = 306 then 0x802f6571f390c01d631674ab75ca999d100 else 0) else (if j < 309 then (if j = 308 then 0x80373452487720cffcc1709d37c1a8bede2 else 0) else (if j = 309 then 0x8039d4322277a1affcde6e1ba83192ca9cf else 0)))))) else (if j < 354 then (if j < 335 then (if j < 333 then (if j < 312 then (if j = 310 then 0x8039e46dff7e1f1ffcff721aa81195d15ba else 0) else (if j = 312 then 0x803d2495e085e37ffcaf6e9b583172d1dd3 else 0)) else (if j < 334 then (if j = 333 then 0x8037e4b1d289001d3f8e6c3245bab49f894 else 0) else (if j = 334 then 0x803ff415d38140fcd7df69f6661ab7a3430 else 0))) else (if j < 348 then (if j < 336 then (if j = 335 then 0x8033f5cdfe85c01ca74e6f2e260ea29ccd0 else 0) else (if j = 336 then 0x8032356dd78f001c8772752e95caa4980d5 else 0)) else (if j < 349 then (if j = 348 then 0x800db67e4d9a836ffd76a39b0612009d5d6 else 0) else (if j < 352 then (if j = 349 then 0x800ce6665696459ffd619edb6625f99a9ef else 0) else (if j = 352 then 0x8008662a4a92090ffd55a45b263de19a5f1 else 0))))) else (if j < 373 then (if j < 357 then (if j < 355 then (if j = 354 then 0x800016ee458f453dd1feba9bd5f9a09b5d9 else 0) else (if j = 355 then 0x800016ce2c8d879de9fab69c2629a2999dd else 0)) else (if j < 358 then (if j = 357 then 0x800017564381c6ecfa37b91cd659779ade2 else 0) else (if j < 359 then (if j = 358 then 0x8000172a4d81c58d1e45b51d662d7b98df6 else 0) else (if j = 359 then 0x800017361c878aab3e82b85df64d82955dd else 0)))) else (if j < 375 then (if j < 374 then (if j = 373 then 0x800017522e81cc8b8e4eb79d36a174979dc else 0) else (if j = 374 then 0x8000178a397c4a1adea0b85e66795d971ea else 0)) else (if j < 432 then (if j = 375 then 0x800017ea4a778aba8a93ba5d96b551975ea else 0) else (if j < 433 then (if j = 432 then 0x800016a1a077d62a9ed194e3e66187a35c3 else 0) else (if j = 433 then 0x8000165da275154b1ad99724e62582a1dc3 else 0)))))))) else (if j < 517 then (if j < 461 then (if j < 447 then (if j < 442 then (if j < 439 then (if j < 437 then (if j = 435 then 0x800016ad607c16cad6e59665164987a21b6 else 0) else (if j = 437 then 0x8000164da983130a8ee49665362981a25c1 else 0)) else (if j < 441 then (if j = 439 then 0x8000165d7487d39abeed97e6660182a05ba else 0) else (if j = 441 then 0x80001726408587ac4a58ba5d661d7a9a5df else 0))) else (if j < 444 then (if j < 443 then (if j = 442 then 0x800016ee4c7fc76d7e27b95d562d6f9edda else 0) else (if j = 443 then 0x803ff6c1dfad54566add9d5dd3ce198d270 else 0)) else (if j < 445 then (if j = 444 then 0x803ff6a9e1bf0fb71abaa06162f63f8aa47 else 0) else (if j < 446 then (if j = 445 then 0x803ff739e5b44fd692db9c1f837a318a662 else 0) else (if j = 446 then 0x803ff71599b910c7b2ca9b60036e3b85e69 else 0))))) else (if j < 455 then (if j < 450 then (if j < 448 then (if j = 447 then 0x803ff739ceb91196cab6a15e537a4288a56 else 0) else (if j = 448 then 0x803ff7119dc78f97aaa2a0a003165a83656 else 0)) else (if j < 451 then (if j = 450 then 0x800017726079875bfa6ebb5db645539d1e7 else 0) else (if j < 454 then (if j = 451 then 0x8000171a427c8cebbe4ab85db6915f9bdd9 else 0) else (if j = 454 then 0x8000178e65714a0b3e86ba5e0699389dde9 else 0)))) else (if j < 457 then (if j < 456 then (if j = 455 then 0x8000173a6e710baba25fbbde168535a19db else 0) else (if j = 456 then 0x803ff7cdb3c00d673eb79d9f63565b8265d else 0)) else (if j < 458 then (if j = 457 then 0x803ff6fdd4bf50c692c2a21e33623f8925c else 0) else (if j < 460 then (if j = 458 then 0x803ff8d8a08d60dcd1b5877128b5f74559a else 0) else (if j = 460 then 0x803ff9dcbb76675ba1998cb377424e45967 else 0)))))) else (if j < 496 then (if j < 488 then (if j < 465 then (if j < 464 then (if j = 461 then 0x803ff9d89e87a48bfd8884b2c7e2364617f else 0) else (if j = 464 then 0x803ff8f0a97b65ac5dbe89b307ca224398b else 0)) else (if j < 487 then (if j = 465 then 0x803ff9848b76271bc5d98cb4e75a2b4596b else 0) else (if j = 487 then 0x80001aa2649a6983c101b92709ea5054c8f else 0))) else (if j < 490 then (if j < 489 then (if j = 488 then 0x80001ac280966903a8fbb7a799f2575208d else 0) else (if j = 489 then 0x80001a826b97e8d41503b7a759ba525389e else 0)) else (if j < 493 then (if j = 490 then 0x80001a56649568b46d0ab526a9be51554ad else 0) else (if j < 495 then (if j = 493 then 0x80001a3a779067846927b32689b24f56cb5 else 0) else (if j = 495 then 0x80001a7a6797e993a916b6e679f65855095 else 0))))) else (if j < 506 then (if j < 503 then (if j < 499 then (if j = 496 then 0x80001a266992e814193ab425c9de485a8aa else 0) else (if j = 499 then 0x800019e2539367e4a93db225999a475b0c5 else 0)) else (if j < 504 then (if j = 503 then 0x803ff71995a5d5d71eeb981c74561387e96 else 0) else (if j < 505 then (if j = 504 then 0x803ff78d8ab152e762cb9cdcf3fe3a83a79 else 0) else (if j = 505 then 0x803ff6c999b654f70ecc9fdc63e62c87a7b else 0)))) else (if j < 509 then (if j < 508 then (if j = 506 then 0x803ff709d1ae5575f2e09ddae4361d8ae88 else 0) else (if j = 508 then 0x803ff9d0b97e630c319f8bf1c8022b45d76 else 0)) else (if j < 515 then (if j = 509 then 0x803ff9407373a6bc9ddc8cf407aa244197b else 0) else (if j < 516 then (if j = 515 then 0x803e4e0d815fad54fd6dffe226393f79d29 else 0) else (if j = 516 then 0x803f2d75b5553196e0ccffdf66b1307ed31 else 0))))))) else (if j < 645 then (if j < 635 then (if j < 588 then (if j < 519 then (if j < 518 then (if j = 517 then 0x803f5dc18d61f10600efffe10661367b534 else 0) else (if j = 518 then 0x803ffd35c266b2a75c57fd5e96792f83547 else 0)) else (if j < 582 then (if j = 519 then 0x803dce69606268a441e5ffe3e5c94d78120 else 0) else (if j = 582 then 0x80390e11ad59d8853694ffdad6cd927a524 else 0))) else (if j < 632 then (if j < 591 then (if j = 588 then 0x80393aa22769e7ac4001e19846b1799597e else 0) else (if j = 591 then 0x803ffcf1d9633218d80afddc86913685d4f else 0)) else (if j < 633 then (if j = 632 then 0x803ff2ba298d6706c2dab7d9495e4d8f4af else 0) else (if j < 634 then (if j = 633 then 0x8000164ef29b5938c549bb16db295a9d50f else 0) else (if j = 634 then 0x8000161f199019d8d14cbf566aed619bd12 else 0))))) else (if j < 640 then (if j < 637 then (if j < 636 then (if j = 635 then 0x800015b7148f5a58e563bd967ac9649c51d else 0) else (if j = 636 then 0x8000199a4945a50b211fc16615220ca44b5 else 0)) else (if j < 638 then (if j = 637 then 0x8000196a2e4e633b4939c125e531f9a1cd3 else 0) else (if j < 639 then (if j = 638 then 0x800019ca6039e92b4ce0ca25a4ce1ba7495 else 0) else (if j = 639 then 0x800019fa6a3aa78b1ceec465d4ea21a9094 else 0)))) else (if j < 642 then (if j < 641 then (if j = 640 then 0x800019ce4243a3fb9519c56684f5fda60b2 else 0) else (if j = 641 then 0x800019ae364de18b154bbbe66551fca54c7 else 0)) else (if j < 643 then (if j = 642 then 0x8000196a274c608b4573ba67456defa18d4 else 0) else (if j < 644 then (if j = 643 then 0x8000195a15545f2b3d82b9e6a56de4a1cea else 0) else (if j = 644 then 0x800019160b52de6b61a5b927657dd89f0f4 else 0)))))) else (if j < 696 then (if j < 691 then (if j < 689 then (if j < 688 then (if j = 645 then 0x8000199e463e657b7925c1a6c51a08a14bc else 0) else (if j = 688 then 0x800015772f97d9694d2bc6552b05539cd0c else 0)) else (if j < 690 then (if j = 689 then 0x8000164304a057893525c015ab514e9d111 else 0) else (if j = 690 then 0x8000162edea6d7e92136bc560b79559c90a else 0))) else (if j < 693 then (if j < 692 then (if j = 691 then 0x800015f2fd9898f9194fbd962b29649b10f else 0) else (if j = 692 then 0x8000168ad2a994e9a131bc152b8d529cd15 else 0)) else (if j < 694 then (if j = 693 then 0x800015e6fca057198538c0d52b314f9d919 else 0) else (if j < 695 then (if j = 694 then 0x8000152f06a398c98933c654cb2d519c50c else 0) else (if j = 695 then 0x800015aed3b695f9d115c4942bb5459b90a else 0))))) else (if j < 704 then (if j < 700 then (if j < 697 then (if j = 696 then 0x80001586f19f1909514ebfd59b2d609ad12 else 0) else (if j = 697 then 0x8000166ed99817195d63b2161b0d699854a else 0)) else (if j < 702 then (if j = 700 then 0x800015eaccab1609e935c613eb414b9e115 else 0) else (if j < 703 then (if j = 702 then 0x800015beadacd759a554bfd49b555f9a11b else 0) else (if j = 703 then 0x8000164e72b716199d58bad47b795a9b928 else 0)))) else (if j < 708 then (if j < 707 then (if j = 704 then 0x800015d680bfd5a9f536c6931ba9489b914 else 0) else (if j = 707 then 0x8000193e2d52217b0563b8e6a561f7a1cde else 0)) else (if j < 709 then (if j = 708 then 0x800018ca0c591c9b41c4b067b571d39dd1e else 0) else (if j < 766 then (if j = 709 then 0x8000190611599d4af1b7b0e755a9e0a14fa else 0) else (if j = 766 then 0x803ff7b1fd26a04e01fabb17cb71ce455d8 else 0)))))))))

private theorem pass000 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 87 oHint uHint (87+k)) 688 8 := by
  decide +kernel


theorem checked : Rows 87 88 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))) (append_segment (append_segment pass608 (append_segment pass624 pass640)) (append_segment pass656 (append_segment pass672 pass688))))))

end Row087

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
