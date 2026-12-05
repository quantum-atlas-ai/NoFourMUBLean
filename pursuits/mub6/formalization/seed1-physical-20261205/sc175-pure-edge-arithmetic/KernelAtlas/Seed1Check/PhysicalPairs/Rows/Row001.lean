import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row001

private def oHint (j : Nat) : Nat := (if j < 290 then (if j < 268 then (if j < 202 then (if j < 116 then (if j = 115 then 0xc8a11b1584ec80141af9b719517efa41f49 else 0) else (if j < 195 then (if j = 116 then 0xcc227ba583f1401372eeb858509b1446f5f else 0) else (if j = 195 then 0xc0d3f006f778e26557a17a2e2a726c0ca0d else 0))) else (if j < 266 then (if j < 203 then (if j = 202 then 0xb2536006b38c22b6136587291b3283155be else 0) else (if j = 203 then 0xaa168006a994a1e7071e89276a8e65261cf else 0)) else (if j < 267 then (if j = 266 then 0xce92d09f0b686353f3f46df36a5a7a00616 else 0) else (if j = 267 then 0xd4d341b70464a2338bf166b379d68500648 else 0)))) else (if j < 286 then (if j < 269 then (if j = 268 then 0xcb12a076ec7a228437d37b2f9a72a0005f1 else 0) else (if j < 271 then (if j = 269 then 0xc65220bada6d2374cbd175ae2b2a9d005f5 else 0) else (if j = 271 then 0xcf14a08f006de184d7d171f01a1e8a0063a else 0))) else (if j < 288 then (if j < 287 then (if j = 286 then 0xb6154006bc92e195ef608a2a1a668b18dbc else 0) else (if j = 287 then 0xc3131006c78262156bac816b4b0ead02dde else 0)) else (if j < 289 then (if j = 288 then 0xb795e006cd8821c6036f82ebca5273185de else 0) else (if j = 289 then 0xad53d0068d96a2266f548c272b769519594 else 0))))) else (if j < 456 then (if j < 445 then (if j < 443 then (if j = 290 then 0xc792f0eebd7922b4a3cb7ceceafac3005d0 else 0) else (if j < 444 then (if j = 443 then 0xa37106a8f7ece15b9cc3895058bfff6ad09 else 0) else (if j = 444 then 0x9ff27710eef59e2c7c8a9b4e0863ff6e4f0 else 0))) else (if j < 447 then (if j < 446 then (if j = 445 then 0xa3716754e6f0dd6bb0d38ed0385fff6e501 else 0) else (if j = 446 then 0xa3311780a4f21eac24d48d90c877ff6c0ff else 0)) else (if j < 448 then (if j = 447 then 0x9ef1f68d05f7dfcba4a78b0e88afff6fd11 else 0) else (if j = 448 then 0x9c732718c4fc5d7cac96968de8d3ff6ece7 else 0)))) else (if j < 504 then (if j < 457 then (if j = 456 then 0x9eb24770d3fc1b6bd4c88d8ef873ff72505 else 0) else (if j < 503 then (if j = 457 then 0x9eb326f0f1f41d8c38b1938e8913ff6d8de else 0) else (if j = 503 then 0xa7af66f4b2eba22b45037b52d8b7ff69123 else 0))) else (if j < 506 then (if j < 505 then (if j = 504 then 0xa2f086ecc1f5a05b4ce97dd128b3ff6d524 else 0) else (if j = 505 then 0xa27176accbf0615be0d18450a94bff690fd else 0)) else (if j < 507 then (if j = 506 then 0xa2f19688f6ece11b60e18110d95bff6a4fe else 0) else (if j = 507 then 0xa33134559ed8a459396371d12937ff6b538 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 431 then (if j < 198 then (if j < 83 then (if j < 16 then (if j < 13 then (if j < 11 then (if j = 10 then 0x800016625b70622842149b9b273255759ef else 0) else (if j < 12 then (if j = 11 then 0x8000169e3e6de2e935e3985bc72658785e8 else 0) else (if j = 12 then 0x8000169de37da109421a971a0712677a9f6 else 0))) else (if j < 14 then (if j = 13 then 0x8000158de68ee1c88e3898180776727a1ee else 0) else (if j < 15 then (if j = 14 then 0x80001726946fe07825cfa25cd6ea5171ddf else 0) else (if j = 15 then 0x8000166a2b8960986ded9e99b7326e761de else 0)))) else (if j < 20 then (if j < 18 then (if j = 16 then 0x8000179a2e7a9d58620fa09b869e5c74df6 else 0) else (if j < 19 then (if j = 18 then 0x800014595a7a6c2a06688893c882a37bdf5 else 0) else (if j = 19 then 0x800013f9ca80ac2a01f57f5408a6a186de3 else 0))) else (if j < 23 then (if j = 20 then 0x80001421db762c59562b8393d872a6821f2 else 0) else (if j < 25 then (if j = 23 then 0x800014220291a918b1f17b93c8d2a0869ec else 0) else (if j = 25 then 0x800015420b80a73939df7bd5088a93881f0 else 0))))) else (if j < 104 then (if j < 86 then (if j < 84 then (if j = 83 then 0x800016167e62e5c869f6969c677e4f74de6 else 0) else (if j < 85 then (if j = 84 then 0x80001616166867692dfe8d1b979261789f3 else 0) else (if j = 85 then 0x800016f24e6a659909ac945d47465d74de1 else 0))) else (if j < 87 then (if j = 86 then 0x800017da4567a0589df49c9d26a654741f6 else 0) else (if j < 88 then (if j = 87 then 0x800018be2e7b5db939898edf966a5874a0e else 0) else (if j = 88 then 0x8000160a2388e46805ed88dc57566675e09 else 0)))) else (if j < 110 then (if j < 106 then (if j = 104 then 0x8037c7f9ebf2d60441ed61e07ffd1775580 else 0) else (if j < 108 then (if j = 106 then 0x800015798682eca8da127716280eb37f613 else 0) else (if j = 108 then 0x800014720c836bb929c57a54a89aab86de6 else 0))) else (if j < 111 then (if j = 110 then 0x800015e9a882a7c8ce237cd5f86a997da08 else 0) else (if j < 172 then (if j = 111 then 0x800015962188e70825d97955889a99851f5 else 0) else (if j = 172 then 0x80043c2258006c0546856526a4725a7f285 else 0)))))) else (if j < 373 then (if j < 300 then (if j < 262 then (if j < 206 then (if j = 198 then 0x803955a1a759df0ffd9e69d29739c5f15d9 else 0) else (if j < 248 then (if j = 206 then 0x80384609545e606ffdaf61954779c0e9de2 else 0) else (if j = 248 then 0x803ffdc07cb8e6b740fdeb850ada6897097 else 0))) else (if j < 264 then (if j = 262 then 0x803fff2ca9902886612fe3061b56549549f else 0) else (if j < 299 then (if j = 264 then 0x8038fffd555f64538a04ce0e6a52438ace2 else 0) else (if j = 299 then 0x800017e6288789ec52159423c8b16a9717b else 0)))) else (if j < 335 then (if j < 305 then (if j = 300 then 0x800016e2069541be62419723187d769956f else 0) else (if j < 333 then (if j = 305 then 0x800016b2128c4b9cae3394e3c8817e95578 else 0) else (if j = 333 then 0x80001759f38c483dc21997a388656398586 else 0))) else (if j < 336 then (if j = 335 then 0x800187c22c84801eba2998638831609b186 else 0) else (if j < 372 then (if j = 336 then 0x8006a6c60793001e9a5d94a308258993d95 else 0) else (if j = 372 then 0x803cb472289c1ceffc7cb6953846da4d9be else 0))))) else (if j < 424 then (if j < 415 then (if j < 374 then (if j = 373 then 0x803ff44607ac9a3fb8a4b8d3885b0c4dd99 else 0) else (if j < 375 then (if j = 374 then 0x803873be5c8f5bbffcb9ac959876bf581c3 else 0) else (if j = 375 then 0x803ff4fa579b57ff809cb452f86b0c4e9ae else 0))) else (if j < 420 then (if j = 415 then 0x803ff429c49f9d88deb0e65ba766428388f else 0) else (if j < 421 then (if j = 420 then 0x80001aaa2195dc746df1a425d6b2c66acfe else 0) else (if j = 421 then 0x80001966658c4fc85df8a3a60696be67d14 else 0)))) else (if j < 428 then (if j < 426 then (if j = 424 then 0x800018aade7e6d14d502b06518c2ad478fd else 0) else (if j < 427 then (if j = 426 then 0x80001906a58ce9055d07ad6538b29f47d15 else 0) else (if j = 427 then 0x800019ae9d9a69d440e7b0e538a2b742d06 else 0))) else (if j < 429 then (if j = 428 then 0x80001902af99e8b3bd36af25885eae4850b else 0) else (if j < 430 then (if j = 429 then 0x800018e68d7d2b062915ab2488ea994a918 else 0) else (if j = 430 then 0x800019a67b8a6b8544f2aea488e6b145507 else 0))))))) else (if j < 556 then (if j < 451 then (if j < 437 then (if j < 434 then (if j < 432 then (if j = 431 then 0x80001892609ae934dd4ca9a50886a84ad1c else 0) else (if j < 433 then (if j = 432 then 0x800019764f8e67964d16a8e488e6954952a else 0) else (if j = 433 then 0x8000190a53852755e56fa76438b2905052a else 0))) else (if j < 435 then (if j = 434 then 0x80001a023a90a7654144aba3f8c6a44a51b else 0) else (if j < 436 then (if j = 435 then 0x80001972008ee7d6515ea5a3b8de954e131 else 0) else (if j = 436 then 0x800018ea56ad2593f169a9e5683ea84a924 else 0)))) else (if j < 442 then (if j < 438 then (if j = 437 then 0x8000189247a4e465895da5e5686e924c538 else 0) else (if j < 439 then (if j = 438 then 0x8000194dfdaca4751174a5a4987a9e4c138 else 0) else (if j = 439 then 0x800018be179ee545459ba3e4886a9451539 else 0))) else (if j < 449 then (if j = 442 then 0x803d13f243a9558ffcc5b01358770956997 else 0) else (if j < 450 then (if j = 449 then 0x803ff5c9feae576b8d7faf53f8af1b54179 else 0) else (if j = 450 then 0x803ff48a5aa5166f70abadd358df244e58d else 0))))) else (if j < 537 then (if j < 454 then (if j < 452 then (if j = 451 then 0x803ff471fdb0d83da13bb21358c71a51d79 else 0) else (if j < 453 then (if j = 452 then 0x803ff54a13a51c0e28bcb09508b7084a59d else 0) else (if j = 453 then 0x803ff47e01a1dc0d314cb65358c2f550997 else 0))) else (if j < 455 then (if j = 454 then 0x803ff53a55a2534ccd6cad9208c71f5658b else 0) else (if j < 536 then (if j = 455 then 0x803ff53e32b052aba5aca89329273256960 else 0) else (if j = 536 then 0x803ff012b3b09bb91a84d19366ea2c54e51 else 0)))) else (if j < 540 then (if j < 538 then (if j = 537 then 0x80001a926a930ea9e9419da40a0125a3517 else 0) else (if j < 539 then (if j = 538 then 0x80001952288f16898181a022d995499ed27 else 0) else (if j = 539 then 0x8000192201a817094156a521f9d93ba011b else 0))) else (if j < 541 then (if j = 540 then 0x8000190e6ea4d3b91d37a222da292ea0512 else 0) else (if j < 542 then (if j = 541 then 0x80001895db9ed8f9b189a4e19989529fd20 else 0) else (if j = 542 then 0x800017e629a59ae91553a661c9a9499d520 else 0)))))) else (if j < 674 then (if j < 639 then (if j < 618 then (if j < 557 then (if j = 556 then 0x8000183e2f8fda9a1d52a4e2796d499e923 else 0) else (if j < 559 then (if j = 557 then 0x8000180e7e9a93b9e95fa1a2c9fd40a1509 else 0) else (if j = 559 then 0x800016be59a2999a114fa721e9b94b9fd0b else 0))) else (if j < 636 then (if j = 618 then 0x8000193e1b669a87966e9dea041e035d669 else 0) else (if j < 638 then (if j = 636 then 0x8034b60a284d7ff7ad3c96d4b4878a78dc7 else 0) else (if j = 638 then 0x80339632284bbff7c92f9115051b7576dd1 else 0)))) else (if j < 645 then (if j < 640 then (if j = 639 then 0x8033b5de27463ff81d469355850f68771ce else 0) else (if j < 641 then (if j = 640 then 0x8035868dee4dbff8c510925454cba475dc3 else 0) else (if j = 641 then 0x803615ddf850bff8b12a9954845f9d771be else 0))) else (if j < 671 then (if j = 645 then 0x803526ca1242bff7b54c9014c4a39b789cc else 0) else (if j < 673 then (if j = 671 then 0x803ff8c18f92f4a6f4ed47a7aafa004ee67 else 0) else (if j = 673 then 0x80001d5e9e206264da30d820e4363256df9 else 0))))) else (if j < 707 then (if j < 680 then (if j < 677 then (if j = 674 then 0x80001b22b13a9f957a42cda18472245ae06 else 0) else (if j < 679 then (if j = 677 then 0x80001cbaa4251fa51a59d6a1442e2a56207 else 0) else (if j = 679 then 0x80001c4e7f27e185ce43cea094823558e06 else 0))) else (if j < 683 then (if j = 680 then 0x80001eba730fe1c48a65db20d3f23a52e07 else 0) else (if j < 684 then (if j = 683 then 0x80001ac693441f058658c9e1646a2b5b614 else 0) else (if j = 684 then 0x8003fffe2b06e5049e4bd2a0045a46575fd else 0)))) else (if j < 714 then (if j < 709 then (if j = 707 then 0x803535922557fff7a9359bd414239b7a1c1 else 0) else (if j < 713 then (if j = 709 then 0x80375595ec55fff87d419e53c3d7bd795b3 else 0) else (if j = 713 then 0x80001ffa3f116503525fdb2063aa5153a07 else 0))) else (if j < 715 then (if j = 714 then 0x800b0ffe010de694c238c2600506415f1f7 else 0) else (if j < 718 then (if j = 715 then 0x80001c1e433c60154673cb60b4523a58e1a else 0) else (if j = 718 then 0x80001ee9ef21e3a4827bd1e014124f55e11 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 752 16 := by
  decide +kernel


private theorem pass768 :
    segment (fun k => checkPair 1 oHint uHint (1+k)) 768 14 := by
  decide +kernel


theorem checked : Rows 1 2 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment (append_segment pass720 pass736) (append_segment pass752 pass768))))))

end Row001

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
