import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row003

private def oHint (j : Nat) : Nat := (if j < 289 then (if j < 268 then (if j < 202 then (if j < 116 then (if j = 115 then 0xc520fb4594e9001406f3a89951c6d84af6a else 0) else (if j < 195 then (if j = 116 then 0xc9221bb996ee801356eaa8d8c0feea4eb86 else 0) else (if j = 195 then 0xc6120007006ce35517c8706cfa9e9e05a29 else 0))) else (if j < 266 then (if j < 203 then (if j = 202 then 0xb451c006b283e415df7d8026fb72b1121cd else 0) else (if j = 203 then 0xaa556006a78ee306eb2c84a57ac687251d7 else 0)) else (if j < 267 then (if j = 266 then 0xd091c147035c23b3e7ff6231ba4ea600638 else 0) else (if j = 267 then 0xd7122272f957a2a37ffc5b31b9beb00066f else 0)))) else (if j < 271 then (if j < 269 then (if j = 268 then 0xcd116112e36e239407e0716d6a72cd00610 else 0) else (if j < 270 then (if j = 269 then 0xc8510146d460a444afe06a2c3b1ecc00616 else 0) else (if j = 270 then 0xdc94f69a79736013df1a6172f89ec30066d else 0))) else (if j < 287 then (if j < 286 then (if j = 271 then 0xd1137132f760e264bbde672e2a16b50065c else 0) else (if j = 286 then 0xb8d3a006bc8ba2e5a77884682aa6b514dca else 0)) else (if j < 288 then (if j = 287 then 0xc591704ac277639527c47828fb36df005f8 else 0) else (if j = 288 then 0xbb147006d27f62b5cf8b7baa6a829d139f0 else 0))))) else (if j < 448 then (if j < 444 then (if j < 290 then (if j = 289 then 0xae5260068890a3963f6685e4ebbac01799e else 0) else (if j < 443 then (if j = 290 then 0xc991b176b46d640467da726aab02f1005ef else 0) else (if j = 443 then 0xa0f356ecd6e021ace4b0994d9867ff6fcfa else 0))) else (if j < 446 then (if j < 445 then (if j = 444 then 0x9e346750d0eade9d9476a90b17f7ff740ee else 0) else (if j = 445 then 0xa1339798c1e49dccf4c09e8d67f7ff73cf5 else 0)) else (if j < 447 then (if j = 446 then 0xa0b347cc83e65eed48c49c4e181bff71cf2 else 0) else (if j = 447 then 0x9bf426b8e8ebe02cd8979a4b8847ff75507 else 0)))) else (if j < 504 then (if j < 457 then (if j < 456 then (if j = 448 then 0x99f50748acf0ddbdb889a44af86fff750e3 else 0) else (if j = 456 then 0x9bb467a0b4efdbdd00ba9ccc0807ff788fb else 0)) else (if j < 503 then (if j = 457 then 0x9bb51720d6e75dcd70a2a2cb78b3ff734d5 else 0) else (if j = 503 then 0xa431c7488fdee22c8cf38a90787bff6dd09 else 0))) else (if j < 506 then (if j < 505 then (if j = 504 then 0x9ef2d728a4e9205c7cdd8c8e8863ff73510 else 0) else (if j = 505 then 0x9eb3a6ecb1e3215d1cc2938de907ff6e8e8 else 0)) else (if j < 507 then (if j = 506 then 0x9f33e6c0dade613cc0cf918e1917ff6f0e8 else 0) else (if j = 507 then 0xa173444592d2245a2d5081ce68f3ff6e928 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 432 then (if j < 172 then (if j < 25 then (if j < 15 then (if j < 12 then (if j < 11 then (if j = 10 then 0x80001622317323f8661f8298f7de807be08 else 0) else (if j = 11 then 0x8000165a156fa4e955ef7ed997d2837e601 else 0)) else (if j < 13 then (if j = 12 then 0x80001651bb8022f95e257e17e7ae9080e11 else 0) else (if j < 14 then (if j = 13 then 0x80001549bc91e388aa447fd5d80a9b8060a else 0) else (if j = 14 then 0x800016e26c72225841da899a97a27a781f5 else 0)))) else (if j < 19 then (if j < 16 then (if j = 15 then 0x80001626018c224885fc865787d6957c9f8 else 0) else (if j < 18 then (if j = 16 then 0x8000174e047e1f287e1c8819774a837b20e else 0) else (if j = 18 then 0x800014496a7aecd9ee526f13788ec18760e else 0))) else (if j < 20 then (if j = 19 then 0x800013f1dc822cb9edd76413f8aebf92600 else 0) else (if j < 23 then (if j = 20 then 0x80001415ec76ecf93e156953987ac58d60f else 0) else (if j = 23 then 0x8000141a1492e9b8a1d5611398e6be91e09 else 0))))) else (if j < 88 then (if j < 85 then (if j < 83 then (if j = 25 then 0x8000153e1d81e7a92dc36114f89ab19360d else 0) else (if j < 84 then (if j = 83 then 0x800015de5564a7a891ff7dda482a7b7a9fd else 0) else (if j = 84 then 0x800015d5ef6aa92952087619782e8a7e20a else 0))) else (if j < 86 then (if j = 85 then 0x800016ae286ba7792db97d5b17f2857a5f7 else 0) else (if j < 87 then (if j = 86 then 0x800017921d69e248c1ff839b17567e79e0d else 0) else (if j = 87 then 0x8000186a0c7e9f793998895d06fe637820e else 0)))) else (if j < 108 then (if j < 104 then (if j = 88 then 0x800015c5fc8c25e815fb8319b7d67479a0c else 0) else (if j < 106 then (if j = 104 then 0x8037880dddf295c449f757e06ffd5374173 else 0) else (if j = 106 then 0x8000153995852d28be076e15a7f6b488e1d else 0))) else (if j < 110 then (if j = 108 then 0x800014661e852c3919a95f9498a6c891e05 else 0) else (if j < 111 then (if j = 110 then 0x800015ddb983a858ba0c69159876ae87a1c else 0) else (if j = 111 then 0x8000158a348a679815bf5f5558aeb78fe11 else 0)))))) else (if j < 374 then (if j < 300 then (if j < 248 then (if j < 206 then (if j = 172 then 0x80065bba6f006c855e7b59e7549a5d8328a else 0) else (if j = 206 then 0x8038c631535e1f5ffdb84c170785dee95fd else 0)) else (if j < 262 then (if j = 248 then 0x803ffdb490b5a62784f0cd436ad6a29c0dc else 0) else (if j < 264 then (if j = 262 then 0x803fff28be8ce7f6a122cb047b5681998da else 0) else (if j = 264 then 0x8039effd6b5ce433b5f0c68bfa765b8e0f8 else 0)))) else (if j < 336 then (if j < 333 then (if j = 300 then 0x800016c20798823dee527f63e8f1ac98174 else 0) else (if j < 335 then (if j = 333 then 0x80001735f58f88ed4227812438d99a96588 else 0) else (if j = 335 then 0x800127a22c88401e563d822468a99499d86 else 0))) else (if j < 372 then (if j = 336 then 0x800646a20796401e4a6d7fe3c891b693196 else 0) else (if j < 373 then (if j = 372 then 0x803cf4e221971a2ffca7a49337c6f656a06 else 0) else (if j = 373 then 0x803ff4ae01a7d6dfeccaa5d167bb26581ea else 0))))) else (if j < 426 then (if j < 420 then (if j < 375 then (if j = 374 then 0x8038a422568bd8effce39cd3f806d75fe01 else 0) else (if j < 415 then (if j = 375 then 0x803ff57a5395549f84cc9fd0f7cf2559201 else 0) else (if j = 415 then 0x803ff491b1a31be8d2b8d4da07da4c8e49d else 0))) else (if j < 421 then (if j = 420 then 0x80001a821c971cf441fe9ce576bacb6951e else 0) else (if j < 424 then (if j = 421 then 0x80001936608d503842039ea596a6be66131 else 0) else (if j = 424 then 0x8000188ecd81ad14e10a9ce558cec14b91d else 0)))) else (if j < 429 then (if j < 427 then (if j = 426 then 0x800018e69590290561109a2598beb44b934 else 0) else (if j < 428 then (if j = 427 then 0x8000198a899ea9e440f29de5b8a6c946928 else 0) else (if j = 428 then 0x800018da9c9e6893c1409be6086abe4c12c else 0))) else (if j < 430 then (if j = 429 then 0x800018ce7f7feb16311c9824d8f6b14e136 else 0) else (if j < 431 then (if j = 430 then 0x8000198a698deba544fa9ba4f8eac748d28 else 0) else (if j = 431 then 0x800018724f9f2944d9549665a892ba4e13b else 0))))))) else (if j < 556 then (if j < 451 then (if j < 437 then (if j < 434 then (if j < 433 then (if j = 432 then 0x800019524191a7b64d1d9664e8eaab4c947 else 0) else (if j = 433 then 0x800018e646886765e975956498b6a653947 else 0)) else (if j < 435 then (if j = 434 then 0x800019da2b946785414b992478c2b84d93b else 0) else (if j < 436 then (if j = 435 then 0x80001951f39228064d63936438e2ac50d4d else 0) else (if j = 436 then 0x800018be45b1a593ed7296e6284ab84e143 else 0)))) else (if j < 442 then (if j < 438 then (if j = 437 then 0x8000186e38a8e47581659326187ea54f554 else 0) else (if j < 439 then (if j = 438 then 0x80001921efb0e4a5017b9365587eb04ed55 else 0) else (if j = 439 then 0x800018960aa2e5653da192652872a654554 else 0))) else (if j < 449 then (if j = 442 then 0x803c346e3ba452bffcef9b9217e717615e4 else 0) else (if j < 450 then (if j = 449 then 0x803ff62dfea854bbe5939e11d7ff315e5cb else 0) else (if j = 450 then 0x803ff4fe569fd31f9cd29851883f3e595e2 else 0))))) else (if j < 537 then (if j < 454 then (if j < 452 then (if j = 451 then 0x803ff4d5f9ab953df952a011581b325c5cb else 0) else (if j < 453 then (if j = 452 then 0x803ff5ba109ed8fe44e39d92f81721549ee else 0) else (if j = 453 then 0x803ff4f1fe9c192d596da511181b105a9e6 else 0))) else (if j < 455 then (if j = 454 then 0x803ff5ae529c905d15879a90181b3660ddf else 0) else (if j < 536 then (if j = 455 then 0x803ff5a631aa504c0db7965138734760db5 else 0) else (if j = 536 then 0x803ff0d686afda48eaa5c3511756335ca6e else 0)))) else (if j < 540 then (if j < 538 then (if j = 537 then 0x80001aa66b8f4e29d55883a589d95ea1540 else 0) else (if j < 539 then (if j = 538 then 0x800019662b8a56297195872429757d9d152 else 0) else (if j = 539 then 0x8000193608a31679356b8b6339b5719ed46 else 0))) else (if j < 541 then (if j = 540 then 0x8000192a71a093290d4d88241a01679f13b else 0) else (if j < 542 then (if j = 541 then 0x800018a9e1995899a99d8ba2c96d849e54c else 0) else (if j = 542 then 0x800017fa2da01a8909698d62c9897e9c54c else 0)))))) else (if j < 643 then (if j < 637 then (if j < 559 then (if j < 557 then (if j = 556 then 0x80001852308b1a4a056b8b6399597e9d14f else 0) else (if j = 557 then 0x800018327e961349d57487e3f9d975a0134 else 0)) else (if j < 618 then (if j = 559 then 0x800016da5a9d9939fd668d62e9a17f9f138 else 0) else (if j < 636 then (if j = 618 then 0x800018ea1b6bdb27726e946b04e1fd5d254 else 0) else (if j = 636 then 0x8035964e2a49bff7c131831544bb7e7d5f8 else 0)))) else (if j < 640 then (if j < 638 then (if j = 637 then 0x8036d6a600547ff850f983949463a67cdf5 else 0) else (if j < 639 then (if j = 638 then 0x803466722c483ff7e5237f55954b697b1fd else 0) else (if j = 639 then 0x8034861e2b427ff8313b81d615435b7b1fa else 0))) else (if j < 641 then (if j = 640 then 0x803686d5f049bff8e5027e94d4f7987a9f7 else 0) else (if j < 642 then (if j = 641 then 0x80371629f94cfff8c91d84d51493917bdf4 else 0) else (if j = 642 then 0x8037e6e5f3413ff839488054e44fad7e9f3 else 0))))) else (if j < 698 then (if j < 677 then (if j < 645 then (if j = 643 then 0x803906d5bd51bff9310583d4641fc77c5eb else 0) else (if j < 671 then (if j = 645 then 0x80362712143e7ff7cd427d5554cf8e7d1fc else 0) else (if j = 671 then 0x803ff9098999b266c8f53f68fb92154d240 else 0))) else (if j < 680 then (if j = 677 then 0x80001b5ea03220a58a55b8a0b4c6365fe2d else 0) else (if j < 691 then (if j = 680 then 0x80001d32721fe264fe61be20148a425d62e else 0) else (if j = 691 then 0x800017aaba6394579e9b4a1dbb918990247 else 0)))) else (if j < 707 then (if j < 702 then (if j = 698 then 0x80001b2e3c4e5846da8150de8bd58789a2a else 0) else (if j < 705 then (if j = 702 then 0x8000192a407314b71e9548de8ba5898ea45 else 0) else (if j = 705 then 0x80001af9d36a14f72eaa4ade8bad8d8d23c else 0))) else (if j < 709 then (if j = 707 then 0x803615d627547ff7b9298754a4538f7edf6 else 0) else (if j < 713 then (if j = 709 then 0x803865e5eb523ff89135879453ffb27e5ef else 0) else (if j = 713 then 0x80001e5a3c236513de5dbe1fc44a545e62f else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 752 16 := by
  decide +kernel


private theorem pass768 :
    segment (fun k => checkPair 3 oHint uHint (3+k)) 768 12 := by
  decide +kernel


theorem checked : Rows 3 4 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment (append_segment pass720 pass736) (append_segment pass752 pass768))))))

end Row003

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
