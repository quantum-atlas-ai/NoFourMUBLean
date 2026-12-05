import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row213

private def oHint (j : Nat) : Nat := (if j < 502 then (if j < 494 then (if j < 490 then (if j < 488 then (if j = 487 then 0xbbd84ffd4491962a10a4a994a3ddefd2de5 else 0) else (if j < 489 then (if j = 488 then 0xbc981ffd578e965a488cb2d2a3f5fbd29cf else 0) else (if j = 489 then 0xbd97effd288c181ac488af93b441d5d5dd2 else 0))) else (if j < 492 then (if j < 491 then (if j = 490 then 0xbc194ffd3085d93a7898a953e42de3d71d9 else 0) else (if j = 491 then 0xc2591ffd208f57bb3c6db65303bdddd55de else 0)) else (if j < 493 then (if j = 492 then 0xc4982ffd238b569af49ebe91c3e5e8d75b4 else 0) else (if j = 493 then 0xc018fffd2781191ab0a9b3d25445e5d9db6 else 0)))) else (if j < 498 then (if j < 496 then (if j < 495 then (if j = 494 then 0xc5d98ffcff8cd6dae0bdb4d3e391e0d85d2 else 0) else (if j = 495 then 0xc35a9ffd298d55fa8cb4b213f349f5d5de2 else 0)) else (if j < 497 then (if j = 496 then 0xc0598ffd30895659e8dfad5403c1fdd75c8 else 0) else (if j = 497 then 0xc55a0ffd2f8756cad4a7bcd19389fcd7dbf else 0))) else (if j < 500 then (if j < 499 then (if j = 498 then 0xc39a4ffceb819a8b60a0b193a40dc4dc1d0 else 0) else (if j = 499 then 0xc2da2ffcfa82593ab0d0ac9443f9d7dcdca else 0)) else (if j < 501 then (if j = 500 then 0xca1bfffcea87d74b98b1b9939319dbd99e3 else 0) else (if j = 501 then 0xc39b4ffd077e998b00b9b19303cde3dbdcc else 0))))) else (if j < 770 then (if j < 764 then (if j < 712 then (if j < 711 then (if j = 502 then 0xc89aeffcf481d7aaece3ba12c395ebdc9b2 else 0) else (if j = 711 then 0xbe0717ba8f5e7ff60886f2af382a5134003 else 0)) else (if j < 763 then (if j = 712 then 0xb845376ee74d7ff61883e0b488be252e415 else 0) else (if j = 763 then 0xc089588ace4efdc6bc4cffec672e702e032 else 0))) else (if j < 768 then (if j < 765 then (if j = 764 then 0xbdceb9624759f996fca1ffe6a6e66d3e067 else 0) else (if j = 765 then 0xbece5a1ee82bbb56f475ffe8266e8c34c74 else 0)) else (if j < 769 then (if j = 768 then 0xc146b8170848bff6c824fd7157925324417 else 0) else (if j = 769 then 0xc08c189a076dfcf654b4ffe8d79e5d3fc1f else 0)))) else (if j < 774 then (if j < 772 then (if j < 771 then (if j = 770 then 0xc248f86e9452ff66906bffeea7f6363040e else 0) else (if j = 771 then 0xc1490772d04b7ff67c8cef3197ea4f2f80f else 0)) else (if j < 773 then (if j = 772 then 0xc38b17fee140fe86f07dffed573e7b2bc1d else 0) else (if j = 773 then 0xc28a9852e9433e07444bffefb76a4528032 else 0))) else (if j < 776 then (if j < 775 then (if j = 774 then 0xc106b7eb253a7ff6f841f3f557ee312001a else 0) else (if j = 775 then 0xc549e7cea255fff64086f66ea772693580e else 0)) else (if j < 777 then (if j = 776 then 0xc24e08ce70573bc70c84ffea971a503904b else 0) else (if j = 777 then 0xc14e699acc43fae73449ffea765a6d33c75 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 479 then (if j < 361 then (if j < 237 then (if j < 232 then (if j < 230 then (if j < 229 then (if j = 224 then 0x800019de6f89e4b5bd3897657ada2f51d21 else 0) else (if j = 229 then 0x800018c28961a3083584929d778df17fa12 else 0)) else (if j < 231 then (if j = 230 then 0x80001816326c6398e1a8885c87c1fe85617 else 0) else (if j = 231 then 0x800017567f6228088982885ca81df384610 else 0))) else (if j < 235 then (if j < 234 then (if j = 232 then 0x80001782726ee7f809728b5c380e0980a08 else 0) else (if j = 234 then 0x8000170a556e65a875b9891b8819f785a15 else 0)) else (if j < 236 then (if j = 235 then 0x800017b6437ea498098c8e9b77de1181207 else 0) else (if j = 236 then 0x8000165e1483a51885d4869a18320c87611 else 0)))) else (if j < 315 then (if j < 240 then (if j < 239 then (if j = 237 then 0x8000172a8575a677b588905b6819fe81207 else 0) else (if j = 239 then 0x8000167dd37c25d921f77e9a982e0e8a21c else 0)) else (if j < 313 then (if j = 240 then 0x80001615fa77690931c77cdab8520f8a618 else 0) else (if j = 313 then 0x8038462ba75b6fb9a4018f7645f99d57dee else 0))) else (if j < 359 then (if j < 329 then (if j = 315 then 0x8036050bc45ca51cf4018bf57615b0581f0 else 0) else (if j = 329 then 0x803fd4a7ff6acc4c2565833e450da047a13 else 0)) else (if j < 360 then (if j = 359 then 0x8000153a9e8fdecefc2c74e66a15689fd6a else 0) else (if j = 360 then 0x8000181e919116da0d2d8066a9c5389c181 else 0))))) else (if j < 398 then (if j < 366 then (if j < 363 then (if j < 362 then (if j = 361 then 0x800018d6519255e9ad6383e529b9449c57f else 0) else (if j = 362 then 0x800017d6449e59c9b54085248a152f9dd7e else 0)) else (if j < 364 then (if j = 363 then 0x800016f681981a4a39288225ca012e9e17c else 0) else (if j = 364 then 0x800018660c9fd998ed8588632a11429a57f else 0))) else (if j < 368 then (if j < 367 then (if j = 366 then 0x8000182e7a8f177a552d8225f9b1369f97d else 0) else (if j = 367 then 0x800018b6418e99a969618665198d479918b else 0)) else (if j < 371 then (if j = 368 then 0x800017a24d931949dd6e8424e9cd459d17b else 0) else (if j = 371 then 0x80001769f3a81ca911828a626a413a9bd7a else 0)))) else (if j < 421 then (if j < 401 then (if j < 400 then (if j = 398 then 0x800015d1959f651746598dd719be1967e2e else 0) else (if j = 400 then 0x80001541ca872b27ca278a95c9ce3a6c21e else 0)) else (if j < 402 then (if j = 401 then 0x800015e9d578a9c89e0f89d6399e337061c else 0) else (if j = 402 then 0x800014a1ab966857ca5f8d1599e6236b229 else 0))) else (if j < 477 then (if j < 440 then (if j = 421 then 0x803d46d34e7f401487e66fb69396035728c else 0) else (if j = 440 then 0x803ff539e5529f78a76358dcea81037fb2f else 0)) else (if j < 478 then (if j = 477 then 0x8000169968952437e2658fd7998a1a65633 else 0) else (if j = 478 then 0x800015a97d95a79766738fd679b22465632 else 0)))))) else (if j < 658 then (if j < 514 then (if j < 483 then (if j < 481 then (if j < 480 then (if j = 479 then 0x800015757d9465587e648dd669d2176a62b else 0) else (if j = 480 then 0x80001569808ae9d8923d8b95f9da326ae1f else 0)) else (if j < 482 then (if j = 481 then 0x800015a133a924672ab293d6f9ba0f5f242 else 0) else (if j = 482 then 0x800015f4fe99672826aa9356a9b2205f63a else 0))) else (if j < 485 then (if j < 484 then (if j = 483 then 0x80001555918029488e668f95a9aa2a6a22a else 0) else (if j = 484 then 0x80001605458b2598d2879156899e1b66234 else 0)) else (if j < 486 then (if j = 485 then 0x80001465369c289842ac919569fa1d64233 else 0) else (if j = 486 then 0x800015d519a2226816c49556f9920b5ea4a else 0)))) else (if j < 638 then (if j < 598 then (if j < 519 then (if j = 514 then 0x803ff8c2204f6e9729bc80540c7102b55cf else 0) else (if j = 519 then 0x803ffa0e01446fb5e1f37e13ec6919b99b2 else 0)) else (if j < 636 then (if j = 598 then 0x803ff8adfe39701835df88147c4101b5db5 else 0) else (if j = 636 then 0x800015aa9f59af28a16b4928eba932941dd else 0))) else (if j < 640 then (if j < 639 then (if j = 638 then 0x800015bebc49f439012043e97be53096dd0 else 0) else (if j = 639 then 0x80001512b540f639553f44694bf927991cd else 0)) else (if j < 641 then (if j = 640 then 0x800016927358ed69c1384a287b7146975ce else 0) else (if j = 641 then 0x80001592705e6db9816d4b688b8536965d8 else 0))))) else (if j < 696 then (if j < 679 then (if j < 675 then (if j < 673 then (if j = 658 then 0x803ff5210b5e6769675d67988ad4ef8f2fd else 0) else (if j = 673 then 0x80001781e8502818de426ba4a6663789215 else 0)) else (if j < 677 then (if j = 675 then 0x80001521eb64280a12376c63c64a448fdfd else 0) else (if j = 677 then 0x800018099d5f24c856856ee4e6761f87a1f else 0))) else (if j < 692 then (if j < 683 then (if j = 679 then 0x8000181d495aa8b9426e6de4c63e2e89e1c else 0) else (if j = 683 then 0x80001781607a63e8328e73a4b6721c88612 else 0)) else (if j < 695 then (if j = 692 then 0x80001681e9c356175e3945a6cbf13d8263f else 0) else (if j = 695 then 0x8000177559e05756723f41a7dc99237fe3c else 0)))) else (if j < 745 then (if j < 703 then (if j < 702 then (if j = 696 then 0x80001621eac8d876764d44a78c212c7f649 else 0) else (if j = 702 then 0x800017ad5ce255c5ae703fe83ca91a7e64a else 0)) else (if j < 704 then (if j = 703 then 0x800018e0d5e3d7562a6d43e77ca5207fa3f else 0) else (if j = 704 then 0x8000190cb3f455e58a7e3fa89cd9177f23d else 0))) else (if j < 748 then (if j < 746 then (if j = 745 then 0x80001b6809f49614f6b142685ce5137e63e else 0) else (if j = 746 then 0x80081ce001d71974a6ac50671c153c7ca2b else 0)) else (if j < 749 then (if j = 748 then 0x8008ec8c01d4997502b253a6aba1507e626 else 0) else (if j < 750 then (if j = 749 then 0x800b9ea801b2db848aad59e62b61587c625 else 0) else (if j = 750 then 0x800ceffc31839ec4cea15ea5cb096a7b61e else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 213 oHint uHint (213+k)) 560 10 := by
  decide +kernel


theorem checked : Rows 213 214 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)) (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))))))

end Row213

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
