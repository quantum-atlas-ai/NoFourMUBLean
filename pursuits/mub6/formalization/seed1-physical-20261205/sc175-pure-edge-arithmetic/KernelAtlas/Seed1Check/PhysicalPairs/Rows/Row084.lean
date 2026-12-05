import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row084

private def oHint (j : Nat) : Nat := (if j < 400 then (if j < 223 then (if j < 219 then (if j < 217 then (if j < 216 then (if j = 215 then 0x472f53e7ff8e5d026a5b4beab289f1783ad else 0) else (if j = 216 then 0x472f52ebff875ff2967e5028a2a9d4797cb else 0)) else (if j < 218 then (if j = 217 then 0x442fa2d7ff811fa2ce954a2b0279d9773cc else 0) else (if j = 218 then 0x47ede3b7ff7fe032567548a922e9ea797bc else 0))) else (if j < 221 then (if j < 220 then (if j = 219 then 0x4a2d8483ff8edd51ea4d4fa812e1f27e39a else 0) else (if j = 220 then 0x466e6483ff931cd17263466b82b9fa7bb93 else 0)) else (if j < 222 then (if j = 221 then 0x426ea2f3ff8a5f01f6a74faad291c37c7b7 else 0) else (if j = 222 then 0x3def62b7ff839f3226c4476d924dc8797c2 else 0)))) else (if j < 227 then (if j < 225 then (if j < 224 then (if j = 223 then 0x3eafb347ff829e928e9243ee3269dd70fcc else 0) else (if j = 224 then 0x432e93cfff849db2a26f4aeb0291e374bc5 else 0)) else (if j < 226 then (if j = 225 then 0x3ceec23fff78e1629acd4a6b5291ad76fed else 0) else (if j = 226 then 0x402f33e7ff8e9ca1ee7f47ada285dd75baf else 0))) else (if j < 398 then (if j < 228 then (if j = 227 then 0x442d94f3ff921a31e6554d2b22c1e77ab95 else 0) else (if j = 228 then 0x42ed73a7ff845fb19e9c466b52d5da7b3af else 0)) else (if j < 399 then (if j = 398 then 0x687c0e90f847571ffce0e84e64ac93e2630 else 0) else (if j = 399 then 0x67bccf713624db2ffcb4ea0c659069e4e2e else 0))))) else (if j < 482 then (if j < 478 then (if j < 402 then (if j < 401 then (if j = 400 then 0x5bf9eefd5f0e1efffccada11c5bc4dd865a else 0) else (if j = 401 then 0x61fb7ffd5611205f9c88e38d05d86ae9219 else 0)) else (if j < 477 then (if j = 402 then 0x5f3cdf18ef3bd8bffcdce30d850c6aebe3c else 0) else (if j = 477 then 0x693c2f18fe3a5a3ffcbcf0ce3470a7e75f5 else 0))) else (if j < 480 then (if j < 479 then (if j = 478 then 0x62fbdefd0a2bdb3ffce2e8cfd4e87ce221e else 0) else (if j = 479 then 0x60fd9f80cb4b18bffca8ec0be44c93f9204 else 0)) else (if j < 481 then (if j = 480 then 0x5d7a4f18ff311ddffcaadd9064c085e722e else 0) else (if j = 481 then 0x62bc0e60d54a177ffcfeec10d3fca4e4e08 else 0)))) else (if j < 486 then (if j < 484 then (if j < 483 then (if j = 482 then 0x5cfabeccd3399bdffce5e81283f4a1e69fb else 0) else (if j = 483 then 0x5cfc7ffd0e1fde2f94b8e7cd854870f15fd else 0)) else (if j < 485 then (if j = 484 then 0x5cbd8ffcd1379baffca5f14d642093faddb else 0) else (if j = 485 then 0x583c0ee8b2469a1ffce6e310841088f1617 else 0))) else (if j < 763 then (if j < 711 then (if j = 486 then 0x5dfd5f00c14d178ffcddf38f7390a9f3ddb else 0) else (if j = 711 then 0xacb74ab1ca5c3ff1e98cb577f7ea76144f9 else 0)) else (if j < 765 then (if j = 763 then 0x9d77b83e07727ff24582983df7169e11124 else 0) else (if j < 775 then (if j = 765 then 0x8df6165a5a7e7bd30192817ff67eab1c946 else 0) else (if j = 775 then 0xa3b92a0df0697ff14587a9fae7d67b134fc else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 377 then (if j < 303 then (if j < 285 then (if j < 270 then (if j < 203 then (if j < 195 then (if j = 99 then 0x80001805828855a91abdadda7741a88adfd else 0) else (if j < 202 then (if j = 195 then 0x803ff61e1c4da05c7a025cd668c5c7ca207 else 0) else (if j = 202 then 0x803ff58a0f76d81d61db5596782dedcfa0f else 0))) else (if j < 268 then (if j = 203 then 0x803ff381f87e9a2e1e035d5567e5e0d5a0a else 0) else (if j < 269 then (if j = 268 then 0x803ff7f1f95f1f0c3d9155179895d0c7e1d else 0) else (if j = 269 then 0x803ff7f20d45e02cb1b05198c8e9d4c5a08 else 0)))) else (if j < 282 then (if j < 271 then (if j = 270 then 0x803ffa8dad4866abe52d55db7a2d6ab5e23 else 0) else (if j < 279 then (if j = 271 then 0x803ff6edc346650c89f5581918d9bfc75fb else 0) else (if j = 279 then 0x803ff489d98be81fb46b5155781da2d925d else 0))) else (if j < 283 then (if j = 282 then 0x803ff4e9ac87696e74cd4e9578899edba47 else 0) else (if j < 284 then (if j = 283 then 0x803c552a0e7aa13ffcae4e55a855c0d424f else 0) else (if j = 284 then 0x803ff459bd902b1f786154d4a83995dda50 else 0))))) else (if j < 291 then (if j < 288 then (if j < 286 then (if j = 285 then 0x803ff52998956b1e9874531338a989e4641 else 0) else (if j < 287 then (if j = 286 then 0x803ff635f684198d6d7a57d5b7d5e0d1a2d else 0) else (if j = 287 then 0x803ff641ba6ddd4d61d251193849e4cca02 else 0))) else (if j < 289 then (if j = 288 then 0x803ff65e1961ddbd399f5b95785dc9ce223 else 0) else (if j < 290 then (if j = 289 then 0x803ff6260689d4fdf97e5096d7e9f5d0e21 else 0) else (if j = 290 then 0x803ff871dc639e4d05574c999885dcc761a else 0)))) else (if j < 296 then (if j < 294 then (if j = 291 then 0x803f95bdb989257ffc614ad5882dafde651 else 0) else (if j < 295 then (if j = 294 then 0x803d853e4674401d434741f1f49ef0af508 else 0) else (if j = 295 then 0x803ff4c5fe73875d5b363af384eeecad502 else 0))) else (if j < 297 then (if j = 296 then 0x803ff48249700abbeb2e417444c2e1abcf5 else 0) else (if j < 301 then (if j = 297 then 0x803ff47a3086c3ccb72d3eb4446303a9106 else 0) else (if j = 301 then 0x803ff36e167bc15dc39b44b294baf6ae8e9 else 0)))))) else (if j < 361 then (if j < 339 then (if j < 332 then (if j < 304 then (if j = 303 then 0x803ff5123364c03d938d41f104fef5b24ed else 0) else (if j < 311 then (if j = 304 then 0x803ff5625871413c436644b1c4b301ab0f7 else 0) else (if j = 311 then 0x803a16ae1e78de8ffc6e531a3861a8bae6d else 0))) else (if j < 334 then (if j = 332 then 0x803c85ca1a76c01d2f4d45ef552eeda791f else 0) else (if j < 337 then (if j = 334 then 0x803ff415e57f80ad9fa946b0452b02a88f8 else 0) else (if j = 337 then 0x803bd5361c88401c93534def3576dc9f124 else 0)))) else (if j < 344 then (if j < 341 then (if j = 339 then 0x8000190da772e4f76e247dd817b2088fa56 else 0) else (if j < 342 then (if j = 341 then 0x800017dda26e67c7e63a7718273e2393a62 else 0) else (if j = 342 then 0x80001831c75f25d836476fd9675a2293268 else 0))) else (if j < 346 then (if j = 344 then 0x80001941857263c83a197e1807ba0793647 else 0) else (if j < 360 then (if j = 346 then 0x800018bdc36162585252719a67660e91669 else 0) else (if j = 360 then 0x800018f6625b24963a224ea5e3c6e189a6b else 0))))) else (if j < 367 then (if j < 364 then (if j < 362 then (if j = 361 then 0x80001a222c59e216323c51e4e3cede89e6e else 0) else (if j < 363 then (if j = 362 then 0x800019162666e6561615546563cae088262 else 0) else (if j = 363 then 0x800017865d5ea766de1d50e563fed689e68 else 0))) else (if j < 365 then (if j = 364 then 0x80001a1a1765e605122e5665636aef86669 else 0) else (if j < 366 then (if j = 365 then 0x8000195e4757e6c54e4a50e5a376ef87a75 else 0) else (if j = 366 then 0x800018c23f5723c73a2d50646442cd8be6a else 0)))) else (if j < 370 then (if j < 368 then (if j = 367 then 0x80001a362d54e665723650e5437efc88669 else 0) else (if j < 369 then (if j = 368 then 0x8000185e3a54a526fa5051642412cf8b276 else 0) else (if j = 369 then 0x800019d61f4f6545f66452e403a6e98967a else 0))) else (if j < 371 then (if j = 370 then 0x800019f1f760e7552a5159a4236af186271 else 0) else (if j < 376 then (if j = 371 then 0x800018da056a2885ae2f58a4d39ee686a67 else 0) else (if j = 376 then 0x800018ee3f59e945a22951a5b3a6f286666 else 0))))))) else (if j < 586 then (if j < 511 then (if j < 424 then (if j < 421 then (if j < 378 then (if j = 377 then 0x800019fe3258e94472445425a34b0084a6f else 0) else (if j < 420 then (if j = 378 then 0x8000185e3b52a7e64e565565143ac483e77 else 0) else (if j = 420 then 0x800018f997b3a255c1ceace0a88e516c91d else 0))) else (if j < 422 then (if j = 421 then 0x80001881e2ab14d8120aa961d82e6069133 else 0) else (if j < 423 then (if j = 422 then 0x800018c17468e6282e4c79d9375e1291e57 else 0) else (if j = 423 then 0x800016a66f621ad98258659a4555f9b0eb2 else 0)))) else (if j < 430 then (if j < 425 then (if j = 424 then 0x8000159e5655de0a328562d9c541f7b1ec4 else 0) else (if j < 427 then (if j = 425 then 0x800017022058dd8a565864d9e569fab1ead else 0) else (if j = 427 then 0x8000171de77d18a94a84655af549feb0ea7 else 0))) else (if j < 440 then (if j = 430 then 0x800016e9b76c9c3a428f639a5549feb2aae else 0) else (if j < 452 then (if j = 440 then 0x8000136a187a141b6b0c645b75b9a6b42d1 else 0) else (if j = 452 then 0x800018162c77934a5a2a9b1d47419c81a51 else 0))))) else (if j < 518 then (if j < 515 then (if j < 512 then (if j = 511 then 0x803f6d09fa63b2286001fd5d936dd38895e else 0) else (if j < 513 then (if j = 512 then 0x8034099e37706a5bf401c9dcf50dee8d5a5 else 0) else (if j = 513 then 0x803e8eb5a05a2b15055effe04395cb7f14b else 0))) else (if j < 516 then (if j = 515 then 0x803ffee9845e6ea3f168fce1938dbb7e157 else 0) else (if j < 517 then (if j = 516 then 0x803ffd41d05175279c68fb9f939dc485953 else 0) else (if j = 517 then 0x803ffe218a657496208dfa209389bd82562 else 0)))) else (if j < 578 then (if j < 519 then (if j = 518 then 0x803c6c61e86ff4380001e95ef3ddce8997e else 0) else (if j < 577 then (if j = 519 then 0x803fffc1546167426a2cfce3c375b878554 else 0) else (if j = 577 then 0x8038bee5b94d9e345e60ffd545e1d87fd5a else 0))) else (if j < 580 then (if j = 578 then 0x80394f01d15a1a4316a0ffd4c591e583d59 else 0) else (if j < 582 then (if j = 580 then 0x80394f25b24e96147acfffd57599e483d4d else 0) else (if j = 582 then 0x8039cec9a6589594d2bbffd68569e081557 else 0)))))) else (if j < 697 then (if j < 596 then (if j < 590 then (if j < 587 then (if j = 586 then 0x80386b420d6a6b3b2c01e2dd3471e488980 else 0) else (if j < 588 then (if j = 587 then 0x802f3862308a15fffc32bb5c854e0d8f1b6 else 0) else (if j = 588 then 0x8031c8da457663fdb401c21ca551f98d9ad else 0))) else (if j < 591 then (if j = 590 then 0x803ebe518766efa6d4a0ffdfe35dc882156 else 0) else (if j < 595 then (if j = 591 then 0x8036eb15fa71aeda4001d69e64b5dc88994 else 0) else (if j = 595 then 0x803e0f394b6268e4a9abffe1c35dc87cd4b else 0)))) else (if j < 617 then (if j < 598 then (if j = 596 then 0x803f7ed5926aefe4190fffe0e329c581558 else 0) else (if j < 613 then (if j = 598 then 0x803f4fd53d5468c35220ffe44369bd78d3b else 0) else (if j = 613 then 0x80388585b65abff5163652e463dfd87adb4 else 0))) else (if j < 632 then (if j = 617 then 0x803726e183517ff5921c572344c78c7e1bb else 0) else (if j < 653 then (if j = 632 then 0x803ff13a41a69f171327b615e93e758b0da else 0) else (if j = 653 then 0x80398ed18e5fca362f0fffd76511eb8494a else 0))))) else (if j < 736 then (if j < 727 then (if j < 710 then (if j = 697 then 0x800016d6cf855549c1a38e51aaa1a999df3 else 0) else (if j < 721 then (if j = 710 then 0x8000183dff635a8a1a378eebe51a0f8ad87 else 0) else (if j = 721 then 0x80001bba4a37258901527b2ac402719b98b else 0))) else (if j < 730 then (if j = 727 then 0x80001b866a2ea6793d4477aaa3d2859e187 else 0) else (if j < 731 then (if j = 730 then 0x80011e5ea80068384d2a75ad63ce7d9ad7f else 0) else (if j = 731 then 0x80052da697006718f95274eb842e779c187 else 0)))) else (if j < 740 then (if j < 738 then (if j = 736 then 0x80001cbe8919a678e941752c93ce819cd7f else 0) else (if j < 739 then (if j = 738 then 0x8000189a6a4f649a49567968d3e682a2d85 else 0) else (if j = 739 then 0x80001a8e7d3ca639d115776b237688a1986 else 0))) else (if j < 745 then (if j = 740 then 0x80001a3e8e396619cd2874ab239a8ea0985 else 0) else (if j < 746 then (if j = 745 then 0x80001c6850ce9547f60c8ccf3a69b99de11 else 0) else (if j = 746 then 0x80001d3806cf16b78a228e0f7a7db39c212 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 84 oHint uHint (84+k)) 688 11 := by
  decide +kernel


theorem checked : Rows 84 85 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))) (append_segment (append_segment pass608 (append_segment pass624 pass640)) (append_segment pass656 (append_segment pass672 pass688))))))

end Row084

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
