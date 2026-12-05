import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row076

private def oHint (j : Nat) : Nat := (if j < 489 then (if j < 211 then (if j < 207 then (if j < 102 then (if j = 99 then 0x43d036ba27ffc2716ba1975bf5525e203bf else 0) else (if j < 103 then (if j = 102 then 0x490fa60659ffc0a1d39d901c85fa461e7c7 else 0) else (if j = 103 then 0x4e4ee6e651ffc0a1fb658b1e55de49207bc else 0))) else (if j < 209 then (if j < 208 then (if j = 207 then 0x7048d447518400195b4169b6b0721148f9c else 0) else (if j = 208 then 0x6e48149b547e8128ff4860f8f005fd4dbb8 else 0)) else (if j < 210 then (if j = 209 then 0x7649f4074a8cc019234073b5b0ce2546b60 else 0) else (if j = 210 then 0x7587941363860018a7616839b01e1146b90 else 0)))) else (if j < 214 then (if j < 212 then (if j = 211 then 0x790593f34f8000193b7264399042243b3b3 else 0) else (if j < 213 then (if j = 212 then 0x7b4513db5b7f41589786583d200606427ba else 0) else (if j = 213 then 0x80c793ef4f89c01877786db900a2353e760 else 0))) else (if j < 487 then (if j < 292 then (if j = 214 then 0x878604773f7d001857a655bb110a2b3b79a else 0) else (if j = 292 then 0x9301032f6a7e8288978f593ff11e41187ae else 0)) else (if j < 488 then (if j = 487 then 0xbb5d987965ffe5a5e4be3399995b5363e5e else 0) else (if j = 488 then 0xb99d584170ffe4f614be365839635769e49 else 0))))) else (if j < 496 then (if j < 492 then (if j < 490 then (if j = 489 then 0xbb5ee8415bffe4e610d5329a190b5764269 else 0) else (if j < 491 then (if j = 490 then 0xbd1e384939ffe83684a3359879776262e56 else 0) else (if j = 491 then 0xbadf079966ffe63650cf3698e9176664658 else 0))) else (if j < 494 then (if j < 493 then (if j = 492 then 0xbb9f57ed62ffe3f5d5033299590b6369653 else 0) else (if j = 493 then 0xbe5f683539ffe6c624d73098b95b6966a58 else 0)) else (if j < 495 then (if j = 494 then 0xbf1fd7e13fffe665f0fb30d9c92f6e6265c else 0) else (if j = 495 then 0xbe5ea7d542ffe7f640cd3498498b6e63a48 else 0)))) else (if j < 500 then (if j < 498 then (if j < 497 then (if j = 496 then 0xc11e487530ffe735e8db2fd899bb6b64e49 else 0) else (if j = 497 then 0xbd1ea7b946ffe6b660dc3657597b7269a38 else 0)) else (if j < 499 then (if j = 498 then 0xbe60c7ad1effe84684e334198907705fa66 else 0) else (if j = 499 then 0xc1e0082905ffe8e648e43019895b735f260 else 0))) else (if j < 502 then (if j < 501 then (if j = 500 then 0xbf60973d2cffe8a670f134d8893b8160e4f else 0) else (if j = 501 then 0xc09fe7ad0fffea06acce3457b9877e61e4a else 0)) else (if j < 510 then (if j = 502 then 0xc1e067dd0affe7b6390930d8a9637f65644 else 0) else (if j = 510 then 0xcee573469a223ffc210a1b6eb0d3b1c959f else 0))))))

private def uHint (j : Nat) : Nat := (if j < 331 then (if j < 261 then (if j < 247 then (if j < 191 then (if j < 166 then (if j < 165 then (if j = 136 then 0x803685899a509f9ffdcd56d647fddbe09e8 else 0) else (if j = 165 then 0x800018f0e96ce498f6a66b6374129a89e58 else 0)) else (if j < 167 then (if j = 166 then 0x8000174d6760e6196e8b61a3148e9a8e654 else 0) else (if j < 168 then (if j = 167 then 0x800015b9996ca68a265c61a284c29994e38 else 0) else (if j = 168 then 0x800014920858e80a5a5f5a22350e9f98634 else 0)))) else (if j < 244 then (if j < 242 then (if j = 191 then 0x8037c5c95e59e16ffdb65915f7c9d2e69e2 else 0) else (if j = 242 then 0x80001acc9f6ca3d7e2c870a3e3ca9f82a65 else 0)) else (if j < 245 then (if j = 244 then 0x80001769446f659932836663148a9b8ba4d else 0) else (if j < 246 then (if j = 245 then 0x800019611b62642882a467e3a462948865b else 0) else (if j = 246 then 0x80001641e5536709966d5ca2c50e9691a44 else 0))))) else (if j < 254 then (if j < 250 then (if j < 248 then (if j = 247 then 0x800016919b64a6c982666022e4de9e8f242 else 0) else (if j = 248 then 0x800014d5ef67a6ea3a475ea265269b95a28 else 0)) else (if j < 252 then (if j = 250 then 0x80001695ab5ba719d2605da2e4da9993a41 else 0) else (if j < 253 then (if j = 252 then 0x8000188ce66ca699528b67a3843a9f8c24f else 0) else (if j = 253 then 0x80049e180158643756fc7b23c36aa37be6a else 0)))) else (if j < 257 then (if j < 255 then (if j = 254 then 0x80001a308466a638debd6a63a3ceab87663 else 0) else (if j < 256 then (if j = 255 then 0x800018f8f860e6f9328e6463844ea18c253 else 0) else (if j = 256 then 0x80001c645d5fa38792f07264138aa68066c else 0))) else (if j < 258 then (if j = 257 then 0x8009cf7c014de436870081a2e3f69777a56 else 0) else (if j < 260 then (if j = 258 then 0x80001aac945a2698c6c06723a3eead87665 else 0) else (if j = 260 then 0x8002af58014ee3d68f0c76a3937eb579e6f else 0)))))) else (if j < 317 then (if j < 277 then (if j < 272 then (if j < 263 then (if j = 261 then 0x800018617d5625f8e67d61a354ca938c650 else 0) else (if j = 263 then 0x80001be0ae4d65e7eace6a2423faa283667 else 0)) else (if j < 275 then (if j = 272 then 0x8000356a5ba4001f59e392e0f6be248bd9a else 0) else (if j < 276 then (if j = 275 then 0x800015ee5f94465e1de7912236d6068c1a5 else 0) else (if j = 276 then 0x8004b59a509e801fb1e194a0c6821d88db9 else 0)))) else (if j < 309 then (if j < 280 then (if j = 277 then 0x8000176a6b8b859dd1c0916256f9e58f9ad else 0) else (if j = 280 then 0x800016a6469489dd31d58de26735f58adaf else 0)) else (if j < 314 then (if j = 309 then 0x800016826287893dbddc9162f6c9ee8c1b4 else 0) else (if j < 316 then (if j = 314 then 0x8034054e5189cf4ffd3fafd59692c156627 else 0) else (if j = 316 then 0x803e34f2259111cffd39be11a6b2ff4462f else 0))))) else (if j < 324 then (if j < 321 then (if j < 320 then (if j = 317 then 0x8039748e1e9591dffd47b79356aae14fe1f else 0) else (if j = 320 then 0x803e03fe4b8bd17ffd6bb8d07727004aa20 else 0)) else (if j < 322 then (if j = 321 then 0x803ff4de009515ee1d87b951275efd47616 else 0) else (if j < 323 then (if j = 322 then 0x803ff3f1fb9d53ff2182bc5067270949e0c else 0) else (if j = 323 then 0x803d6522369ad00ffd0fb79226c31048e19 else 0)))) else (if j < 327 then (if j < 325 then (if j = 324 then 0x8039d3ae2b98134ffd4fb3130706e552a0f else 0) else (if j < 326 then (if j = 325 then 0x803ff47660938eafc553b50f873b274ae10 else 0) else (if j = 326 then 0x803ff519fc9e945d19afb550b77b0f4e1f9 else 0))) else (if j < 328 then (if j = 327 then 0x803ff3f1e8a853eead87b7d0d747164d5f4 else 0) else (if j < 330 then (if j = 328 then 0x803c64ce399fcefffd1db2d1f6df144fe08 else 0) else (if j = 330 then 0x8033c4464f95126ffd21a855f6f2c15ca0b else 0))))))) else (if j < 625 then (if j < 536 then (if j < 443 then (if j < 417 then (if j < 416 then (if j = 331 then 0x803ff55a13a6514e2555b15177472b4b1f7 else 0) else (if j = 416 then 0x803ff3d6229d549d99bcb08ff7f713505eb else 0)) else (if j < 418 then (if j = 417 then 0x803ff3a24b9d4f2f7d7db38f076729509fa else 0) else (if j < 419 then (if j = 418 then 0x803c93ae6b968f3ffd57acd2a782fd4fe03 else 0) else (if j = 419 then 0x803ff35625a891dffd3db3112767234b5f3 else 0)))) else (if j < 514 then (if j < 513 then (if j = 443 then 0x80001775b4609d3a6a857dd5d699daa5a9b else 0) else (if j = 513 then 0x803c996b1f5d137007da4ef983edf5632b3 else 0)) else (if j < 515 then (if j = 514 then 0x8039395f0469ce805bff50f56435f96a6b8 else 0) else (if j < 519 then (if j = 515 then 0x8038995efb5d5c80077154b4f4a5ee6aea1 else 0) else (if j = 519 then 0x8038f997065f54a007cd4e741471f56cec3 else 0))))) else (if j < 619 then (if j < 548 then (if j < 544 then (if j = 536 then 0x803ff37f4fabe005b9b22ce85b460563664 else 0) else (if j = 544 then 0x803ff17b80922757e16d35251b063557282 else 0)) else (if j < 553 then (if j = 548 then 0x803ff376ec9e27449e2223a1ec462e6c260 else 0) else (if j < 598 then (if j = 553 then 0x803ff457239420f5760a22e24c0a4e67a62 else 0) else (if j = 598 then 0x803bb9ab005b52201fff4cf713e1f967ace else 0)))) else (if j < 622 then (if j < 620 then (if j = 619 then 0x8000183e7d35656556f0a3e6b36e824ba7b else 0) else (if j < 621 then (if j = 620 then 0x800017aa634ea12612de9f25e3aa7354a78 else 0) else (if j = 621 then 0x800018824e4c24d5aaa69fa5e3e67651270 else 0))) else (if j < 623 then (if j = 622 then 0x800017de5047e3968abba024d3e6795167c else 0) else (if j < 624 then (if j = 623 then 0x800018127834a69526fea266136a854a68e else 0) else (if j = 624 then 0x800017a260451e177ae0a524a396745427b else 0)))))) else (if j < 640 then (if j < 630 then (if j < 627 then (if j < 626 then (if j = 625 then 0x8000175e544760b6e6eda16413927a53292 else 0) else (if j = 626 then 0x800018023256e1167abd9de4c3de6d56e7e else 0)) else (if j < 628 then (if j = 627 then 0x800017d62b5a9d57fe9aa023e40e685a66f else 0) else (if j < 629 then (if j = 628 then 0x80001882433be585f6d4a424c3967d4ce8e else 0) else (if j = 629 then 0x8000176631521d086abba26303e67058a7e else 0)))) else (if j < 637 then (if j < 631 then (if j = 630 then 0x800018ca6543e26502f5a1e8d392465227a else 0) else (if j < 636 then (if j = 631 then 0x800019566c3524957ac6a5e8c3b24c4d270 else 0) else (if j = 636 then 0x803ff911d07df388e88540215aea7553a68 else 0))) else (if j < 638 then (if j = 637 then 0x803ff94d7e8f6e59e0983ca1fabe6e5427f else 0) else (if j < 639 then (if j = 638 then 0x803ff8f2066c38b9583343df5a769c52a71 else 0) else (if j = 639 then 0x803ff8ee036c786934424820bae6824ea57 else 0))))) else (if j < 645 then (if j < 642 then (if j < 641 then (if j = 640 then 0x803ff9ad9881aefaa06744617aa27e4ea74 else 0) else (if j = 641 then 0x803ff9557d906dd9cca045a31b4e564d258 else 0)) else (if j < 643 then (if j = 642 then 0x803ff9b96d896bb96cef40e36afe6150663 else 0) else (if j < 644 then (if j = 643 then 0x803ff9b9229d67aa64ed41a41b124e4ea6c else 0) else (if j = 644 then 0x803ff9d91696e65a19343d643aa65f5127c else 0)))) else (if j < 707 then (if j < 698 then (if j = 645 then 0x803ff99dc17172694ca03ee18a928553e70 else 0) else (if j < 706 then (if j = 698 then 0x80001dc20c3d1ed50e65d45fb4164c50621 else 0) else (if j = 706 then 0x8003fffd8c39a173ca88d65f33ce6650e16 else 0))) else (if j < 708 then (if j = 707 then 0x803ff8a1aa91eef8f0be3e221b2e5a54a6d else 0) else (if j < 709 then (if j = 708 then 0x803ff92921a4635a75353da45ae64451684 else 0) else (if j = 709 then 0x803ff8f14ba1e7c9811843644b823c4e65a else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 76 oHint uHint (76+k)) 704 3 := by
  decide +kernel


theorem checked : Rows 76 77 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 (append_segment pass544 pass560)) (append_segment pass576 (append_segment pass592 pass608))) (append_segment (append_segment pass624 (append_segment pass640 pass656)) (append_segment pass672 (append_segment pass688 pass704))))))

end Row076

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
