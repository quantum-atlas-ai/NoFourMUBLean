import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row029

private def oHint (j : Nat) : Nat := (if j < 619 then (if j < 508 then (if j < 460 then (if j < 440 then (if j < 84 then (if j = 83 then 0xb0b09203e901bd2861891b2d7bb497ffd27 else 0) else (if j < 85 then (if j = 84 then 0xa931b28b82027d29299a18ecab78a4ffd41 else 0) else (if j = 85 then 0xa771e273a90ffcd8517e15edbb24b1ffd45 else 0))) else (if j < 458 then (if j = 440 then 0xc3a141f729b796940f174ebffa190c13ee2 else 0) else (if j < 459 then (if j = 458 then 0xb6613ae97c1b271c51e6a6e6c88c01b5dff else 0) else (if j = 459 then 0xb81ffad98f20662c59d0a8a5d8bc01ba1e8 else 0)))) else (if j < 463 then (if j < 461 then (if j = 460 then 0xb5217a599b1b677b7a1a9fa668d401bb5f9 else 0) else (if j < 462 then (if j = 461 then 0xb5627b097f2466ab79f4a127588801b8206 else 0) else (if j = 462 then 0xb720aa358a1767cc91f9a9e528f001b91e6 else 0))) else (if j < 464 then (if j = 463 then 0xb7e13aa1822366cc21e2a8a568dc01bb9e2 else 0) else (if j < 465 then (if j = 464 then 0xb5212a5d9115e7dbe218a2e668c401b8dfb else 0) else (if j = 465 then 0xb4e24a29811968bbba23a2e5e8e401b9df7 else 0))))) else (if j < 578 then (if j < 575 then (if j < 509 then (if j = 508 then 0xb6e0aad18b1b273c19eaa56618c001b99f4 else 0) else (if j < 510 then (if j = 509 then 0xb4a16a718510e90bda24a16678c801b8601 else 0) else (if j = 510 then 0xb76149fd9132e3ab8218a4e7587401b79fc else 0))) else (if j < 576 then (if j = 575 then 0x2a12176877f55956d68f2b857ae581ffed4 else 0) else (if j < 577 then (if j = 576 then 0x2f11469cb8f41d677e1c36c47ae599ffe9c else 0) else (if j = 577 then 0x3d51d7a48ee41c17ca4837095aa96bffe89 else 0)))) else (if j < 581 then (if j < 579 then (if j = 578 then 0x3ad0e7d894eb19b69e8a30476b4963ffea6 else 0) else (if j < 580 then (if j = 579 then 0x3f90a714d6eb5d97520d3c866b3570ffe7a else 0) else (if j = 580 then 0x4c514808aedd1c078a3d3d0abb0546ffe68 else 0))) else (if j < 582 then (if j = 581 then 0x3b904718b7e6ded7961636875b1187ffe75 else 0) else (if j < 583 then (if j = 582 then 0x42d0882478de98f762a02eca9b2d5bffe88 else 0) else (if j = 583 then 0x488fd780cfe15ca78a223a88bb5d61ffe62 else 0)))))) else (if j < 632 then (if j < 625 then (if j < 622 then (if j < 620 then (if j = 619 then 0xb0b230065d9ce6c67afe3fbe19356b1baf8 else 0) else (if j < 621 then (if j = 620 then 0xb331100631a5a8f69ad843bbb9b5891cacd else 0) else (if j = 621 then 0xb3f4106a35aa2825e2e33a3ff90d7e182f5 else 0))) else (if j < 623 then (if j = 622 then 0xadb2a0063a99e7c6bb10463d38a1a8122fb else 0) else (if j < 624 then (if j = 623 then 0xa7f320067b92a3a6d32a47fc8865791bb17 else 0) else (if j = 624 then 0xaf30b0061b98a8e752fb45bb1981b1142d7 else 0)))) else (if j < 628 then (if j < 626 then (if j = 625 then 0xa77120062f93e677ab0f4db918d5b816af2 else 0) else (if j < 627 then (if j = 626 then 0xaff5200616a8a6a69f083e3e78ed9f11301 else 0) else (if j = 627 then 0xb3f3d005f2a6aa06aafe3cfea951c5096e4 else 0))) else (if j < 629 then (if j = 628 then 0xa636c0065294e326cf4e403f97e59a0a74a else 0) else (if j < 630 then (if j = 629 then 0xab71e006039768877716483b28f5da0b6ea else 0) else (if j = 630 then 0xaef59226c8886102efa3393ff9515d14318 else 0))))) else (if j < 651 then (if j < 648 then (if j < 646 then (if j = 632 then 0xaf3220067b9661c6136747fad9a9b30f6d7 else 0) else (if j < 647 then (if j = 646 then 0x308f478049ed9bb7269d2ac77afd75ffebd else 0) else (if j = 647 then 0x3f10c6d4bee5dfb86de140882aa17affe68 else 0))) else (if j < 649 then (if j = 648 then 0x4bd05728d7df9f9849d943896af557ffe53 else 0) else (if j < 650 then (if j = 649 then 0x4acf7698f7df2248dd8e44c87b1572ffe3a else 0) else (if j = 650 then 0x428f17b470e0dcb7ca6433ca2b055effe80 else 0)))) else (if j < 654 then (if j < 652 then (if j = 651 then 0x3f0e07d472e91886babe2bc82bb155ffea1 else 0) else (if j < 653 then (if j = 652 then 0x4a8f784881e3d9b6d2933689eb7931ffe8a else 0) else (if j = 653 then 0x528f8814a5da58680668394bcb613bffe5b else 0))) else (if j < 656 then (if j < 655 then (if j = 654 then 0x41cd3714b7e8ddf746323446dba96fffe77 else 0) else (if j = 655 then 0x538ed6e4ffdb9f78fda742c99b7158ffe32 else 0)) else (if j < 657 then (if j = 656 then 0x574e277cd5df974876403d4a4bd135ffe4c else 0) else (if j = 657 then 0x548db770b8dc98092233380b5bb149ffe44 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 397 then (if j < 231 then (if j < 127 then (if j < 115 then (if j < 78 then (if j < 75 then (if j = 61 then 0x803ff9258a8e20c0c7ba356ae866a3346ec else 0) else (if j < 76 then (if j = 75 then 0x80001956a25c5a66ae4951a5d94105aea4e else 0) else (if j = 76 then 0x8000168a787657d84e7d4ce5a95106aaa6e else 0))) else (if j < 113 then (if j = 78 then 0x80001406da7cd199e2a149e76958ebac270 else 0) else (if j < 114 then (if j = 113 then 0x80001701868b1db7e6b47720d9216f96dff else 0) else (if j = 114 then 0x8000175db6962496822e7ae10995948cdd5 else 0)))) else (if j < 122 then (if j < 117 then (if j = 115 then 0x800018d19eaa9e661e178061b95dae7c5ea else 0) else (if j < 118 then (if j = 117 then 0x80001785ae9d9a973a7f7a61c91d8f87a00 else 0) else (if j = 118 then 0x800017e1b18fdc471e8a7ca1a8f1878d1f7 else 0))) else (if j < 124 then (if j = 122 then 0x800017d5707be0f8428879e0993d61999f4 else 0) else (if j < 126 then (if j = 124 then 0x80001781c191dfc79a347a21b96d838b9ed else 0) else (if j = 126 then 0x800018919d8ca466de0e7fe1097d8a8b9d9 else 0))))) else (if j < 168 then (if j < 151 then (if j < 142 then (if j = 127 then 0x800017a9e88d6156d22e7ce1f941918b9dc else 0) else (if j < 143 then (if j = 142 then 0x8000197d6970a916c630901795ea4b9163b else 0) else (if j = 143 then 0x800019715c6567c782568f57e5da4c8da4a else 0))) else (if j < 165 then (if j = 151 then 0x80001a2924696777725992d7a5a6448f64e else 0) else (if j < 166 then (if j = 165 then 0x80001cbcde661ee72a9d8f18d6b2147d680 else 0) else (if j = 166 then 0x80001bfd3f502276baa68fd786fe2d7528b else 0)))) else (if j < 188 then (if j < 172 then (if j = 168 then 0x80001951bb55a4a76a6f90d7a70e4d70676 else 0) else (if j < 187 then (if j = 172 then 0x80381ffe381aa92321fe501f7a39b0bb5a5 else 0) else (if j = 187 then 0x803ffda1f84ca4966190329f4a0596e818e else 0))) else (if j < 200 then (if j = 188 then 0x803ffca1eb4de79765673c9dd9f9ade018c else 0) else (if j < 204 then (if j = 200 then 0x8000190d4c6dac874e1d8fd7a5a66591635 else 0) else (if j = 204 then 0x8000199d475aa5f8a6648f9855ce418c655 else 0)))))) else (if j < 259 then (if j < 246 then (if j < 243 then (if j < 240 then (if j = 231 then 0x8038957a022cbc98ddec6cde14c7ff34a66 else 0) else (if j < 242 then (if j = 240 then 0x803945356d3a7b49da316f9fb46bff2f670 else 0) else (if j = 242 then 0x80001dd0b76ce095b6a68a1866fa0f80284 else 0))) else (if j < 244 then (if j = 243 then 0x80001b59466fe0e6ce5d8f586702217c26d else 0) else (if j < 245 then (if j = 244 then 0x80001ae94c6ea3b63e708b17c722357867a else 0) else (if j = 245 then 0x80001e48dd512015fac4905797120a7c287 else 0)))) else (if j < 252 then (if j < 247 then (if j = 246 then 0x80001b5d9944e4d642969116b7463972284 else 0) else (if j < 250 then (if j = 247 then 0x80001ac57863e635fe5e8c5737564374a75 else 0) else (if j = 250 then 0x80001b61565423b74a6e9257f7023274e76 else 0))) else (if j < 254 then (if j = 252 then 0x80001c68c86d63171e6a8dd8e6da247ae75 else 0) else (if j < 255 then (if j = 254 then 0x80001e10805ca2e68ab18b5856e21e7a68e else 0) else (if j = 255 then 0x80001de8a5562426b68f8f9837021c79a7e else 0))))) else (if j < 357 then (if j < 264 then (if j < 261 then (if j = 259 then 0x80001d50fa63e3c4fea08fd7a722277727c else 0) else (if j < 262 then (if j = 261 then 0x80001ded1c4123e5d2a9915707521778282 else 0) else (if j = 262 then 0x80001acd9c4ee816365e94171746546d26c else 0))) else (if j < 292 then (if j = 264 then 0x80001b097d60a4553ea299d7d6fa3a6c276 else 0) else (if j < 326 then (if j = 292 then 0x80001971ca6b5c694616796206657098690 else 0) else (if j = 326 then 0x8000161a567713da32804f9ef82554d1a33 else 0)))) else (if j < 373 then (if j < 359 then (if j = 357 then 0x80001866a19c5f09f06582623a311870266 else 0) else (if j < 372 then (if j = 359 then 0x80001752a09322ab443e7e21da091178a6a else 0) else (if j = 372 then 0x800018ba849723788c9384a0da25117865e else 0))) else (if j < 374 then (if j = 373 then 0x8000195a579dde06d54689206a3d2e6ee5a else 0) else (if j < 375 then (if j = 374 then 0x8000179eab8f2229e88f80e1d9fd1a76265 else 0) else (if j = 375 then 0x800019667e97df66e11889e0da112671658 else 0))))))) else (if j < 569 then (if j < 511 then (if j < 450 then (if j < 441 then (if j < 418 then (if j = 397 then 0x8000159d5d91224a2e494996d9de5094a53 else 0) else (if j < 421 then (if j = 418 then 0x8002c3b2a76dc81ffe3a485d57cd43ee61f else 0) else (if j = 421 then 0x8000156268750a7d5672509e479160e061a else 0))) else (if j < 442 then (if j = 441 then 0x800018767296ded988c383e19a092572263 else 0) else (if j < 449 then (if j = 442 then 0x800018da6c9f9707cd7c86a1ba293a69660 else 0) else (if j = 449 then 0x80001a8e409e18930a57945dfa39536964d else 0)))) else (if j < 453 then (if j < 451 then (if j = 450 then 0x8000195e61975a1711848aa0e9f93c6c65a else 0) else (if j < 452 then (if j = 451 then 0x800019b23b9e58453a0d8ddf4a314c6a655 else 0) else (if j = 452 then 0x800019da45965ff5fd6b8d5f9a0d3371a53 else 0))) else (if j < 454 then (if j = 453 then 0x800019c24f97df5491c78cdeea1d4271251 else 0) else (if j < 455 then (if j = 454 then 0x80001a066a9c16943a2c8fdfca094f68a52 else 0) else (if j = 455 then 0x80001a324c9dd183caa6941e3a0d6965251 else 0))))) else (if j < 563 then (if j < 517 then (if j < 512 then (if j = 511 then 0x800015568d5eb6d8cd036fe4d546f34668d else 0) else (if j < 516 then (if j = 512 then 0x800012e2d75cf91d381a682464df1d456a0 else 0) else (if j = 516 then 0x80001526894df9d865406e64d513163fe99 else 0))) else (if j < 518 then (if j = 517 then 0x800016a24b607677514f72a43566f147686 else 0) else (if j < 562 then (if j = 518 then 0x8000153e816479c8c0d06ce475170b46e91 else 0) else (if j = 562 then 0x803ff89359764b86ce3c8d10269ef558acd else 0)))) else (if j < 566 then (if j < 564 then (if j = 563 then 0x803ff872f46d4dd7428b96123602ee4aaef else 0) else (if j < 565 then (if j = 564 then 0x803ff78b5e5951174677960fd672d459ed6 else 0) else (if j = 565 then 0x803ff8cb6169ce368e3e9790a65adb4e6f1 else 0))) else (if j < 567 then (if j = 566 then 0x803ff7cb67578ca7a6929e90860adb4b6f7 else 0) else (if j < 568 then (if j = 567 then 0x803ff9a3bf7744b6ddf6918fb6a6f9522d2 else 0) else (if j = 568 then 0x803ff933a46a891682309c10063ae0496fc else 0)))))) else (if j < 637 then (if j < 586 then (if j < 572 then (if j < 570 then (if j = 569 then 0x803ff927717285a726559710f622fd49aeb else 0) else (if j < 571 then (if j = 570 then 0x803ff7b7197513f58e8393917626ce54af5 else 0) else (if j = 571 then 0x803ff8cf1e7d4bd63e6b979235e2ec44f0a else 0))) else (if j < 573 then (if j = 572 then 0x803ff7db227ecd863e848f516622f354ae2 else 0) else (if j < 574 then (if j = 573 then 0x803ff93f58884c155e1d8f915656ec4daf4 else 0) else (if j = 574 then 0x803ff83b9f73cd65e631968fa672e255ad7 else 0)))) else (if j < 591 then (if j < 587 then (if j = 586 then 0x800014bea55f36ab1c7e6f24255af147292 else 0) else (if j < 588 then (if j = 587 then 0x800b83fa958161affc4c6fa226768463a66 else 0) else (if j = 588 then 0x80057306d367314edc016ba3157ee75028b else 0))) else (if j < 597 then (if j = 591 then 0x800014ca9363fa2ad4536ce3e5230d45e95 else 0) else (if j < 636 then (if j = 597 then 0x8000159e615b38b6cd8d70e4f50f0e40695 else 0) else (if j = 636 then 0x8000184e5b9a67252573696379b2278657a else 0))))) else (if j < 745 then (if j < 703 then (if j < 638 then (if j = 637 then 0x800018e641a5e3d5396d69a309f22584977 else 0) else (if j < 644 then (if j = 638 then 0x800018629d8ea945cd10622489721d8c58a else 0) else (if j = 644 then 0x80001929f0aa1f5549de722249ea207fd78 else 0))) else (if j < 706 then (if j = 703 then 0x803ff2e1daaa56b797744b22b850ab8bbb7 else 0) else (if j < 707 then (if j = 706 then 0x803fab40558d99b42fff4060e89c84967df else 0) else (if j = 707 then 0x8000180247a4e564d99f69e339f22485171 else 0)))) else (if j < 748 then (if j < 746 then (if j = 745 then 0x803ff86852ba16657be644e04854a1963cc else 0) else (if j < 747 then (if j = 746 then 0x803a29d801bd98d517bc4edf182cd79b776 else 0) else (if j = 747 then 0x80354c6001989b153785565f58490f90b40 else 0))) else (if j < 750 then (if j < 749 then (if j = 748 then 0x80331c34019f1b04fb83575f48451b94f23 else 0) else (if j = 749 then 0x8033ec900197dbe4eb7e58de98311597b28 else 0)) else (if j < 769 then (if j = 750 then 0x80337e0001749dc4ff8d56de58510d9af28 else 0) else (if j = 769 then 0x803d4918f77556c623fe519f37bd39667ff else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 29 oHint uHint (29+k)) 752 2 := by
  decide +kernel


theorem checked : Rows 29 30 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment pass720 (append_segment pass736 pass752))))))

end Row029

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
