import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row054

private def oHint (j : Nat) : Nat := (if j < 475 then (if j < 388 then (if j < 385 then (if j < 108 then (if j = 107 then 0x44ae237340007e67f9f30f775b18a3c39bb else 0) else (if j < 384 then (if j = 108 then 0x42af8207970e7ff715da0c78baeca8c5db0 else 0) else (if j = 384 then 0xa6cc290f3403a6932f4237f379000185778 else 0))) else (if j < 386 then (if j = 385 then 0xabcb794b520065a2e7423475f8e80879f89 else 0) else (if j < 387 then (if j = 386 then 0xad4d98c7390063949332403558d0027ab6e else 0) else (if j = 387 then 0xb20d59472f07e1c48f1c3ef7d8a4017536b else 0)))) else (if j < 469 then (if j < 467 then (if j = 388 then 0xabcb186f6602e3e3ff33347509140176ba1 else 0) else (if j < 468 then (if j = 467 then 0xb2cd08a3550625d30b483bb488ac0176fa6 else 0) else (if j = 468 then 0xb3cd48eb2d11a433473b3d75a8800178f90 else 0))) else (if j < 473 then (if j < 472 then (if j = 469 then 0xb9cd69174b09e2c3633f3d382868016df9a else 0) else (if j = 472 then 0xb80af8678905a143fb31337898c801643c8 else 0)) else (if j < 474 then (if j = 473 then 0xb18e3833360d23c4274142343898017b387 else 0) else (if j = 474 then 0xbb8f58d329126024f31445b87850016d37d else 0))))) else (if j < 611 then (if j < 608 then (if j < 476 then (if j = 475 then 0xb991082f210f21d4f7374c7618440174371 else 0) else (if j < 507 then (if j = 476 then 0xbd0fd8633512e313a34b46f63828017079c else 0) else (if j = 507 then 0xd11fda796afd8562cb04cd584f5801222d8 else 0))) else (if j < 609 then (if j = 608 then 0x696d4590ee913ff82d6c5e653d8a1b3b9af else 0) else (if j < 610 then (if j = 609 then 0x696d15d8c2917ff8ad675c267d4a163b5ba else 0) else (if j = 610 then 0x642dc604ff9c3ff7bd2e5ea39e16293bd96 else 0)))) else (if j < 614 then (if j < 612 then (if j = 611 then 0x682dd5c4f5943ff84d455e654dc21a391aa else 0) else (if j < 613 then (if j = 612 then 0x696d65bd0e8f3ff7d1605fe4fdd20d3b9ab else 0) else (if j = 613 then 0x61edb6611ca03ff7250f5ce38e7e173d592 else 0))) else (if j < 616 then (if j < 615 then (if j = 614 then 0x636e364d18a0fff780fe5c64ae5a113a59b else 0) else (if j = 615 then 0x60aeb65105aa7ff790e658a4ce6a2538197 else 0)) else (if j < 617 then (if j = 616 then 0x666dc604f49abff8052f58663dc6133a5b5 else 0) else (if j = 617 then 0x63ad4648d499bff7dd4b5ae51daa2a3c9a4 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 362 then (if j < 307 then (if j < 190 then (if j < 135 then (if j < 103 then (if j < 101 then (if j = 99 then 0x80001849eca31ee516406fa3b9b1a687dd0 else 0) else (if j < 102 then (if j = 101 then 0x8000181614965c857e6270a4795d938b1d9 else 0) else (if j = 102 then 0x80001831ca94dac64a946da3a951808e5fb else 0))) else (if j < 104 then (if j = 103 then 0x80001911e199dbe5ca427364196d8f881e2 else 0) else (if j < 134 then (if j = 104 then 0x800018fe13a26474cdab83e2f985e571db4 else 0) else (if j = 134 then 0x80001a4d1e6ae9770e478e9715ba0faae30 else 0)))) else (if j < 138 then (if j < 136 then (if j = 135 then 0x800019b551642537fa618cd805d211a4a36 else 0) else (if j < 137 then (if j = 136 then 0x800019353451e818c6868d17b57e2ba263a else 0) else (if j = 137 then 0x80001968f36deb67c2548cd7b5861aaa630 else 0))) else (if j < 172 then (if j < 166 then (if j = 138 then 0x800019195d7769772a1c8ad8261209aaa1e else 0) else (if j = 166 then 0x803f1ffd1c4825344a6133e02bd9bcc3d6a else 0)) else (if j < 189 then (if j = 172 then 0x80001e19ff172a93be7e941a16f5cb8ca62 else 0) else (if j = 189 then 0x80001a152a53e788b65d8fd745821ea5638 else 0))))) else (if j < 248 then (if j < 238 then (if j < 191 then (if j = 190 then 0x800019a5656be5e85a0f8c5845fa06a7e28 else 0) else (if j < 192 then (if j = 191 then 0x800018f11466ac68862e8c57c58224aa227 else 0) else (if j = 192 then 0x8000196d5463ab474e3a8d9705ce21a8e25 else 0))) else (if j < 241 then (if j = 238 then 0x803ffa22ff79e0c10644724c4885ece19db else 0) else (if j < 246 then (if j = 241 then 0x803ff88ec162a55322726d8d08b602db1dc else 0) else (if j = 246 then 0x803ffec18940e863ba51359e3c1dd6c0565 else 0)))) else (if j < 265 then (if j < 250 then (if j = 248 then 0x803ffc2dad6e2a54ddb8341dcb75e0c3187 else 0) else (if j < 262 then (if j = 250 then 0x803ffee5164f6a14f6172e9eac25cabfd86 else 0) else (if j = 262 then 0x803ffe8991432cf3edf63cdd3bf5dbbbd72 else 0))) else (if j < 286 then (if j < 270 then (if j = 265 then 0x803ff64f12836a1301ea6ecc1931e8daddb else 0) else (if j = 270 then 0x80001cfdce5163f5cdfd81a5758d8085ea7 else 0)) else (if j < 289 then (if j = 286 then 0x8000186a5d6ee085ee4b6fe7b5e5818ba97 else 0) else (if j = 289 then 0x800018a6516b5c870a4f6de756415e91a97 else 0)))))) else (if j < 331 then (if j < 323 then (if j < 320 then (if j < 316 then (if j = 307 then 0x801144da7a918c4ffd465be0e9713fba602 else 0) else (if j < 317 then (if j = 316 then 0x800018eebc905f49d45879e6aa14ce7ba5d else 0) else (if j = 317 then 0x8000183ec1949d1b183f77270a20d778a62 else 0))) else (if j < 321 then (if j = 320 then 0x8000186ab988ddb92cde79e6a9ece97825c else 0) else (if j < 322 then (if j = 321 then 0x800019be6c905fd6494c81e489f9017624c else 0) else (if j = 322 then 0x800019326d959d570d517f651a050872e51 else 0)))) else (if j < 326 then (if j < 324 then (if j = 323 then 0x8000196a9b965b98fcb17e662a18e574a5a else 0) else (if j < 325 then (if j = 324 then 0x800017d2a1931aba50d97826aa00f77525e else 0) else (if j = 325 then 0x800019529a901917795e802609ecff71a55 else 0))) else (if j < 328 then (if j < 327 then (if j = 326 then 0x80001a4e55989b845de087a36a151c6f644 else 0) else (if j = 327 then 0x8000195e489c18f675be82a44a191d6ea4c else 0)) else (if j < 330 then (if j = 328 then 0x80001946899c15e8952b7f661a1cfd6ee57 else 0) else (if j = 330 then 0x800016ded69753ad807673e7ba1ce675a67 else 0))))) else (if j < 353 then (if j < 350 then (if j < 348 then (if j = 331 then 0x80001a36539b17b5cdbd87e43a19136ca4a else 0) else (if j < 349 then (if j = 348 then 0x80143502798d0c3ffd4f6020692d5db4204 else 0) else (if j = 349 then 0x801334e67c894eeffd375ea0290d5cb7e07 else 0))) else (if j < 351 then (if j = 350 then 0x800eb4969d8950dffd0956a0c9592fc260c else 0) else (if j < 352 then (if j = 351 then 0x800a848ea681d39ffcf35061395516cb211 else 0) else (if j = 352 then 0x80113486798513bffd145c60290150bc608 else 0)))) else (if j < 356 then (if j < 354 then (if j = 353 then 0x8003a3bea480d47ffd1f46e1e97cdcdbe17 else 0) else (if j < 355 then (if j = 354 then 0x800af4569581127ffd294f60591d1ad0a16 else 0) else (if j = 355 then 0x8006f41a798292cffd4a4ba0a928ffd8e14 else 0))) else (if j < 358 then (if j < 357 then (if j = 356 then 0x8000148e8f7b526f157340e1b94cd1e5221 else 0) else (if j = 357 then 0x8000144a867a8f9fb1983fa1b920d1ea21d else 0)) else (if j < 359 then (if j = 358 then 0x800694029577517ffd7649210904fcdb61b else 0) else (if j = 359 then 0x800013b6797bd07f39d53f210948bfed228 else 0))))))) else (if j < 667 then (if j < 442 then (if j < 373 then (if j < 368 then (if j < 363 then (if j = 362 then 0x8035652dd766dedd8dea4b5937f92fffe08 else 0) else (if j < 366 then (if j = 363 then 0x803563e22a62a02dd5d34f9828212fffdfd else 0) else (if j = 366 then 0x80362579f85d9f1d99d34ad928351effe0d else 0))) else (if j < 369 then (if j = 368 then 0x803614b1e360a04d82034c59082d2effdfe else 0) else (if j < 371 then (if j = 369 then 0x8035f601935b1fbd562b47d9883133ffe03 else 0) else (if j = 371 then 0x803594d58f6b20dd6a234ad997f13effdfb else 0)))) else (if j < 416 then (if j < 374 then (if j = 373 then 0x80001516537d526cf2114621d910e3dea24 else 0) else (if j < 375 then (if j = 374 then 0x800013fe8f72923e95dd40e1f914cae8228 else 0) else (if j = 375 then 0x800015ba747192cc5216452268e4eedca27 else 0))) else (if j < 440 then (if j < 417 then (if j = 416 then 0x8000197e5b9418a5561284e399e92f6f649 else 0) else (if j = 417 then 0x800019067f98d496e9d680e559f91c6d650 else 0)) else (if j < 441 then (if j = 440 then 0x803ff7ccd6ca9dc96dd350699966893da4a else 0) else (if j = 441 then 0x8000145e6f790d6f61e83d60b91cc9f0628 else 0))))) else (if j < 455 then (if j < 451 then (if j < 449 then (if j = 442 then 0x8000141e6d7a8d4f85ee3ea128f0d1f0220 else 0) else (if j < 450 then (if j = 449 then 0x8000165e4677539aaa634ae248c507d222d else 0) else (if j = 450 then 0x800015426f6f8dde16213f2158d0dfeb22b else 0))) else (if j < 453 then (if j = 451 then 0x80001536457a512cb24645a198dce7e0e2a else 0) else (if j < 454 then (if j = 453 then 0x800015aa5376d60ad6524ba278dcf5d362c else 0) else (if j = 454 then 0x800015c66f70104bf65d44e278b0f1dea2b else 0)))) else (if j < 662 then (if j < 567 then (if j = 455 then 0x800015ee52708f4c267444a1b894f6e0a31 else 0) else (if j < 661 then (if j = 567 then 0x80353ffdc6821345d988dc5dc6fde461d7e else 0) else (if j = 661 then 0x80001851ea9765b5260176a34a3e087c966 else 0))) else (if j < 665 then (if j < 664 then (if j = 662 then 0x8000196dd9a1e0657ddf75a2fa59f47d174 else 0) else (if j = 664 then 0x8000191dfb97e38561ce75636a2a007e16c else 0)) else (if j < 666 then (if j = 665 then 0x8000196a23a2a29555786e239a65f98196d else 0) else (if j = 666 then 0x80001916279ee0258db16fa3ea45ee82d70 else 0)))))) else (if j < 682 then (if j < 675 then (if j < 672 then (if j < 668 then (if j = 667 then 0x8000193a4d9a6404ed7f70640a260082d62 else 0) else (if j < 669 then (if j = 668 then 0x800018624298e5857d8b6e640a3e018156b else 0) else (if j = 669 then 0x8000188ddda46304861e7722fa81fe7c561 else 0))) else (if j < 673 then (if j = 672 then 0x80396057ff3699f97b0960eb87fcd269f4d else 0) else (if j < 674 then (if j = 673 then 0x803971c7ff2c9d387ae75ceac800b870b65 else 0) else (if j = 674 then 0x8039d007c3561a48faf75faa77fcc170f54 else 0)))) else (if j < 678 then (if j < 676 then (if j = 675 then 0x80390007b856db38eef45f6b57e4bd6fb55 else 0) else (if j < 677 then (if j = 676 then 0x803810078a6318397afb61e997d4ef6ef3c else 0) else (if j = 677 then 0x803e8007d8499868f734552ab7e49a707a8 else 0))) else (if j < 680 then (if j < 679 then (if j = 678 then 0x803e724bff1d5d47ef264fab77ec72743c8 else 0) else (if j = 679 then 0x803d3007d34719d8fb2c556ba7d0966efa6 else 0)) else (if j < 681 then (if j = 680 then 0x803ff24f2357d847cf704be977c48876bdb else 0) else (if j = 681 then 0x803ea00756731977f34151aa77bc7c77fbb else 0))))) else (if j < 713 then (if j < 685 then (if j < 683 then (if j = 682 then 0x8037f007268199d8def65fa947c4d974b47 else 0) else (if j < 684 then (if j = 683 then 0x803b70071888d7687f2459a8c7c8be77775 else 0) else (if j = 684 then 0x803ff58a983f1cc6cb8f4569a7dc647cff7 else 0))) else (if j < 687 then (if j < 686 then (if j = 685 then 0x803df006f984177897515269c7a4a074bb0 else 0) else (if j = 686 then 0x803df00665b059277f615129579c7d7f7b0 else 0)) else (if j < 710 then (if j = 687 then 0x803a40069ea558587b215ae857a8ca79f64 else 0) else (if j = 710 then 0x803ffa85bf6bdd845307c09bd8a90183208 else 0)))) else (if j < 717 then (if j < 715 then (if j = 713 then 0x803ff53dd48c99755fbe45a7b7a870847f2 else 0) else (if j < 716 then (if j = 715 then 0x803ff2c1deaf9596cfa74a675794937fbd8 else 0) else (if j = 716 then 0x803ff2aa1e96d6a77f90476957a07b7bbe9 else 0))) else (if j < 719 then (if j < 718 then (if j = 717 then 0x803ff3a12bc259d5dfce46a7f7905f87fec else 0) else (if j = 718 then 0x803ff72cc0a9d91543f242e667a07a86ffb else 0)) else (if j < 762 then (if j = 719 then 0x803ff5fd11b657f517d64c65678092847e1 else 0) else (if j = 762 then 0x803ff49e569322559eab576847472e2867b else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 54 oHint uHint (54+k)) 720 9 := by
  decide +kernel


theorem checked : Rows 54 55 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432))) (append_segment (append_segment pass448 (append_segment pass464 pass480)) (append_segment pass496 (append_segment pass512 pass528)))) (append_segment (append_segment (append_segment pass544 (append_segment pass560 pass576)) (append_segment pass592 (append_segment pass608 pass624))) (append_segment (append_segment pass640 (append_segment pass656 pass672)) (append_segment pass688 (append_segment pass704 pass720))))))

end Row054

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
