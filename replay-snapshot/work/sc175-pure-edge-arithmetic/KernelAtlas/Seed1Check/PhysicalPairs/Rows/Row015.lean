import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row015

private def oHint (j : Nat) : Nat := (if j < 477 then (if j < 224 then (if j < 219 then (if j < 216 then (if j < 215 then (if j = 40 then 0x53efd1f6d0b74aaffd1d2cb8229f9480572 else 0) else (if j = 215 then 0x45aa7423ff8099136686536a6379bf7ff6c else 0)) else (if j < 217 then (if j = 216 then 0x45ea5377ff771bc3ae9b566853a5a482387 else 0) else (if j < 218 then (if j = 217 then 0x42aa932fff715b83debc51aa2375aa80f88 else 0) else (if j = 218 then 0x45e92413ff739bb35a9750e8f3c5b780b7e else 0)))) else (if j < 221 then (if j < 220 then (if j = 219 then 0x48a904cfff821972e66d56a863c1be83761 else 0) else (if j = 220 then 0x44a984a3ff885882668e50eb7385c482755 else 0)) else (if j < 222 then (if j = 221 then 0x42a9d333ff7a9bc31ac3566a03999484b75 else 0) else (if j < 223 then (if j = 222 then 0x3dea32d3ff735bb352eb506c3359968377c else 0) else (if j = 223 then 0x3f2ae34fff72db33a2c04bacf379b07938a else 0))))) else (if j < 398 then (if j < 226 then (if j < 225 then (if j = 224 then 0x43aa23f3ff759ab3a69150ea63b5b27ab88 else 0) else (if j = 225 then 0x3f2a22a7ff695e53b6db506a039d8b7f7a8 else 0)) else (if j < 227 then (if j = 226 then 0x412a93dbff8019c2fea84f6cc38daf7c370 else 0) else (if j < 228 then (if j = 227 then 0x452994dfff855822ce7652aad3b9bd7e361 else 0) else (if j = 228 then 0x4268c3cbff785bd2b2bf4feac3b5a982772 else 0)))) else (if j < 400 then (if j < 399 then (if j = 398 then 0x69febf2952285c2ffc8af74e25dc0ee9e13 else 0) else (if j = 399 then 0x6c3d6f79a31060bf2472f10cf70001e6213 else 0)) else (if j < 401 then (if j = 400 then 0x64b9fea5c808237ec892e052373001d7a2f else 0) else (if j < 402 then (if j = 401 then 0x653b5fb1c80064cea061e68e974409e6609 else 0) else (if j = 402 then 0x63fe4f4953255ecf588aed4d966401f0a15 else 0)))))) else (if j < 711 then (if j < 482 then (if j < 479 then (if j < 478 then (if j = 477 then 0x677e4fb55b171e0ffc87fc0f158028ecde1 else 0) else (if j = 478 then 0x643e2f71710ca01fb49cf5d0261001e85fe else 0)) else (if j < 480 then (if j = 479 then 0x607faff5292c1d9fe061f60c558016ffdec else 0) else (if j < 481 then (if j = 480 then 0x5e3cbf6d6317a23fcc5bea50960401ed613 else 0) else (if j = 481 then 0x61be3efd29281baffcc7f89194e837ebde4 else 0)))) else (if j < 484 then (if j < 483 then (if j = 482 then 0x5abcbf4d2c179f7ffcb9f313d4e82eebddc else 0) else (if j = 483 then 0x5e7d3ffd8004234ee48eed0ee69009f29e6 else 0)) else (if j < 485 then (if j = 484 then 0x5c3d4ffd3c195f9f7494f24fc56c36f81c8 else 0) else (if j < 486 then (if j = 485 then 0x577eef690a26df2ffc99f110b5140dfb5ef else 0) else (if j = 486 then 0x5bbeef9d092b9aaffcc0fc50946848fa5b9 else 0))))) else (if j < 768 then (if j < 762 then (if j < 712 then (if j = 711 then 0xaab9aa8a12517ff1b185bcfc37da730a0ca else 0) else (if j = 712 then 0xb2396aa6094c3ff2716dc7b7e8964b084e4 else 0)) else (if j < 763 then (if j = 762 then 0xb799264dfbe627b3a17768d49ffda43869e else 0) else (if j < 765 then (if j = 763 then 0x9db9187e4b627e925d7da2bff72e9d0b8ee else 0) else (if j = 765 then 0x8e3616fa9b68795355928b3ff69eae1d513 else 0)))) else (if j < 771 then (if j < 769 then (if j = 768 then 0xa2f97886425fbff2bd60ab3df7d27e048ff else 0) else (if j = 769 then 0x9d786a0a3150fe6179b1ae7ff72e8012cc1 else 0)) else (if j < 772 then (if j = 771 then 0xa77b6a0a31553ff1f16ab7bcb8825f04cd5 else 0) else (if j < 775 then (if j = 772 then 0x99b918165965fd42bd799c7ff7ba920b4ee else 0) else (if j = 775 then 0xa23bca0e3a5bfff1097fb37f37be7908cc6 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 346 then (if j < 301 then (if j < 281 then (if j < 79 then (if j < 55 then (if j = 51 then 0x8039569d96f78b9b514692cf6ffd296a5e8 else 0) else (if j < 56 then (if j = 55 then 0x8039168597f40f5a5d5997cf0ffd1b6d5dc else 0) else (if j = 56 then 0x8038c70dd6f88c1a192a914f0ffd236a9f9 else 0))) else (if j < 80 then (if j = 79 then 0x80001849ad7d249839f86461c862178adf7 else 0) else (if j < 81 then (if j = 80 then 0x800016c9937c66888243631f286a238ca11 else 0) else (if j = 81 then 0x8000183df368e1880e426be1d7f2068c9fd else 0)))) else (if j < 294 then (if j < 282 then (if j = 281 then 0x803ff6bd5b8374ec4089575b1a90edbc675 else 0) else (if j < 285 then (if j = 282 then 0x803ff505ac7e2edd00ec53988c3cb6c425c else 0) else (if j = 285 then 0x803ff56d9e90326ce0695615ac38aacfa60 else 0))) else (if j < 296 then (if j < 295 then (if j = 294 then 0x803ff5061c72049d0f4f4636b81258990c2 else 0) else (if j = 295 then 0x803ff4bdc5728e7d0b194636a8963d930d5 else 0)) else (if j < 297 then (if j = 296 then 0x803ff452196fd12ba7184bf7484e3c930c5 else 0) else (if j = 297 then 0x803ff45606880b8c3eff48f75822568e8d5 else 0))))) else (if j < 337 then (if j < 311 then (if j < 303 then (if j = 301 then 0x803ff355eb79486d37894e75b8425095cbb else 0) else (if j < 304 then (if j = 303 then 0x803ff50e026046bd37824af4187e5199cc2 else 0) else (if j = 304 then 0x803ff532346f477c034d4d34d83264928c8 else 0))) else (if j < 332 then (if j = 311 then 0x803e76e6206ce6effc04525aea4d1fb7285 else 0) else (if j < 334 then (if j = 332 then 0x803ff57def72c33d8b5447b458666792cd7 else 0) else (if j = 334 then 0x803ff3f5bc7b87dd5b894fb348b65c8f4d0 else 0)))) else (if j < 340 then (if j < 338 then (if j = 337 then 0x803ff499fc8741dd0f634ef417ce898ecd3 else 0) else (if j < 339 then (if j = 338 then 0x8000192dab7c24677df380174931b08e658 else 0) else (if j = 339 then 0x800019c1b673a33712147f984941a68a660 else 0))) else (if j < 342 then (if j < 341 then (if j = 340 then 0x800019a9e46fe1d759fe7a985969a78b265 else 0) else (if j = 341 then 0x8000186db06ee6779a2c7858d8d5c48ce67 else 0)) else (if j < 344 then (if j = 342 then 0x800018e5d45d6447fa39721a08f9c08c26c else 0) else (if j = 344 then 0x80001a05907221b806097f984939a78ea50 else 0)))))) else (if j < 517 then (if j < 376 then (if j < 368 then (if j < 365 then (if j = 346 then 0x80001979cf6020281a49745ac8f9ae8b26d else 0) else (if j < 367 then (if j = 365 then 0x8000189e5259a4c6364b56e466ce4e7aa71 else 0) else (if j = 367 then 0x800019963356a4764a3756e446da5c7a665 else 0))) else (if j < 369 then (if j = 368 then 0x800017a648566377ba505763172e3280275 else 0) else (if j < 370 then (if j = 369 then 0x8000192225516386c26757e326f6497c678 else 0) else (if j = 370 then 0x80001949f463e585fa585e2336c25578e6b else 0)))) else (if j < 421 then (if j < 377 then (if j = 376 then 0x8000183a485ae756862a57a466be5d7b663 else 0) else (if j < 420 then (if j = 377 then 0x80001946345aa7555a48592456826b7866a else 0) else (if j = 420 then 0x8000193596b4e1e545dfa9a008f2406cd2a else 0))) else (if j < 515 then (if j < 422 then (if j = 421 then 0x800018b9e5ab5437aa1ca66158b64b67d40 else 0) else (if j = 422 then 0x8000196d7d67a497f6427b99b8b9be8ce5a else 0)) else (if j < 516 then (if j = 515 then 0x803fffb17b516ea34d9afda2b5317678535 else 0) else (if j = 516 then 0x803ffe01c64376271889fba0358d707e93d else 0))))) else (if j < 591 then (if j < 532 then (if j < 518 then (if j = 517 then 0x803ffee17e59b56598adfa61454d707c14a else 0) else (if j < 519 then (if j = 518 then 0x803cfd25e46576676401ec9f35997c82d69 else 0) else (if j = 519 then 0x803e1ffd565726124260f664d5198574135 else 0))) else (if j < 582 then (if j < 551 then (if j = 532 then 0x800018623c935a557a5992e0a9d92c63a7c else 0) else (if j = 551 then 0x800019fa6f8dd2051a749c9e1a151c5fa8d else 0)) else (if j < 588 then (if j = 582 then 0x803b5f718850d8b4aea3ffd466e58981d6f else 0) else (if j = 588 then 0x8031b93a416fa56d7001c2dc56bdb7881ad else 0)))) else (if j < 731 then (if j < 617 then (if j = 591 then 0x80371b99f369b02a0401d79e562d998358c else 0) else (if j < 632 then (if j = 617 then 0x803546bd7951fff5aa285564e6138c6d19b else 0) else (if j = 632 then 0x803ff12a1ea41ff74339a312d99a659a910 else 0))) else (if j < 749 then (if j < 746 then (if j = 731 then 0x80066e527c0065a88d747c6e15f62a8a567 else 0) else (if j = 746 then 0x8007bcbc01da97f752168f919c8d298d62d else 0)) else (if j < 750 then (if j = 749 then 0x800aee2801b45aa6ee408bd3fb49618da30 else 0) else (if j = 750 then 0x80080f18019adbf7423e8e52db495b91a32 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 15 oHint uHint (15+k)) 752 16 := by
  decide +kernel


theorem checked : Rows 15 16 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment pass720 (append_segment pass736 pass752))))))

end Row015

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
