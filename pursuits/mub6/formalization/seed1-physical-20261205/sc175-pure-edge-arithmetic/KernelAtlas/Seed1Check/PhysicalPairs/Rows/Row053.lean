import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row053

private def oHint (j : Nat) : Nat := (if j < 476 then (if j < 467 then (if j < 386 then (if j < 385 then (if j = 384 then 0xa50ee93ae20ce6c41b294e7028d4018fb37 else 0) else (if j = 385 then 0xaa8ea97af409262407244e3298a80186741 else 0)) else (if j < 387 then (if j = 386 then 0xab1038feeb08e4354b1b54b258a40185b2f else 0) else (if j < 388 then (if j = 387 then 0xaf109986d510a2a576fd56b458680182323 else 0) else (if j = 388 then 0xa98d88a3150ae4a4a7224af1a8ec0181f5e else 0)))) else (if j < 472 then (if j < 468 then (if j = 467 then 0xafcfb8e2ff0e2653ef2e51f168800182b5f else 0) else (if j < 469 then (if j = 468 then 0xb0904932d31964d43f1e54b258540185346 else 0) else (if j = 469 then 0xb5d10962e51263c48b1856f48830017c746 else 0))) else (if j < 473 then (if j = 472 then 0xb4ce08b7270d22a4c7194d34f88c0172776 else 0) else (if j < 474 then (if j = 473 then 0xae90b87ee7142464df2955f1387c0186345 else 0) else (if j = 474 then 0xb7526932d1196165baf75bf51824017b331 else 0))))) else (if j < 611 then (if j < 608 then (if j < 507 then (if j = 476 then 0xb852d8c6da19e3f497285c333804017db4e else 0) else (if j = 507 then 0xd25f7af946ffc602deefc9968ed81a27af4 else 0)) else (if j < 609 then (if j = 608 then 0x692e0514ed95fff84d7364258cfe3d32db8 else 0) else (if j < 610 then (if j = 609 then 0x6a2e2540bc96fff8d97361673cba39301c6 else 0) else (if j = 610 then 0x652e957101a03ff7dd396523fd7a4b325a2 else 0)))) else (if j < 615 then (if j < 612 then (if j = 611 then 0x692ed524f398fff875526425ed263f2e1b7 else 0) else (if j < 613 then (if j = 612 then 0x6a2e452d0d937ff7f56b6525ad3e2d31db8 else 0) else (if j = 613 then 0x632e95c51ea3fff7451d62a44dde34345a0 else 0))) else (if j < 616 then (if j = 615 then 0x622fc5a905af7ff7b0f55e658dc6472d5a6 else 0) else (if j < 617 then (if j = 616 then 0x666e9578f19ffff829375de6bd3633311bf else 0) else (if j = 617 then 0x636e15d0d09e7ff7f95360e56d1a4c339ac else 0))))))

private def uHint (j : Nat) : Nat := (if j < 349 then (if j < 248 then (if j < 172 then (if j < 134 then (if j < 102 then (if j < 101 then (if j = 99 then 0x8000187ddea69ff4ce38825baa3dd38b5ad else 0) else (if j = 101 then 0x8000184a079a5db53657825cc9f1bd8e9b5 else 0)) else (if j < 103 then (if j = 102 then 0x80001861b998dc06068b801bb9f1a7921d5 else 0) else (if j < 104 then (if j = 103 then 0x80001941d29ddd158638855c49fdbb8b5bf else 0) else (if j = 104 then 0x8000190e08a465d491a589a119c5f57199d else 0)))) else (if j < 137 then (if j < 135 then (if j = 134 then 0x80001a991865aa76c2529b0db5f637b9227 else 0) else (if j < 136 then (if j = 135 then 0x80001a05495ee627ae6c990f06023bb222c else 0) else (if j = 136 then 0x80001989304be8d87a92998ea5a65fae62e else 0))) else (if j < 138 then (if j = 137 then 0x800019b4ef696c37765c984ec5c243b7e26 else 0) else (if j < 166 then (if j = 138 then 0x8000195957732a96e222960f564a2eb8e16 else 0) else (if j = 166 then 0x803fffdd703925b422534ad5ec4db9da542 else 0))))) else (if j < 192 then (if j < 189 then (if j < 186 then (if j = 172 then 0x80001ee1fd0a6c130695941407add59526d else 0) else (if j < 187 then (if j = 186 then 0x80001971d15de4c74e3c8dd3771e299425c else 0) else (if j = 187 then 0x800019cd7268a298064c8d9606a61f91a65 else 0))) else (if j < 190 then (if j = 189 then 0x80001a65254e687866689c4e25b64cb262c else 0) else (if j < 191 then (if j = 190 then 0x800019e55e6767081615980f862e2db5e1e else 0) else (if j = 191 then 0x800019391261ed484233980ee5ba51b6e1c else 0)))) else (if j < 238 then (if j < 193 then (if j = 192 then 0x800019b94f5e6c57024399cdc5fe4eb621c else 0) else (if j < 194 then (if j = 193 then 0x800018896a6b6b87b61f969135fa4baee15 else 0) else (if j = 194 then 0x800019696d5e6bf821f7994f45fe4bb3e12 else 0))) else (if j < 241 then (if j = 238 then 0x803ffa03227e5e60ea4375c599add2e85ec else 0) else (if j < 246 then (if j = 241 then 0x803ff862e5656353067372c5f9cdefe11ed else 0) else (if j = 246 then 0x803ffe99d134a8a3a6444f93bc65dcd3945 else 0)))))) else (if j < 320 then (if j < 270 then (if j < 251 then (if j < 250 then (if j = 248 then 0x803ffbe9fd62ea54b9ad4d93abc1e5d5d65 else 0) else (if j = 250 then 0x803ffea96d41aa44d20c49142c75cdd3563 else 0)) else (if j < 262 then (if j = 251 then 0x803ffb92883a2a338a2554d62bba07bfd59 else 0) else (if j < 265 then (if j = 262 then 0x803ffe91d2376cc3c1f05055bc25cccdd59 else 0) else (if j = 265 then 0x803ff5fb3687e8b2e9e47484ca2ddee01ed else 0)))) else (if j < 314 then (if j < 286 then (if j = 270 then 0x80001ce5ba5663b5ee0083246601698aa9a else 0) else (if j < 289 then (if j = 286 then 0x800018524a71a0860e527f2056999092e7a else 0) else (if j = 289 then 0x8000187a3e6f1c772a567ce006f96b9967a else 0))) else (if j < 316 then (if j = 314 then 0x8006f7bedd8b5b7d4001805fba390b89a3b else 0) else (if j < 317 then (if j = 316 then 0x800019669991e028989b8a9e0a750b8123e else 0) else (if j = 317 then 0x800018c69f961d99c889885e8a850f7ea42 else 0))))) else (if j < 326 then (if j < 323 then (if j < 321 then (if j = 320 then 0x800018ee968b9e17e9238a9dfa45287da3f else 0) else (if j < 322 then (if j = 321 then 0x80001a225291a015458990dc2a49417a635 else 0) else (if j = 322 then 0x8000199e5496dd2605938e9cca594477e39 else 0))) else (if j < 324 then (if j = 323 then 0x800019ce7c97dbe7d8fb8f1dba71227963d else 0) else (if j < 325 then (if j = 324 then 0x8000185681951a79252388de4a5d2e7ae41 else 0) else (if j = 325 then 0x800019b67c9298e661a5905d6a3d407663a else 0)))) else (if j < 330 then (if j < 327 then (if j = 326 then 0x80001a9a43995b33821c961b1a615c73a32 else 0) else (if j < 328 then (if j = 327 then 0x800019b2359d1845a1fe915c3a695773a37 else 0) else (if j = 328 then 0x8000199a6e9d95679577901dba75387423c else 0))) else (if j < 331 then (if j = 330 then 0x8000176eb299939c48c1851f9a79187be47 else 0) else (if j < 348 then (if j = 331 then 0x80001a7a409c1754f9fd96dc0a615270e35 else 0) else (if j = 348 then 0x8014f51a728d8ceffd43655e196154b7a03 else 0))))))) else (if j < 573 then (if j < 374 then (if j < 358 then (if j < 354 then (if j < 352 then (if j = 349 then 0x8013d4fa7689cfaffd2a639dd94552bb206 else 0) else (if j = 352 then 0x8011f4a27285949ffd05621d89394bbf208 else 0)) else (if j < 355 then (if j = 354 then 0x800be4728d8213affd13589c696d19d3612 else 0) else (if j < 357 then (if j = 355 then 0x8007c43a6d8353effd39555c497d02db612 else 0) else (if j = 357 then 0x800014527a7b507fe9834adbf990d2efa19 else 0)))) else (if j < 366 then (if j < 359 then (if j = 358 then 0x8007a426897812effd5f531cd954ffdd617 else 0) else (if j < 363 then (if j = 359 then 0x800013be6e7d114f65c04a9b49bcbef2e23 else 0) else (if j = 363 then 0x8033d3ba4763208d65d45e5288d92dffdf1 else 0))) else (if j < 368 then (if j = 366 then 0x803475321a5e5fbd2dd159d388ed1affdff else 0) else (if j < 369 then (if j = 368 then 0x80348476056160cd12015bd338e92bffdf1 else 0) else (if j = 369 then 0x803475c1b65be04ce229585388ed31ffdf5 else 0))))) else (if j < 450 then (if j < 417 then (if j < 415 then (if j = 374 then 0x8000140a8473132ec5c94c1c3980ceed623 else 0) else (if j < 416 then (if j = 415 then 0x8000164d42a0a129de2650949a0e5797e34 else 0) else (if j = 416 then 0x800019d64795d7e47e50931b4a356d74636 else 0))) else (if j < 441 then (if j = 417 then 0x80001962679b53860e19909cfa495872e39 else 0) else (if j < 442 then (if j = 441 then 0x80001466647a4e1f79d948db0998c5f6223 else 0) else (if j = 442 then 0x80001426607bcdcfa5e4499b496ccef5e1d else 0)))) else (if j < 455 then (if j < 451 then (if j = 450 then 0x8000155263704e9e1a184b1b9948e0efe24 else 0) else (if j < 454 then (if j = 451 then 0x80001546387b51bcb64250dc1948eee4625 else 0) else (if j = 454 then 0x800015de6270910bfe5650dcb918fbe2624 else 0))) else (if j < 562 then (if j = 455 then 0x800015fa46718fcc2272509c0908fde4a2a else 0) else (if j < 567 then (if j = 562 then 0x80368ffdba789496059bdf9a16ee0965183 else 0) else (if j = 567 then 0x80365ffdc7839355ed7bdc59b6da1b63590 else 0)))))) else (if j < 676 then (if j < 667 then (if j < 664 then (if j < 661 then (if j = 573 then 0x80380ffdbc8e56957944e4d8b6d1ff69d81 else 0) else (if j < 662 then (if j = 661 then 0x8000187dcc9825a51a16875d6a423779960 else 0) else (if j = 662 then 0x80001991bba1e0856df787dcca62257956e else 0))) else (if j < 665 then (if j = 664 then 0x80001945db98a38555e6875d5a362f7a966 else 0) else (if j < 666 then (if j = 665 then 0x8000199202a3a2c53592819d5a7a277d964 else 0) else (if j = 666 then 0x80001936099f60057dcd825dba521d7f16a else 0)))) else (if j < 673 then (if j < 669 then (if j = 667 then 0x8000195e2d9ba404d199821e9a32297e55b else 0) else (if j < 672 then (if j = 669 then 0x800018b5c2a4e3047a3287dd1a7e2e7955d else 0) else (if j = 672 then 0x8039d033ff35d9294b2a6b6787f0e56935c else 0))) else (if j < 674 then (if j = 673 then 0x803a41b7ff2adc882f0e66e67800c171b79 else 0) else (if j < 675 then (if j = 674 then 0x803a0007bd56d978b3176a6617ecd870f60 else 0) else (if j = 675 then 0x80391007aa579ab8bf116aa6c7e4d46fb5e else 0))))) else (if j < 683 then (if j < 680 then (if j < 677 then (if j = 676 then 0x80381007806497994b156ca557d1096db45 else 0) else (if j < 679 then (if j = 677 then 0x803f1007cf4a9768a35b626517dcb3703b9 else 0) else (if j = 679 then 0x803dd007c047d928b7556325e7dcad6ebb6 else 0))) else (if j < 681 then (if j = 680 then 0x803ff27f0b5a179777915c22b7dca877fe0 else 0) else (if j < 682 then (if j = 681 then 0x803f6007487418a7976e5fa457c89278bce else 0) else (if j = 682 then 0x803800071782d958af126b24b7c8f173f50 else 0)))) else (if j < 687 then (if j < 685 then (if j = 683 then 0x803bc0070f8a1698374665e397c8d776f83 else 0) else (if j < 686 then (if j = 685 then 0x803e8006e58596c85779616397b8bb73fbf else 0) else (if j = 686 then 0x803ea00650b198772f8d5f6307b8927ffc1 else 0))) else (if j < 710 then (if j = 687 then 0x803a60068fa697b84740676327b8e27936e else 0) else (if j < 715 then (if j = 710 then 0x803ffac9e2681c3486eac39718a11f919f2 else 0) else (if j = 715 then 0x803ff2e1d1af15068bc55a20a7bcb0803dd else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 53 oHint uHint (53+k)) 720 10 := by
  decide +kernel


theorem checked : Rows 53 54 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432))) (append_segment (append_segment pass448 (append_segment pass464 pass480)) (append_segment pass496 (append_segment pass512 pass528)))) (append_segment (append_segment (append_segment pass544 (append_segment pass560 pass576)) (append_segment pass592 (append_segment pass608 pass624))) (append_segment (append_segment pass640 (append_segment pass656 pass672)) (append_segment pass688 (append_segment pass704 pass720))))))

end Row053

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
