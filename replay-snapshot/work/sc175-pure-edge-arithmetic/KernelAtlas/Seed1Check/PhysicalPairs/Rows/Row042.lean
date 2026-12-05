import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row042

private def oHint (j : Nat) : Nat := (if j < 623 then (if j < 509 then (if j < 464 then (if j < 462 then (if j = 458 then 0xbe9eab69640d67acf1e7ae6349a001c11a5 else 0) else (if j = 462 then 0xbf9e6aad7306a8cd3dfbb0e2a9fc01bfd93 else 0)) else (if j < 465 then (if j = 464 then 0xbd5e9ae57a07688c6e1aaaa369d401c21a1 else 0) else (if j < 508 then (if j = 465 then 0xbde02aad6e09e9ac4a23aae339f801c199d else 0) else (if j = 508 then 0xbf9e3b65750aa86ca1eaad22b9d001c4d99 else 0)))) else (if j < 620 then (if j < 582 then (if j = 509 then 0xbd1ebaf96c02e9ec6621aaa329e401c2d9f else 0) else (if j < 619 then (if j = 582 then 0x294f87c015ffd78762ab3b4efc6d44dc264 else 0) else (if j = 619 then 0xa8f5a006e3931d05f7694c3768997b332e9 else 0))) else (if j < 621 then (if j = 620 then 0xacf310069f9c60a66f2e51f4591db1322b1 else 0) else (if j < 622 then (if j = 621 then 0xadb77006ce9c9e05776548b878659430ae4 else 0) else (if j = 622 then 0xa9351006c7929ee617634fb5c889ad2bae5 else 0))))) else (if j < 629 then (if j < 626 then (if j < 624 then (if j = 623 then 0xa376c007178b1a462f764df658356e32f1a else 0) else (if j < 625 then (if j = 624 then 0xa972b00687952106bb4c51743939d028eb7 else 0) else (if j = 625 then 0xa5b2f006a9915f472f3a54b238fdc729adc else 0))) else (if j < 627 then (if j = 626 then 0xab368006a99d9de65b4e4cf568b1bf2aade else 0) else (if j < 628 then (if j = 627 then 0xadb4f006719d61a627594c75b919e624ab5 else 0) else (if j = 628 then 0xa13a00071a8b5885fb984877a7ed8926f44 else 0)))) else (if j < 650 then (if j < 632 then (if j = 629 then 0xa87350067c946126cb5451b3a919ec222c5 else 0) else (if j < 646 then (if j = 632 then 0xaef3a006c08f9f75df784c33f995c2272cc else 0) else (if j = 646 then 0x1fd0d7301fffd8c776aa3f4e0c0155d428d else 0))) else (if j < 651 then (if j = 650 then 0x2a4df76c16ffdb97ae6c430e5c1147de25b else 0) else (if j < 654 then (if j = 651 then 0x2a8de78c32ffd806d6b63f8dacb947d4273 else 0) else (if j = 654 then 0x2b8ca6d470ffde36fe39484bbc6d6ed6251 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 353 then (if j < 178 then (if j < 117 then (if j < 71 then (if j < 67 then (if j < 65 then (if j = 61 then 0x803ff7edad85e1520bad3666ca7a5c41eb3 else 0) else (if j < 66 then (if j = 65 then 0x800017aab76b95d81a4f5aa609f54095a20 else 0) else (if j = 66 then 0x8000164ec37e12589e674e269a3d209b642 else 0))) else (if j < 69 then (if j < 68 then (if j = 67 then 0x8000184aa1645838023b5fe609e15c91e04 else 0) else (if j = 68 then 0x800016c2ac7894884a6853a65a313a9622d else 0)) else (if j < 70 then (if j = 69 then 0x80001576c7888f190a8643e7ba75099fe4f else 0) else (if j = 70 then 0x8000157eac8c91c8e26f4966da5d1e9b24c else 0)))) else (if j < 104 then (if j < 75 then (if j < 72 then (if j = 71 then 0x800014ded092cec90a7f43a76a3cfba0e6e else 0) else (if j = 72 then 0x800018f6a35e1917d6226865796d5e92605 else 0)) else (if j < 77 then (if j = 75 then 0x8000182a9f68d7b7da4363e579515596a14 else 0) else (if j = 77 then 0x800016a6c67213289a7050a74a1d1e9c632 else 0))) else (if j < 114 then (if j < 113 then (if j = 104 then 0x800019463dbcadf354ca8e645b967e115dc else 0) else (if j = 113 then 0x800017e5ba929fb71e3e806229ddd8741b8 else 0)) else (if j < 115 then (if j = 114 then 0x8000183dd09e2245fa0485232a4dfb6718b else 0) else (if j = 115 then 0x8000187dd5a22255c5eb8963ca3a08591a1 else 0))))) else (if j < 170 then (if j < 126 then (if j < 120 then (if j < 118 then (if j = 117 then 0x800017f5d39960268e23836319f1f0669b7 else 0) else (if j = 118 then 0x800017fdc2982076d2208462d9d9e26e1ac else 0)) else (if j < 122 then (if j = 120 then 0x800018b5eca8e2d53dc78ca4fa4a175218a else 0) else (if j = 122 then 0x80001835a590e0673a3382a219f9c9769ae else 0))) else (if j < 132 then (if j < 131 then (if j = 126 then 0x8000187dbd9d629621fb89231a41eb67190 else 0) else (if j = 131 then 0x803fff829b10a29585ba36247cb566ced15 else 0)) else (if j < 169 then (if j = 132 then 0x803fff064121e535a5ba3a624c9178ca52f else 0) else (if j = 169 then 0x8032bfd2480066a50e144da24c3131bf96f else 0)))) else (if j < 174 then (if j < 172 then (if j < 171 then (if j = 170 then 0x802ecffdfa056834e23253e11c2923bb589 else 0) else (if j = 171 then 0x80384ffdec0fe894c21a46612cd547c015c else 0)) else (if j < 173 then (if j = 172 then 0x803d5ffe231be78425ea4ba24bdd54c9143 else 0) else (if j = 173 then 0x803a4ffe3e05a65535f841624cb145c8d46 else 0))) else (if j < 176 then (if j < 175 then (if j = 174 then 0x80378ffe9c02e5c4add14763cc912dc6541 else 0) else (if j = 175 then 0x803a4ffa7a006684ede23ce3dcb53ac9148 else 0)) else (if j < 177 then (if j = 176 then 0x803c0fdea800640525d73ce49c894acbd2b else 0) else (if j = 177 then 0x803ffff5ec1ca9b449f43be10d7166c2d36 else 0)))))) else (if j < 221 then (if j < 185 then (if j < 181 then (if j < 179 then (if j = 178 then 0x803f6ffe41122664ddd93d220d055bcc121 else 0) else (if j < 180 then (if j = 179 then 0x803a3ffe1a14a814bde348e14cb545c5146 else 0) else (if j = 180 then 0x803ffff63816a634bdde3562fce568cb131 else 0))) else (if j < 183 then (if j < 182 then (if j = 181 then 0x803fff6dfc1ca8e555d13be10d0d68c753c else 0) else (if j = 182 then 0x803d2ffea50365553dab3da38cf132d1920 else 0)) else (if j < 184 then (if j = 183 then 0x803f1ffea307655525a33524acdd42d1926 else 0) else (if j = 184 then 0x803fff16462826d57d893862ac6d6fcbd3e else 0)))) else (if j < 217 then (if j < 215 then (if j < 186 then (if j = 185 then 0x803faffe4717a864c5a43ee1ad0948cf527 else 0) else (if j = 186 then 0x803fff628f1ca5351d8e3d62cc795dd3519 else 0)) else (if j < 216 then (if j = 215 then 0x803ff6cf246f68239a05800e6a6a4ea5d97 else 0) else (if j = 216 then 0x803ff6b30361ac640204838fea527d9817f else 0))) else (if j < 219 then (if j < 218 then (if j = 217 then 0x803ff626f6612ac46a387e50da5e7395598 else 0) else (if j = 218 then 0x803ff772f664a9736a2c7c500a4658a558e else 0)) else (if j < 220 then (if j = 219 then 0x803ff7c33170691299e682cd8a4e4aae183 else 0) else (if j = 220 then 0x803ff6b3398066325e1f7c4d5ab226b299a else 0))))) else (if j < 257 then (if j < 225 then (if j < 223 then (if j < 222 then (if j = 221 then 0x803ff5bf36672c639216840eca2a7f99591 else 0) else (if j = 222 then 0x803ff51f19676ab416557dd03a966f925a5 else 0)) else (if j < 224 then (if j = 223 then 0x803ff6270e5e28048a4f7a105a9267941b5 else 0) else (if j = 224 then 0x803ff76f1659e83436177dcf7a466a9c5a2 else 0))) else (if j < 227 then (if j < 226 then (if j = 225 then 0x803ff6670d542cc43e31848f68eaa39c5a6 else 0) else (if j = 226 then 0x803ff623406ea7538a277fcdaa3657a45af else 0)) else (if j < 228 then (if j = 227 then 0x803ff74f57706712c9f186cb891256b85b0 else 0) else (if j = 228 then 0x803ff66f226ba952f2437c0f0a5657a4d9d else 0)))) else (if j < 329 then (if j < 311 then (if j < 260 then (if j = 257 then 0x80075ffcf02ea385b6ac761bda252e9ea39 else 0) else (if j = 260 then 0x80064ffce739a33562a3751a6a2d489924c else 0)) else (if j < 315 then (if j = 311 then 0x801b76d67487444ffd715f9fabdd38a81b8 else 0) else (if j = 315 then 0x800173129f8a401f9a8c43638adca3e55cf else 0))) else (if j < 351 then (if j < 330 then (if j = 329 then 0x8005038a9a85832ffe3d48e14a20cde81d6 else 0) else (if j = 330 then 0x80004326968047dffe234920f9acd3ed1dd else 0)) else (if j < 352 then (if j = 351 then 0x8008b64edf9b531f9c0168228b9cd584e5b else 0) else (if j = 352 then 0x800685e2d29f90bffc2664634cecc777e4c else 0))))))) else (if j < 479 then (if j < 404 then (if j < 373 then (if j < 356 then (if j < 354 then (if j = 353 then 0x8001d6fed59ad91d980174617b5ced79262 else 0) else (if j < 355 then (if j = 354 then 0x800176dae29bd9ad540172618ba0f375a60 else 0) else (if j = 355 then 0x80001846a99a5d6a546c81e10b053165a57 else 0))) else (if j < 358 then (if j < 357 then (if j = 356 then 0x80001856a79d1cea187784a0cacd226c253 else 0) else (if j = 357 then 0x800019227f9c1cd7d5048ca1caad4d5b248 else 0)) else (if j < 372 then (if j = 358 then 0x800017eeaa969c2a2cae7fe20ad12c67259 else 0) else (if j = 372 then 0x8000190e7c9bdce7b9128ee0ba814264641 else 0)))) else (if j < 400 then (if j < 398 then (if j < 375 then (if j = 373 then 0x800019a6649c5b76497694e14a955956e3c else 0) else (if j = 375 then 0x8000196a679edc468d5a94617a75505b239 else 0)) else (if j < 399 then (if j = 398 then 0x803ff968e2d959e899a04767bcca4037a1e else 0) else (if j = 399 then 0x803ff9c8ffc6db89297846a6fc924b3862c else 0))) else (if j < 402 then (if j < 401 then (if j = 400 then 0x803ffa10f3c31f18d15e47a74c4a4839e2f else 0) else (if j = 401 then 0x803ffa9d1fb7dd79593447266c3e3f40232 else 0)) else (if j < 403 then (if j = 402 then 0x803ff92cfcd79a38819d4b27ecb63735222 else 0) else (if j = 403 then 0x803ff753775b9c17cd946cb76919ef4558f else 0))))) else (if j < 412 then (if j < 408 then (if j < 406 then (if j < 405 then (if j = 404 then 0x803ff7fb815d5bf7d95666f80945ef44994 else 0) else (if j = 405 then 0x803ff79b5f6bd7c7e9986a35c8ea0b4b988 else 0)) else (if j < 407 then (if j = 406 then 0x803ff84f726f57d78d5f657678fa0c4ad8f else 0) else (if j = 407 then 0x803ff7bb746c18f749916bf6c8c5ff4699b else 0))) else (if j < 410 then (if j < 409 then (if j = 408 then 0x803ff7335572577759cd6f34987e164f587 else 0) else (if j = 409 then 0x803ff7fb6a60d928317965f6393e0a4898c else 0)) else (if j < 411 then (if j = 410 then 0x803ff8877662d8f8493d61f6690e0c4bd96 else 0) else (if j = 411 then 0x803ff833567514c7e188647458d62c50188 else 0)))) else (if j < 449 then (if j < 414 then (if j < 413 then (if j = 412 then 0x803ff783467194a839be69f388c22b51181 else 0) else (if j = 413 then 0x803ff7bf3c8511b761d36c3278064054d91 else 0)) else (if j < 415 then (if j = 414 then 0x803ff7a3596d161805ac6db4f87215499a3 else 0) else (if j = 415 then 0x803ff8376a6d9757e5666bb537921c515ba else 0))) else (if j < 477 then (if j < 454 then (if j = 449 then 0x80001a3a52a09853fa1aa0a1fab56348a2c else 0) else (if j = 454 then 0x800019f254a11894c1f29b22aa85634ce31 else 0)) else (if j < 478 then (if j = 477 then 0x803ffa30ebce5a48e17a46673ca63a40614 else 0) else (if j = 478 then 0x803ff9c4e0d3dc08519047681cae393ae16 else 0)))))) else (if j < 663 then (if j < 633 then (if j < 483 then (if j < 481 then (if j < 480 then (if j = 479 then 0x803ff9cd0cd49848d57b4a674cca2a3c21b else 0) else (if j = 480 then 0x803ffa50f3c9dd68cd4f48e76c7a303de25 else 0)) else (if j < 482 then (if j = 481 then 0x803ff954e6e219b7e5ae48a80ce2303d605 else 0) else (if j = 482 then 0x803ffa2ce3d6dbf8117947682cd22142605 else 0))) else (if j < 485 then (if j < 484 then (if j = 483 then 0x803ffa3512ca5b28916648e7dca6273de1b else 0) else (if j = 484 then 0x803ffa6512d018f89d6348278cd21d42e0e else 0)) else (if j < 536 then (if j = 485 then 0x803ff96cf0e05aa7e9944b28acfe1d39e0b else 0) else (if j = 536 then 0x800013ba62f297b729a24e581e51b978a0d else 0)))) else (if j < 659 then (if j < 635 then (if j < 634 then (if j = 633 then 0x803b2017ff3e1c184b2e6f70d911102c336 else 0) else (if j = 634 then 0x8039c15bff275e28371b6db0995d0031b29 else 0)) else (if j < 637 then (if j = 635 then 0x80377133ff315ea81efd702ea93d1438318 else 0) else (if j = 637 then 0x800018ae32a76304eda07863ea6a7268d2f else 0))) else (if j < 661 then (if j < 660 then (if j = 659 then 0x803ffb42003b6cd735a6b59bcb98b986db3 else 0) else (if j = 660 then 0x803ffae2332df036adaeb05aec109f8e5b6 else 0)) else (if j < 662 then (if j = 661 then 0x803ffb523731ad57298cb49bebd89495592 else 0) else (if j = 662 then 0x803ffbb5f6496956c9aebf9c1af4f079dac else 0))))) else (if j < 690 then (if j < 667 then (if j < 665 then (if j < 664 then (if j = 663 then 0x803ffbaa013fa90715bfbc1bcb40d885596 else 0) else (if j = 664 then 0x803ffb62173b6c76a9afb91b8b7cc8841ad else 0)) else (if j < 666 then (if j = 665 then 0x803ffb620d4e6c165988bc1beb24e477dc6 else 0) else (if j = 666 then 0x803ffb6213486ab619c0bc1afb54f1789b9 else 0))) else (if j < 669 then (if j < 668 then (if j = 667 then 0x803ffb362f42ed15b5b8ba9a8b40e17f5c2 else 0) else (if j = 668 then 0x803ffada2e40af167589b45b1b88b18a9c2 else 0)) else (if j < 689 then (if j = 669 then 0x803ffbba29406966d999bd1c0b34c08e186 else 0) else (if j = 689 then 0x803ae0b3ff3e1ac8870f6d700921192c33f else 0)))) else (if j < 697 then (if j < 692 then (if j < 691 then (if j = 690 then 0x80395007ae611ae89ef672ed18ad4934f21 else 0) else (if j = 691 then 0x803a5007f7405ce8bb08706f892d202db2a else 0)) else (if j < 696 then (if j = 692 then 0x803b7007d35fd7491af16ead88c95629f42 else 0) else (if j = 696 then 0x80391007d4519d18a2eb716cf90d3635325 else 0))) else (if j < 702 then (if j < 699 then (if j = 697 then 0x803a1113ff35db48af056e2e68e12d30b41 else 0) else (if j = 699 then 0x8039b007e74d9c589ef76e2c6959382ff3a else 0)) else (if j < 778 then (if j = 702 then 0x803aa0078a6bdac8b6ef6daa28f95136742 else 0) else (if j = 778 then 0x803ff719a47fa412afaf40a66a825a3b2ab else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 42 oHint uHint (42+k)) 736 5 := by
  decide +kernel


theorem checked : Rows 42 43 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 (append_segment pass384 pass400)) (append_segment pass416 (append_segment pass432 pass448))) (append_segment (append_segment pass464 (append_segment pass480 pass496)) (append_segment pass512 (append_segment pass528 pass544)))) (append_segment (append_segment (append_segment pass560 (append_segment pass576 pass592)) (append_segment pass608 (append_segment pass624 pass640))) (append_segment (append_segment pass656 (append_segment pass672 pass688)) (append_segment pass704 (append_segment pass720 pass736))))))

end Row042

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
