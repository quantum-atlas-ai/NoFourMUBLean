import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row032

private def oHint (j : Nat) : Nat := (if j < 621 then (if j < 500 then (if j < 462 then (if j < 460 then (if j < 459 then (if j = 458 then 0xbfe41bf19a00672bf20da8711720038a657 else 0) else (if j = 459 then 0xc222bbf9b106a5bbe5f3ab70d73c018be43 else 0)) else (if j < 461 then (if j = 460 then 0xbd64eb21ca01672ac656a0f19758018aa63 else 0) else (if j = 461 then 0xbf25fc15a30b664ade21a37296f40187e6a else 0))) else (if j < 464 then (if j < 463 then (if j = 462 then 0xbd634b05af0067fbde29aa2ef790128ce3e else 0) else (if j = 463 then 0xc1a43bb1a90a667b7a10abb09758018b642 else 0)) else (if j < 465 then (if j = 464 then 0xba641b09bb0067cb264ca1f00764158c659 else 0) else (if j = 465 then 0xbb659ae5ac00690aea60a3702778048c65d else 0)))) else (if j < 576 then (if j < 509 then (if j < 508 then (if j = 500 then 0xc5662db064ffcd54e236cf17be009a17acc else 0) else (if j = 508 then 0xbf642bb9c00066cb6e1da57147480987a5c else 0)) else (if j < 575 then (if j = 509 then 0xb6649addbe00689ae2589def37782f89264 else 0) else (if j = 575 then 0x2d12b6a882ffdc77922b37863b954aff6a3 else 0))) else (if j < 619 then (if j < 581 then (if j = 576 then 0x329275cccef9de28b9c94085eb855fffe6f else 0) else (if j = 581 then 0x3c11065cc6f09ef8d1c03ec85bb94bffe55 else 0)) else (if j < 620 then (if j = 619 then 0xad28220df09bea38524d6ff298ee3d0069c else 0) else (if j = 620 then 0xafa7f1f9d79fec88363a7071c95e4300685 else 0))))) else (if j < 629 then (if j < 625 then (if j < 623 then (if j < 622 then (if j = 621 then 0xae297275daa46a87f2376cb398ca400069f else 0) else (if j = 622 then 0xaa2931f5e1992a48666971b2487e4e006a7 else 0)) else (if j < 624 then (if j = 623 then 0xa96951b5fb95e8a8a676723248823a006b7 else 0) else (if j = 624 then 0xab6831f9d395eba8926071f13912540068d else 0))) else (if j < 627 then (if j < 626 then (if j = 625 then 0xa8e8f199d193aad8f27973b0b8ca51006a3 else 0) else (if j = 626 then 0xabaa1251bda12a5862506ef238d24b006a0 else 0)) else (if j < 628 then (if j = 627 then 0xab699271be9deb283e566f7208ce5d00690 else 0) else (if j = 628 then 0xa56ac249d896a788b67f70f238224a006c6 else 0)))) else (if j < 646 then (if j < 631 then (if j < 630 then (if j = 629 then 0xa8293209c694eac8ae7972f0f8a6630069a else 0) else (if j = 630 then 0xb069f3922691e61622ae66b3798e1b006ac else 0)) else (if j < 632 then (if j = 631 then 0xab6bc46e477be5c70e7d65b5789a18006d1 else 0) else (if j = 632 then 0xaf6871ea019a26682a936eb099c24700683 else 0))) else (if j < 651 then (if j < 650 then (if j = 646 then 0x30d016ac52f9dd78223d3547bb9d43ffe97 else 0) else (if j = 650 then 0x41cf36f476ee1e78b6033c0abbb524ffe63 else 0)) else (if j < 654 then (if j = 651 then 0x3e4d97446bf8dc47325535884c8117ffe7f else 0) else (if j = 654 then 0x418d963cc0f49ea8adcc3d878c6133ffe54 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 250 then (if j < 142 then (if j < 113 then (if j < 71 then (if j < 68 then (if j < 66 then (if j = 65 then 0x8000189a915fd927625f6ea797d9ce66a6e else 0) else (if j < 67 then (if j = 66 then 0x800016568b815388ba736627c805c667a85 else 0) else (if j = 67 then 0x800019ba735f9c877dfa7227c7d9dc65255 else 0))) else (if j < 69 then (if j = 68 then 0x80001762867f966772606aa7f801d663674 else 0) else (if j < 70 then (if j = 69 then 0x80001522b69bcc6926815ee90845b46928b else 0) else (if j = 70 then 0x8000153e60a452a92a4763a7d829d165685 else 0)))) else (if j < 74 then (if j < 72 then (if j = 71 then 0x80001362bda4cdb9a6935be8985d9e6c6a1 else 0) else (if j < 73 then (if j = 72 then 0x80001a8276471f47261174a717d1c56be54 else 0) else (if j = 73 then 0x8000166abe69d667f29c6a27d7ddbf6528f else 0))) else (if j < 75 then (if j = 74 then 0x8000182ea64e1c87b264716787bdc266677 else 0) else (if j < 77 then (if j = 75 then 0x8000194e91611c46663b6ee77811b070659 else 0) else (if j = 77 then 0x800016d6d06ed4682a6f6769180db269278 else 0))))) else (if j < 124 then (if j < 117 then (if j < 114 then (if j = 113 then 0x80001795ba9b1d96727d9123f89e43549ba else 0) else (if j < 115 then (if j = 114 then 0x80001805eca4a42511fb95240916644d18c else 0) else (if j = 115 then 0x8000198dd9bb1d44a1e19ca468d28b3ad9b else 0))) else (if j < 118 then (if j = 117 then 0x80001851e0add9f5ca459624a8926b451b6 else 0) else (if j < 122 then (if j = 118 then 0x80001889e5a1dc25964b97e498665f4b1ad else 0) else (if j = 122 then 0x80001851aa8ce0f6be4f92e3d8be31589b1 else 0)))) else (if j < 132 then (if j < 126 then (if j = 124 then 0x80001839f4a11f3631fa94a4a8e6554b1a6 else 0) else (if j < 127 then (if j = 126 then 0x80001921dc9e63a551d6996418fa5a4c190 else 0) else (if j = 127 then 0x80001856199d614559f396a4c8c65c4dd94 else 0))) else (if j < 135 then (if j < 134 then (if j = 132 then 0x803ffcee5d40617671b25763a95a509a15f else 0) else (if j = 134 then 0x800019d9d69318c69e30a3a4679e494b9cb else 0)) else (if j < 138 then (if j = 135 then 0x8000199dde8e57671e41a26477925e4b1c0 else 0) else (if j = 138 then 0x80001959de9859d6a220a024d7ce4d485d1 else 0)))))) else (if j < 201 then (if j < 168 then (if j < 165 then (if j < 143 then (if j = 142 then 0x8000199d576b69d6ae44a498b4eaa674e2e else 0) else (if j < 151 then (if j = 143 then 0x800019994a6028f75267a518d4c2b27023a else 0) else (if j = 151 then 0x80001a510f636877566da798848aa772e42 else 0))) else (if j < 166 then (if j = 165 then 0x80001c40fa5e5f17c290ac1a355aaa48e88 else 0) else (if j < 167 then (if j = 166 then 0x80001b85614363274aa0ae18b5a2c440293 else 0) else (if j = 167 then 0x800019897c652218624baa99a59eba4a274 else 0)))) else (if j < 186 then (if j < 172 then (if j = 168 then 0x800018f5d149a577ea6ead1835dad541e7d else 0) else (if j < 184 then (if j = 172 then 0x80399ffe6617a8b2bdfd56221a4dc3b3d68 else 0) else (if j = 184 then 0x803ffdea254f64e631475324093a449c575 else 0))) else (if j < 199 then (if j < 197 then (if j = 186 then 0x803ffc768c4825c5358d5863694235a6d4c else 0) else (if j = 197 then 0x800018617b74adc6d9fca119051ea97aa11 else 0)) else (if j < 200 then (if j = 199 then 0x800018598a696b67e204a119551aac77a18 else 0) else (if j = 200 then 0x800019313967ad572e34a51894a2bd75627 else 0))))) else (if j < 240 then (if j < 229 then (if j < 204 then (if j = 201 then 0x800019698a5ba7c7f231a3d8d516a572e2d else 0) else (if j < 205 then (if j = 204 then 0x800019c53355a7687272a55924a6ad6ee45 else 0) else (if j = 205 then 0x800019f165632667ba39a4d8e4fe9674a36 else 0))) else (if j < 231 then (if j = 229 then 0x8033865df543357851fe899bb4abff33228 else 0) else (if j < 232 then (if j = 231 then 0x803415b2063e7748e1e98c1b94bbff2fa2a else 0) else (if j = 232 then 0x8034360a0049763871d98a1c4493ff2ea34 else 0)))) else (if j < 246 then (if j < 243 then (if j = 240 then 0x803495758f4a3639a2208e1cc47bff2b634 else 0) else (if j < 244 then (if j = 243 then 0x80001b115d686117564daad9b5c2a84ba74 else 0) else (if j = 244 then 0x80001a7960672446ca66a75915e6ba47a83 else 0))) else (if j < 248 then (if j < 247 then (if j = 246 then 0x80001b25b535a5c6ba93af97b5f6cb3ea8a else 0) else (if j = 247 then 0x80001a85895a27067653a918361ac744e7d else 0)) else (if j < 249 then (if j = 248 then 0x800018a1c867a5978a2ca698862ac04be69 else 0) else (if j = 249 then 0x800019e9c95a63b70e49aa98661eb44a270 else 0))))))) else (if j < 469 then (if j < 375 then (if j < 329 then (if j < 262 then (if j < 252 then (if j = 250 then 0x80001b2d6b482477c265b018d5b2c64227c else 0) else (if j < 259 then (if j = 252 then 0x80001c14d766a3a7aa5aaada0586b54867d else 0) else (if j = 259 then 0x80001d09075ca4557a96a3985632825528c else 0))) else (if j < 264 then (if j = 262 then 0x80001ac1a542a936a656a816f666aa4ee78 else 0) else (if j < 265 then (if j = 264 then 0x80001ad5765d24a5aaa1a3d75666645ce8e else 0) else (if j = 265 then 0x8035e35e085f7977ea1289db447fff34e33 else 0)))) else (if j < 359 then (if j < 330 then (if j = 329 then 0x800b144e9a85091ffdb25fe0a86d72b6e10 else 0) else (if j < 357 then (if j = 330 then 0x8004336a8c86081ffe0259a1286d4fc2a17 else 0) else (if j = 357 then 0x800018f6989d5af8e4cc9f64c91dae37a5b else 0))) else (if j < 373 then (if j < 372 then (if j = 359 then 0x800017fa8d935fda0ca69aa478e5ab40661 else 0) else (if j = 372 then 0x8000194a7896608780f29fa39915a740a53 else 0)) else (if j < 374 then (if j = 373 then 0x800019c2569d9ad64586a2a2d951b63ba4f else 0) else (if j = 374 then 0x8000184e9d909eb8c4ef9c2478edac3f65b else 0))))) else (if j < 450 then (if j < 441 then (if j < 385 then (if j = 375 then 0x800019ee7a985ba60170a423691db23be4d else 0) else (if j < 386 then (if j = 385 then 0x80001b36965d9d86619fb8e94596314e1b4 else 0) else (if j = 386 then 0x80001a7e815f5d67699bb42935a23c4d5bf else 0))) else (if j < 442 then (if j = 441 then 0x800018f66b979ba8a1179f23d905b43ca5a else 0) else (if j < 449 then (if j = 442 then 0x800019426da0941769a7a123b93dbe37654 else 0) else (if j = 449 then 0x80001ae64a9dd582da7aab607975cd39e3f else 0)))) else (if j < 453 then (if j < 451 then (if j = 450 then 0x800019ca6298d6a675c2a4630915c03a24f else 0) else (if j < 452 then (if j = 451 then 0x80001a0e419e9564fe2fa5618965c83b249 else 0) else (if j = 452 then 0x80001a464495dce559afa562192db73f649 else 0))) else (if j < 455 then (if j < 454 then (if j = 453 then 0x80001a2e4f979c7429f9a3a17949bf41245 else 0) else (if j = 454 then 0x80001a726f9d1323e259a8620941cb38e45 else 0)) else (if j < 466 then (if j = 455 then 0x80001a8a569ece83aabcab604959dc38642 else 0) else (if j = 466 then 0x80001aa28c669d65f1c9b2e925ae374f5bd else 0)))))) else (if j < 641 then (if j < 589 then (if j < 514 then (if j < 470 then (if j = 469 then 0x80001aae9b6e9826d5b1b6e8f58a354e1be else 0) else (if j < 471 then (if j = 470 then 0x80001a529564993709dbb36925823b4e9c4 else 0) else (if j = 471 then 0x80001a62a8709816fda7b429c56a404b5c4 else 0))) else (if j < 519 then (if j = 514 then 0x8000176a505a6e14d6509365541f8b1826d else 0) else (if j < 574 then (if j = 519 then 0x800017f23d57ede4ae5893250447801ae6b else 0) else (if j = 574 then 0x803ff82b8c79cb96ca14aa0ee5d7a337a72 else 0)))) else (if j < 636 then (if j < 592 then (if j = 589 then 0x800016ea545f30059a0b94e523ff971626d else 0) else (if j < 598 then (if j = 592 then 0x800015fe6b5f78465d798f6423afa91d272 else 0) else (if j = 598 then 0x8000170a3e4d7265464d91a4c3f3ad13279 else 0))) else (if j < 638 then (if j < 637 then (if j = 636 then 0x8000189e349be6f4c9948b24394a9455557 else 0) else (if j = 637 then 0x8000191e1aa52414e5938c63c97e8f52959 else 0)) else (if j < 640 then (if j = 638 then 0x800018ba7490e895713784a5390e895a969 else 0) else (if j = 640 then 0x80001916259723e6257589e4392e8454d73 else 0))))) else (if j < 671 then (if j < 644 then (if j < 642 then (if j = 641 then 0x80001861f29b6545b1c78d23a9528f51168 else 0) else (if j < 643 then (if j = 642 then 0x800018e5eb9ee36525e1912389429050d5d else 0) else (if j = 643 then 0x800018f9cba361f59de490a329728c4d968 else 0))) else (if j < 645 then (if j = 644 then 0x8000195dc8a7e02511fd946309628a4e55f else 0) else (if j < 670 then (if j = 645 then 0x80001932399765450d888b24392a8359d5d else 0) else (if j = 670 then 0x803ffd7e1077e0d3bdb4d55d27299865de2 else 0)))) else (if j < 707 then (if j < 697 then (if j = 671 then 0x803ffc0a1e57ad24459dca5d87d15072df4 else 0) else (if j < 703 then (if j = 697 then 0x8039b11bff2c59d91324792a871d912d770 else 0) else (if j = 703 then 0x803e8006bc9895c8cb5577e9464da01ffdb else 0))) else (if j < 709 then (if j < 708 then (if j = 707 then 0x8000184625a5659479be8b240986905494e else 0) else (if j = 708 then 0x800018f1e3ab1f153df88ea319a27753d60 else 0)) else (if j < 745 then (if j = 709 then 0x80001811dca4a3153e0c8ee3697a8d5015e else 0) else (if j = 745 then 0x803f348563ab956707b87026f641902a3ff else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 32 oHint uHint (32+k)) 736 15 := by
  decide +kernel


theorem checked : Rows 32 33 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 (append_segment pass384 pass400)) (append_segment pass416 (append_segment pass432 pass448))) (append_segment (append_segment pass464 (append_segment pass480 pass496)) (append_segment pass512 (append_segment pass528 pass544)))) (append_segment (append_segment (append_segment pass560 (append_segment pass576 pass592)) (append_segment pass608 (append_segment pass624 pass640))) (append_segment (append_segment pass656 (append_segment pass672 pass688)) (append_segment pass704 (append_segment pass720 pass736))))))

end Row032

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
