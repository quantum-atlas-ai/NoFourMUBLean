import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row170

private def oHint (j : Nat) : Nat := (if j < 681 then (if j < 673 then (if j < 424 then (if j < 329 then (if j = 315 then 0x6359b83a187e0a4e71afffd531aa6748aa7 else 0) else (if j < 423 then (if j = 329 then 0x6a58a89e377557debcabffd7513a8249682 else 0) else (if j = 423 then 0xc318a76bff473263311557f754a74f4a988 else 0))) else (if j < 443 then (if j < 425 then (if j = 424 then 0xc398970fff48b1d3053a55f754e36249174 else 0) else (if j = 425 then 0xc519d76bff45b0739d1f4f7465af5c48195 else 0)) else (if j < 672 then (if j = 443 then 0xcc5c9ffdf453ab1568ab9ee234df9f79cab else 0) else (if j = 672 then 0x4f2edffcc15d197b1181fa14618dd4bfd92 else 0)))) else (if j < 677 then (if j < 675 then (if j < 674 then (if j = 673 then 0x562b8e50de6d9a4a8da1ffd5b17de0a51c9 else 0) else (if j = 674 then 0x4ded5f3cf365586aad88ffd3e155deb3db7 else 0)) else (if j < 676 then (if j = 675 then 0x4bacefacaf65da2af182ffd56109c4b89b9 else 0) else (if j = 676 then 0x4e2d8ffcdf5559aac591f1d6519de1bdd8b else 0))) else (if j < 679 then (if j < 678 then (if j = 677 then 0x536bff10f45d19aa7daaffd6015df1a8dac else 0) else (if j = 678 then 0x59aa4ec4b2699c7a2db6ffd8f119f19bdc0 else 0)) else (if j < 680 then (if j = 679 then 0x512c0fd8a05b9bcab9a3ffd7a101ddae5a5 else 0) else (if j = 680 then 0x576a6f44e6545bba35c0ffd8c11dfd9e9ab else 0))))) else (if j < 713 then (if j < 684 then (if j < 682 then (if j = 681 then 0x52aa2eaced645ada45a8ffd7811de7a1dca else 0) else (if j < 683 then (if j = 682 then 0x48ec1ffcc75ada2ac58dfb56e0f1cdb91ad else 0) else (if j = 683 then 0x4cab6f35095a190a8d9fffd63105e9ad9b3 else 0))) else (if j < 686 then (if j < 685 then (if j = 684 then 0x5be99ffc9953df19ddc2fa9c00ea0498da8 else 0) else (if j = 685 then 0x4e6b3ffcc74f1b6ab5acff1880d1e4ae59f else 0)) else (if j < 687 then (if j = 686 then 0x4c693f00eb5edb3a6d9dffd8a0b1d8a61d0 else 0) else (if j = 687 then 0x45ab3ffce651d97ad996fdd80079d8b85a8 else 0)))) else (if j < 717 then (if j < 715 then (if j < 714 then (if j = 713 then 0x58688f08f2571d29bdbfffda80ddff949c4 else 0) else (if j = 714 then 0x5fe80ffcb44be17965bff59d90fa12909b1 else 0)) else (if j < 716 then (if j = 715 then 0x51e91ef9114c1b1a81beffd9c0bdf9a05b1 else 0) else (if j = 716 then 0x52291f84d24f9d0a65b7ffd9e0b1f0a21b3 else 0))) else (if j < 719 then (if j < 718 then (if j = 717 then 0x51a7fefcec565d5a39a9ffdae091e99b9cc else 0) else (if j = 718 then 0x56285f98f93f9e2a41c0ffdb90a1ff989b2 else 0)) else (if j < 723 then (if j = 719 then 0x53274d05206659daa5ccffdb4085fd975c8 else 0) else (if j = 723 then 0x57272efd014a1faa19a7ffdcb06dff925c6 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 495 then (if j < 220 then (if j < 207 then (if j < 200 then (if j < 198 then (if j < 197 then (if j = 196 then 0x800dc90da777e3777a10ff5b90067d58a5d else 0) else (if j = 197 then 0x800ea8a5a47826b6fa18fd5bb0068457662 else 0)) else (if j < 199 then (if j = 198 then 0x800d78b5ca7465d74df6ffdab0368156265 else 0) else (if j = 199 then 0x800e6881b1702577a620fb5c50068657260 else 0))) else (if j < 204 then (if j < 201 then (if j = 200 then 0x800ff8e18870e6874636f95c70068958e5b else 0) else (if j = 201 then 0x800e5911bf66a4079a31fd1bc0068456e62 else 0)) else (if j < 205 then (if j = 204 then 0x800fe9098b6723a8264af5dda006845a654 else 0) else (if j < 206 then (if j = 205 then 0x800e996d9d6fe2f7aa22ff1b90067e5965a else 0) else (if j = 206 then 0x800bd9157175669805fcffd970628159e5e else 0))))) else (if j < 212 then (if j < 209 then (if j < 208 then (if j = 207 then 0x800f7a3dfd656136b222e2a980064b4ae60 else 0) else (if j = 208 then 0x80106a55f96562266e20e4a8f0064b4ae60 else 0)) else (if j < 210 then (if j = 209 then 0x80102a860e6d9f068a0ae4e98006424be5c else 0) else (if j < 211 then (if j = 210 then 0x8010eaa2096e1ff64606e6e90006424ba5c else 0) else (if j = 211 then 0x80103ad5e067e1a6be03e5a8e0064c4a65e else 0)))) else (if j < 216 then (if j < 215 then (if j = 212 then 0x80111ac5f36961a685fce8688006494a65c else 0) else (if j = 215 then 0x800ba7a66f54a56975a3e7e590066a741c5 else 0)) else (if j < 217 then (if j = 216 then 0x800aa7564c56a579a9c5e72580067273dc5 else 0) else (if j < 218 then (if j = 217 then 0x800ca77e474e26b9e5bfe426200675749c2 else 0) else (if j = 218 then 0x800927e63f5224d9b1c9e865600674745bd else 0)))))) else (if j < 265 then (if j < 225 then (if j < 223 then (if j < 222 then (if j = 220 then 0x800c07b69655e569098de9a5c0066871dc8 else 0) else (if j = 222 then 0x800eb732784a27e9b5a9e2e6d00675729c3 else 0)) else (if j < 224 then (if j = 223 then 0x800da7aa68466699d5b8e56650066f755bb else 0) else (if j = 224 then 0x800af7d6614da449b5c4e9a570066c755bc else 0))) else (if j < 228 then (if j < 226 then (if j = 225 then 0x8008273e6f3e27ca39c2e6e600067b785a4 else 0) else (if j = 226 then 0x800c8772a04ba6796596e8a6000669745bd else 0)) else (if j < 238 then (if j = 228 then 0x800c079e7a4ca63969b0e726300673725be else 0) else (if j < 241 then (if j = 238 then 0x80001973376159763dc384b814ddd29111e else 0) else (if j = 241 then 0x80001706c73de3791a03adf302ee028893b else 0))))) else (if j < 378 then (if j < 301 then (if j < 293 then (if j = 265 then 0x8001837753502fa94145cb779006237c145 else 0) else (if j = 293 then 0x800819f98a78b4136605ce6c20069449e48 else 0)) else (if j < 347 then (if j = 301 then 0x8009a929c979f45349f4c4edf0069a4da3b else 0) else (if j < 360 then (if j = 347 then 0x802c9a56936616690d89f32730062358631 else 0) else (if j = 360 then 0x80108775d28d20e83201d821c0069164a58 else 0)))) else (if j < 410 then (if j < 409 then (if j = 378 then 0x800ca6856597e647e63fde5cb006a46427e else 0) else (if j = 409 then 0x8032887db9619d8cf182a92f000613ab9a6 else 0)) else (if j < 487 then (if j = 410 then 0x8032e8adcb5f5d9d1961a5af900616ab1ac else 0) else (if j < 490 then (if j = 487 then 0x800015c22adc135775ebca20c50db453a7b else 0) else (if j = 490 then 0x8000156216c6967881f8c722e461bc58a75 else 0))))))) else (if j < 549 then (if j < 533 then (if j < 528 then (if j < 499 then (if j < 496 then (if j = 495 then 0x800014be38c119b74a2dca22a44db856a7d else 0) else (if j = 496 then 0x800014ea2ccb1457ae43ca62c435ba54287 else 0)) else (if j < 527 then (if j = 499 then 0x8000157dd8b79688fe49c8247375c759e81 else 0) else (if j = 527 then 0x800964c70c8e6248ad46ae3bc006a456186 else 0))) else (if j < 530 then (if j < 529 then (if j = 528 then 0x8009f4ef028ca2687958ac7c3006a456586 else 0) else (if j = 529 then 0x800aa4e31193a3c8252facbc7006a853987 else 0)) else (if j < 531 then (if j = 530 then 0x8008440b0294a3e82d6badfc8006aa5497c else 0) else (if j < 532 then (if j = 531 then 0x800674c3b0835ec8ad00ffdb3246b84adc9 else 0) else (if j = 532 then 0x8003f4ef4188e2681539ffda026ebc4b5cd else 0))))) else (if j < 541 then (if j < 538 then (if j < 537 then (if j = 533 then 0x800183bb8780e0792d39ffdb224ec64cdb1 else 0) else (if j = 537 then 0x8008cd1935855db5962effcee53e6b45a3d else 0)) else (if j < 539 then (if j = 538 then 0x80057cb11f7e21759242ffcea51e7c41e47 else 0) else (if j < 540 then (if j = 539 then 0x8006fcc11f8960c59e19ffcfc5167842a37 else 0) else (if j = 540 then 0x8006ac99548a5fd53612ffcfc4fe7644e35 else 0)))) else (if j < 544 then (if j < 542 then (if j = 541 then 0x80039c60e882e3061640ffcf84f6853da49 else 0) else (if j = 542 then 0x80029bed2688a4456e1effcfd4c6903fa3e else 0)) else (if j < 546 then (if j = 544 then 0x800014d710842538c529e097c4e2b0571af else 0) else (if j < 547 then (if j = 546 then 0x800576473c87e0883502ffd9c26ab34a9de else 0) else (if j = 547 then 0x8006369eec8ba027556affd8f28ea54c1ec else 0)))))) else (if j < 671 then (if j < 599 then (if j < 551 then (if j < 550 then (if j = 549 then 0x8002a55aed9622774d6dffd8e2beaf4addc else 0) else (if j = 550 then 0x8002c5730b89def83179ffd9a28aae4d1d4 else 0)) else (if j < 556 then (if j = 551 then 0x8007f79ef188daf7ad6cffd91286994c5f7 else 0) else (if j = 556 then 0x8000fbdd048025260233ffcf14da943ce4b else 0))) else (if j < 605 then (if j < 602 then (if j = 599 then 0x800a35cee48f6098555bb03af0069d56194 else 0) else (if j = 602 then 0x800a054ae793a0c7ed7eaf3bb0069d5558e else 0)) else (if j < 606 then (if j = 605 then 0x8008851ed598a487556eaf3be006a952d89 else 0) else (if j < 670 then (if j = 606 then 0x800875d2bd99a307616bb1bb0006a352994 else 0) else (if j = 670 then 0x8035bb629d899dc1be17ffc607ade05ae66 else 0))))) else (if j < 753 then (if j < 742 then (if j < 741 then (if j = 671 then 0x8038ea36c261ebe295c5ea801ae1a961e67 else 0) else (if j = 741 then 0x803e370d46aa7ff3298268a74467c066973 else 0)) else (if j < 743 then (if j = 742 then 0x803f67411097bff39dd86ae80403ea60164 else 0) else (if j < 744 then (if j = 743 then 0x803df7a956abfff40d0c65e8b433bf6497d else 0) else (if j = 744 then 0x803e9809249dbff182005926c55fc36b963 else 0)))) else (if j < 761 then (if j < 760 then (if j = 753 then 0x803ec5fdbaa6bff6cc7b7e68d2bfdb5998a else 0) else (if j = 760 then 0x803f0501ee8fbec8a47f90e92197ff4f987 else 0)) else (if j < 767 then (if j = 761 then 0x803f454e18a3fff7c4178928c1ffe955990 else 0) else (if j < 780 then (if j = 767 then 0x8038a55988917e66316cbee30007dd4c1bd else 0) else (if j = 780 then 0x803735996394fd5511cab6e62007be519b5 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 170 oHint uHint (170+k)) 608 5 := by
  decide +kernel


theorem checked : Rows 170 171 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288))))) (append_segment (append_segment (append_segment (append_segment pass304 pass320) (append_segment pass336 (append_segment pass352 pass368))) (append_segment (append_segment pass384 pass400) (append_segment pass416 (append_segment pass432 pass448)))) (append_segment (append_segment (append_segment pass464 pass480) (append_segment pass496 (append_segment pass512 pass528))) (append_segment (append_segment pass544 pass560) (append_segment pass576 (append_segment pass592 pass608))))))

end Row170

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
