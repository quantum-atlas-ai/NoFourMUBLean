import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row143

private def oHint (j : Nat) : Nat := (if j < 164 then (if j < 158 then (if j < 155 then (if j < 153 then (if j = 152 then 0xaddd19b6219f229b3001a509464e26af67e else 0) else (if j = 153 then 0xb31d79da23a7a12adc01a707262224b7e85 else 0)) else (if j < 156 then (if j = 155 then 0xb25c1a09f6b1e4c9d801a806766e37b0686 else 0) else (if j < 157 then (if j = 156 then 0xbb59f9c1b0cb67790001b500c6be70a5e8f else 0) else (if j = 157 then 0xb5dcb975eeb4643a8801af85164247ab28d else 0)))) else (if j < 161 then (if j < 159 then (if j = 158 then 0xb59d09fa05a9e2aab401aac655f229b6e8f else 0) else (if j < 160 then (if j = 159 then 0xb25d59821a9be1cbe401abc7461e31af284 else 0) else (if j = 160 then 0xb21e696e28a0a09bc001a787862a2cb3e80 else 0))) else (if j < 162 then (if j = 161 then 0xb01d49c9f9ad24da5001a747c6763bab67f else 0) else (if j < 163 then (if j = 162 then 0xb8dd59c5f8b5e31a4401ae84261e3bb528f else 0) else (if j = 163 then 0xbd1bda55c6bee5396c01b182361649b5a98 else 0))))) else (if j < 767 then (if j < 519 then (if j < 514 then (if j = 164 then 0xb45a59f9c6c0a848e401aa83c70a6aa4a7d else 0) else (if j < 515 then (if j = 514 then 0xc35898936e3115a6b2ad54ea52b620ffd4d else 0) else (if j = 515 then 0xc41a693b62259cf5b288546b132219ffd31 else 0))) else (if j < 598 then (if j = 519 then 0xc1d948af7d251a567a8a532912d22effd56 else 0) else (if j < 766 then (if j = 598 then 0xc31a18c75f2657c70ea055a8f32621ffd43 else 0) else (if j = 766 then 0x748a36c3ff298c3b3a26d55f2238c96a3eb else 0)))) else (if j < 780 then (if j < 778 then (if j = 767 then 0x8007f723ff234e8c41c0e51f120092757c7 else 0) else (if j < 779 then (if j = 778 then 0x778886ffff2e0b0b1e1dde5f9230bd62bea else 0) else (if j = 779 then 0x848976bbff2b0cac15e6df9e81ccb27afbc else 0))) else (if j < 781 then (if j = 780 then 0x87c6170bff2d8b2c01e2f21f41b8966c3c1 else 0) else (if j < 782 then (if j = 781 then 0x7e096763ff310cca8602dadd51ecd5707de else 0) else (if j = 782 then 0x8f47577bff2f0d1b79c3ef1cc170b17b3b0 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 435 then (if j < 274 then (if j < 207 then (if j < 175 then (if j < 171 then (if j < 170 then (if j = 169 then 0x80093f49ca006785867f981906225f6d66c else 0) else (if j = 170 then 0x800fdf79cf0068559a5c9059a6be4b7464d else 0)) else (if j < 173 then (if j = 171 then 0x80001efdbf00e815ee77a05625ce726b287 else 0) else (if j < 174 then (if j = 173 then 0x80001d81971de6666a88a197a59a6f6768f else 0) else (if j = 174 then 0x80001ee59417e844c6959fd825428265296 else 0)))) else (if j < 179 then (if j < 176 then (if j = 175 then 0x80001ebd871267859a99a498056a7065a8c else 0) else (if j = 176 then 0x80001d2d8130e525b6aaa19985526d6528f else 0)) else (if j < 182 then (if j = 179 then 0x80001d5dae23a7f61a5e9dd705be786a689 else 0) else (if j < 183 then (if j = 182 then 0x80001c096440e7267a7fa118b56e7565293 else 0) else (if j = 183 then 0x80001c8d5e3e26765685a399156e6b65a8a else 0))))) else (if j < 212 then (if j < 209 then (if j < 208 then (if j = 207 then 0x803ff48a9bbf9c68e54e7e9c63b65662b7e else 0) else (if j = 208 then 0x803ff50ed5aa1f87fd51755ce3ce496ab85 else 0)) else (if j < 210 then (if j = 209 then 0x803ff496a2d4d6f9512a7f5d53865460b7d else 0) else (if j < 211 then (if j = 210 then 0x803ff506d7bddaf8692e76ddf3964867f86 else 0) else (if j = 211 then 0x803ff4ce76c25baa1d167c5dc3562769b9a else 0)))) else (if j < 214 then (if j < 213 then (if j = 212 then 0x803ff596d4a99f38d101729dc3a62c6c7a1 else 0) else (if j = 213 then 0x803ff556bdd0955994f878df13563566b90 else 0)) else (if j < 264 then (if j = 214 then 0x803ff65ea5b458f9611376dea3ae2f64f97 else 0) else (if j < 270 then (if j = 264 then 0x803c4ffd10759b338e7f48e6e89965b5204 else 0) else (if j = 270 then 0x80357ffd9f711d76712cd2dff8357e4e5e5 else 0)))))) else (if j < 351 then (if j < 283 then (if j < 277 then (if j < 275 then (if j = 274 then 0x803716e63a63c01e4ad8966103a0fea8323 else 0) else (if j = 275 then 0x803305be326fc01ed6dc921f845d369f6ff else 0)) else (if j < 278 then (if j = 277 then 0x8034375a3c66001e36b790a0a4612a9e706 else 0) else (if j < 280 then (if j = 278 then 0x803c25f63c50001f4b1f9ee142c4b1afb68 else 0) else (if j = 280 then 0x8034d6761c70001e8ed194a053e51c9eb28 else 0)))) else (if j < 309 then (if j < 292 then (if j = 283 then 0x803ed8226f38801e0f0ba062a2b489b0f7a else 0) else (if j = 292 then 0x803ff66279bf1b49dccf819e43d63862765 else 0)) else (if j < 311 then (if j = 309 then 0x8036863e455b801ea703975ff3f102a1b2f else 0) else (if j < 337 then (if j = 311 then 0x803f68be0f60401f66549a20f298c0afb7a else 0) else (if j = 337 then 0x80001535e7a362d7663c5c5f67a5c1c7dce else 0))))) else (if j < 420 then (if j < 354 then (if j < 353 then (if j = 351 then 0x800fb4d2629120cffc16691f07adffab1d4 else 0) else (if j = 353 then 0x800be47e569226bf5001669f87ea02ae9bc else 0)) else (if j < 355 then (if j = 354 then 0x800d74d25e8fa80eac01675fb7e603ac5c0 else 0) else (if j < 397 then (if j = 355 then 0x8009c4f244942b6dd4016560683a02ad5a8 else 0) else (if j = 397 then 0x8000147abd1fac2a6e4c43e833ca60a128d else 0)))) else (if j < 431 then (if j < 428 then (if j = 420 then 0x80001aaa30ae976489db89e3d9b65b6c514 else 0) else (if j = 428 then 0x803955f1649498b62fba6413d6d6823f7ff else 0)) else (if j < 433 then (if j = 431 then 0x8038f5bd18959af6ffb8699476b666413ff else 0) else (if j < 434 then (if j = 433 then 0x803925bd3c855ae7afaa6a53a702713d3ff else 0) else (if j = 434 then 0x80386694ff94da86d3b065d486c264447ff else 0))))))) else (if j < 654 then (if j < 587 then (if j < 510 then (if j < 437 then (if j < 436 then (if j = 435 then 0x8038462cd68fdc57b7b26bd4c6ba54433ff else 0) else (if j = 436 then 0x8039060127a9d6d5f3c764d4e68a6f42bff else 0)) else (if j < 438 then (if j = 437 then 0x8038357930a016b6ffc969d4b6866c407ff else 0) else (if j < 439 then (if j = 438 then 0x80386634ddae97c65bc96715965e59463ff else 0) else (if j = 439 then 0x803985c906a218a6f7b96914c6ae63407ff else 0)))) else (if j < 577 then (if j < 575 then (if j = 510 then 0x803ff581748a2797f28a6bdd596a991c313 else 0) else (if j = 575 then 0x800017b5858aa3b4d2f67dd5e8a24c49717 else 0)) else (if j < 582 then (if j = 577 then 0x800017e16a8460d57f217e95f8864d46b23 else 0) else (if j < 583 then (if j = 582 then 0x80001805528ada7607577f15c8824145f33 else 0) else (if j = 583 then 0x800017bd7a8d5985b35c7d95489a4a46f2d else 0))))) else (if j < 648 then (if j < 619 then (if j < 588 then (if j = 587 then 0x800bb4d5e5a7904ffd4079d9786a3a5daaf else 0) else (if j = 588 then 0x8004641610a05b3ffcb57818488e5053ed8 else 0)) else (if j < 621 then (if j = 619 then 0x800019ae73705fe79d8497e2d7fd88869c9 else 0) else (if j < 627 then (if j = 621 then 0x80001a0a52859df7cd479a60f8457d839e6 else 0) else (if j = 627 then 0x80001976339419990145981f58798085df8 else 0)))) else (if j < 651 then (if j < 650 then (if j = 648 then 0x8000176d6b895e0573597c54e88a5843f3c else 0) else (if j = 650 then 0x800017a1328fdde603487d95a8aa4f42331 else 0)) else (if j < 652 then (if j = 651 then 0x8000175143951a75d3777b54b8ae4a43b46 else 0) else (if j < 653 then (if j = 652 then 0x800016e93d8e9815dbd67813685a5541b7c else 0) else (if j = 653 then 0x800017a13890d0f6bbdc7bd44862504235c else 0)))))) else (if j < 765 then (if j < 719 then (if j < 657 then (if j < 656 then (if j = 654 then 0x800017556396dc55c7367cd558de4d44b22 else 0) else (if j = 656 then 0x80017725409b0c470fff79d3c8765843b57 else 0)) else (if j < 710 then (if j = 657 then 0x8000177d289d4da7b3b97d54f8aa4e42336 else 0) else (if j < 714 then (if j = 710 then 0x803ff888eca0de59423d725b27f613e8cd7 else 0) else (if j = 714 then 0x8036cc08019535b55df8545bf99f8364d6b else 0)))) else (if j < 762 then (if j < 723 then (if j = 719 then 0x803917a001df70857a31581daae3845a124 else 0) else (if j = 723 then 0x8031aae801afaee5e223615e198b1866983 else 0)) else (if j < 763 then (if j = 762 then 0x800019420099d5daad40b4d819d1a163e03 else 0) else (if j < 764 then (if j = 763 then 0x803ffabbc2086358a515bd14375158762d1 else 0) else (if j = 764 then 0x80353b8b710061d8557ea69697b9ab77a8c else 0))))) else (if j < 772 then (if j < 769 then (if j < 768 then (if j = 765 then 0x80306bfb4b006477a1889dd8f7c5b779e6a else 0) else (if j = 768 then 0x803ff8273e442109f121c25606d14d76ace else 0)) else (if j < 770 then (if j = 769 then 0x803ff9a745245f198576bd5367517a752c3 else 0) else (if j < 771 then (if j = 770 then 0x803ff83afa4a5c9a9966c314c6b573752c7 else 0) else (if j = 771 then 0x803ff6a2fd4f224a5d67c896769556786ac else 0)))) else (if j < 775 then (if j < 773 then (if j = 772 then 0x803ff963a2012239c96ec515273561716b6 else 0) else (if j < 774 then (if j = 773 then 0x803ff82f4136dd4ae54fc79566a968732c3 else 0) else (if j = 774 then 0x803ff642ed5f5f3b4546ca1706495975eba else 0))) else (if j < 776 then (if j = 775 then 0x803ff8b35331a498dd3fc39506f1557d6aa else 0) else (if j < 777 then (if j = 776 then 0x803ff9fb671cde0a054cc35376f978782b8 else 0) else (if j = 777 then 0x803ffae7a910225928f1c0d3f729637baae else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 143 oHint uHint (143+k)) 624 16 := by
  decide +kernel


theorem checked : Rows 143 144 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304))))) (append_segment (append_segment (append_segment (append_segment pass320 pass336) (append_segment pass352 (append_segment pass368 pass384))) (append_segment (append_segment pass400 pass416) (append_segment pass432 (append_segment pass448 pass464)))) (append_segment (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))) (append_segment (append_segment pass560 pass576) (append_segment pass592 (append_segment pass608 pass624))))))

end Row143

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
