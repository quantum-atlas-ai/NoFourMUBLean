import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row134

private def oHint (j : Nat) : Nat := (if j < 743 then (if j < 147 then (if j < 144 then (if j < 140 then (if j = 139 then 0x5f6ecdba0a6f934b10dfa0d9f37922ffdea else 0) else (if j < 141 then (if j = 140 then 0x5f308e3e1a71520aecc6a01c22fd14ffdf8 else 0) else (if j = 141 then 0x61ef9e4a0e6ed2ca50f39c5d132d0cffdf4 else 0))) else (if j < 145 then (if j = 144 then 0x5b2eeda9fd77d21b5cd4a91943211dffdf1 else 0) else (if j < 146 then (if j = 145 then 0x566e1dc9e17954fa94e8ae58f32103ffdfa else 0) else (if j = 146 then 0x5caf4e2dff77d1ea94e4a41be2e10cffdfd else 0)))) else (if j < 150 then (if j < 148 then (if j = 147 then 0x5c2e2dfde474540a74fea65b933500ffded else 0) else (if j < 149 then (if j = 148 then 0x5baede29fe715589d8f6a29bd334f7ffe02 else 0) else (if j = 149 then 0x582f8e59ea7a92ea74e0ab9c72a4f2ffdfe else 0))) else (if j < 741 then (if j = 150 then 0x57adfe25cc7b536a2513aa9bb2d4f5ffdfd else 0) else (if j < 742 then (if j = 741 then 0x5713677f668817f2568d6a27a3590383fff else 0) else (if j = 742 then 0x5f1217a335879831f2ca5ea843851a83fff else 0))))) else (if j < 756 then (if j < 753 then (if j < 744 then (if j = 743 then 0x5a51f787668d98521a7e65e813350787fff else 0) else (if j < 752 then (if j = 744 then 0x5a1267eb4d8557919ac96467436d1883fff else 0) else (if j = 752 then 0x5d5246e7618e59529e7863297360fe847ff else 0))) else (if j < 754 then (if j = 753 then 0x5cd1f6a385931a92fa2763a9a358f3873ff else 0) else (if j < 755 then (if j = 754 then 0x5f9195cf8b979993424263eb6330f0837ff else 0) else (if j = 755 then 0x65d076db4396d8226297596b03491184bff else 0)))) else (if j < 759 then (if j < 757 then (if j = 756 then 0x6410a637649599a286845e6c0330fb833ff else 0) else (if j < 758 then (if j = 757 then 0x5b51e6b77f9317c2aa6868ea0300f6853ff else 0) else (if j = 758 then 0x5c52378b488a55f21ecb6568c3351481fff else 0))) else (if j < 761 then (if j < 760 then (if j = 759 then 0x5f510727578dd72226b563aa83050184bff else 0) else (if j = 760 then 0x6510861f7997db2312325aab9364fb85fff else 0)) else (if j < 762 then (if j = 761 then 0x60d095fba69b9b5331f461ab8328ec877ff else 0) else (if j = 762 then 0x69cf754f999bd943e222572da32cfb853ff else 0))))))

private def uHint (j : Nat) : Nat := (if j < 313 then (if j < 264 then (if j < 186 then (if j < 180 then (if j < 172 then (if j < 166 then (if j = 165 then 0x80001da8ba5ca0c7368baed4b6b64d6ea42 else 0) else (if j = 166 then 0x80001d6ce35761971e82aad406c6596f24a else 0)) else (if j < 176 then (if j = 172 then 0x803fffad345862f31a8256ee89654d95dbb else 0) else (if j < 178 then (if j = 176 then 0x803cfffd51345d245aee68afa8a16485dbb else 0) else (if j = 178 then 0x803ffe0d8e3f1df582ae66ef091953891b3 else 0)))) else (if j < 182 then (if j < 181 then (if j = 180 then 0x803ffe9599385c54f6d76370a8ad68811cd else 0) else (if j = 181 then 0x803ffdb59630a0b6768c636f7939727ddc0 else 0)) else (if j < 184 then (if j = 182 then 0x803ffef90f4222b52eac6c30e91141815b3 else 0) else (if j < 185 then (if j = 184 then 0x803ffca14a53e2f5fe8a6831f8a16274ddf else 0) else (if j = 185 then 0x803ffe116d4623e5625c692ef95148815c7 else 0))))) else (if j < 244 then (if j < 202 then (if j < 195 then (if j = 186 then 0x803ffc213c68e195a2936bb0a8ad3b861c6 else 0) else (if j = 195 then 0x803ff39ecac156aa055b7f67d3817f7db32 else 0)) else (if j < 242 then (if j = 202 then 0x803ff3d6a6e24ebaed358268834d857ab2f else 0) else (if j < 243 then (if j = 242 then 0x80001f0c7b60e215aeadaf1566865b6b63f else 0) else (if j = 243 then 0x80001cb12862a1472244abd486ea4a73635 else 0)))) else (if j < 252 then (if j < 247 then (if j = 244 then 0x80001c74f06b22e6a66ea955a69e576ea46 else 0) else (if j < 250 then (if j = 247 then 0x80001ca10b64a3f6d645a7d486ca5d71e40 else 0) else (if j = 250 then 0x80001d490652a2e7d638ab12c6fe5475a3c else 0))) else (if j < 254 then (if j = 252 then 0x80001de88c5ea4975a5bae9416ae567063e else 0) else (if j < 259 then (if j = 254 then 0x80001fc41456a436aaacaf543686646b248 else 0) else (if j = 259 then 0x80001ee4cb5823c54e88a79476726e72642 else 0)))))) else (if j < 285 then (if j < 279 then (if j < 268 then (if j < 266 then (if j = 264 then 0x80001c8dd33de685ba38a212c65e7e79650 else 0) else (if j = 266 then 0x803ff56af7a998c9c50a786883a96d7c353 else 0)) else (if j < 269 then (if j = 268 then 0x803ff4a6cbc892ea851a7c6a13415f7ff42 else 0) else (if j < 277 then (if j = 269 then 0x803ff5cea5b4538ac52d7ee9639d5f79346 else 0) else (if j = 277 then 0x8000162dbe97549842fb735e88f9f0aad75 else 0)))) else (if j < 282 then (if j < 280 then (if j = 279 then 0x8000154db5a52386429b7460193dd8a9563 else 0) else (if j = 280 then 0x80001501cda79e57d27d73a05955dba9957 else 0)) else (if j < 283 then (if j = 282 then 0x8000162d9b9861d58af7751e98fde5a917e else 0) else (if j < 284 then (if j = 283 then 0x80001699d88fe0563aad771ef901eaa6175 else 0) else (if j = 284 then 0x80001579bea62a45e23474e0b951d8a615d else 0))))) else (if j < 290 then (if j < 287 then (if j < 286 then (if j = 285 then 0x800016a1ca9eea84ee34749fb925e4a3978 else 0) else (if j = 286 then 0x803ff30abef1109b84d27fe8e305727ff41 else 0)) else (if j < 288 then (if j = 287 then 0x803ff44663d4110bb1408329e32d5680b34 else 0) else (if j < 289 then (if j = 288 then 0x803ff396bfd6564aece38027535d7a7bb4d else 0) else (if j = 289 then 0x803ff4aa8bf28c3bcccc82e8833d7978344 else 0)))) else (if j < 309 then (if j < 291 then (if j = 290 then 0x803ff5f689c850cba8e37eeab345447d352 else 0) else (if j < 292 then (if j = 291 then 0x800016e9a592e3a64e8874dec90defa517c else 0) else (if j = 292 then 0x803bfffd8a6d15d88142eb1e593990345b9 else 0))) else (if j < 310 then (if j = 309 then 0x800014f5e59a1db81e9376a02911e2aa554 else 0) else (if j < 312 then (if j = 310 then 0x8000159a029aa5c71a107760f941dca5153 else 0) else (if j = 312 then 0x8000154dd9a62797160272a13959d8a8951 else 0))))))) else (if j < 615 then (if j < 518 then (if j < 483 then (if j < 318 then (if j < 315 then (if j = 313 then 0x8007c4867b91241f940170dfe8a201aa568 else 0) else (if j = 315 then 0x800c0452928c614ffc1e73606885ffa4577 else 0)) else (if j < 481 then (if j = 318 then 0x80026422749568ce98017021193a06a8137 else 0) else (if j < 482 then (if j = 481 then 0x8036e59d3ea01926a3a36c56c611ef5cbff else 0) else (if j = 482 then 0x8036b619048e5c476ba36dd66631e45d7ff else 0)))) else (if j < 485 then (if j < 484 then (if j = 483 then 0x8036a57579749cb7db9b6f14f665fd58fff else 0) else (if j = 484 then 0x803665cd42805a4813a86f55a659f458bff else 0)) else (if j < 511 then (if j = 485 then 0x8036d4ed37925b978bae70568615ea5abff else 0) else (if j < 516 then (if j = 511 then 0x800017c98c951ce6a6b48d17a905fa4dede else 0) else (if j = 516 then 0x8000180d7388a075d2eb8c57b8c5fd4d6f0 else 0))))) else (if j < 594 then (if j < 586 then (if j < 584 then (if j = 518 then 0x800018318f93a43586738f184932014d6bc else 0) else (if j = 584 then 0x800015c17eafce8d12238ad7591dfb4cae5 else 0)) else (if j < 591 then (if j = 586 then 0x80001751749adb38da618dd83909fb4a6dc else 0) else (if j < 592 then (if j = 591 then 0x800017fd6e95e38706418f58d9360249abf else 0) else (if j = 592 then 0x800016b937a7968896ec849718ddf84ff0b else 0)))) else (if j < 610 then (if j < 608 then (if j = 594 then 0x80001731309796f7476386d6b88df84d729 else 0) else (if j < 609 then (if j = 608 then 0x800019021f815e2845a9a06009798076dc2 else 0) else (if j = 609 then 0x800019d6017620886d8fa52059497e781b2 else 0))) else (if j < 611 then (if j = 610 then 0x800019064e8c98d799ca9fdeb99186739d7 else 0) else (if j < 612 then (if j = 611 then 0x800019763d7e9b5819b0a25fa95986769c1 else 0) else (if j = 612 then 0x800018de22939818e19d9ede19857d791dd else 0)))))) else (if j < 644 then (if j < 639 then (if j < 636 then (if j < 616 then (if j = 615 then 0x80001a22658a18b7019da41f39597e721d8 else 0) else (if j = 616 then 0x800019f62a841db81d65a3e059516e771c8 else 0)) else (if j < 637 then (if j = 636 then 0x800018d27f7c2306659285a508f5877fdd9 else 0) else (if j < 638 then (if j = 637 then 0x8000194667869ff6dd778724a945937d1c3 else 0) else (if j = 638 then 0x8000192e9a6fa737391d81e358e5b4815d5 else 0)))) else (if j < 641 then (if j < 640 then (if j = 639 then 0x8000189a7e6b28777949802318c5b2879d0 else 0) else (if j = 640 then 0x8000198a5778a2582d3683231929c3829ae else 0)) else (if j < 642 then (if j = 641 then 0x80001896427de2b79d8d8323b911a5851bb else 0) else (if j < 643 then (if j = 642 then 0x8000192a527e9e5689e188e5f9017e7edc6 else 0) else (if j = 643 then 0x800019362a865e479da486e44949a180dac else 0))))) else (if j < 651 then (if j < 646 then (if j < 645 then (if j = 644 then 0x8000199e4587da2675f68c2689397a7a9b7 else 0) else (if j = 645 then 0x800019a2807520c67d9a86a578dd8e7f1d2 else 0)) else (if j < 649 then (if j = 646 then 0x8000178935abe848659c96d939c9d5412c0 else 0) else (if j < 650 then (if j = 649 then 0x800015f1a3a1a01be9608d986939e94decf else 0) else (if j = 650 then 0x8000174546a8651945a5955949a1dc426c5 else 0)))) else (if j < 707 then (if j < 654 then (if j = 651 then 0x800017e13fa9e4d7d1de975939f9da406b2 else 0) else (if j < 657 then (if j = 654 then 0x800016d96aa9a27a059192d869b5de46ac4 else 0) else (if j = 657 then 0x800016c55bafd91bc5ad9298a995e4456c6 else 0))) else (if j < 708 then (if j = 707 then 0x8000185a7a895fd5f5cf86a6591d707c5d9 else 0) else (if j < 751 then (if j = 708 then 0x800019264c905906bdea8866a959827a5b5 else 0) else (if j = 751 then 0x80322d84017eb00596386998a9775562d89 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 134 oHint uHint (134+k)) 640 9 := by
  decide +kernel


theorem checked : Rows 134 135 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304))))) (append_segment (append_segment (append_segment (append_segment pass320 pass336) (append_segment pass352 (append_segment pass368 pass384))) (append_segment (append_segment pass400 pass416) (append_segment pass432 (append_segment pass448 pass464)))) (append_segment (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))) (append_segment (append_segment pass560 (append_segment pass576 pass592)) (append_segment pass608 (append_segment pass624 pass640))))))

end Row134

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
