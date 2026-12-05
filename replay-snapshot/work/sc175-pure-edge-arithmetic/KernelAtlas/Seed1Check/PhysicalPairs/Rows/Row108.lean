import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row108

private def oHint (j : Nat) : Nat := (if j < 423 then (if j < 236 then (if j < 232 then (if j < 230 then (if j = 229 then 0x29a5b482b97c7ff2c18b1a621c22042ff9a else 0) else (if j < 231 then (if j = 230 then 0x2529036ad77dbff2fd9d18a48af9f526bf8 else 0) else (if j = 231 then 0x2a266392cf81fff315841ba41b7dfc2afba else 0))) else (if j < 234 then (if j < 233 then (if j = 232 then 0x25e643970380fff27d7a12a23b8e172ffc7 else 0) else (if j = 233 then 0x23e77396b97ffff2e1b01ca16b8df92c7db else 0)) else (if j < 235 then (if j = 234 then 0x2be4132e7a8d3ff379ac28e14c29ee2c392 else 0) else (if j = 235 then 0x25260366d1887ff2c1891b1f2bf61331fba else 0)))) else (if j < 239 then (if j < 237 then (if j = 236 then 0x29e4424a6e95bff3b1bf2f1f0c1dec2cfa2 else 0) else (if j < 238 then (if j = 237 then 0x2da253868491bff3318b27de3cde0833b60 else 0) else (if j = 238 then 0x172463b66f84f8c1c299139fcd11dc243ff else 0))) else (if j < 241 then (if j < 240 then (if j = 239 then 0x27e80232ac85fee3add927634a81e028fff else 0) else (if j = 240 then 0x2a28b22adb867e13a9b823646a25ec2abff else 0)) else (if j < 265 then (if j = 241 then 0x2ca712c2736d35948ead2a237a35c3333ff else 0) else (if j = 265 then 0x286770d6a18ebc046a1623627aa5dc2f7ff else 0))))) else (if j < 433 then (if j < 426 then (if j < 424 then (if j = 423 then 0x496488dac500608ada5377ee890c7d63adc else 0) else (if j < 425 then (if j = 424 then 0x4ba38912b20060eb12437d2c88ec8469ad0 else 0) else (if j = 425 then 0x4ba4f8c6ac00610ade6a75af89048d632c8 else 0))) else (if j < 430 then (if j < 429 then (if j = 426 then 0x41a2698272005d8bfe657a2e28dc5a696f3 else 0) else (if j = 429 then 0x47a2c96272005f6ba6637a2db8d47b6aad6 else 0)) else (if j < 432 then (if j = 430 then 0x43e2f97e63005e7c02667a2ee8d06067ee8 else 0) else (if j = 432 then 0x39e0ca1614005afcf28c78afd89c386c704 else 0)))) else (if j < 437 then (if j < 434 then (if j = 433 then 0x42dd9abe16005b8cbe5e872aa88851786d9 else 0) else (if j < 435 then (if j = 434 then 0x3d1e8aa1fb0059fd2283826da890386fef5 else 0) else (if j = 435 then 0x395d7b11bc0059ddc682842dc8401e76efd else 0))) else (if j < 727 then (if j < 439 then (if j = 437 then 0x319daaa9dd09559e0e86832d284c0175f2c else 0) else (if j = 439 then 0x3819ab95a108d5de6a6a9329f8040181b02 else 0)) else (if j < 730 then (if j = 727 then 0xc22c15166190f8932dc47abff6be9f1c550 else 0) else (if j = 730 then 0xbf2b74da7c9236a319d977fff65e9626953 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 343 then (if j < 156 then (if j < 123 then (if j < 117 then (if j < 114 then (if j < 113 then (if j = 112 then 0x800018115b80184a0e98af5f089d797e1b3 else 0) else (if j = 113 then 0x800017a14d74954b12deb11ee8617281db2 else 0)) else (if j < 115 then (if j = 114 then 0x800017817474dd9ac64cad9db89988841aa else 0) else (if j < 116 then (if j = 115 then 0x800018a15b8994b9da95b21f38ad7a795b2 else 0) else (if j = 116 then 0x800018dd9d8314e8c6a1b0a0f8817b769b3 else 0)))) else (if j < 119 then (if j < 118 then (if j = 117 then 0x800017e17584d0fa6ad5b21f8875777bdb2 else 0) else (if j = 118 then 0x8000187d8c74d1c9fee5b320c84d7279db2 else 0)) else (if j < 121 then (if j = 119 then 0x800017e5bb7f9649a67fae602869897bdab else 0) else (if j < 122 then (if j = 121 then 0x800017f902735b8c3a6ab29c78b57985daa else 0) else (if j = 122 then 0x800018613d5e1a1bc69eb2de386978835aa else 0))))) else (if j < 133 then (if j < 125 then (if j < 124 then (if j = 123 then 0x800018bd067394fb9ac6b65e48916e7e1b1 else 0) else (if j = 124 then 0x800017997b7319ab8e53b1dd887d8b839a2 else 0)) else (if j < 126 then (if j = 125 then 0x800018e9696816bb0e8fb5df086d7e7c9a6 else 0) else (if j < 127 then (if j = 126 then 0x800018915f665d9b1e45b1ddd89587811a6 else 0) else (if j = 127 then 0x800017f9b96a9a1a7a5faf9f28558d805a7 else 0)))) else (if j < 135 then (if j < 134 then (if j = 133 then 0x80001889475b6715cb487f2fe7924d4959d else 0) else (if j = 134 then 0x800018fd8669e455a6e4822e7786434f9a1 else 0)) else (if j < 136 then (if j = 135 then 0x800018b58e6563960ef47eef07864450d9e else 0) else (if j < 137 then (if j = 136 then 0x80001805625827b65b2d7e6fb79a514b595 else 0) else (if j = 137 then 0x800017cd3672a8662efc7d6e67aa534a1b1 else 0)))))) else (if j < 318 then (if j < 189 then (if j < 158 then (if j < 157 then (if j = 156 then 0x8032298109689ea427ff5e9766225f8c2ef else 0) else (if j = 157 then 0x803349350e66203423ff5e16860e688d6f5 else 0)) else (if j < 162 then (if j = 158 then 0x80365824c27be2a463ff5d15e55e788d71f else 0) else (if j < 163 then (if j = 162 then 0x80354889117361b38bff5c9555ae708df1d else 0) else (if j = 163 then 0x8034788cd27622b417ff5e9725be5e8cb0b else 0)))) else (if j < 192 then (if j < 191 then (if j = 189 then 0x800018f17c576466a6fd842ed78a425058d else 0) else (if j = 191 then 0x80001781466e2946aae57fae07ae544b5a6 else 0)) else (if j < 281 then (if j = 192 then 0x800018719e61e6c596ee822ee782484e999 else 0) else (if j < 292 then (if j = 281 then 0x803ff4898fa142ddd32a43af1606e5ac0f1 else 0) else (if j = 292 then 0x803ff781a8575ffe15995b1af99584c39ee else 0))))) else (if j < 338 then (if j < 325 then (if j < 324 then (if j = 318 then 0x800074fa669487cffd958be227e5ae70a47 else 0) else (if j = 324 then 0x800015a2328e8afc8e5e9022d80d8e7223e else 0)) else (if j < 328 then (if j = 325 then 0x800017726e78885a5ebb9363382d6573e45 else 0) else (if j < 330 then (if j = 328 then 0x800016da508e045cde4994e288218372635 else 0) else (if j = 330 then 0x800674e6649383cffdde8b6247adae7723d else 0)))) else (if j < 340 then (if j < 339 then (if j = 338 then 0x8000193a236c2795d1fa5da6c432e77f631 else 0) else (if j = 339 then 0x80001a923461667492225ce6f3c7037d63b else 0)) else (if j < 341 then (if j = 340 then 0x80001a6e625ee4e529fa5767b3eafe7ea37 else 0) else (if j < 342 then (if j = 341 then 0x800018821260ea3602325f26343aea7ea34 else 0) else (if j = 342 then 0x800019623b4c67965e3658268432f680239 else 0))))))) else (if j < 598 then (if j < 514 then (if j < 418 then (if j < 345 then (if j < 344 then (if j = 343 then 0x800018b25a5ae576363358e71446df7fa40 else 0) else (if j = 344 then 0x80001a36115e24566a145b66243eec81235 else 0)) else (if j < 346 then (if j = 345 then 0x800018ae5c62e47701ef57e6f482d482633 else 0) else (if j < 416 then (if j = 346 then 0x80001a12384f2256665358a63436e581249 else 0) else (if j = 416 then 0x800016aa4d7b8cf9c2e192e3e8256176a39 else 0)))) else (if j < 422 then (if j < 419 then (if j = 418 then 0x8000160a7a7d01fd529f932307e55c7565e else 0) else (if j = 419 then 0x800015ae2990c5cd2688946337e97d74a38 else 0)) else (if j < 511 then (if j = 422 then 0x800019c5e753a7d646575f652436ec8023f else 0) else (if j < 513 then (if j = 511 then 0x8037ce6dd1625234deb1ffdb5645c282cf5 else 0) else (if j = 513 then 0x8038eec1b16287152359ffdb3621ce868e9 else 0))))) else (if j < 586 then (if j < 516 then (if j < 515 then (if j = 514 then 0x8039ceddc668c1d41bbbffdab60dd8898e4 else 0) else (if j = 515 then 0x8038aeedcb571202fb3fffda3691c4838f3 else 0)) else (if j < 517 then (if j = 516 then 0x80375eb1bb4f993456b5ffda86b9b880cf7 else 0) else (if j < 518 then (if j = 517 then 0x8037fe89a95898d40ec2ffdae6a1b47f901 else 0) else (if j = 518 then 0x8036fe71d85ddcb36673ffda76a1b47f505 else 0)))) else (if j < 590 then (if j < 589 then (if j = 586 then 0x80383de1b164cf47e256ffdc8621bb810f5 else 0) else (if j = 589 then 0x8033ac859d8000185f26e0dd75ede689929 else 0)) else (if j < 595 then (if j = 590 then 0x8038ae29716bcb468700ffdc75fdbd838f9 else 0) else (if j < 596 then (if j = 595 then 0x80399e45636e83d68371ffdc15d9cb870ef else 0) else (if j = 596 then 0x80385e7dad698d741332ffdb4621c5850f6 else 0)))))) else (if j < 765 then (if j < 671 then (if j < 656 then (if j < 632 then (if j = 598 then 0x80398eed925c49046398ffda0655d088ce6 else 0) else (if j = 632 then 0x803b53e9a9637ef556944da3a3f3ff7e1a3 else 0)) else (if j < 657 then (if j = 656 then 0x803edd1db46e5e78c937ffe52455ad850d2 else 0) else (if j < 670 then (if j = 657 then 0x803ffce59c80197c4c84ffa4241db0880e0 else 0) else (if j = 670 then 0x800019ba316620c8dd88a5ea8609d98155d else 0)))) else (if j < 712 then (if j < 711 then (if j = 671 then 0x8000193a484fa859b53ba4aa75e9f186940 else 0) else (if j = 711 then 0x800018b2035f6729618b81a6c4aa859a177 else 0)) else (if j < 763 then (if j = 712 then 0x800016d9c47e68e9bd91876494de7d9a57e else 0) else (if j < 764 then (if j = 763 then 0x80001ba6ba19a6f92541786b53ee979dd63 else 0) else (if j = 764 then 0x80053ce2d40065689d76772b84aa7497d72 else 0))))) else (if j < 772 then (if j < 769 then (if j < 768 then (if j = 765 then 0x800a9d16d10066782d7774aa04fa709598d else 0) else (if j = 768 then 0x8000190e644c2689e14c7ee8f42a8c9e56a else 0)) else (if j < 770 then (if j = 769 then 0x80001a7a433e645925997e6914be7798d6c else 0) else (if j < 771 then (if j = 770 then 0x800018ee2959a3e9ad8e8227c4be719b56f else 0) else (if j = 771 then 0x8000176a286666d9b18d81a654be869b975 else 0)))) else (if j < 775 then (if j < 773 then (if j = 772 then 0x80001a2ea027e5f9a970792a0436979f55e else 0) else (if j < 774 then (if j = 773 then 0x800018e67c48e40a25647ea9644e7f9fd61 else 0) else (if j = 774 then 0x80001736446725fa45688426c48a799f170 else 0))) else (if j < 776 then (if j = 775 then 0x8000195a5f4a269909797d2824868e99d76 else 0) else (if j < 777 then (if j = 776 then 0x80001a928c33a35971747c6a8472759bd68 else 0) else (if j = 777 then 0x80001c1ed9122659292b772c93da829ed6a else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 108 oHint uHint (108+k)) 672 3 := by
  decide +kernel


theorem checked : Rows 108 109 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 (append_segment pass432 pass448)) (append_segment pass464 (append_segment pass480 pass496)))) (append_segment (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))) (append_segment (append_segment pass592 (append_segment pass608 pass624)) (append_segment pass640 (append_segment pass656 pass672))))))

end Row108

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
