import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row125

private def oHint (j : Nat) : Nat := (if j < 436 then (if j < 410 then (if j < 406 then (if j < 404 then (if j = 403 then 0x50acd80dd6d82bb594b54299599fff441dd else 0) else (if j < 405 then (if j = 404 then 0x51ae37f9e7df2c05489c3d1ad94bff43def else 0) else (if j = 405 then 0x4b6d2849cadd29b5e4ac3e9929dbff3f1f3 else 0))) else (if j < 408 then (if j < 407 then (if j = 406 then 0x4c2e685dcfe3eb85409435db19c3ff3e9fd else 0) else (if j = 407 then 0x4d2d186dbddcac6560a73b9a2a13ff3f9de else 0)) else (if j < 409 then (if j = 408 then 0x49ebd8b5a7da2a25b8c33fd86a5fff3f5d9 else 0) else (if j = 409 then 0x4f2cd811c7e2e92594c43f5b7983ff3d5e7 else 0)))) else (if j < 413 then (if j < 411 then (if j = 410 then 0x502e87eddde9a9c544a5381d692fff3c1ff else 0) else (if j < 412 then (if j = 411 then 0x496c9885a8e7a815a4c139db49ffff38df0 else 0) else (if j = 412 then 0x48ab687da6e2a6462cd341d96a13ff39de7 else 0))) else (if j < 415 then (if j < 414 then (if j = 413 then 0x432b69157fe626f610c63a58cabfff381e8 else 0) else (if j = 414 then 0x4aabd845a8e0a8f610c33fda7a0fff399e1 else 0)) else (if j < 428 then (if j = 415 then 0x4dadf7fdc7e52c45649b365d59c3ff37df2 else 0) else (if j = 428 then 0x29e7bba09f0efd43e37da18dc23bff03ff0 else 0))))) else (if j < 664 then (if j < 660 then (if j < 440 then (if j = 436 then 0x27665ba441237a3403ada18d0263ff033f7 else 0) else (if j < 659 then (if j = 440 then 0x27a34ac4593137a427b69d4d6297fd017ff else 0) else (if j = 659 then 0x4bd1d70fa171cd957e973927d70df335bff else 0))) else (if j < 662 then (if j < 661 then (if j = 660 then 0x5310d7c39b63cee58a9038eae6bde232bff else 0) else (if j = 661 then 0x5650d77f76710de506c33c28f669da3e7ff else 0)) else (if j < 663 then (if j = 662 then 0x44d21727c175cbe4baac2fa6578a06383ff else 0) else (if j = 663 then 0x4ad1d6ff9f788b74e6c937e67715ec3dfff else 0)))) else (if j < 668 then (if j < 666 then (if j < 665 then (if j = 664 then 0x4c11a783aa6ccdb4f2a633e8972df0363ff else 0) else (if j = 665 then 0x48505767c66ecc655a812da8873e1831bff else 0)) else (if j < 667 then (if j = 666 then 0x47d07777c26f0a8532aa2d68d75a08327ff else 0) else (if j = 667 then 0x4c5007e7c1650ce5069e2c6ab739fe307ff else 0))) else (if j < 670 then (if j < 669 then (if j = 668 then 0x520f777b9f6acd75b28d34ea96adfb327ff else 0) else (if j = 669 then 0x5310774f7f78cc1472e737a75695e543fff else 0)) else (if j < 671 then (if j = 670 then 0x48d0274380880d429f1025a7e7a20a39bff else 0) else (if j = 671 then 0x5c8f2703506fd1f45ef6372bc5e9eb3c7ff else 0))))))

private def uHint (j : Nat) : Nat := (if j < 283 then (if j < 157 then (if j < 141 then (if j < 135 then (if j < 130 then (if j < 129 then (if j = 128 then 0x800018768a785aea2d3f8ce4660e316fa19 else 0) else (if j = 129 then 0x8000181e7e8cdc79552d8d24662a2b72a07 else 0)) else (if j < 133 then (if j = 130 then 0x800017ea5d80dbc90da68d25a65e2b6b207 else 0) else (if j < 134 then (if j = 133 then 0x80001836348517a76a559b67287576651ff else 0) else (if j = 134 then 0x8000193a609397561e049c67580d9865df2 else 0)))) else (if j < 138 then (if j < 136 then (if j = 135 then 0x800017f2888b91a8063299a818c56f629f5 else 0) else (if j < 137 then (if j = 136 then 0x800016aa5a795559965d99a809114c64dfa else 0) else (if j = 137 then 0x80001762259558d7f2219a2698d969691f3 else 0))) else (if j < 139 then (if j = 138 then 0x800017ee859ed5b6e1ec986758957f699ec else 0) else (if j < 140 then (if j = 139 then 0x800013e68149e5fa56695be9d3467f9f22a else 0) else (if j = 140 then 0x800014c2a856e529b60c5d69a3c2699aa2f else 0))))) else (if j < 149 then (if j < 146 then (if j < 144 then (if j = 141 then 0x8000134a8b6027c9ba355e69635a709c63b else 0) else (if j < 145 then (if j = 144 then 0x80001592694de1c966875fa8f3d6689de1f else 0) else (if j = 145 then 0x800016364346e3b84acc6068c3de6a9ee15 else 0))) else (if j < 147 then (if j = 146 then 0x8000151275622378de5061e893e65c9ae2f else 0) else (if j < 148 then (if j = 147 then 0x800014fe305865d9468161e883ba6d9ca24 else 0) else (if j = 148 then 0x8000146e7a552838a66b5e696372729ca2f else 0)))) else (if j < 154 then (if j < 152 then (if j = 149 then 0x80001666575fa2f8565163a8146e5598220 else 0) else (if j < 153 then (if j = 152 then 0x800018ca64865b88b96c91a53666256aa00 else 0) else (if j = 153 then 0x8000188e7a95988775aa916726d20363207 else 0))) else (if j < 155 then (if j = 154 then 0x80001976738a9686d5ea95a836f5f55b20a else 0) else (if j < 156 then (if j = 155 then 0x800018f243959b86f5b79526a6d60f64dea else 0) else (if j = 156 then 0x80001a1e308795e50a8c9969f775e7515f5 else 0)))))) else (if j < 193 then (if j < 163 then (if j < 160 then (if j < 158 then (if j = 157 then 0x80001992417d58865a4895e8a705fb59dff else 0) else (if j < 159 then (if j = 158 then 0x800018822e8c1c3791db91e666b61f665ef else 0) else (if j = 159 then 0x800019226076d92819e48ee6f6ba1860a11 else 0))) else (if j < 161 then (if j = 160 then 0x800018b687841857f1bb902786960362a17 else 0) else (if j < 162 then (if j = 161 then 0x800019324e869c6739b995a6c69a11669ef else 0) else (if j = 162 then 0x8000190e518d98b60a2994690715f55adfc else 0)))) else (if j < 190 then (if j < 164 then (if j = 163 then 0x80001902108f5b95fe3d93e807260b5e9e4 else 0) else (if j < 189 then (if j = 164 then 0x800019a63d90da75c60196e80725fe5d9e8 else 0) else (if j = 189 then 0x8000182e657b9538ae239ca808a16f635ee else 0))) else (if j < 191 then (if j = 190 then 0x8000180e9a91d22859e19aa818d175651e3 else 0) else (if j < 192 then (if j = 191 then 0x800016962f8b99595a129a27191d506a5ec else 0) else (if j = 192 then 0x8000183a7789d7b72a0c9aa8283d7d679f2 else 0))))) else (if j < 276 then (if j < 273 then (if j < 194 then (if j = 193 then 0x8000165e7c941598c6109427e9315a695ee else 0) else (if j < 272 then (if j = 194 then 0x800017b68c865688b1d799a868ad6d681e3 else 0) else (if j = 272 then 0x800018a9589f43bca6a2ab5969ecd780a70 else 0))) else (if j < 274 then (if j = 273 then 0x8004a7c1aa99001e267ca25a19950e7e272 else 0) else (if j < 275 then (if j = 274 then 0x800019dd68941149167bab19b970fe87e47 else 0) else (if j = 275 then 0x800018cd8592cc9b266ea6d9d9750184e5d else 0)))) else (if j < 279 then (if j < 277 then (if j = 276 then 0x80001865689f026d8a80a9d969d8da81a73 else 0) else (if j < 278 then (if j = 277 then 0x800019bd79920b7ade66ac18f964f387a5d else 0) else (if j = 278 then 0x800019756b8d55a91a67a71a79290d89a45 else 0))) else (if j < 280 then (if j = 279 then 0x800019cd779619f80224a71ad93d1a8b627 else 0) else (if j < 282 then (if j = 280 then 0x800019618196d22a2e24a7da296d0788243 else 0) else (if j = 282 then 0x80001a3565929ac71657a91ab91d1a8ca24 else 0))))))) else (if j < 584 then (if j < 469 then (if j < 384 then (if j < 291 then (if j < 284 then (if j = 283 then 0x800019fd958b98b82e2ba85a28f9288c22c else 0) else (if j < 285 then (if j = 284 then 0x800019ed8697608721d9a51bb8f5328fe0b else 0) else (if j = 285 then 0x80001a61899b6335d5d2a5dba8cd45931f5 else 0))) else (if j < 308 then (if j = 291 then 0x80001a795f91da880619ab5a18f50f9062c else 0) else (if j < 312 then (if j = 308 then 0x800017659b98c26e726ba4198998f681280 else 0) else (if j = 312 then 0x800019a98d95dad8e9d1a51ae929218ce26 else 0)))) else (if j < 388 then (if j < 385 then (if j = 384 then 0x800015f120896d48724a5e9129be1e9da70 else 0) else (if j < 386 then (if j = 385 then 0x800016a5658ca758064661d3899a209765c else 0) else (if j = 386 then 0x80001541688b6809324c601189aa2b9ae68 else 0))) else (if j < 466 then (if j = 388 then 0x80001559028f2a2a26405b90b9de209d67b else 0) else (if j < 467 then (if j = 466 then 0x800015997194a7679e776011e9aa3199263 else 0) else (if j = 467 then 0x800015811293276926815b9119de269aa79 else 0))))) else (if j < 514 then (if j < 511 then (if j < 470 then (if j = 469 then 0x800015fd729c21c8925d5f9319ae2e96e5d else 0) else (if j < 510 then (if j = 470 then 0x800015198590e298ea8f5fd209a63797266 else 0) else (if j = 510 then 0x803ffc04c9a8116a8de3b41f656ea749211 else 0))) else (if j < 512 then (if j = 511 then 0x800018d26c5de27c989dab67964a54808f6 else 0) else (if j < 513 then (if j = 512 then 0x800018568459222e3c55ac68964a6b7b0e3 else 0) else (if j = 513 then 0x80001982535aa06a893baa2626624087d04 else 0)))) else (if j < 517 then (if j < 515 then (if j = 514 then 0x80001a1e47621cb7fde0a7a506a2118c92e else 0) else (if j < 516 then (if j = 515 then 0x80001a52505523a8497dac65e66a288ad0b else 0) else (if j = 516 then 0x8000193e684e661b4cdeace7364e59840e4 else 0))) else (if j < 518 then (if j = 517 then 0x800019ea4858e65a30ecaee6662a49864f9 else 0) else (if j < 519 then (if j = 518 then 0x8000197a605ca6ba90c3ace7764649810fe else 0) else (if j = 519 then 0x80001ab64859df969a03a9e4569e0290d2e else 0)))))) else (if j < 610 then (if j < 591 then (if j < 587 then (if j < 585 then (if j = 584 then 0x8008e70e4d78582ffc8c9d6586c2587b543 else 0) else (if j < 586 then (if j = 585 then 0x800017966167dc3ee89ea6e6b64e6b810fd else 0) else (if j = 586 then 0x800087d27d649e5ffc1aabe7962a7b7d4e3 else 0))) else (if j < 588 then (if j = 587 then 0x800e46fa3d80131ffcd4982487124f78d67 else 0) else (if j < 590 then (if j = 588 then 0x8005178a78659b8ffc59a62726767679901 else 0) else (if j = 590 then 0x800018ee3b67e15c90b2aa25f6265e84507 else 0)))) else (if j < 598 then (if j < 594 then (if j = 591 then 0x800018ca675f23bda04bade7861a6f7ece7 else 0) else (if j < 595 then (if j = 594 then 0x8000188a4f5ca1ec18faa6e626625d84cff else 0) else (if j = 595 then 0x8000197221661f3aa14fa8a4d64e438951c else 0))) else (if j < 608 then (if j = 598 then 0x80001a0a2e5960382ddca6e456b21d8e524 else 0) else (if j < 609 then (if j = 608 then 0x800016ae1c93a4c89d7499a399c9f467560 else 0) else (if j = 609 then 0x8000183de389a58861749d6279b1f46357a else 0))))) else (if j < 616 then (if j < 613 then (if j < 611 then (if j = 610 then 0x80001722619b1fa725a098e229c1ea6b57b else 0) else (if j < 612 then (if j = 611 then 0x800017aa3c8e60c7f9919ba2c9a9ea68179 else 0) else (if j = 612 then 0x8000165e299f2059995399e4a9e9e168157 else 0))) else (if j < 614 then (if j = 613 then 0x8000171e70b39b17d94b9822c9fddb6997a else 0) else (if j < 615 then (if j = 614 then 0x800018566ba4da1771689ba239c9d967990 else 0) else (if j = 615 then 0x800018fe759cde45b97f9ae0c9adeb66da3 else 0)))) else (if j < 706 then (if j < 617 then (if j = 616 then 0x80001812249c63c801249b2349d5f261579 else 0) else (if j < 618 then (if j = 617 then 0x800018b2108ba62685909720f9d60563993 else 0) else (if j = 618 then 0x8000189de7ac60c7e53591e1fa7deb6118e else 0))) else (if j < 745 then (if j = 706 then 0x8038ede8dc421dfb15fd9854a4a9b3ffd7d else 0) else (if j < 747 then (if j = 745 then 0x803778c1676b997cbdf58e93f4a9d9ffd87 else 0) else (if j = 747 then 0x8036ef700153dcaaca5494960505bef517e else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 125 oHint uHint (125+k)) 656 2 := by
  decide +kernel


theorem checked : Rows 125 126 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 pass432) (append_segment pass448 (append_segment pass464 pass480)))) (append_segment (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))) (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))))))

end Row125

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
