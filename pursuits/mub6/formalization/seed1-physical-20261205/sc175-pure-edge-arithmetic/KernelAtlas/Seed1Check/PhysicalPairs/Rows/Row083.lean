import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row083

private def oHint (j : Nat) : Nat := (if j < 478 then (if j < 225 then (if j < 220 then (if j < 217 then (if j < 216 then (if j = 215 then 0x442cb46bff855b42e65c472d8285f679b8a else 0) else (if j = 216 then 0x446cb38fff7e1e130e7a4aeb929dda7b3a7 else 0)) else (if j < 218 then (if j = 217 then 0x41ed036bff789e133e8f452da285e1787a8 else 0) else (if j < 219 then (if j = 218 then 0x452b8437ff77de72ca7443ebe2e5ee7a39c else 0) else (if j = 219 then 0x46aaf4ffff865b3272504bab22b5f57fb79 else 0)))) else (if j < 222 then (if j < 221 then (if j = 220 then 0x436bc4ebff8a9b01fa6642ee42a5fd7cf72 else 0) else (if j = 221 then 0x406c037bff811d927aa14a6d7291ca7df93 else 0)) else (if j < 223 then (if j = 222 then 0x3caca33bff7adde2a2bc42301265d07a39d else 0) else (if j < 224 then (if j = 223 then 0x3d2d03cbff79dd23068e3ef0828de471ba8 else 0) else (if j = 224 then 0x40ec0453ff7b9c131a6d45adc29de8757a3 else 0))))) else (if j < 399 then (if j < 227 then (if j < 226 then (if j = 225 then 0x3bec32dbff709ff30ac244ed72a5b878bc9 else 0) else (if j = 226 then 0x3e2c8457ff851b32767f42f0128de376f8d else 0)) else (if j < 228 then (if j = 227 then 0x416b0553ff8958a26e5848ed92a9ed7c377 else 0) else (if j < 398 then (if j = 228 then 0x412af417ff7c5e322299422dc2d9e07bf8f else 0) else (if j = 398 then 0x65fd7efcd148d93ffcc4e491346c7fef201 else 0)))) else (if j < 401 then (if j < 400 then (if j = 399 then 0x657e8ffd0a275d4ffc92e70f055051f3dfc else 0) else (if j = 400 then 0x5b3bcf912f1320dffca3d794058036e7228 else 0)) else (if j < 402 then (if j = 401 then 0x613b2ffd3b19e22f2082d910e5bc6fef9ec else 0) else (if j < 477 then (if j = 402 then 0x5cfecfacbd3f1aeffcb8e00ff4c454fca05 else 0) else (if j = 477 then 0x653d5f78db39dc3ffcaaeb91842496f2dcb else 0)))))) else (if j < 712 then (if j < 483 then (if j < 480 then (if j < 479 then (if j = 478 then 0x603d9f74e02d5d5ffcc5e512a4a468f01ec else 0) else (if j = 479 then 0x5ebd3f84b54f1b2f88a4e08ff43497ffdd7 else 0)) else (if j < 481 then (if j = 480 then 0x5abbcf90d533dfbffc8cd8d3548071f4200 else 0) else (if j < 482 then (if j = 481 then 0x5efd6ec4af4a19bffce8e793c3b095f1dd9 else 0) else (if j = 482 then 0x58fbff2cae399deffcd1e255a3a893f25d0 else 0)))) else (if j < 485 then (if j < 484 then (if j = 483 then 0x5b7c5ffcf426a06f18b2dcd1652c77f91cd else 0) else (if j = 484 then 0x59fcdfecbc3b1def84a9e411d4049bffdb2 else 0)) else (if j < 486 then (if j = 485 then 0x547d8f548548dc6ff4ccdd9373c87affde3 else 0) else (if j < 711 then (if j = 486 then 0x593e2f509a4d59bfe8d2ec52b33ca3ffdad else 0) else (if j = 711 then 0xadb99b95cb51bff1b189c078285a5d0c4e8 else 0))))) else (if j < 769 then (if j < 764 then (if j < 763 then (if j = 712 then 0xbf7a6c95ae417ff29d6bda31196a2f0c0e1 else 0) else (if j = 763 then 0x9d39a8ee046bfff20d809ffe37928b08d1a else 0)) else (if j < 765 then (if j = 764 then 0x8ef708262c6dbcc22db08ffff6ea8b1712b else 0) else (if j < 768 then (if j = 765 then 0x8cb776ce547cbb72d592863ff6fe9d1553f else 0) else (if j = 768 then 0xa6792985f8613ff2c562adf9186e6209525 else 0)))) else (if j < 772 then (if j < 771 then (if j = 769 then 0x9eb96acdf3543ff109b5ad7e6792700e4e7 else 0) else (if j = 771 then 0xb13c1bc9d6503ff1f966c336296a41094e2 else 0)) else (if j < 775 then (if j = 772 then 0x9dbb18fe0f6a7ff2356f9e3e18668105106 else 0) else (if j < 777 then (if j = 775 then 0xa37b9aedef613ff0f184b3bb384a630b4ed else 0) else (if j = 777 then 0x89b7a636827bbc130976887ff7228311d56 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 513 then (if j < 363 then (if j < 304 then (if j < 295 then (if j < 285 then (if j < 284 then (if j = 282 then 0x803ff4c59785694ea0e9425cc8d97ed5e25 else 0) else (if j = 284 then 0x803ff42da98f6bef9c6d48dbc87d75d8a31 else 0)) else (if j < 294 then (if j = 285 then 0x803ff52d8693ec8e847a471a28e96ae0623 else 0) else (if j = 294 then 0x803ff51e3b79806cf3533d38c4deec9cceb else 0))) else (if j < 297 then (if j < 296 then (if j = 295 then 0x803ff4d9ec7a8a6cbb1f3c38a57ad2974fb else 0) else (if j = 296 then 0x803ff4863877cd8b531942392552cb960ee else 0)) else (if j < 301 then (if j = 297 then 0x803ff486228d86fc17113fb954fae9924ff else 0) else (if j < 303 then (if j = 301 then 0x803ff3860781444d0b8c4577a53adf990e2 else 0) else (if j = 303 then 0x803ff52e2169c2cceb8542762572e19d4e3 else 0))))) else (if j < 337 then (if j < 332 then (if j < 311 then (if j = 304 then 0x803ff5664b7803fbab504576b536ef958ef else 0) else (if j = 311 then 0x803906ba11775e4ffc81501c68b19db9254 else 0)) else (if j < 334 then (if j = 332 then 0x803f05ae0d7b801d175441b5856eee96502 else 0) else (if j = 334 then 0x803ff421d784438d1793477555a6ed934ef else 0))) else (if j < 342 then (if j < 341 then (if j = 337 then 0x803e1502138e001c7b574cb355bee19050d else 0) else (if j = 341 then 0x800017dda6686747f6526bdd6702198f266 else 0)) else (if j < 361 then (if j = 342 then 0x80001845cf5825284a5d64de7722178ea6c else 0) else (if j < 362 then (if j = 361 then 0x80001a22385c21b622334ea92402da7d261 else 0) else (if j = 362 then 0x8000190632696646020a50e993fade7b656 else 0)))))) else (if j < 376 then (if j < 367 then (if j < 365 then (if j < 364 then (if j = 363 then 0x8000175a70606766d2124d29642ad37e25e else 0) else (if j = 364 then 0x80001a122168e5e4f2265329b3a2ec7925d else 0)) else (if j < 366 then (if j = 365 then 0x8000193a5759e6b532434d69d3aaeb7ae69 else 0) else (if j = 366 then 0x800018b64d58a39736224d68446eca8025e else 0))) else (if j < 369 then (if j < 368 then (if j = 367 then 0x80001a323956e6555e2b4da983b6f87b25c else 0) else (if j = 368 then 0x800018364a562506f2494e282442cb7fa6b else 0)) else (if j < 370 then (if j = 369 then 0x800019c229516505e65f4fa833dae57ce6d else 0) else (if j < 371 then (if j = 370 then 0x800019e1fb6467550a4d5668639eee79263 else 0) else (if j = 371 then 0x800018ba0e6d68a59627552903cee379e5b else 0))))) else (if j < 421 then (if j < 378 then (if j < 377 then (if j = 376 then 0x800018ca4e5be9658e1d4ee953daf17aa5c else 0) else (if j = 377 then 0x800019e23e5ba9544a3c51694382ff78a63 else 0)) else (if j < 420 then (if j = 378 then 0x8000182a4854a8063e5254a6a46ac97c66f else 0) else (if j = 420 then 0x8000192da0b6604551eaada328364c65d27 else 0))) else (if j < 452 then (if j < 422 then (if j = 421 then 0x800018a9f0ad91a7e229aa6477de5b6193d else 0) else (if j = 422 then 0x800018d5756225a83e666edde7220a8e65d else 0)) else (if j < 511 then (if j = 452 then 0x8000182a2b7393ba2a3a9263e7197c7ae4f else 0) else (if j < 512 then (if j = 511 then 0x803ffd59e6617347c020f426b2cdcd7c550 else 0) else (if j = 512 then 0x803479c22f6eabfba001c46324a5e784d9b else 0))))))) else (if j < 617 then (if j < 587 then (if j < 517 then (if j < 515 then (if j < 514 then (if j = 513 then 0x803fff3d8556ab14618ff9e8c2ddc67393a else 0) else (if j = 514 then 0x803fbffd68616432264df82a32b9c87053d else 0)) else (if j < 516 then (if j = 515 then 0x803fff15725c2ee36597f1299319b97354f else 0) else (if j = 516 then 0x803ffd79ba4e76370491efa85321bf7994a else 0))) else (if j < 519 then (if j < 518 then (if j = 517 then 0x803ffe51756335759cb3ee68b30dba7755a else 0) else (if j = 518 then 0x803e0ccdd66db6d76001e4672329c77e96e else 0)) else (if j < 582 then (if j = 519 then 0x803fffd9445f27120a5af0eb1311b86e54d else 0) else (if j < 586 then (if j = 582 then 0x803acf39945814450eb9ffdbd4b5dd7a94d else 0) else (if j = 586 then 0x8039bb9dfb676c8af401dee4a3d5dc7e56f else 0))))) else (if j < 595 then (if j < 590 then (if j < 588 then (if j = 587 then 0x802f987a298956affc2bb7e1950a04875ad else 0) else (if j = 588 then 0x8031f8fa3c74a55d8001bce23501f2859a5 else 0)) else (if j < 591 then (if j = 590 then 0x803ffec16764b0365cc4f8e872a9c576946 else 0) else (if j = 591 then 0x8037bb5dea6fb0a9f001d1a4e435d77fd89 else 0))) else (if j < 597 then (if j < 596 then (if j = 595 then 0x803fffd5245f28b419dffbea1295c571d38 else 0) else (if j = 596 then 0x803fff217b697043793cf5e93295c47654c else 0)) else (if j < 598 then (if j = 597 then 0x803ffe8d7a5bf4e47110f32a02b1be78142 else 0) else (if j < 613 then (if j = 598 then 0x803f7ffd26522872f254f46bd2f9bd6e933 else 0) else (if j = 613 then 0x80388571a95ffff5322d4e29a3fbd76c1a9 else 0)))))) else (if j < 729 then (if j < 721 then (if j < 697 then (if j < 632 then (if j = 617 then 0x8036c6e174553ff5b61354a6a4e38a741b3 else 0) else (if j = 632 then 0x803ff0e233a1dfc7334aae5a4886898a8ce else 0)) else (if j < 710 then (if j = 697 then 0x80001666ee811609d5a08d569a7994921e6 else 0) else (if j = 710 then 0x8000182e046258e9ee5f86ee64c6178a58d else 0))) else (if j < 725 then (if j < 722 then (if j = 721 then 0x80001c8a692aa518dd4376b0f40e5b91d75 else 0) else (if j = 722 then 0x80001bfe522f23390d7e76efc46a5791574 else 0)) else (if j < 727 then (if j = 725 then 0x800019e64153e5195150772df41a6994186 else 0) else (if j < 728 then (if j = 727 then 0x80001c5e8322263919367330b3de7294d71 else 0) else (if j = 728 then 0x80001b6a5c3ce399514b7730440a5a93976 else 0))))) else (if j < 736 then (if j < 731 then (if j < 730 then (if j = 729 then 0x80001a764e416349c969766f04226196973 else 0) else (if j = 730 then 0x8004ae96b0006768053473f0f45a5d8f179 else 0)) else (if j < 734 then (if j = 731 then 0x8007ede298006658bd5c736eb4aa5c91982 else 0) else (if j < 735 then (if j = 734 then 0x80001992654ba4b9ad5174ae6406729617c else 0) else (if j = 735 then 0x80001a826f46a2d96d4e75efc4126193d78 else 0)))) else (if j < 738 then (if j < 737 then (if j = 736 then 0x80001dba9b0ca658b13671b273de6e93167 else 0) else (if j = 737 then 0x800018d2575de31a014b77edb4026497581 else 0)) else (if j < 739 then (if j = 738 then 0x80001926754823fa494f742ea3e2739a170 else 0) else (if j < 740 then (if j = 739 then 0x80001b428b3425f9b50772f103827698570 else 0) else (if j = 740 then 0x80001af6993125e9ad1c7070d3a27f9756e else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 83 oHint uHint (83+k)) 688 12 := by
  decide +kernel


theorem checked : Rows 83 84 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 pass544) (append_segment pass560 (append_segment pass576 pass592))) (append_segment (append_segment pass608 (append_segment pass624 pass640)) (append_segment pass656 (append_segment pass672 pass688))))))

end Row083

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
