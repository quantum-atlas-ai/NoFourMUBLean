import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row111

private def oHint (j : Nat) : Nat := (if j < 429 then (if j < 239 then (if j < 234 then (if j < 231 then (if j < 230 then (if j = 229 then 0x266643bed476bff2f5aa29610cf1d92139e else 0) else (if j = 230 then 0x21e96292ed777ff351c229230bd1cb17ff9 else 0)) else (if j < 232 then (if j = 231 then 0x26e722b6f07bfff345a72ae32c31d01bfc2 else 0) else (if j < 233 then (if j = 232 then 0x22a6a2c7207a7ff2c9992260ec61ee21bc7 else 0) else (if j = 233 then 0x2067a2cac87a3ff341d22c5fcc79d11e7da else 0)))) else (if j < 236 then (if j < 235 then (if j = 234 then 0x28e4926692883ff3b1cb37a04ce9c41df99 else 0) else (if j = 235 then 0x21e6329ee582fff315a829ddacdded23fb8 else 0)) else (if j < 237 then (if j = 236 then 0x2724618e7d90bff40dde3d5d9cf1c7203a1 else 0) else (if j < 238 then (if j = 237 then 0x2aa2d2ce9e8d3ff35da6355d4da1e126364 else 0) else (if j = 238 then 0x1324e2ba8f7d38b212c3205dbdedbd18fff else 0))))) else (if j < 424 then (if j < 241 then (if j < 240 then (if j = 239 then 0x24a82166bc7ffef40dfb36a19b59ba1b7ff else 0) else (if j = 240 then 0x2728e15af27ffe0401db32a2daedc81d7ff else 0)) else (if j < 265 then (if j = 241 then 0x2a6781fa95657544e6cb34e1bab9ad2c3ff else 0) else (if j < 423 then (if j = 265 then 0x2727f006c5867b44ca3c30e0bb21c2287fa else 0) else (if j = 423 then 0x4a2448d6c800613a9258812ee9a8615c2c1 else 0)))) else (if j < 426 then (if j < 425 then (if j = 424 then 0x4ca38902b700618ac64b84ed19806b61eb8 else 0) else (if j = 425 then 0x4c6498c6ae0061aaa66d7fafd994705beaf else 0)) else (if j < 427 then (if j = 426 then 0x4322098677005e7ba266852e49903a61ad3 else 0) else (if j < 428 then (if j = 427 then 0x3fe209966d005d8bfa66876f2990205eae2 else 0) else (if j = 428 then 0x42e01a0a72005d5bd64b8e2b69882d676d5 else 0)))))) else (if j < 439 then (if j < 434 then (if j < 431 then (if j < 430 then (if j = 429 then 0x48e2a9527800602b566a836e39785f622bc else 0) else (if j = 430 then 0x4522598a67005f3bba64862ed9743f612c9 else 0)) else (if j < 432 then (if j = 431 then 0x3d9f6a5232005c6cbe51906c694c056b2e6 else 0) else (if j < 433 then (if j = 432 then 0x3c1fea3618005c1c9e8487af79601065add else 0) else (if j = 433 then 0x44dd1ada19005c7c625b926a49343073ab9 else 0)))) else (if j < 436 then (if j < 435 then (if j = 434 then 0x3f5d4ad5fd005b1cda73926ca9380f6cece else 0) else (if j = 435 then 0x3ddc6b2dc1035b2d4e71936ca8f00173acf else 0)) else (if j < 437 then (if j = 436 then 0x3c5caac5fa0d586d1e5d976a292801706e7 else 0) else (if j < 438 then (if j = 437 then 0x3a1ceaade31217cd2e7091eb491401726e9 else 0) else (if j = 438 then 0x3c9a4b258a1dd61da6769a2a48a00178ade else 0))))) else (if j < 727 then (if j < 720 then (if j < 440 then (if j = 439 then 0x4058eb9daa1157fd8e52a067d8b001812c5 else 0) else (if j = 440 then 0x435509fdad3e562c9a5aa962e82c019e2a2 else 0)) else (if j < 721 then (if j = 720 then 0xc26c16fe1d843ad26dcb907ff7267411136 else 0) else (if j < 725 then (if j = 721 then 0xc1ab565e158f3902b5db89fff68e8c16d48 else 0) else (if j = 725 then 0xc2adc622348f3a62b5b48d3ff732820d144 else 0)))) else (if j < 736 then (if j < 730 then (if j = 727 then 0xc16cc5324497f7e345c3847ff6d69b1354c else 0) else (if j < 734 then (if j = 730 then 0xbe6c350a5f97b5d329db81bff66a921e94e else 0) else (if j = 734 then 0xbd6e04f67891b8236da8813ff756871095a else 0))) else (if j < 739 then (if j = 736 then 0xba6c53baa89a7453ddc6793ff6968d1fd66 else 0) else (if j < 740 then (if j = 739 then 0xbbadc4268f94f74421997cfff6e29b10974 else 0) else (if j = 740 then 0xb8adf3a2c894751435a2743ff6f2991757a else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 507 then (if j < 200 then (if j < 190 then (if j < 138 then (if j < 135 then (if j < 134 then (if j = 133 then 0x800018b539596795a3568e7337d21c329a4 else 0) else (if j = 134 then 0x800019317a67a4c57af290b1c7ba143a1a7 else 0)) else (if j < 137 then (if j = 135 then 0x800018e183636405e3028d3267c2153b5a4 else 0) else (if j = 137 then 0x800017ed257129160b0a8b71b7e62633db8 else 0))) else (if j < 143 then (if j < 142 then (if j = 138 then 0x800018358a77661592c58af0c7ce203c1b9 else 0) else (if j = 142 then 0x8036e747a28155a73551783ff78d994d177 else 0)) else (if j < 151 then (if j = 143 then 0x803686cb96709508598779bff785944c179 else 0) else (if j < 189 then (if j = 151 then 0x8036377f95775527f55575bff7ad974ad82 else 0) else (if j = 189 then 0x800019197154e4f6770b923217ca143a994 else 0))))) else (if j < 194 then (if j < 192 then (if j < 191 then (if j = 190 then 0x800018d9996ce3267aae8eb087be15415a7 else 0) else (if j = 191 then 0x80001799376cea0686f18d7137ea2a355ae else 0)) else (if j < 193 then (if j = 192 then 0x8000189d945f674566fa90b237b61a3959f else 0) else (if j = 193 then 0x800017758a7468560ac2897057ce263d9b9 else 0))) else (if j < 197 then (if j < 196 then (if j = 194 then 0x8000187da864666662aa90f067be194059f else 0) else (if j = 196 then 0x80379703bb85d338112576fff77da14bd81 else 0)) else (if j < 198 then (if j = 197 then 0x803736bfae8417b7a12077fff785994dd7a else 0) else (if j < 199 then (if j = 198 then 0x803896d3c083571870df77bff79d974bd80 else 0) else (if j = 199 then 0x8037565fa57315e92946783ff789954b982 else 0)))))) else (if j < 317 then (if j < 206 then (if j < 204 then (if j < 201 then (if j = 200 then 0x803656e79571d848514b773ff7a58d4d17e else 0) else (if j = 201 then 0x8037b6e7a06dd469215778fff79d924ad80 else 0)) else (if j < 205 then (if j = 204 then 0x803666a79361d469b58677fff7998f49d88 else 0) else (if j = 205 then 0x80375763a77993987938763ff7a5994a585 else 0))) else (if j < 285 then (if j < 281 then (if j = 206 then 0x80379713ad769639010671fff7a9944cd8f else 0) else (if j = 281 then 0x803ff48579a1463cfb414eb2565aa69d0f6 else 0)) else (if j < 313 then (if j = 285 then 0x803ff4f63f7f5449d6d052f8a69e858a0d3 else 0) else (if j < 314 then (if j = 313 then 0x8000165e718d4e7eb1379e2238b16d59e63 else 0) else (if j = 314 then 0x8000174a79828bfcb1c4a0a288c54b5da64 else 0))))) else (if j < 327 then (if j < 322 then (if j < 320 then (if j = 317 then 0x800017062a8c0fdb2e1fa1a298d5525f650 else 0) else (if j = 320 then 0x8000175658774e899ea8a0a3b8b52c6465e else 0)) else (if j < 323 then (if j = 322 then 0x800017121a865189a688a1e348cd4163e47 else 0) else (if j < 326 then (if j = 323 then 0x800017f63e844c6aba42a5a2a8d14060a4c else 0) else (if j = 326 then 0x800017ee367d51587aa8a3a368dd2f66e3f else 0)))) else (if j < 416 then (if j < 331 then (if j = 327 then 0x8000168a0a8ecd1aea90a52388b13d6523e else 0) else (if j = 331 then 0x8000180239834a3a4a87a8e348c12d64a3f else 0)) else (if j < 418 then (if j = 416 then 0x800016be55790b39b6fca3e4a88d1469e4f else 0) else (if j < 421 then (if j = 418 then 0x8000362e807ac01d62b3a2230839206c270 else 0) else (if j = 421 then 0x8000188e288006494301a62118990b75e59 else 0))))))) else (if j < 631 then (if j < 585 then (if j < 515 then (if j < 513 then (if j < 511 then (if j = 507 then 0x80001986e390e5a3fd1ca3a8ca02803ccf5 else 0) else (if j = 511 then 0x80384e71cb6253955683ffdcc5fda57bd27 else 0)) else (if j < 514 then (if j = 513 then 0x80395ec9ab6289356b2bffdce5e1af7e51d else 0) else (if j = 514 then 0x803a3ef1bc6883d44794ffdca5d1b780518 else 0))) else (if j < 517 then (if j < 516 then (if j = 515 then 0x80396f09c25753634719ffdbe64da87bd23 else 0) else (if j = 516 then 0x80381eb9b54fda44c68affdbf66d9d7a526 else 0)) else (if j < 518 then (if j = 517 then 0x8038dea1a1595a046e98ffdc56559a7912f else 0) else (if j < 584 then (if j = 518 then 0x8037de85d05e1d83e647ffdbc6519c79932 else 0) else (if j = 584 then 0x8037fca1b080c01c460ff89ee53db48052f else 0))))) else (if j < 594 then (if j < 589 then (if j < 586 then (if j = 585 then 0x8037ad5190790019c2c5f71e4575ba82128 else 0) else (if j = 586 then 0x8038bde5ad6510e8322cffddd5e19d7a129 else 0)) else (if j < 590 then (if j = 589 then 0x80358cf9917ec0187315e9de7595c783942 else 0) else (if j < 591 then (if j = 590 then 0x80393e356d6b8d46d2ceffddd5bda17c92a else 0) else (if j = 591 then 0x80380e39ac5cdc361e0affdcd6459277d34 else 0)))) else (if j < 596 then (if j < 595 then (if j = 594 then 0x8038be757f624db682dfffdcb5e5a77fd1f else 0) else (if j = 595 then 0x803a0e595d6e4636af42ffdda59dab7f523 else 0)) else (if j < 597 then (if j = 596 then 0x8038fe91a5698f346704ffdcd5dda87dd27 else 0) else (if j < 598 then (if j = 597 then 0x80381ead925f55e466d0ffdbe625a17e927 else 0) else (if j = 598 then 0x803a1f09875c0ac48b76ffdbe615b18011a else 0)))))) else (if j < 715 then (if j < 670 then (if j < 656 then (if j < 653 then (if j = 631 then 0x8036377586483ff64df05aa384d79475dc2 else 0) else (if j = 653 then 0x803dde217a5f27c65974ffe6d4f5637112a else 0)) else (if j < 657 then (if j = 656 then 0x803cdd29aa6d9ee8315fffe684957675122 else 0) else (if j = 657 then 0x803e0ced967cdacb3cc3ffe574657a7852d else 0))) else (if j < 680 then (if j < 671 then (if j = 670 then 0x80001a023762e0e8dd79aba9d5d1d583959 else 0) else (if j = 671 then 0x8000198e4f4d6839a92caa2995b9ed8953d else 0)) else (if j < 684 then (if j = 680 then 0x8000184a1f9c559905c79a578b99697e1db else 0) else (if j < 713 then (if j = 684 then 0x80001ac97e919a687dcc9897ab356e821e0 else 0) else (if j = 713 then 0x80001a6937bd97d775e89a16bba5647e1e1 else 0))))) else (if j < 765 then (if j < 718 then (if j < 717 then (if j = 715 then 0x800018a16ac713e8a5f29716bbc5657ede3 else 0) else (if j = 717 then 0x800018bd10d9d8c845c59b56ebf1547e1d6 else 0)) else (if j < 763 then (if j = 718 then 0x80001bdc96bd1807c21994962b456e845f3 else 0) else (if j < 764 then (if j = 763 then 0x80001baea123e5d90147816d14865a8f175 else 0) else (if j = 764 then 0x80031d56ce00648885717fae14f2438bd74 else 0)))) else (if j < 772 then (if j < 768 then (if j = 765 then 0x80088d7aca0065f81d707bec352e4a8c58b else 0) else (if j = 768 then 0x8000192a51536599bd5185ea94b6539057f else 0)) else (if j < 773 then (if j = 772 then 0x80001a3a8831e4e98175816ba4ca5b90573 else 0) else (if j < 777 then (if j = 773 then 0x80001912694fa319f96985ab04da4791977 else 0) else (if j = 777 then 0x80001c1abd1de51909337dade45e5393d75 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 111 oHint uHint (111+k)) 656 16 := by
  decide +kernel


theorem checked : Rows 111 112 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320))))) (append_segment (append_segment (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400))) (append_segment (append_segment pass416 pass432) (append_segment pass448 (append_segment pass464 pass480)))) (append_segment (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))) (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))))))

end Row111

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
