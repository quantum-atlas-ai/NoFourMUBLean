import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row066

private def oHint (j : Nat) : Nat := (if j < 490 then (if j < 212 then (if j < 209 then (if j < 207 then (if j = 102 then 0x4092f75e04ffc09193afa01c02be9431fc4 else 0) else (if j < 208 then (if j = 207 then 0x768623738c7f8018db6e59fb0085cc4c7c6 else 0) else (if j = 208 then 0x75c3e38fa57880484b8e4b7f0005a84f3f9 else 0))) else (if j < 210 then (if j = 209 then 0x7b481367788a4018b76067f940b1ef4b77f else 0) else (if j < 211 then (if j = 210 then 0x7c04d3539f81c018039058fe4011cf4a3b8 else 0) else (if j = 211 then 0x7fc2c333887b4018b79d54bdd041e13f7de else 0)))) else (if j < 292 then (if j < 213 then (if j = 212 then 0x83c3d3538379c387d3a248bff0bdbd49bc7 else 0) else (if j < 214 then (if j = 213 then 0x85c5d37f7b874017f39262fc806a0143f7c else 0) else (if j = 214 then 0x8e03f4077177c017c7ca487e8101f140fbc else 0))) else (if j < 488 then (if j < 487 then (if j = 292 then 0x94c1e3537b7744c83386547ff1321527faa else 0) else (if j = 487 then 0xbb1e287972ffe435c4ce2d1a09a7326e653 else 0)) else (if j < 489 then (if j = 488 then 0xb95de83d7effe385f4ce3058b9af387363f else 0) else (if j = 489 then 0xbb1f784d66ffe385f0e32bda894f396ea60 else 0))))) else (if j < 497 then (if j < 493 then (if j < 491 then (if j = 490 then 0xbcdf384d4cffe6d63cb62cd949bb3d6d255 else 0) else (if j < 492 then (if j = 491 then 0xba5f67a16fffe5063cdb30d929574e6e24b else 0) else (if j = 492 then 0xbb1f87f16affe265d90f2dd979534a73642 else 0))) else (if j < 495 then (if j < 494 then (if j = 493 then 0xbda0283d4affe525fce7299939a34571650 else 0) else (if j = 494 then 0xbe6027e949ffe4e5e9072b19e96f546d64e else 0)) else (if j < 496 then (if j = 495 then 0xbd9f37d152ffe67620dd2ed899cf506de3d else 0) else (if j = 496 then 0xc01f087544ffe575bced29591a074470240 else 0)))) else (if j < 500 then (if j < 498 then (if j = 497 then 0xbc5f47b557ffe53638ed3057b9bf557362d else 0) else (if j < 499 then (if j = 498 then 0xbda187b92cffe6f658f12c19f943536a661 else 0) else (if j = 499 then 0xc120f83119ffe7360cf5279a299b4e6b25e else 0))) else (if j < 502 then (if j < 501 then (if j = 500 then 0xbea0f74138ffe74660fd2f18a9776b6b241 else 0) else (if j = 501 then 0xbfa0e7ad24ffe8766cdf2c5849c35d6ca47 else 0)) else (if j < 510 then (if j = 502 then 0xc0e107e51effe5e615192a58f99f6070a3b else 0) else (if j = 510 then 0xd2e952ee9a1efffcd0fc0c70109fc7d159c else 0))))))

private def uHint (j : Nat) : Nat := (if j < 321 then (if j < 248 then (if j < 190 then (if j < 165 then (if j < 136 then (if j < 135 then (if j = 133 then 0x803745dd6157a20ffdaa5556f8b599e85d9 else 0) else (if j = 135 then 0x803685f5a459dd3ffda65556c885a1e61e8 else 0)) else (if j < 137 then (if j = 136 then 0x80364589954edfdffdd359973885a1dfde9 else 0) else (if j < 149 then (if j = 137 then 0x8037c5a53e64227ffda25857185d97ea5db else 0) else (if j = 149 then 0x80373e020c8696e465ddffe073f60958190 else 0)))) else (if j < 167 then (if j < 166 then (if j = 165 then 0x80001908c974e2892eae6165049a4b95268 else 0) else (if j = 166 then 0x80001721715fa4e9969659e4750e519825f else 0)) else (if j < 168 then (if j = 167 then 0x800015599e71e52a8e535be3d526599ca42 else 0) else (if j < 189 then (if j = 168 then 0x8000140e2d54e74aaa615663556e659ea39 else 0) else (if j = 189 then 0x80364691964ddf6ffd99569708c598e21e8 else 0))))) else (if j < 243 then (if j < 193 then (if j < 191 then (if j = 190 then 0x8036c68da25d1caffd7d56d6a86d9ae69ee else 0) else (if j = 191 then 0x8037a5c1545b222ffdaf5b96f85197e59e4 else 0)) else (if j < 194 then (if j = 193 then 0x803785658a5fdf0ffdb05b568811a2e81e7 else 0) else (if j < 242 then (if j = 194 then 0x8037169d9e515eeffd8959d6487197e5ded else 0) else (if j = 242 then 0x80001b386279e217bed86525846a488f676 else 0)))) else (if j < 245 then (if j < 244 then (if j = 243 then 0x80001789697562d94e605fa485364796250 else 0) else (if j = 244 then 0x80001735387864b936855ea46506529525a else 0)) else (if j < 246 then (if j = 245 then 0x800019b1176222588aad5e2514f64593a68 else 0) else (if j < 247 then (if j = 246 then 0x800016260d4aa6599e735763e5825699a4a else 0) else (if j = 247 then 0x80001665a76766797e5e5a6405565a97a4c else 0)))))) else (if j < 263 then (if j < 256 then (if j < 252 then (if j < 250 then (if j = 248 then 0x8000145e076b664a72375b23757e639be2e else 0) else (if j = 250 then 0x80001689be58663a165757a4154e579be49 else 0)) else (if j < 254 then (if j = 252 then 0x800018b4b976a5b98a835ea4f4be549625e else 0) else (if j < 255 then (if j = 254 then 0x80001a84416f6558facc5f65446a5793673 else 0) else (if j = 255 then 0x80001954db62e6495e895b24f4de5496a60 else 0)))) else (if j < 259 then (if j < 258 then (if j = 256 then 0x80001d301f65e157830664a5f43e498ea7d else 0) else (if j = 258 then 0x80001b486259a5e8d2d25be544925693a74 else 0)) else (if j < 261 then (if j = 259 then 0x800019dd05682467caab5e25c4de508de6e else 0) else (if j < 262 then (if j = 261 then 0x800018c5914de528de7c59e495524b96259 else 0) else (if j = 262 then 0x800016460849a869aa4f55e435826a9763e else 0))))) else (if j < 284 then (if j < 279 then (if j < 278 then (if j = 263 then 0x80001cf8894624f7bedd5e25b4a64e8fe75 else 0) else (if j = 278 then 0x800017063a8450abf9f086e4d7f16b9f5af else 0)) else (if j < 282 then (if j = 279 then 0x8000176a329012db09c883e52855669c5ae else 0) else (if j < 283 then (if j = 282 then 0x8000180a2b8855c9c9e88364a87d6b9c9aa else 0) else (if j = 283 then 0x80001872637a0fab75c68665b8214e9f1b6 else 0)))) else (if j < 311 then (if j < 291 then (if j = 284 then 0x800017be1f8b598a3da285e5085968985b7 else 0) else (if j < 310 then (if j = 291 then 0x800018ce2d7f144b299a87a508354a9e9bd else 0) else (if j = 310 then 0x800017d26b7a900c999488a647d14b9c9c2 else 0))) else (if j < 312 then (if j = 311 then 0x800019ae727a460ead358767579d4ca05b4 else 0) else (if j < 320 then (if j = 312 then 0x8000179e398c531c2d7786e5c815569b5bd else 0) else (if j = 320 then 0x803fa3826689156ffd3eaf92b7dabe54e0a else 0))))))) else (if j < 515 then (if j < 369 then (if j < 327 then (if j < 323 then (if j < 322 then (if j = 321 then 0x803ff505fc931bad0973ad94780aac54a00 else 0) else (if j = 322 then 0x803ff3c1f7a0186e5975b1d3a7cec0555f3 else 0)) else (if j < 325 then (if j = 323 then 0x803e55223d9c137ffccfacd4d75ed153a06 else 0) else (if j < 326 then (if j = 325 then 0x803ff46a739190af115ba8d287fadc57df7 else 0) else (if j = 326 then 0x803ff549f8a057bba1caab13f816c65a1df else 0)))) else (if j < 366 then (if j < 331 then (if j = 327 then 0x803ff3a9d8ae561e019aaed3d7e2d5579d7 else 0) else (if j = 331 then 0x803ff58e0aa8d2ed4568a6d487e6e6571de else 0)) else (if j < 367 then (if j = 366 then 0x80001905c3561f0a3e268a15d7bdc6a0245 else 0) else (if j < 368 then (if j = 367 then 0x800019899e585fd98e418a1687e1be9ae50 else 0) else (if j = 368 then 0x800018cda5575fca0a4f869607f9b99ee54 else 0))))) else (if j < 419 then (if j < 397 then (if j < 370 then (if j = 369 then 0x800019e168551e599e848616b841989ba67 else 0) else (if j = 370 then 0x800019e132625f592e92839808458b99671 else 0)) else (if j < 416 then (if j = 397 then 0x803ff3963178dca982d8d75fa69251758de else 0) else (if j < 417 then (if j = 416 then 0x803ff3a2259e562c85f0a7d2e8a6cc5b9cc else 0) else (if j = 417 then 0x803ff3365ba18eaef9a5aa11e816e65b9dc else 0)))) else (if j < 512 then (if j < 511 then (if j = 419 then 0x803fc2de1bad923ffd4fa993e80ee8551d5 else 0) else (if j = 511 then 0x803f48038a5f244006b552bed3d97c71a97 else 0)) else (if j < 513 then (if j = 512 then 0x803f65e3d85cf1139148633ff391866a26b else 0) else (if j < 514 then (if j = 513 then 0x803c495f235e92f007da4cfa74499075ead else 0) else (if j = 514 then 0x8037f962fb6c8e205bff517524b5a87a6a9 else 0)))))) else (if j < 630 then (if j < 536 then (if j < 517 then (if j < 516 then (if j = 515 then 0x80371972f25f1d1007645574a501a47a697 else 0) else (if j = 516 then 0x803e98876048e90006cc53fd23fd8471a9c else 0)) else (if j < 518 then (if j = 517 then 0x8039a90f1259664006e254f854819276e9f else 0) else (if j < 519 then (if j = 518 then 0x803b87f76064ed60063a5c3a84218e74688 else 0) else (if j = 519 then 0x8036e9baf261d50007c550f334f5ac7caaf else 0)))) else (if j < 596 then (if j < 589 then (if j = 536 then 0x803ff2bb3ecae094d9aa22676d218476a59 else 0) else (if j = 589 then 0x8038a84ef07a8582dbff5677b451a375a9c else 0)) else (if j < 597 then (if j = 596 then 0x803778d3006c5bb0075d56f624a99e79698 else 0) else (if j < 598 then (if j = 597 then 0x8039b8771461e2e0071958f8544d9776698 else 0) else (if j = 598 then 0x8039f9a2eb5d92603fff4db68471a379abc else 0))))) else (if j < 680 then (if j < 632 then (if j < 631 then (if j = 630 then 0x800018e65c49e1248b13992963ae3158e86 else 0) else (if j = 631 then 0x800019de6131a4e58eb39d2953c6395427b else 0)) else (if j < 634 then (if j = 632 then 0x80001702485d9977aafe9627f3ea2262286 else 0) else (if j < 677 then (if j = 634 then 0x80001b0e9243de15a253c0a31432165ee31 else 0) else (if j = 677 then 0x80001962e34156e7627c4ddf9c491f93a51 else 0)))) else (if j < 701 then (if j < 688 then (if j = 680 then 0x80001ae6af34d8c7067b509fec2d2690a4d else 0) else (if j < 698 then (if j = 688 then 0x80001c9254465fc4d642c6e2b3d6285ca2a else 0) else (if j = 698 then 0x80001e261634deb4fe69cf6273b22b57628 else 0))) else (if j < 706 then (if j = 701 then 0x80001f4996462153e674cb21d3864259a2c else 0) else (if j < 747 then (if j = 706 then 0x80083ffd4549e1140685c2a1a4423d5de16 else 0) else (if j = 747 then 0x800baffd084da084ba8db7e124ce3a62218 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 66 oHint uHint (66+k)) 704 13 := by
  decide +kernel


theorem checked : Rows 66 67 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 (append_segment pass544 pass560)) (append_segment pass576 (append_segment pass592 pass608))) (append_segment (append_segment pass624 (append_segment pass640 pass656)) (append_segment pass672 (append_segment pass688 pass704))))))

end Row066

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
