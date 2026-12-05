import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row070

private def oHint (j : Nat) : Nat := (if j < 491 then (if j < 213 then (if j < 210 then (if j < 208 then (if j = 207 then 0x69c703e7817a8019734a4fb831cd8d567e1 else 0) else (if j < 209 then (if j = 208 then 0x6786243b847441590f5143fa81a9685d7ff else 0) else (if j = 209 then 0x708843af7885401927475df741d9b950f9e else 0))) else (if j < 211 then (if j = 210 then 0x6ec5a3bf957d4018a7674efb51619153fd4 else 0) else (if j < 212 then (if j = 211 then 0x71c323a781758019577649fb019d9a497ff else 0) else (if j = 212 then 0x7482c3878c7501a8a3893bbe71ad7152fff else 0)))) else (if j < 487 then (if j < 214 then (if j = 213 then 0x7a45a3bb7d8200186b79583a819dc949b9d else 0) else (if j < 292 then (if j = 214 then 0x8143c447707280184fab3d7c124db2493dc else 0) else (if j = 292 then 0x864013bba26983b84787473f41c1cf2dbf6 else 0))) else (if j < 489 then (if j < 488 then (if j = 487 then 0xbb9ce84d78ffe4e5a8cd2618cab71372e4c else 0) else (if j = 488 then 0xb95ce81585ffe425d0d029d7aab31778238 else 0)) else (if j < 490 then (if j = 489 then 0xbbde882d73ffe435b4e123199a671572e5e else 0) else (if j = 490 then 0xbd5e282d56ffe7660cb525182adf197224f else 0))))) else (if j < 497 then (if j < 494 then (if j < 492 then (if j = 491 then 0xbade678179ffe57610db2a582a532e72246 else 0) else (if j < 493 then (if j = 492 then 0xbb5e97cd77ffe2e5a50f27188a572777e3d else 0) else (if j = 493 then 0xbe1f481d58ffe5b5bce621585acb1d7664b else 0))) else (if j < 495 then (if j = 494 then 0xbedef7c556ffe555c1052458da7f3171e48 else 0) else (if j < 496 then (if j = 495 then 0xbddde7a95affe6d60cdc29175adb3072e32 else 0) else (if j = 496 then 0xc05db8494dffe6059cea2257cb2f2075e35 else 0)))) else (if j < 500 then (if j < 498 then (if j = 497 then 0xbc1e379162ffe58614ee2ad6bac33178225 else 0) else (if j < 499 then (if j = 498 then 0xbea097a53dffe77614ed23991a5f2c6ea60 else 0) else (if j = 499 then 0xc19fd8112affe7c5d0f21f190acf2570258 else 0))) else (if j < 502 then (if j < 501 then (if j = 500 then 0xbf1fc72145ffe7763cfc29579a73496fa3a else 0) else (if j = 501 then 0xc01fd79133ffe8c638de25574adf3671e40 else 0)) else (if j < 510 then (if j = 502 then 0xc0dff7bd30ffe635dd182397fabb3775a35 else 0) else (if j = 510 then 0xd76752f28f1cff9d70e9006ff24f9bd657a else 0))))))

private def uHint (j : Nat) : Nat := (if j < 320 then (if j < 247 then (if j < 168 then (if j < 135 then (if j < 92 then (if j < 91 then (if j = 89 then 0x800016066956ed79a97d5f628cbd65a053c else 0) else (if j = 91 then 0x8000168a2f572d8a99595fa1bcb172a2d34 else 0)) else (if j < 95 then (if j = 92 then 0x800016f25f432ef9a58461a19ccd73a2528 else 0) else (if j < 133 then (if j = 95 then 0x800016a2694bb09a25325e21ccf96fa3d27 else 0) else (if j = 133 then 0x803756195e53a1affdb34d56aa697ceb59f else 0)))) else (if j < 165 then (if j < 136 then (if j = 135 then 0x803696319d55dd0ffdad4d566a2d86e95b0 else 0) else (if j < 137 then (if j = 136 then 0x803665c9914b5f8ffdd95196ea1585e31b7 else 0) else (if j = 137 then 0x8037e5e13860222ffdac5096ca0d7ced5a0 else 0))) else (if j < 166 then (if j = 165 then 0x800018490774e2e94e925c62e6963699e22 else 0) else (if j < 167 then (if j = 166 then 0x800016a5a05e6529a682562286e23f9ca19 else 0) else (if j = 167 then 0x80001501c870e51a824557e216f645a05fe else 0))))) else (if j < 193 then (if j < 190 then (if j < 189 then (if j = 168 then 0x800013e64b53672a965753e1c71253a25f5 else 0) else (if j = 189 then 0x803676c5924a1f1ffda34ed6ba557ee55b4 else 0)) else (if j < 191 then (if j = 190 then 0x8036e6c59a591c7ffd884f163a0980ea5b7 else 0) else (if j < 192 then (if j = 191 then 0x8037d5fd4e5721cffdb95396a9f17ce91ae else 0) else (if j = 192 then 0x8037266d874f5feffda05015ba357dec9aa else 0)))) else (if j < 244 then (if j < 194 then (if j = 193 then 0x803785a5825b5edffdba5456598189eadb8 else 0) else (if j < 242 then (if j = 194 then 0x803736d1964d9e9ffd965295f9ed7ee91bb else 0) else (if j = 242 then 0x80001a3ca77a228802b75fa326723394630 else 0))) else (if j < 245 then (if j = 244 then 0x800016a96a76e4d94e715a6276de3e99a16 else 0) else (if j < 246 then (if j = 245 then 0x800018f94d61a2e8b29359e306d23298622 else 0) else (if j = 246 then 0x800015ea2b49a6699e6555223722469da04 else 0)))))) else (if j < 278 then (if j < 255 then (if j < 252 then (if j < 250 then (if j = 247 then 0x80001611cd65e66986515722470a489ba09 else 0) else (if j = 250 then 0x80001635e457a62a0e4b54625706459fe05 else 0)) else (if j < 253 then (if j = 252 then 0x8000180cf67625b99a6d59e2d69e3f9aa1c else 0) else (if j < 254 then (if j = 253 then 0x8006ad900167e2d78ae769a2e63a328d635 else 0) else (if j = 254 then 0x8000199c8a6f65891ab15a22f66e4198a2c else 0)))) else (if j < 258 then (if j < 256 then (if j = 255 then 0x800018b11662a6496a7456e2e6ba409b61c else 0) else (if j < 257 then (if j = 256 then 0x80001c046d66e1f7cae05f2376563493e35 else 0) else (if j = 257 then 0x800b6f280159a316b2ea70a266763088228 else 0))) else (if j < 260 then (if j = 258 then 0x80001a68a859e628eeb756e3068a439922c else 0) else (if j < 263 then (if j = 260 then 0x80034f380154a3068f0462a3166a398ea35 else 0) else (if j = 263 then 0x80001bf4c649e537f6c05a6386723c94a32 else 0))))) else (if j < 291 then (if j < 282 then (if j < 279 then (if j = 278 then 0x8000171e358950eb56017b6429ed70a115a else 0) else (if j = 279 then 0x800017823095137a59d478e47a556c9e157 else 0)) else (if j < 283 then (if j = 282 then 0x80001812298d95d939f579242a4d719e558 else 0) else (if j < 284 then (if j = 283 then 0x8000188a617ecffac9d57aa51a1552a1562 else 0) else (if j = 284 then 0x800017ca1d909a4999a97be47a217099968 else 0)))) else (if j < 312 then (if j < 310 then (if j = 291 then 0x800018de2b83d4ba89a77c646a1950a096d else 0) else (if j < 311 then (if j = 310 then 0x800017ea6b7f913bd5997c2589ed509e96c else 0) else (if j = 311 then 0x800019ce777dc72e1d2c8027a8915f9ed81 else 0))) else (if j < 316 then (if j = 312 then 0x800017b63791546b697b7ba529fd5e9c96b else 0) else (if j < 317 then (if j = 316 then 0x803ff4c2238a567fd922b4d0b91697545f0 else 0) else (if j = 317 then 0x803a142e1d9394fffd39af5308968c5cde9 else 0))))))) else (if j < 536 then (if j < 366 then (if j < 325 then (if j < 322 then (if j < 321 then (if j = 320 then 0x803ff37a558493ffbd8cb20f597ea0599db else 0) else (if j = 321 then 0x803ff4e9f08d1a5cf1bbaf5119ba8a5a1ce else 0)) else (if j < 323 then (if j = 322 then 0x803ff3a9ec9a571e41bab3d0696a9f5a9c3 else 0) else (if j < 324 then (if j = 323 then 0x803f34f6319711affd18afd128feb7575d8 else 0) else (if j = 324 then 0x803a431a2796d4affd6bac12c8e6935f5d4 else 0)))) else (if j < 328 then (if j < 326 then (if j = 325 then 0x803ff456658c4f5ef5a0ab8f499abb5d1c5 else 0) else (if j < 327 then (if j = 326 then 0x803ff519f199967bce04add0a9b2a55f5ad else 0) else (if j = 327 then 0x803ff385d1a814fe11d3b150c96eb55c9a7 else 0))) else (if j < 331 then (if j = 328 then 0x803d047a369f4e1ffd49abd178eabe5ddc5 else 0) else (if j < 342 then (if j = 331 then 0x803ff55e03a211ad61a5a991398ac55c5ab else 0) else (if j = 342 then 0x800017362a62e449b9c868d7e981ea9fa15 else 0))))) else (if j < 418 then (if j < 369 then (if j < 368 then (if j = 366 then 0x80001905c7545efa3e2a85d4f8cdb6a3a21 else 0) else (if j = 368 then 0x800018d1a9555fca0e528255190da9a2a2f else 0)) else (if j < 416 then (if j = 369 then 0x800019dd6e539e69a6858115c9558a9fa41 else 0) else (if j < 417 then (if j = 416 then 0x803ff3861d98152cb21fab0fea2aad60999 else 0) else (if j = 417 then 0x803ff3264f9b8def01d8accee9a6c5609a9 else 0)))) else (if j < 514 then (if j < 419 then (if j = 418 then 0x803c434a6f90cf4ffd86a85278eebd5a5d1 else 0) else (if j < 513 then (if j = 419 then 0x803ff2ca13a7914ff186ad10e972ca59da9 else 0) else (if j = 513 then 0x803c59673759d27007de383a56a96779e81 else 0))) else (if j < 515 then (if j = 514 then 0x803809670d68cda06bff403526a1857da89 else 0) else (if j < 519 then (if j = 515 then 0x8037097f035b1c90076743f4a6e1837da76 else 0) else (if j = 519 then 0x8036f9c3055dd48007c73f7346c98a7fe93 else 0)))))) else (if j < 677 then (if j < 628 then (if j < 621 then (if j < 598 then (if j = 536 then 0x803ff37b09cc206465cc20a51ebd6783607 else 0) else (if j = 598 then 0x8039f9a6ff58d1d053ff3af676897c7ce9a else 0)) else (if j < 626 then (if j = 621 then 0x800018ae565965b582667fe6a739f069632 else 0) else (if j < 627 then (if j = 626 then 0x800017f62b6561668a907e65a70dee6da46 else 0) else (if j = 627 then 0x800017c22e691cc8526081650715ec6fa3b else 0)))) else (if j < 673 then (if j < 629 then (if j = 628 then 0x8000186a1d4368364eab836566a2056465c else 0) else (if j < 672 then (if j = 629 then 0x80001706275d1ce9169182a446e5f46ea4c else 0) else (if j = 672 then 0x800018aae34196c826784b1e2dc90a99e0f else 0))) else (if j < 674 then (if j = 673 then 0x80001b5ed72fdc16763b519f4de907931f5 else 0) else (if j < 676 then (if j = 674 then 0x800018d2ed4dd7174e66499edde1039960c else 0) else (if j = 676 then 0x80001762dc56d398969043ddedc1079de25 else 0))))) else (if j < 684 then (if j < 680 then (if j < 678 then (if j = 677 then 0x800019daf03b96673e79475ede34f798a0d else 0) else (if j < 679 then (if j = 678 then 0x80001d1ea91ede36063b549f5dd10e8fdf1 else 0) else (if j = 679 then 0x800019deac3fd9b7a65d4ddebd9d1396209 else 0))) else (if j < 681 then (if j = 680 then 0x80001b82b92d5876d67a4a5f1e20ff95207 else 0) else (if j < 683 then (if j = 681 then 0x800019f2bd4b9a36c24b4c9f6db90d95205 else 0) else (if j = 683 then 0x800017e6cf6054b7ce7c435eddd5039ba20 else 0)))) else (if j < 713 then (if j < 685 then (if j = 684 then 0x80001e3e5516de66265d559f3d9d1a8edf6 else 0) else (if j < 710 then (if j = 685 then 0x8000186e9b5856b82277471ead8d1299a1e else 0) else (if j = 710 then 0x803ff9013aafa0c799cb2724ad8dad71647 else 0))) else (if j < 714 then (if j = 713 then 0x80001c867339dc15ba5f4f5fcdcd0f911fc else 0) else (if j < 715 then (if j = 714 then 0x80050ffdfa12a2657247635fac6d50875ea else 0) else (if j = 715 then 0x8000187a85631507ea88429f2dad0c99a26 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 70 oHint uHint (70+k)) 704 9 := by
  decide +kernel


theorem checked : Rows 70 71 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336))))) (append_segment (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416))) (append_segment (append_segment pass432 (append_segment pass448 pass464)) (append_segment pass480 (append_segment pass496 pass512)))) (append_segment (append_segment (append_segment pass528 (append_segment pass544 pass560)) (append_segment pass576 (append_segment pass592 pass608))) (append_segment (append_segment pass624 (append_segment pass640 pass656)) (append_segment pass672 (append_segment pass688 pass704))))))

end Row070

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
