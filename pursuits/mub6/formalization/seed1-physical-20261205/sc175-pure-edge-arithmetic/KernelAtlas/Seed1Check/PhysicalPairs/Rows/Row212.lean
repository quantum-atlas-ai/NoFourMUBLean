import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row212

private def oHint (j : Nat) : Nat := (if j < 644 then (if j < 495 then (if j < 491 then (if j < 489 then (if j < 488 then (if j = 487 then 0xbbd55ffd4d9318597098abd2638221d8dd2 else 0) else (if j = 488 then 0xbc155ffd668dd899a084b49023a62cd89c0 else 0)) else (if j < 490 then (if j = 489 then 0xbed59ffd418ed8ea3c79b351c3aa06db1c5 else 0) else (if j = 490 then 0xbc967ffd3b875b69ec88ab9193d215dd5c6 else 0))) else (if j < 493 then (if j < 492 then (if j = 491 then 0xc2963ffd339019aa8c62b910635613db9cc else 0) else (if j = 492 then 0xc655affd458d97aa3892c28f735a19dd9a6 else 0)) else (if j < 494 then (if j = 493 then 0xc1968ffd4082da6a189ab71023ca14e01a7 else 0) else (if j = 494 then 0xc7d6bffd1690984a28aeb8d1c30e12df5bc else 0)))) else (if j < 499 then (if j < 497 then (if j < 496 then (if j = 495 then 0xc3578ffd348e1879ccadb41182fa2adc1cb else 0) else (if j = 496 then 0xc1568ffd3c8b989930d2b011c3662dde1b1 else 0)) else (if j < 498 then (if j = 497 then 0xc5572ffd4587990a0c9dbf4ee33a2ede5ac else 0) else (if j = 498 then 0xc617fffd04851b6adc8cb611a37df4e25bf else 0))) else (if j < 501 then (if j < 500 then (if j = 499 then 0xc5578ffd0c869a7a20bcb0d2536e07e39b4 else 0) else (if j = 500 then 0xcb98fffd008ad92acca4bd5112a613e05ca else 0)) else (if j < 502 then (if j = 501 then 0xc4d87ffd18809b8a58a9b4d0a36e14e29b7 else 0) else (if j = 502 then 0xcb185ffd1285d8ea24d3be50b31a19e359c else 0))))) else (if j < 769 then (if j < 763 then (if j < 711 then (if j < 708 then (if j = 644 then 0x91317c4cc1d2c4c49784ffc992434f60613 else 0) else (if j = 708 then 0x9531dc7cbec683a4eba8ffc8221b7069def else 0)) else (if j < 712 then (if j = 711 then 0xb587d6faab5cbff62c97df2f981e693981f else 0) else (if j = 712 then 0xacc3c68739407ff62c9bc63838ce4429032 else 0))) else (if j < 765 then (if j < 764 then (if j = 763 then 0xbec967bed2547ff6e03af9abd7128c35022 else 0) else (if j = 764 then 0xc00dd88a4761bd171879ffe5f6ca8743c45 else 0)) else (if j < 768 then (if j = 765 then 0xc10d8912e4383e57244effe7964ea23ac52 else 0) else (if j = 768 then 0xb987c7671449fff6ec36eb70e78e6b2d02a else 0)))) else (if j < 773 then (if j < 771 then (if j < 770 then (if j = 769 then 0xbf4b27da1c6d7ff65c9ef7e907a2764440d else 0) else (if j = 770 then 0xba4867a2c94c3ff6ac74e9afe8164e34021 else 0)) else (if j < 772 then (if j = 771 then 0xb90926cef346fff69c9cdbb257e66433c28 else 0) else (if j = 772 then 0xc00b4752e844bff70876f52cc72e8f3401d else 0))) else (if j < 775 then (if j < 774 then (if j = 773 then 0xbe89a7b7113d3ff75041f2f0977a5f2b42b else 0) else (if j = 774 then 0xb785b72761307ff71456dc37b812482042f else 0)) else (if j < 776 then (if j = 775 then 0xbe4b1722a7593ff67492e6ede75a7c3e824 else 0) else (if j < 777 then (if j = 776 then 0xc48c981e8455fff71859feaad7126b3bc24 else 0) else (if j = 777 then 0xc3cdf8c2c14dbe176424ffe9a65a7e3b451 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 477 then (if j < 265 then (if j < 234 then (if j < 231 then (if j < 230 then (if j = 229 then 0x800019166d6762c8217d975bd64a427fe19 else 0) else (if j = 230 then 0x800018661871e378cd9e8e5af65e5284e21 else 0)) else (if j < 232 then (if j = 231 then 0x800017ae606827d8797a8d9b06c64c83618 else 0) else (if j < 233 then (if j = 232 then 0x800017d6507567e7f56b905a86b66080212 else 0) else (if j = 233 then 0x8000188e077be19875b0921a66465983220 else 0)))) else (if j < 237 then (if j < 235 then (if j = 234 then 0x8000174e3a74a5585db48e59d6c24d84e1f else 0) else (if j < 236 then (if j = 235 then 0x800017fa27846497f58493d9a6826581214 else 0) else (if j = 236 then 0x80001699fb89a5086dcd8c5856d26086e1f else 0))) else (if j < 239 then (if j = 237 then 0x8000176e677c66279d8494d996d25481211 else 0) else (if j < 240 then (if j = 239 then 0x800016b9bb81a5e90dee855906ba6288e2a else 0) else (if j = 240 then 0x8000165ddd7de91919bd82d926ee6488e23 else 0))))) else (if j < 399 then (if j < 315 then (if j < 310 then (if j = 265 then 0x800015b9dd92287871ca8058f76e408aa2e else 0) else (if j < 313 then (if j = 310 then 0x803b66fbde54216868e56d7ff51df44bde8 else 0) else (if j = 313 then 0x8038d6079c606e79f40198759455ff525f5 else 0))) else (if j < 329 then (if j = 315 then 0x8035c4e7b76222bd9001937474aa0c535f7 else 0) else (if j < 398 then (if j = 329 then 0x803ff463ea74c5fd059292bcf26e403ca1e else 0) else (if j = 398 then 0x800016019698a6773e52919508d66765a36 else 0)))) else (if j < 402 then (if j < 400 then (if j = 399 then 0x80001605d28628b7a2238f1498ba736aa32 else 0) else (if j < 401 then (if j = 400 then 0x80001561cc812cb7be218e9378d68b69a2d else 0) else (if j = 401 then 0x80001605d572eb6892098e13e8a2836d62d else 0))) else (if j < 421 then (if j = 402 then 0x800014d5ad8f69e7c256909369026f69633 else 0) else (if j < 440 then (if j = 421 then 0x803cc6af2c83401523dc7a3563261754e84 else 0) else (if j = 440 then 0x803ff53db8635bc8bf825c1c59097174347 else 0)))))) else (if j < 519 then (if j < 482 then (if j < 479 then (if j < 478 then (if j = 477 then 0x800016c9658e6597de629415789a6862e3c else 0) else (if j = 478 then 0x800015d97c8ea907626e93d438be756323c else 0)) else (if j < 480 then (if j = 479 then 0x800015ad7d8d66c87a5d91d448de6768234 else 0) else (if j < 481 then (if j = 480 then 0x8000159182842b688e368f93b8e2836862c else 0) else (if j = 481 then 0x800015e931a125b72aae97d4d8ce5e5d247 else 0)))) else (if j < 485 then (if j < 483 then (if j = 482 then 0x80001630fd91688826a697d468ba715d243 else 0) else (if j < 484 then (if j = 483 then 0x800015858f79aad8866193d348b67967e38 else 0) else (if j = 484 then 0x800016414283e708ca8395d448ae6963e3e else 0))) else (if j < 486 then (if j = 485 then 0x800014ad37942a183ea49593190a6f6263b else 0) else (if j < 514 then (if j = 486 then 0x80001625159a23a816c19914e8ce505da4d else 0) else (if j = 514 then 0x803ff8ba36532f0679c28450097de3ae9f9 else 0))))) else (if j < 544 then (if j < 533 then (if j < 531 then (if j = 519 then 0x803ff9fe1747f0e551e980d019b5e7b41da else 0) else (if j < 532 then (if j = 531 then 0x8000170ab7662759a115a6160506c7931b6 else 0) else (if j = 532 then 0x8000176a5a68a8992d57a4561542b991dc2 else 0))) else (if j < 534 then (if j = 533 then 0x800017026f632689c1709f568556ac951c9 else 0) else (if j < 543 then (if j = 534 then 0x8000179e7e5ce529c169a2558572a994dcb else 0) else (if j = 543 then 0x80001836145967f98d99a015957aa594dd3 else 0)))) else (if j < 552 then (if j < 545 then (if j = 544 then 0x800017ca326529c97951a196652ab195dc5 else 0) else (if j < 546 then (if j = 545 then 0x80001815e067a918ddb49f96958a9e911d8 else 0) else (if j = 546 then 0x800017fa6965a8d9711ca8d5650ebd941ba else 0))) else (if j < 598 then (if j = 552 then 0x80001909e859263929c5a01555be8f941dd else 0) else (if j < 658 then (if j = 598 then 0x803ff8ae133bb0d795e28a1059a1ceb19db else 0) else (if j = 658 then 0x803ff520f9649e79a7d6689629596989719 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 212 oHint uHint (212+k)) 560 11 := by
  decide +kernel


theorem checked : Rows 212 213 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)) (append_segment (append_segment pass496 pass512) (append_segment pass528 (append_segment pass544 pass560))))))

end Row212

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
