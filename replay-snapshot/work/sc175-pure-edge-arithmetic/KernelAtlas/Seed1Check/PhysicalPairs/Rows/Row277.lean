import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row277

private def oHint (j : Nat) : Nat := (if j < 585 then (if j < 513 then (if j < 508 then (if j < 461 then (if j = 460 then 0x83f2b544ba9c97effe008548ee0a337ddb1 else 0) else (if j < 465 then (if j = 461 then 0x7db295948ea3d82ffdf97dca8e3a1081dbd else 0) else (if j = 465 then 0x80b28574a39f167ffe1985ca1de63c789b4 else 0))) else (if j < 511 then (if j < 509 then (if j = 508 then 0x843275a8b09d569ffe0480099de228831bc else 0) else (if j = 509 then 0x80b26548949ad83ffe27838a9d8a217cdd4 else 0)) else (if j < 512 then (if j = 511 then 0xc0abbc2d826e8deffcd8b79717083eff5b3 else 0) else (if j = 512 then 0xbb2c3c6977708dff010ab297175007ffde7 else 0)))) else (if j < 517 then (if j < 515 then (if j < 514 then (if j = 513 then 0xc2ebbc1d8068d0efa4dbbad7470c60ffd7e else 0) else (if j = 514 then 0xc96d3c75696411effcc9c55666d47fff554 else 0)) else (if j < 516 then (if j = 515 then 0xc76d9c596465504ffcebc9d636f059f917b else 0) else (if j = 516 then 0xbeec9c397065d17ed91bba18173828ffda0 else 0))) else (if j < 519 then (if j < 518 then (if j = 517 then 0xc52d6c5d626990cffcd2c717b6a427ff19b else 0) else (if j = 518 then 0xc32ddc99636b4f3fc0e3c15706d012ffdc3 else 0)) else (if j < 584 then (if j = 519 then 0xc86e0c315563522ffcefd09616dc9dee151 else 0) else (if j = 584 then 0xae288a99a37fce1ffcd2a318d7649ee61d9 else 0))))) else (if j < 593 then (if j < 589 then (if j < 587 then (if j < 586 then (if j = 585 then 0xb92a2b619970922f98c0a998b73c5effda3 else 0) else (if j = 586 then 0xbaea9bc188754dafe0dbb098571836ffdbc else 0)) else (if j < 588 then (if j = 587 then 0xade87ae58d8587cffd22a419674085e89e2 else 0) else (if j = 588 then 0xb62b2c0175764d3f1513ac98575c09ffde8 else 0))) else (if j < 591 then (if j < 590 then (if j = 589 then 0xbdaaabd18e6e14bf8497b01886e476ffd8b else 0) else (if j = 590 then 0xbdab5bdd7c70537f8caeb69986a84cffd98 else 0)) else (if j < 592 then (if j = 591 then 0xbc6c1c296d70905f50e8b798b6e416ffdc7 else 0) else (if j = 592 then 0xb9ea3bed936bd6be3cc6aa5aa6ac69ffd9a else 0)))) else (if j < 597 then (if j < 595 then (if j < 594 then (if j = 593 then 0xb72b3c217a7a0fff20c9ab5877081cffdee else 0) else (if j = 594 then 0xbaaafbd18665d4fe450baeda47085dffd81 else 0)) else (if j < 596 then (if j = 595 then 0xbfeb8bfd7869958f24bfb959b69c6bffd6f else 0) else (if j = 596 then 0xc42cbc39716a522ffcb2bfd816905afe18a else 0))) else (if j < 708 then (if j < 598 then (if j = 597 then 0xbe6d1c216b6454aead04b859d6d447ffd85 else 0) else (if j = 598 then 0xc56dbc4d5d5d149f190bc358a6f076ffd38 else 0)) else (if j < 709 then (if j = 708 then 0x498fd1ed23b7d63827ff4217ce7de961a85 else 0) else (if j = 709 then 0x494f81310ebed81857ff49974e4db864aa1 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 479 then (if j < 398 then (if j < 303 then (if j < 295 then (if j < 294 then (if j = 293 then 0x80001bb95865e735d63baf981655e373678 else 0) else (if j = 294 then 0x80001be1986aec0441f3ae17f669c07828d else 0)) else (if j < 296 then (if j = 295 then 0x80001bf57a6b30450197ad17666db5796a0 else 0) else (if j < 302 then (if j = 296 then 0x80001ba9b77271740d7aaa575691af7a2a8 else 0) else (if j = 302 then 0x80001b79865d21563288afd8663dfc6fa69 else 0)))) else (if j < 360 then (if j < 332 then (if j = 303 then 0x80001c0589546a356a26b097a635d97368d else 0) else (if j < 345 then (if j = 332 then 0x80001b61a0652bd62daaad17f685c678284 else 0) else (if j = 345 then 0x8000166298a016cabd26712799cc5ad998d else 0))) else (if j < 378 then (if j = 360 then 0x803ff6b73f575bfba8fc8c55a7f01d9d7d3 else 0) else (if j < 388 then (if j = 378 then 0x803ff59e7653e48b7da18c56686c1699bc3 else 0) else (if j = 388 then 0x800015a9cf76998d51fe5627e7cc3cc82d6 else 0))))) else (if j < 472 then (if j < 401 then (if j < 399 then (if j = 398 then 0x803eeffd1893d4073994f95655894e4bed0 else 0) else (if j = 399 then 0x803d3ffd6c6fd7c7b176f396b5dd2d54ec7 else 0)) else (if j < 440 then (if j = 401 then 0x803b5ffd8b55db885d5ae9d7f6390a5a6cd else 0) else (if j < 471 then (if j = 440 then 0x8000172d0a999fba8a2571e3f959f8cfc6f else 0) else (if j = 471 then 0x800015da518ad4ab15fa596868548ab4ea2 else 0)))) else (if j < 475 then (if j < 473 then (if j = 472 then 0x80001625f181558cf9e75467f80859c4abe else 0) else (if j < 474 then (if j = 473 then 0x800014fdf3789a8caa165867e7d447c4acf else 0) else (if j = 474 then 0x800015ce2d8d951c11cf56a858586cbe6a5 else 0))) else (if j < 477 then (if j = 475 then 0x800014ee2c8197cc160e57e8780858c0ebb else 0) else (if j < 478 then (if j = 477 then 0x803deffd188095780199ef97b5d53e53abd else 0) else (if j = 478 then 0x803d9ffd247bd8a72da2f41775d53051ac7 else 0)))))) else (if j < 546 then (if j < 486 then (if j < 481 then (if j < 480 then (if j = 479 then 0x803d4ffd2684d2e84d90f09725d5314dee5 else 0) else (if j = 480 then 0x803c1ffd1c75dac82962ed5855e92150edd else 0)) else (if j < 482 then (if j = 481 then 0x803faffcdf9c1386e5c9f916f58d464aed3 else 0) else (if j < 484 then (if j = 482 then 0x803d6ffcd484d897b1adee18b5dd2e506cd else 0) else (if j = 484 then 0x803c5ffd2873955879a2e918561923546d3 else 0)))) else (if j < 533 then (if j < 531 then (if j = 486 then 0x803ecffcfa925087d9c9f0d775c1414ded7 else 0) else (if j < 532 then (if j = 531 then 0x803fd08e1ef5ec488d0594959da3a100550 else 0) else (if j = 532 then 0x803ff2096ef86f57396e93d60d7f9a01d4e else 0))) else (if j < 535 then (if j = 533 then 0x803e80b9b6f46cc8955c94d65d4f9e00558 else 0) else (if j < 544 then (if j = 535 then 0x803ff319abf729f6dd5f8c15ae0f490fd6c else 0) else (if j = 544 then 0x803d62c925efb008415b91974ccfaf0055f else 0))))) else (if j < 569 then (if j < 549 then (if j < 547 then (if j = 546 then 0x803ff39950f5ee27b9248e566db77a02570 else 0) else (if j < 548 then (if j = 547 then 0x803ff48d16f4acf5d9af8cd60dcf5b0cd67 else 0) else (if j = 548 then 0x803ff66866f3ed64ae2c8a96ed874c12d64 else 0))) else (if j < 550 then (if j = 549 then 0x803ff374e6fb6f265dc58e96dd77640d95a else 0) else (if j < 553 then (if j = 550 then 0x803ff2f91cf9ebf731b38f163dcf750655e else 0) else (if j = 553 then 0x803ff7445cf3a8358a1f8556cdf33113d7a else 0)))) else (if j < 744 then (if j < 574 then (if j = 569 then 0x803dba75c4655ca58ed75e2cc7a85effd6e else 0) else (if j < 632 then (if j = 574 then 0x803d7a4a265ba0d3e2ce5b2b47bc6bffd7f else 0) else (if j = 632 then 0x800015de47b54338e30187ec29f8d5b2d03 else 0))) else (if j < 758 then (if j = 744 then 0x80001931058160839bb472d8c9ee05afd7a else 0) else (if j < 779 then (if j = 758 then 0x8000191109881ef43f8f741949f604af96e else 0) else (if j = 779 then 0x8000152e2d84a10d710c5a60f9360bcf8f1 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 277 oHint uHint (277+k)) 496 10 := by
  decide +kernel


theorem checked : Rows 277 278 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240)))) (append_segment (append_segment (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304)) (append_segment (append_segment pass320 pass336) (append_segment pass352 pass368))) (append_segment (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)) (append_segment (append_segment pass448 pass464) (append_segment pass480 pass496)))))

end Row277

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
