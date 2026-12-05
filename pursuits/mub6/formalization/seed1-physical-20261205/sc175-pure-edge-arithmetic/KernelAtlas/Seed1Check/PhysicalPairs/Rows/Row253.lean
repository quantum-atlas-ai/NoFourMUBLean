import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row253

private def oHint (j : Nat) : Nat := (if j < 698 then (if j < 690 then (if j < 634 then (if j < 604 then (if j < 349 then (if j = 296 then 0x5bd9973ad0804fc91e1676cabffd79945b6 else 0) else (if j = 349 then 0x9d668929b187401c22e7d716e3a20a5aecb else 0)) else (if j < 633 then (if j = 604 then 0x4f68effcdd848c54732a97cbea890a82336 else 0) else (if j = 633 then 0x7f4c5ffcec54dd0b1534d652e449eec9d4e else 0))) else (if j < 688 then (if j < 635 then (if j = 634 then 0x84caaffcf454dbbb8127edceb401fbc514b else 0) else (if j = 635 then 0x880caffcc454dd4b5148e2d3f3e1f5bf548 else 0)) else (if j < 689 then (if j = 688 then 0x8b8c2ffccb5a5c9b5934f21372ddf4bc160 else 0) else (if j = 689 then 0x854c1ffcec555cfb292de3133371f3c6555 else 0)))) else (if j < 694 then (if j < 692 then (if j < 691 then (if j = 690 then 0x864d1ffcf9519d3acd40d2d6b381f8c794f else 0) else (if j = 691 then 0x8b4c3ffd02511c5b013cdf13a3b60fc313e else 0)) else (if j < 693 then (if j = 692 then 0x8d4d3ffcfc4add5ae94fdbd6a30202c6946 else 0) else (if j = 693 then 0x8c8e2ffcc1531e7af155ddd79331f7bd551 else 0))) else (if j < 696 then (if j < 695 then (if j = 694 then 0x8f8e6ffcba58dddadd54e49832c5f7b6d62 else 0) else (if j = 695 then 0x8fcdcffce2505ddae94be618023df3be565 else 0)) else (if j < 697 then (if j = 696 then 0x8fcd7ffcea519ceae94fe016c32a08bcd4a else 0) else (if j = 697 then 0x8fcd9ffcdd499dfb255bdad7538a0cc052b else 0))))) else (if j < 721 then (if j < 702 then (if j < 700 then (if j < 699 then (if j = 698 then 0x934fbffc9d555efacd71dcd9336e0ab3142 else 0) else (if j = 699 then 0x92d09ffcba4f1efa897dcf9b539a0ab4d44 else 0)) else (if j < 701 then (if j = 700 then 0x9410affca5541f9a7579db9ae2da00b255d else 0) else (if j = 701 then 0x94125ffc865cdf9a2588ce1d936e08aa15e else 0))) else (if j < 704 then (if j < 703 then (if j = 702 then 0x970f1ffce84c9d5ab569e258e2ae0bb6951 else 0) else (if j = 703 then 0x93cfdffcd846debab977d8da92c9fcba556 else 0)) else (if j < 705 then (if j = 704 then 0x96d04ffcc8509eea7d6de51a3241fbb1d6f else 0) else (if j = 705 then 0x98528ffcba4a1fca2d9bcedd035211af14d else 0)))) else (if j < 731 then (if j < 727 then (if j < 722 then (if j = 721 then 0xae0ccb6b25006751932d9e6a51be4721794 else 0) else (if j = 722 then 0xaf8f7b7304006742272aa666723a5720388 else 0)) else (if j < 730 then (if j = 727 then 0xb70e4c22d3006a711342af27b1825f16f99 else 0) else (if j = 730 then 0xb051ccbedd006a8137089f69b25e4c2b345 else 0))) else (if j < 745 then (if j < 736 then (if j = 731 then 0xae558cea6a006ab31ef39d6623ca5430b0e else 0) else (if j = 736 then 0xc112bcbe980cac800748ba26411a8c1337f else 0)) else (if j < 746 then (if j = 745 then 0x9912cffcce451fea3597d41c730a05ad964 else 0) else (if j = 746 then 0x9c91fffcee3ce02aa578e59a425df9ae174 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 459 then (if j < 390 then (if j < 283 then (if j < 271 then (if j < 268 then (if j < 267 then (if j = 266 then 0x80001f0e2e3d22446ddbfd58139dd33f6d0 else 0) else (if j = 267 then 0x80001f1df83e6423ee0afd98734dde3e2d8 else 0)) else (if j < 269 then (if j = 268 then 0x80001eee104ba273ede4f9d96349d8426cd else 0) else (if j = 269 then 0x80001ed213362294f5f9f7595381dd402ce else 0))) else (if j < 278 then (if j < 274 then (if j = 271 then 0x80001d79de3ee5650630e959e3c9f3446c5 else 0) else (if j = 274 then 0x8001e9c973826a1302b2a8401d2dfc5eaa1 else 0)) else (if j < 279 then (if j = 278 then 0x800179a5617a6e333e9da7c01d2e065bea5 else 0) else (if j < 282 then (if j = 279 then 0x8004598d7a8930738a1ca9001d11fc61a99 else 0) else (if j = 282 then 0x800499d56582eff28a7ea8801d02095dea2 else 0))))) else (if j < 312 then (if j < 285 then (if j < 284 then (if j = 283 then 0x800189c18c7cef535a49a8801d0a0a5ee9b else 0) else (if j = 284 then 0x8005d971768cb423f9c4a9001cfe0362a93 else 0)) else (if j < 290 then (if j = 285 then 0x800629b56a90b4b321dda7401cf61061e92 else 0) else (if j < 291 then (if j = 290 then 0x80001fbdfb40e384b1aeff98c335d93fecf else 0) else (if j = 291 then 0x8005a9e55f8570f42601ae001cd20360296 else 0)))) else (if j < 385 then (if j < 384 then (if j = 312 then 0x8001c961838cf2a53982a5001d6df66468e else 0) else (if j = 384 then 0x803ff60df859d83713d36b436d15426c7e9 else 0)) else (if j < 386 then (if j = 385 then 0x803ff71a2e5d50e68fe36105bcf15e6e7d3 else 0) else (if j < 388 then (if j = 386 then 0x803ff53e385bd2886bc571823d19536afd9 else 0) else (if j = 388 then 0x803fb585b86252da47a177801d694966fe7 else 0)))))) else (if j < 411 then (if j < 403 then (if j < 396 then (if j < 394 then (if j = 390 then 0x803858557745df3ffd6d719937918cdc5c4 else 0) else (if j = 394 then 0x8037589539541e7ffd6d641e273d93db9bd else 0)) else (if j < 398 then (if j = 396 then 0x803837c18558dccffd5e6d1af72594de1c7 else 0) else (if j = 398 then 0x8003d7e14ccc93185238ffc33781617fe85 else 0))) else (if j < 405 then (if j < 404 then (if j = 403 then 0x80312885f7605dbc9d68b2801a799fb5223 else 0) else (if j = 404 then 0x803018ae08609ddc7155b2c01a85a9af62c else 0)) else (if j < 409 then (if j = 405 then 0x8030d8a5f966d97cb583af801aa9a8b3e20 else 0) else (if j < 410 then (if j = 409 then 0x803108fdea615afcb979b1001a9da6b2225 else 0) else (if j = 410 then 0x80308916005f5b5cb15fafc01ab1aeaea2b else 0))))) else (if j < 446 then (if j < 414 then (if j < 412 then (if j = 411 then 0x8030990dd86b17aca99baec01acdabb0624 else 0) else (if j = 412 then 0x803228edd36a15ed01b2ad401acda3b7a16 else 0)) else (if j < 444 then (if j = 414 then 0x8032b8bdca6bda6d1d70afc01a8998b9e1e else 0) else (if j < 445 then (if j = 444 then 0x8002755669c9d5175a08bdc01e394f5ceb3 else 0) else (if j = 445 then 0x800065ba73bdd546c634bf401de9535c6c1 else 0)))) else (if j < 448 then (if j < 447 then (if j = 446 then 0x8000151a32c514b81e37bb00cdf1435fec5 else 0) else (if j = 447 then 0x8000157a6dbb56e76214bf016da9515e2b8 else 0)) else (if j < 456 then (if j = 448 then 0x8000f46646db91a85e1bbb801e853b5cabe else 0) else (if j < 457 then (if j = 456 then 0x8000157e59cc50c7da2abc805e214a5bec3 else 0) else (if j = 457 then 0x8001a4b677ce14070239bf001e35475aac0 else 0))))))) else (if j < 506 then (if j < 470 then (if j < 464 then (if j < 462 then (if j < 460 then (if j = 459 then 0x8034949a32665a764fd4ca80182582683a6 else 0) else (if j = 460 then 0x8036b3b6366c18b6cfefcac0180d76663c1 else 0)) else (if j < 463 then (if j = 462 then 0x80361506445cdab5bfeec4c018757b673b5 else 0) else (if j = 463 then 0x8035f4b6306818a633ecc840182583683af else 0))) else (if j < 466 then (if j < 465 then (if j = 464 then 0x8036f45a36639a8653eac68018516c653cd else 0) else (if j = 465 then 0x8038148e336718863ff7c44018516f657d2 else 0)) else (if j < 467 then (if j = 466 then 0x803ff5e65b6793356bfe68876c2d5d6f3c9 else 0) else (if j < 469 then (if j = 467 then 0x803ff629e36650a85bda7543bc795c687da else 0) else (if j = 469 then 0x803ff67e3972c9e78fda6b858c79706bfc5 else 0))))) else (if j < 484 then (if j < 479 then (if j < 477 then (if j = 470 then 0x803ff58e5e630ca7d3f37504cc396e69fc2 else 0) else (if j = 477 then 0x8001d83d2ac253990239ffc257a95583688 else 0)) else (if j < 481 then (if j = 479 then 0x8002b77d31c252e96257ffc0b7d95384e92 else 0) else (if j < 482 then (if j = 481 then 0x8003b7711bce53d89a61ffc157ed4e81a94 else 0) else (if j = 482 then 0x8000a7c4d4c016b97a69ffc048213a8569f else 0)))) else (if j < 486 then (if j < 485 then (if j = 484 then 0x800097b106b654a9ea6afcc018194488a9a else 0) else (if j = 485 then 0x800266f0fec1d659627afd00183544846a2 else 0)) else (if j < 504 then (if j = 486 then 0x8002874905cb11d97a79ffc038114186e98 else 0) else (if j < 505 then (if j = 504 then 0x8000156237aed7982e43b6c4ace551642bc else 0) else (if j = 505 then 0x8000142e49bfd7f7ba53bb827d893d606c6 else 0)))))) else (if j < 565 then (if j < 536 then (if j < 509 then (if j < 508 then (if j = 506 then 0x800014e27ab2d996765abc836d294e5f2c1 else 0) else (if j = 508 then 0x803724f6236256d6dff4c90017e97d63fd2 else 0)) else (if j < 520 then (if j = 509 then 0x803984ca195f176713ffc44058196760ff7 else 0) else (if j < 524 then (if j = 520 then 0x80032383958da0296506fac019623653a2d else 0) else (if j = 524 then 0x800444ab1c9862e80930f94019622e5363e else 0)))) else (if j < 562 then (if j < 544 then (if j = 536 then 0x8000124fecb9df672cdd3c7d67766374527 else 0) else (if j = 544 then 0x800014631e8ca628b90b7ae3d8aa4f6f99c else 0)) else (if j < 563 then (if j = 562 then 0x80083c357c76df164217f6c0192a314de6c else 0) else (if j < 564 then (if j = 563 then 0x80052b49307da2d6f21bef40197e3b4b276 else 0) else (if j = 564 then 0x8005bb295e73a3069631ec8019623d4ea78 else 0))))) else (if j < 572 then (if j < 569 then (if j < 567 then (if j = 565 then 0x80060b6d6a7f61f68df8f14019663b4da6b else 0) else (if j = 567 then 0x8008dc859f7edc9621eefac019262b4ea62 else 0)) else (if j < 570 then (if j = 569 then 0x8005eba97581df06a9fbf4001966304d66c else 0) else (if j < 571 then (if j = 570 then 0x8004baed457d64865629eac0197e464da72 else 0) else (if j = 571 then 0x8003fb115488a236a9f4efc019963a4c26b else 0)))) else (if j < 574 then (if j < 573 then (if j = 572 then 0x80058b655b7c6166522defc0196a374da74 else 0) else (if j = 573 then 0x80075bfd8883dfb611e5f740194e344da61 else 0)) else (if j < 710 then (if j = 574 then 0x80035c11877d6085ae08f5001946414c663 else 0) else (if j < 779 then (if j = 710 then 0x80309a4a2882dc142a6bffc8778dea54a55 else 0) else (if j = 779 then 0x8034d5f1f2a633f778df7c401d5ec773e22 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 253 oHint uHint (253+k)) 528 2 := by
  decide +kernel


theorem checked : Rows 253 254 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256))))) (append_segment (append_segment (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384))) (append_segment (append_segment (append_segment pass400 pass416) (append_segment pass432 pass448)) (append_segment (append_segment pass464 pass480) (append_segment pass496 (append_segment pass512 pass528))))))

end Row253

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
