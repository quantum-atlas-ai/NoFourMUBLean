import KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row308

private def oHint (j : Nat) : Nat := (if j < 589 then (if j < 517 then (if j < 513 then (if j < 511 then (if j = 336 then 0x3a28021f149a401c2ef913373928d2b6e46 else 0) else (if j < 512 then (if j = 511 then 0xb1e97a35b175107ffce3a91777907be31fa else 0) else (if j = 512 then 0xb42abab5a6730e4ffcf8a41707c017f661f else 0))) else (if j < 515 then (if j < 514 then (if j = 513 then 0xb62a3a49a77052effcd5b057078c7de85ce else 0) else (if j = 514 then 0xb92b4a79906d947ffcd3ba96875ca6e1dab else 0)) else (if j < 516 then (if j = 515 then 0xb8ab8a7d8f6d924ffcf5bf5677648cdd9c2 else 0) else (if j = 516 then 0xb9ebdab19669515ffd01b29747981ef8dda else 0)))) else (if j < 585 then (if j < 519 then (if j < 518 then (if j = 517 then 0xb76b2a899371127ffcdcba97c72c5ce4de0 else 0) else (if j = 518 then 0xb66b7aad957110dffcecb45747504ce6dff else 0)) else (if j < 584 then (if j = 519 then 0xb9ac3a717a6c540ffcf8c8d64744c0d4598 else 0) else (if j = 584 then 0xa1e6d8edcb85112ffcd094d8d7f8c9ce223 else 0))) else (if j < 587 then (if j < 586 then (if j = 585 then 0xace8a975c47794fffcad9bd827e072e9e00 else 0) else (if j = 586 then 0xada899ddba7b901ffcdba01877b068e7e08 else 0)) else (if j < 588 then (if j = 587 then 0xa1e68935ba8a0a1ffd2a9299e7c8c4d3218 else 0) else (if j = 588 then 0xaea98a49a97a0d8ffd009ad837e019f7624 else 0))))) else (if j < 596 then (if j < 592 then (if j < 590 then (if j = 589 then 0xb1a95a05b275176ffc80a497d7887ceade9 else 0) else (if j < 591 then (if j = 590 then 0xb2e9ca29a577551ffc9fab18f73c60ebde9 else 0) else (if j = 591 then 0xb3aa8a819c75d10ffcd8ab1857642ef0a07 else 0))) else (if j < 594 then (if j < 593 then (if j = 592 then 0xb6aa4a75ac71175ffc7ba558c72c3bfb5ee else 0) else (if j = 593 then 0xad696a49aa7fd0cffcb49cd8179c42ec632 else 0)) else (if j < 595 then (if j = 594 then 0xb8ab2a5da26994dfe8d5aa18b7702dffdc6 else 0) else (if j = 595 then 0xb82aba75977056bffc9db218b7185cf39be else 0)))) else (if j < 644 then (if j < 598 then (if j < 597 then (if j = 596 then 0xb52a8a519b72945ffcc0b41807248ce09da else 0) else (if j = 597 then 0xb9ac9a8d8869148ffce5b498973438f69c6 else 0)) else (if j < 643 then (if j = 598 then 0xbced1aa17964556ffcf7bf97a7506ff1d7e else 0) else (if j = 643 then 0x4591435cddbbd25893ff2edbee19cc70e86 else 0))) else (if j < 708 then (if j < 707 then (if j = 644 then 0x471113c4e6b7d1c867ff2b1b8de5cd6eab1 else 0) else (if j = 707 then 0x4750827108c453081fff3498ae617e736d5 else 0)) else (if j < 709 then (if j = 708 then 0x4a8f02d106b853586bff2c9afe35ec7366e else 0) else (if j = 709 then 0x4a4eb230edc0950887ff325a7e21a07b292 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 533 then (if j < 469 then (if j < 387 then (if j < 384 then (if j < 378 then (if j = 345 then 0x800816b6789dd7ca0d5647e77a380bffdcf else 0) else (if j = 378 then 0x8037967a5162a47a6d9e6497b9b401bff7d else 0)) else (if j < 385 then (if j = 384 then 0x8006d5f9e97a59bc1e06356698dc01e5ef1 else 0) else (if j < 386 then (if j = 385 then 0x800486861080d54bbe0030a7291001e52f1 else 0) else (if j = 386 then 0x8007a5d60e7a980c2dff342708dc01e66ed else 0)))) else (if j < 466 then (if j < 388 then (if j = 387 then 0x8005f64e2989d4abe1d13127992c01e5ae0 else 0) else (if j = 388 then 0x8008a5f1d079d93ce9f8342688cc01e9aec else 0)) else (if j < 467 then (if j = 466 then 0x800416162782567b22133227790c01e3eed else 0) else (if j < 468 then (if j = 467 then 0x80063625e57a575c421a3166c8d801e8ef3 else 0) else (if j = 468 then 0x8005d61df486174c05ef3226f91001e82e3 else 0))))) else (if j < 474 then (if j < 471 then (if j < 470 then (if j = 469 then 0x8004367e298a524badf62da7c93401e6ee5 else 0) else (if j = 470 then 0x8005f5fe297bd50bc61e306798e401e6ef0 else 0)) else (if j < 472 then (if j = 471 then 0x800595f24a8b13ab6dee30a8492401e52dc else 0) else (if j < 473 then (if j = 472 then 0x80078659ee83152ccde12f6718f801ebee2 else 0) else (if j = 473 then 0x80081551f07a9a3c6e0d3566b8c401e8eea else 0)))) else (if j < 507 then (if j < 475 then (if j = 474 then 0x80071606268dd4cc19c630a7b92801e96d2 else 0) else (if j < 476 then (if j = 475 then 0x8007b54a248217bbee03336788e401e96dc else 0) else (if j = 476 then 0x8004b5ce1486551bda113027790001e7ee9 else 0))) else (if j < 531 then (if j = 507 then 0x8038f61fff469625f2766eaf074dc54da8b else 0) else (if j < 532 then (if j = 531 then 0x803ff16e20f9e96844f8671bbde30e43d19 else 0) else (if j = 532 then 0x803ff2f165fcacb6e169661c3dc70946510 else 0)))))) else (if j < 632 then (if j < 547 then (if j < 544 then (if j < 535 then (if j = 533 then 0x803ff13dabfe6a98614d699c0dcf283c112 else 0) else (if j = 535 then 0x803ff4359ffa66b67d605cdb7e62b655136 else 0)) else (if j < 545 then (if j = 544 then 0x803ff32902fe2f380d45731c3d4b7326d0e else 0) else (if j < 546 then (if j = 545 then 0x803ff53c69fdaef5d1ea645d5d87084790a else 0) else (if j = 546 then 0x803ff49548f9eb3769205fdc6e02eb46935 else 0)))) else (if j < 549 then (if j < 548 then (if j = 547 then 0x803ff5a505f8a9f575b25c9c0e2ec853d26 else 0) else (if j = 548 then 0x803ff76c4ff8aaa452335c5ccdfac35751c else 0)) else (if j < 550 then (if j = 549 then 0x803ff458d7ffec860dc563dc8dcadf4d11d else 0) else (if j < 553 then (if j = 550 then 0x803ff41108fe68e6ddb6615c2e22ec4a11b else 0) else (if j = 553 then 0x803ff87041f7e5052e27595c4e5ab654932 else 0))))) else (if j < 769 then (if j < 759 then (if j < 757 then (if j = 632 then 0x800594f25cbc401a3ee55a2dd9a44bfdd10 else 0) else (if j = 757 then 0x800018116293210546e73f9e99fd8df8138 else 0)) else (if j < 766 then (if j = 759 then 0x80001809647fe045b32540de69c5b0f8d1f else 0) else (if j < 767 then (if j = 766 then 0x8006754e237961ad613538e36931bcffcdc else 0) else (if j = 767 then 0x8003f59a077f234d012535232955bbffce8 else 0)))) else (if j < 780 then (if j < 777 then (if j = 769 then 0x800016a54ec95eb889d04825c929c9a6ddd else 0) else (if j < 779 then (if j = 777 then 0x800015dece96dd69553853a6687e8b81d9b else 0) else (if j = 779 then 0x8005f56e2b80208d891235e38951baffce0 else 0))) else (if j < 781 then (if j = 780 then 0x80001599ee8ba49bc94535634991bdfa8ec else 0) else (if j < 782 then (if j = 781 then 0x800345f60285e2ecb5103423a965c2ffcda else 0) else (if j = 782 then 0x80007615e691244c5cf82fe389a9c4ffcdc else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 0 16 := by
  exact threshold_segment 308 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 16 16 := by
  exact threshold_segment 308 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 32 16 := by
  exact threshold_segment 308 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 48 16 := by
  exact threshold_segment 308 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 64 16 := by
  exact threshold_segment 308 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 80 16 := by
  exact threshold_segment 308 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 96 16 := by
  exact threshold_segment 308 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 112 16 := by
  exact threshold_segment 308 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 128 16 := by
  exact threshold_segment 308 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 144 16 := by
  exact threshold_segment 308 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 160 16 := by
  exact threshold_segment 308 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 176 16 := by
  exact threshold_segment 308 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 192 16 := by
  exact threshold_segment 308 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 208 16 := by
  exact threshold_segment 308 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 224 16 := by
  exact threshold_segment 308 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 240 16 := by
  exact threshold_segment 308 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 256 16 := by
  exact threshold_segment 308 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 272 16 := by
  exact threshold_segment 308 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 288 16 := by
  exact threshold_segment 308 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 304 16 := by
  exact threshold_segment 308 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 320 16 := by
  exact threshold_segment 308 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 336 16 := by
  exact threshold_segment 308 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 352 16 := by
  exact threshold_segment 308 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 368 16 := by
  exact threshold_segment 308 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 384 16 := by
  exact threshold_segment 308 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 400 16 := by
  exact threshold_segment 308 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 416 16 := by
  exact threshold_segment 308 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 432 16 := by
  exact threshold_segment 308 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 448 16 := by
  exact threshold_segment 308 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 308 oHint uHint (308+k)) 464 11 := by
  exact threshold_segment 308 oHint uHint 464 11 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 308 309 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336))) (append_segment (append_segment (append_segment pass352 pass368) (append_segment pass384 pass400)) (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)))))

end Row308

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
