import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row049

private def oHint (j : Nat) : Nat := (if j < 474 then (if j < 467 then (if j < 387 then (if j < 385 then (if j = 384 then 0x9e8628cf73006002df98417b66b873597a5 else 0) else (if j < 386 then (if j = 385 then 0xa285b9178d005e729b95407d467c9f4bba6 else 0) else (if j = 386 then 0xa507b87776005d14378249fcc68c8c4c793 else 0))) else (if j < 388 then (if j = 387 then 0xaa46a90f70059aa41f7948fff61c9e43392 else 0) else (if j < 466 then (if j = 388 then 0xa3845803b5005cb39f8d3dfd16c48545bd1 else 0) else (if j = 466 then 0xae07190770005f325bb949be45e4784e3b3 else 0)))) else (if j < 470 then (if j < 468 then (if j = 467 then 0xacc57863b4005f023fa942bcd6308844be9 else 0) else (if j < 469 then (if j = 468 then 0xb10448bf95051d4247b541fff5d07444be7 else 0) else (if j = 469 then 0xb34658eb98079b82bb9c477ff5b4b3397c6 else 0))) else (if j < 472 then (if j < 471 then (if j = 470 then 0xb008c85b90005d0393994f3d460ca340faf else 0) else (if j = 471 then 0xb5c9e8cf5c061ab45b8856bff598a03fb8d else 0)) else (if j < 473 then (if j = 472 then 0xaf840803d80659a38b873f7ff63cb72ebeb else 0) else (if j = 473 then 0xaf45c7df9b005d835bb446fe36285c48fe0 else 0))))) else (if j < 611 then (if j < 507 then (if j < 475 then (if j = 474 then 0xb60878936b11d9747b67513ff5acb438fa5 else 0) else (if j < 476 then (if j = 475 then 0xb9c8a7e783041b941ba852fff5987e3d7c6 else 0) else (if j = 476 then 0xbd47082fa2085c5287c04c3ff56086397f7 else 0))) else (if j < 609 then (if j < 608 then (if j = 507 then 0xd1181b2d65f10532ff07d7980e24a1006ef else 0) else (if j = 608 then 0x6bedb5d4f18b7ff805797562bcb69229d89 else 0)) else (if j < 610 then (if j = 609 then 0x6c6d95f0cc8cfff8817374643c5e9227195 else 0) else (if j = 610 then 0x676e064d01933ff79d4676a0cd22a32bd70 else 0)))) else (if j < 614 then (if j < 612 then (if j = 611 then 0x6b6e05f8fb8cfff8255877628cbe9927585 else 0) else (if j < 613 then (if j = 612 then 0x6c2d960112887ff7ad6f76628cfe7e2ad89 else 0) else (if j = 613 then 0x65ade6951c95fff7152e73a0ed92882dd71 else 0))) else (if j < 616 then (if j < 615 then (if j = 614 then 0x682e36691b95fff7792175221d3e8c28d7d else 0) else (if j = 615 then 0x656ec671049ebff7990c7321cd3eab26173 else 0)) else (if j < 617 then (if j = 616 then 0x69ae2628f493bff7f94470e39cde8f26991 else 0) else (if j = 617 then 0x65adf664ce957ff7f95473224cdea62ad75 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 588 then (if j < 250 then (if j < 151 then (if j < 104 then (if j < 102 then (if j < 101 then (if j = 99 then 0x800018c602af1d242e398562c86273615b1 else 0) else (if j = 101 then 0x8000189226a35af4a65485a3c81a5b651bc else 0)) else (if j < 103 then (if j = 102 then 0x800018a5e3a299155688836317fe4d669dd else 0) else (if j = 103 then 0x80001981faa81a14da3588e3581e5d615c4 else 0))) else (if j < 140 then (if j < 136 then (if j = 104 then 0x8000192629a9e3e421a485e2e9a62368d8e else 0) else (if j = 136 then 0x800019851043e888eabba514f326da87a5e else 0)) else (if j < 142 then (if j = 140 then 0x8000195eb37695ea4525996734d677795a1 else 0) else (if j < 144 then (if j = 142 then 0x80001939c990ddf59a56936446c67b5b5dc else 0) else (if j = 144 then 0x800019ae6f755459c1999a65558e627e18e else 0))))) else (if j < 187 then (if j < 172 then (if j < 166 then (if j = 151 then 0x800019a5a18e9b96765d982336be7d5e9cb else 0) else (if j = 166 then 0x803fffbd6e45a29422594ee099ce67a7149 else 0)) else (if j < 186 then (if j = 172 then 0x80001d46360d6cb3aa82a217e5ae4c73a8a else 0) else (if j = 186 then 0x80001945bb5b64c7de3e9a5894de9973280 else 0))) else (if j < 191 then (if j < 189 then (if j = 187 then 0x800019cd576562888e509819c4d27279286 else 0) else (if j = 189 then 0x80001a690846a7b8d690a7d4b32acb8a25c else 0)) else (if j < 238 then (if j = 191 then 0x80001938ef5aac88ae63a315833ec58f251 else 0) else (if j < 241 then (if j = 238 then 0x803ff9c31d7bdbb15674654dc975aed4e29 else 0) else (if j = 241 then 0x803ff7ead961e1038eaf620e899dc9cc62b else 0)))))) else (if j < 514 then (if j < 440 then (if j < 286 then (if j < 265 then (if j = 250 then 0x803ffea95c4fa734da0f4c5eea0277a1169 else 0) else (if j = 265 then 0x803ff50b338528237a1565cd89e9c1c7a2a else 0)) else (if j < 289 then (if j = 286 then 0x8000184e7f6922a4ea6692e8d30ea64a29b else 0) else (if j = 289 then 0x8000189a71655ee60e649128937a7f4f69c else 0))) else (if j < 511 then (if j < 510 then (if j = 440 then 0x803ff6bcc6bea17a3de46f6667c33923a29 else 0) else (if j = 510 then 0x800019717b73583ccda4c06843fa4a605b3 else 0)) else (if j < 512 then (if j = 511 then 0x80001752845e9309b28c90a333579344624 else 0) else (if j < 513 then (if j = 512 then 0x8000177690591ac89e5991e4038f7c40a28 else 0) else (if j = 513 then 0x800017427d5b8d5a5ed290a2832bab45622 else 0))))) else (if j < 519 then (if j < 516 then (if j < 515 then (if j = 514 then 0x8000176e7b5f0d69a2e990e2832fa04861e else 0) else (if j = 515 then 0x800018428a509687d2c396a3836b8f41214 else 0)) else (if j < 517 then (if j = 516 then 0x800017d2854c18d862af95a3735f9a3d620 else 0) else (if j = 517 then 0x8000182e6a595a38167994e313c77543a17 else 0))) else (if j < 585 then (if j < 584 then (if j = 519 then 0x8000185288529417dadc9623036f8d44612 else 0) else (if j = 584 then 0x8007b5165784450ffdfb8160d4873760229 else 0)) else (if j < 586 then (if j = 585 then 0x800014b2697780bfc28886610317ba4f235 else 0) else (if j < 587 then (if j = 586 then 0x8000169274674dec1a608c62036f9e47e2c else 0) else (if j = 587 then 0x8005151e6d8386affdcd8221045f4a5ae2f else 0))))))) else (if j < 675 then (if j < 661 then (if j < 594 then (if j < 590 then (if j < 589 then (if j = 588 then 0x800016e2815e16ea7a3f8e22c39f8743631 else 0) else (if j = 589 then 0x8000159a4c79c36e269d87613333a751a2f else 0)) else (if j < 592 then (if j = 590 then 0x800016de3e6f0fab2a848c61939f8b4c628 else 0) else (if j = 592 then 0x800015a644788e3c866586e163af7b52e32 else 0))) else (if j < 596 then (if j < 595 then (if j = 594 then 0x8000164a5e614f3b2ac88de1b33fab46e2e else 0) else (if j = 595 then 0x800016c2366ecc7b6eb38c2133739b4d229 else 0)) else (if j < 597 then (if j = 596 then 0x8000176a5f679379429b8fa2938f7f4a221 else 0) else (if j < 598 then (if j = 597 then 0x800017165d5f1758d2b49122a3878646226 else 0) else (if j = 598 then 0x800017426a55513982f79321f32faa45222 else 0))))) else (if j < 667 then (if j < 664 then (if j < 662 then (if j = 661 then 0x800018a5bb91a6155e1f9460b8e28b5ad7b else 0) else (if j = 662 then 0x8000199dab99e165be01952088ea7759d8e else 0)) else (if j < 665 then (if j = 664 then 0x8000195dcb9124359df09420e8ce815b983 else 0) else (if j = 665 then 0x80001999f59c2385819c8da1590a755e584 else 0))) else (if j < 672 then (if j < 669 then (if j = 667 then 0x8000196a229464b519a28ce1f8fe6863578 else 0) else (if j = 669 then 0x800018c5b39d23b4ca3c94e0991a7b5b17c else 0)) else (if j < 673 then (if j = 672 then 0x8038b06bff345939ab107eab25c9b738357 else 0) else (if j < 674 then (if j = 673 then 0x803871cfff2bdc78bae97bea55b1aa3df69 else 0) else (if j = 674 then 0x80392007cc5099a94afe7e6a45b1ac3cb61 else 0)))))) else (if j < 685 then (if j < 679 then (if j < 677 then (if j < 676 then (if j = 675 then 0x80382007c2531a592afd7e6b159daa3b760 else 0) else (if j = 676 then 0x80372007955ed7c9bafe7e2935d5c33f745 else 0)) else (if j < 678 then (if j = 677 then 0x803c8007e445981963267a69f549b435ba3 else 0) else (if j = 678 then 0x803b9213ff245c486311776a4535a738bb0 else 0))) else (if j < 681 then (if j < 680 then (if j = 679 then 0x803af007df46591947207aaab545b23539b else 0) else (if j = 680 then 0x803ff0fb7e4fd728976d742964c5b231bf4 else 0)) else (if j < 682 then (if j = 681 then 0x803b4007726c99188b2579298525a73c3a4 else 0) else (if j < 683 then (if j = 682 then 0x803680073c7ad9392af77d2905b5b64374c else 0) else (if j = 683 then 0x80393007337f9768ff157ae8458db542371 else 0))))) else (if j < 713 then (if j < 687 then (if j < 686 then (if j = 685 then 0x803a3007257c17590f2f78e8b549bb3bf94 else 0) else (if j = 686 then 0x8039c006a8a0d8c8333a78688531a043f94 else 0)) else (if j < 710 then (if j = 687 then 0x8037d006c69a57f8e7157aa7f599b346360 else 0) else (if j = 710 then 0x803ffbe9bf7c96e422ded49c9655a969205 else 0))) else (if j < 716 then (if j < 715 then (if j = 713 then 0x803f02ea658697f6a3a36fa7c4a9a23dfff else 0) else (if j = 715 then 0x803ff0ea55a65447bfa470a7b4c5a63abf9 else 0)) else (if j < 718 then (if j = 716 then 0x803f60c6a98e94e8638672296499ae32bff else 0) else (if j < 762 then (if j = 718 then 0x803e546178a5176683cb6c2674dd9f42fff else 0) else (if j = 762 then 0x803c93ee819523a7621b85a184d7ff19a41 else 0))))))))

private theorem pass000 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 49 oHint uHint (49+k)) 720 14 := by
  decide +kernel


theorem checked : Rows 49 50 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352))))) (append_segment (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 (append_segment pass416 pass432))) (append_segment (append_segment pass448 (append_segment pass464 pass480)) (append_segment pass496 (append_segment pass512 pass528)))) (append_segment (append_segment (append_segment pass544 (append_segment pass560 pass576)) (append_segment pass592 (append_segment pass608 pass624))) (append_segment (append_segment pass640 (append_segment pass656 pass672)) (append_segment pass688 (append_segment pass704 pass720))))))

end Row049

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
