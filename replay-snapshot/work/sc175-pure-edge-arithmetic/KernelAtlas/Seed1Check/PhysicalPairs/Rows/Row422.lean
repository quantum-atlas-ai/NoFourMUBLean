import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row422

private def oHint (j : Nat) : Nat := (if j < 558 then (if j < 537 then (if j < 525 then (if j < 522 then (if j < 521 then (if j = 520 then 0x63b0374c219e763a3984a5e4b901e0bb401 else 0) else (if j = 521 then 0x62eda7e001a3b349f9aca1a4c905eeb0430 else 0)) else (if j < 523 then (if j = 522 then 0x6b6e09500195ef79e9c9a7e60871c2b2c4d else 0) else (if j < 524 then (if j = 523 then 0x67af18e001937209c1cdaba57885cdb7823 else 0) else (if j = 524 then 0x6bef1914018eef9a65d0b4e62809a9b503f else 0)))) else (if j < 528 then (if j < 526 then (if j = 525 then 0x6ead6a54018c2d1979f1ab65e845b2b1c62 else 0) else (if j = 526 then 0x712e0adc0182ea69be0db5a6a7c598b146b else 0)) else (if j < 529 then (if j = 528 then 0x6e2d3a8c01876be96e0bade5f819b4afc68 else 0) else (if j < 530 then (if j = 529 then 0x6d6d99bc018aec6a2df8b3a627d5aeae868 else 0) else (if j = 530 then 0x6caca9d8018b2c59ea05b125b801b5ac072 else 0))))) else (if j < 542 then (if j < 539 then (if j < 538 then (if j = 537 then 0xc767c9120745ce36ebff6b7ad2d4f8b5a17 else 0) else (if j = 538 then 0xd0a599d201384f26dfff72b73290d9ca211 else 0)) else (if j < 540 then (if j = 539 then 0xcea6d9f9b54c8e66dbff77b77224e8c6215 else 0) else (if j < 541 then (if j = 540 then 0xcfa789ddf6424e36a7ff6af94244f0c3e24 else 0) else (if j = 541 then 0xd365ea51a9434de757ff7ef4c218d1d4205 else 0)))) else (if j < 555 then (if j < 554 then (if j = 542 then 0xd6e69a19e939cfd6b7ff75b54240cbd5e15 else 0) else (if j = 554 then 0xc72948263639d0b733ff66fb7344e9b760a else 0)) else (if j < 556 then (if j = 555 then 0xc66a8842224090272bff62fbf314fab6a10 else 0) else (if j < 557 then (if j = 556 then 0xd226d94a0a3210d73bff75b552e8c7d29fb else 0) else (if j = 557 then 0xd3a7d9e204344e1747ff6a77e258e0cf219 else 0)))))) else (if j < 672 then (if j < 602 then (if j < 560 then (if j < 559 then (if j = 558 then 0xd3292999f03c0fa70bff6b779264e1cee18 else 0) else (if j = 559 then 0xd7a879e1ea318f8783ff7234b260cbdce09 else 0)) else (if j < 561 then (if j = 560 then 0xc8ea87fa363291c79bff6779c378dec19f8 else 0) else (if j < 600 then (if j = 561 then 0xca6948c1e244cf578fff7238b2cce5c31fc else 0) else (if j = 600 then 0x722caad40185e8ea0a0bb46657b599ac08e else 0)))) else (if j < 605 then (if j < 604 then (if j = 602 then 0x70ec9bd0017f28094e24b26627f19fac882 else 0) else (if j = 604 then 0x732bcc8c017d23298e3eb32647bd98a84a7 else 0)) else (if j < 606 then (if j = 605 then 0x6fad1ae8017da89a1e26bc26678994aa484 else 0) else (if j < 607 then (if j = 606 then 0x72abdb7c017fa54a322cb7a6577d93a68ab else 0) else (if j = 607 then 0x712c5c1c0175e4c9fa41baa6779990a709a else 0))))) else (if j < 680 then (if j < 676 then (if j < 674 then (if j = 672 then 0x8c7247269d5b88383b88ffd42810c260a81 else 0) else (if j = 674 then 0x8bf266bea45d48687b81ffd2480ccb6328d else 0)) else (if j < 677 then (if j = 676 then 0x8a729636966dc668b37effd2a81ccc5f692 else 0) else (if j < 679 then (if j = 677 then 0x88f346c69b630818a36dffd1c81cd25ea9d else 0) else (if j = 679 then 0x8bf2671698590a787769ffd227d8d261a9a else 0)))) else (if j < 685 then (if j < 682 then (if j = 680 then 0x87339776506a89387369ffd05804e05c6b4 else 0) else (if j < 683 then (if j = 682 then 0x8cf1f5fe8d69c8e8d776ffd117ccd66529e else 0) else (if j = 683 then 0x89b2d5ba847546f91370ffcff800dd61aac else 0))) else (if j < 687 then (if j = 685 then 0x8972c63a5d760898db6affd047ecde5feb0 else 0) else (if j < 715 then (if j = 687 then 0x8d7224f67f7c4799676affcf079ce4672b4 else 0) else (if j = 715 then 0x87b3461201900779076fffcd07d4f65fad3 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 688 then (if j < 619 then (if j < 587 then (if j < 470 then (if j = 466 then 0x803ff8c14469325426b56debf9853b75216 else 0) else (if j < 536 then (if j = 470 then 0x803ff8015c63ed65c6cf6b2b79ad536fe1f else 0) else (if j = 536 then 0x800016fa60939e79b1457154c6aacab41a8 else 0))) else (if j < 593 then (if j < 592 then (if j = 587 then 0x802f552a45b7a57cf0017bd26c3a60619f6 else 0) else (if j = 592 then 0x803ff5bde0ddec46b0cc7888afe2a94f9ba else 0)) else (if j < 618 then (if j = 593 then 0x8033b5f62ebbad8a3c0175914d06745e5e9 else 0) else (if j = 618 then 0x800018855db2146a25e8c25a19016c6ddf6 else 0)))) else (if j < 624 then (if j < 622 then (if j < 621 then (if j = 619 then 0x80392f5245699dd3fd72ffd93745826498b else 0) else (if j = 621 then 0x8039bf3e34755db45d41ffd957517f63d8c else 0)) else (if j < 623 then (if j = 622 then 0x80386ef1f76e5f458147ffd9c76d7963185 else 0) else (if j = 623 then 0x80386f05fe6561f4218fffda67497a6597a else 0))) else (if j < 629 then (if j < 628 then (if j = 624 then 0x80388ee629749835f156ffd8f77d8a5f98d else 0) else (if j = 628 then 0x8038cef9b56364154575ffdb17897363d6c else 0)) else (if j < 635 then (if j = 629 then 0x80383eb5db751a96f142ffd997a9825e984 else 0) else (if j = 635 then 0x800018a99082e7e5ca4aa090a802696ba5e else 0))))) else (if j < 703 then (if j < 699 then (if j < 695 then (if j < 694 then (if j = 688 then 0x80001a153e9467a5222baa9087fe5f6a247 else 0) else (if j = 694 then 0x80001b94ada5e7b4a635b1d047e25b67641 else 0)) else (if j < 696 then (if j = 695 then 0x80001bac9ba926b51a28b351e7fe4866a30 else 0) else (if j = 696 then 0x80001979469566a55e47a590a8025a6be56 else 0))) else (if j < 701 then (if j < 700 then (if j = 699 then 0x80001b14aea066e5424faad0a7c65a6865b else 0) else (if j = 700 then 0x80001d1419b227049e46b810e7ca4c64a3c else 0)) else (if j < 702 then (if j = 701 then 0x80034da401b1e7442254b3d0a7a65767244 else 0) else (if j = 702 then 0x80001bdca2a725c46e55b01067d64e6964d else 0)))) else (if j < 740 then (if j < 705 then (if j < 704 then (if j = 703 then 0x80001cc832a9a6850e4eb311c7d64765e3f else 0) else (if j = 704 then 0x80044e2c01b02643f654b81267d23b67228 else 0)) else (if j < 706 then (if j = 705 then 0x80013d9c01ae25a48666b45147aa4666a4a else 0) else (if j = 706 then 0x800bfe4001aa24b46663abd4d7b6336ca2b else 0))) else (if j < 746 then (if j < 745 then (if j = 740 then 0x800016935661a5d74d51566a68ea4b78997 else 0) else (if j = 745 then 0x80092e9001a1a5048a63aed4a7ba2f6ae2b else 0)) else (if j < 747 then (if j = 746 then 0x800bffd80190e5842e62afd637ba216c615 else 0) else (if j = 747 then 0x800d7f2001972474a26aa955a7a22c6de2e else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 422 oHint uHint (422+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 422 oHint uHint (422+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 422 oHint uHint (422+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 422 oHint uHint (422+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 422 oHint uHint (422+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 422 oHint uHint (422+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 422 oHint uHint (422+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 422 oHint uHint (422+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 422 oHint uHint (422+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 422 oHint uHint (422+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 422 oHint uHint (422+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 422 oHint uHint (422+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 422 oHint uHint (422+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 422 oHint uHint (422+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 422 oHint uHint (422+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 422 oHint uHint (422+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 422 oHint uHint (422+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 422 oHint uHint (422+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 422 oHint uHint (422+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 422 oHint uHint (422+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 422 oHint uHint (422+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 422 oHint uHint (422+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 422 oHint uHint (422+k)) 352 9 := by
  decide +kernel


theorem checked : Rows 422 423 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352)))))

end Row422

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
