import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row481

private def oHint (j : Nat) : Nat := (if j < 698 then (if j < 691 then (if j < 688 then (if j < 634 then (if j = 633 then 0x1cd8988da680d65337f3aae09ea90200686 else 0) else (if j < 635 then (if j = 634 then 0x1e97293da17a98224fffb4de0e9cf80567f else 0) else (if j = 635 then 0x1fd478f9c278d8423bf9aa5def80d5006a8 else 0))) else (if j < 689 then (if j = 688 then 0x2f92e7d9e0869a4227d39d9abffcf90de98 else 0) else (if j < 690 then (if j = 689 then 0x2654f755c38ad742effea05cafe10f00696 else 0) else (if j = 690 then 0x27d46685f19195b397db959e8fa521006a1 else 0)))) else (if j < 694 then (if j < 692 then (if j = 691 then 0x20947809e17fd602d7f8aa1e9ed10e00694 else 0) else (if j < 693 then (if j = 692 then 0x3352056a0a9954d43bd18d9c0ff542006b7 else 0) else (if j = 693 then 0x36928671f78d587383c3929afffd1a0aab0 else 0))) else (if j < 696 then (if j < 695 then (if j = 694 then 0x3b9176a6128eda52eb9e8f9a6ffd0e156a6 else 0) else (if j = 695 then 0x469174d626a398a447758099dffd4718eaa else 0)) else (if j < 697 then (if j = 696 then 0x27d0d7121487173293e79c1cbffcfb006b4 else 0) else (if j = 697 then 0x2bd2d749df831623a7e7a05cef4511006b6 else 0))))) else (if j < 704 then (if j < 701 then (if j < 699 then (if j = 698 then 0x35d0c7cde37c59b2d3d89b59dffcf6092c5 else 0) else (if j < 700 then (if j = 699 then 0x328fa6921f8517935fca941c0ffcfb036d4 else 0) else (if j = 700 then 0x49109596119899a3ff8486d8affd2f192ba else 0))) else (if j < 702 then (if j = 701 then 0x420fd73dfb8cdb52cb918dd98ffcf819ec0 else 0) else (if j < 703 then (if j = 702 then 0x3b8e958e409457d383a58c5acffd1d0c2c5 else 0) else (if j = 703 then 0x484fc4163ca81784bf707c9a4ffd4412ecf else 0)))) else (if j < 745 then (if j < 705 then (if j = 704 then 0x514fe49228a9d9b457577d981ffd4021eb7 else 0) else (if j < 706 then (if j = 705 then 0x46ce657e0f9a97e42f9586d92ffd260fadf else 0) else (if j = 706 then 0x544f0689aea69b13937882168ffd1f24ad1 else 0))) else (if j < 747 then (if j < 746 then (if j = 745 then 0x55ce941a0ab5d8f4c3557897bffd401eadf else 0) else (if j = 746 then 0x66cf6301d0d35a8553246ad4effd602f6e6 else 0)) else (if j < 749 then (if j = 747 then 0x608ea710fec39af3ff7a7853cffd2f28f04 else 0) else (if j = 749 then 0x7dd0e3eccaf6dda5672a618e4ffd7b42711 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 593 then (if j < 541 then (if j < 531 then (if j < 505 then (if j < 504 then (if j = 503 then 0x800018fd3463e958425870dc38224f82619 else 0) else (if j = 504 then 0x8000192d776465189237755d67b64186210 else 0)) else (if j < 506 then (if j = 505 then 0x800017ed4e77279832556c5c97fa618361a else 0) else (if j = 506 then 0x80001885996c2617326676dd27925781e12 else 0))) else (if j < 533 then (if j < 532 then (if j = 531 then 0x8000150a925fa029be40596208d5ab8aa6e else 0) else (if j = 532 then 0x800015e2475da2f8c66d56a20881c987a7f else 0)) else (if j < 537 then (if j = 533 then 0x8000147e7a5d20aa1667572188f99e8c27c else 0) else (if j < 540 then (if j = 537 then 0x80001a65a2741da6ee636dd9fa89c47ce56 else 0) else (if j = 540 then 0x80001989c07fe1b62e3d6fd85a99c67c663 else 0))))) else (if j < 548 then (if j < 545 then (if j < 543 then (if j = 541 then 0x800019494f77a3175a7e721999c9d980a56 else 0) else (if j = 543 then 0x80001666254f6338f29850e1f8a1cf87e8a else 0)) else (if j < 547 then (if j = 545 then 0x800016bdec5aa54812a35421785ddf85a91 else 0) else (if j = 547 then 0x8000174e2f5be177da8455621845dd85e87 else 0))) else (if j < 552 then (if j < 550 then (if j = 548 then 0x800017edea59e3073ab653e1a821e88469b else 0) else (if j = 550 then 0x80001612445e5fd9068355e168adb988e8b else 0)) else (if j < 557 then (if j = 552 then 0x800017de0c4d21380eb44fa21865e286292 else 0) else (if j < 592 then (if j = 557 then 0x80001835f96aa0b74e76675a59cdda7f677 else 0) else (if j = 592 then 0x80360505a59d823ffe7e5b251752549f993 else 0)))))) else (if j < 631 then (if j < 622 then (if j < 620 then (if j < 619 then (if j = 593 then 0x803635b5bf9f052ffe02576467de67941a5 else 0) else (if j = 619 then 0x803ff931306dde8c49cea0ec866283305d7 else 0)) else (if j < 621 then (if j = 620 then 0x803ff97107819e4ca181a42c55eeab301c7 else 0) else (if j = 621 then 0x803ff9b4e88d1e4ca55f99ed6692902e1d9 else 0))) else (if j < 624 then (if j < 623 then (if j = 622 then 0x803ff824a280227e39929bed9662932b1e7 else 0) else (if j = 623 then 0x803ff838cb6863fcb212a12e25f27f311db else 0)) else (if j < 625 then (if j = 624 then 0x803ff8c0f073dcde9593a36c065aa12add5 else 0) else (if j < 628 then (if j = 625 then 0x803ff7bc5d6f25ae81eea36e35aaa12e5d2 else 0) else (if j = 628 then 0x803ff8704277a42de5fc9b2f96367d2dde0 else 0))))) else (if j < 639 then (if j < 636 then (if j < 632 then (if j = 631 then 0x803ffa50d55ba01c76049c3045a69536db3 else 0) else (if j = 632 then 0x803ff82ca6749e7dba15a82f448adb37997 else 0)) else (if j < 638 then (if j = 636 then 0x8000194d6e819c8a2dde9ed36b192286a4c else 0) else (if j = 638 then 0x8000196dbb6ce2bad5509a930b514384a3d else 0))) else (if j < 658 then (if j < 645 then (if j = 639 then 0x800018fd986a64badd7796534b593987645 else 0) else (if j = 645 then 0x80001a2d7678991a71eda513bab92786643 else 0)) else (if j < 707 then (if j = 658 then 0x800015ae0077cc9d5a91ab1dd8a52a6368b else 0) else (if j < 710 then (if j = 707 then 0x800018c54f9616a9d642a2131ae51089a55 else 0) else (if j = 710 then 0x800019710e9dcc7966fcb01539450595e3e else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 481 oHint uHint (481+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 481 oHint uHint (481+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 481 oHint uHint (481+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 481 oHint uHint (481+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 481 oHint uHint (481+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 481 oHint uHint (481+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 481 oHint uHint (481+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 481 oHint uHint (481+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 481 oHint uHint (481+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 481 oHint uHint (481+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 481 oHint uHint (481+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 481 oHint uHint (481+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 481 oHint uHint (481+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 481 oHint uHint (481+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 481 oHint uHint (481+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 481 oHint uHint (481+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 481 oHint uHint (481+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 481 oHint uHint (481+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 481 oHint uHint (481+k)) 288 14 := by
  decide +kernel


theorem checked : Rows 481 482 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288)))))

end Row481

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
