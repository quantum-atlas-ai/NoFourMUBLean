import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row625

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 668 then (if j < 644 then (if j < 639 then (if j < 636 then (if j < 634 then (if j = 633 then 0x803ffb55b857eaf619e845193ba20db4186 else 0) else (if j = 634 then 0x803ffbf5dc52ea94b6114617cbbe37b0577 else 0)) else (if j < 637 then (if j = 636 then 0x8000155d4b99e9687a4838942a421ba16a9 else 0) else (if j < 638 then (if j = 637 then 0x800015dd1ea7e4890a4a3592ea5a30a529c else 0) else (if j = 638 then 0x80001619948be978f1e93f55d9fe1d9c296 else 0)))) else (if j < 641 then (if j < 640 then (if j = 639 then 0x800015155d8aace91e2138951a4212a0aa8 else 0) else (if j = 640 then 0x80001629359ae3ca161e37138a3235a5290 else 0)) else (if j < 642 then (if j = 641 then 0x80001484dea4e7f99e8c2f11fa9e25ab6a8 else 0) else (if j < 643 then (if j = 642 then 0x80001588fea1e4c8fa9633d2aa422aa82a9 else 0) else (if j = 643 then 0x80001550b3afe269e2a52d10fa9639ae2a0 else 0))))) else (if j < 662 then (if j < 659 then (if j < 645 then (if j = 644 then 0x80001620daad5f593ab03251ba3e3caaa9e else 0) else (if j = 645 then 0x8000167568916648a22f3f5589ea1f9d698 else 0)) else (if j < 660 then (if j = 659 then 0x80001841c4805a08567660e0d8999f9da31 else 0) else (if j < 661 then (if j = 660 then 0x80001849fd76df47ae3664a0c8bdac9e20a else 0) else (if j = 661 then 0x800017e9cb851ec71676625f98c9c49ee0a else 0)))) else (if j < 665 then (if j < 663 then (if j = 662 then 0x80001935b38c5827c25c65209895b395230 else 0) else (if j < 664 then (if j = 663 then 0x80001815c685d57822c15f20d841a69d249 else 0) else (if j = 664 then 0x800018f5ce825c17824a662088adb399a17 else 0))) else (if j < 666 then (if j = 665 then 0x80001949e992dca721e66820d905c68f608 else 0) else (if j < 667 then (if j = 666 then 0x800018b1ff8b5617a65c64a1c879b39422a else 0) else (if j = 667 then 0x800019161887dcd6be076b61a8c5c0919fa else 0)))))) else (if j < 709 then (if j < 689 then (if j < 677 then (if j < 669 then (if j = 668 then 0x800017fa118a5e873613666148f9bf955fc else 0) else (if j = 669 then 0x800017f1d192daa68e9b61dfd899d599219 else 0)) else (if j < 683 then (if j = 677 then 0x80396711cb6f17a61bb24f2146219566fff else 0) else (if j < 685 then (if j = 683 then 0x803956959c85568623b84fe185f9ab613ff else 0) else (if j = 685 then 0x803957993281d8e677b54fa2962d985efff else 0)))) else (if j < 697 then (if j < 691 then (if j = 689 then 0x803ffcd562662aa545e13d193b9e2caf997 else 0) else (if j = 691 then 0x803ffc45c15ea6e4ba224419bb5635b2574 else 0)) else (if j < 707 then (if j = 697 then 0x803ffda14b4da795a63e425bbbc616aad7a else 0) else (if j < 708 then (if j = 707 then 0x800014812ea86708768836522a861ea72a8 else 0) else (if j = 708 then 0x80001540e3b69d29aac232905a9638ade94 else 0))))) else (if j < 766 then (if j < 763 then (if j < 711 then (if j = 709 then 0x800013c0c6b224a956ea2e101ac226b0eaa else 0) else (if j = 711 then 0x80001b85de42a2f7922388d8459a5188280 else 0)) else (if j < 764 then (if j = 763 then 0x80001e6a230ae4f6e60d8e57a5924289e80 else 0) else (if j < 765 then (if j = 764 then 0x800a6e8e4000633706268b9a863a178965f else 0) else (if j = 765 then 0x800d9e664d0065b69a16895a86be178864c else 0)))) else (if j < 775 then (if j < 769 then (if j = 766 then 0x800019a9283aa41a72a792d3345a878eeaf else 0) else (if j < 772 then (if j = 769 then 0x80001db2051860879a3e8c98953a3b89e91 else 0) else (if j = 772 then 0x80001cd21c13e38796428e16f5a65386a81 else 0))) else (if j < 776 then (if j = 775 then 0x80001bde14372486b62289d755ea5186e7e else 0) else (if j < 777 then (if j = 776 then 0x80001d3202255f87aa3991d8656a368967b else 0) else (if j = 777 then 0x80001d7a1021e3072e0c965815ae338766b else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 625 oHint uHint (625+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 625 oHint uHint (625+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 625 oHint uHint (625+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 625 oHint uHint (625+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 625 oHint uHint (625+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 625 oHint uHint (625+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 625 oHint uHint (625+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 625 oHint uHint (625+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 625 oHint uHint (625+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 625 oHint uHint (625+k)) 144 14 := by
  decide +kernel


theorem checked : Rows 625 626 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144))))

end Row625

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
