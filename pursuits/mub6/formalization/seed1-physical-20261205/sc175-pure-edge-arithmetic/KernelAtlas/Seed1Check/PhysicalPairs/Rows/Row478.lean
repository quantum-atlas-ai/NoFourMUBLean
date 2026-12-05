import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row478

private def oHint (j : Nat) : Nat := (if j < 695 then (if j < 689 then (if j < 635 then (if j < 634 then (if j = 633 then 0x2417b811af8ad5137be2a29eceed16006a1 else 0) else (if j = 634 then 0x225648d1ab83964277ffae9cbeed060169b else 0)) else (if j < 688 then (if j = 635 then 0x25940891c382d6d28feca51c5f88eb006c0 else 0) else (if j = 688 then 0x33d29799d98f18b277cc9b591ffd050e2b1 else 0))) else (if j < 691 then (if j < 690 then (if j = 689 then 0x2c148709c593d5c33fef9bdacffd1b00eb1 else 0) else (if j = 690 then 0x2d13f65de89ad463d7cf919c9fd929006bc else 0)) else (if j < 692 then (if j = 691 then 0x269417c9e089946323e9a39d6ee91f006ab else 0) else (if j < 694 then (if j = 692 then 0x39120569fba1d3a483be8b5a1ffd46032d0 else 0) else (if j = 694 then 0x3f51468df99898f3379a8ed86ffd16162bf else 0))))) else (if j < 699 then (if j < 697 then (if j < 696 then (if j = 695 then 0x4ad184f206abd7848b6d81179ffd481b6c2 else 0) else (if j = 696 then 0x2d10a6ee04915592e3db989b1ffd0800ecc else 0)) else (if j < 698 then (if j = 697 then 0x30928729d28dd4a3dfdc9c9b2f651b006d1 else 0) else (if j = 698 then 0x39d06799d486183317d39997fffd0308ee0 else 0))) else (if j < 702 then (if j < 701 then (if j = 699 then 0x384f967600919653a7c09159effd0a04aee else 0) else (if j = 701 then 0x468fa735c99a1a230f928cd70ffd041b2db else 0)) else (if j < 703 then (if j = 702 then 0x408ea5961f9f5653c79d8a58cffd260dade else 0) else (if j < 705 then (if j = 703 then 0x4dcff44e0db216c4fb677c979ffd4816ae8 else 0) else (if j = 705 then 0x4cce859dd6a916c4678f85967ffd3012efa else 0))))))

private def uHint (j : Nat) : Nat := (if j < 557 then (if j < 540 then (if j < 506 then (if j < 504 then (if j = 503 then 0x80001901446868980a50736007127b7e5fa else 0) else (if j < 505 then (if j = 504 then 0x8000193d86686448622f7761769671825ef else 0) else (if j = 505 then 0x800017ed5d7ba6e7fa506e6086e28f7f9fa else 0))) else (if j < 533 then (if j < 532 then (if j = 506 then 0x8000188daa70e546e66278e12672877e1f1 else 0) else (if j = 532 then 0x8000163e425ce3e85a6658e487321484e64 else 0)) else (if j < 537 then (if j = 533 then 0x800014e6745be179b6625923c7b5e889a63 else 0) else (if j = 537 then 0x80001a499f6e1e571a6e6d5d7949f67ca40 else 0)))) else (if j < 545 then (if j < 541 then (if j = 540 then 0x80001971bc79e23662496fdbc959f57c64c else 0) else (if j < 543 then (if j = 541 then 0x8000192d4a7123d7868b70dd687e0c80a3e else 0) else (if j = 543 then 0x800016be234f23e8929053a467561884e6d else 0))) else (if j < 550 then (if j < 548 then (if j = 545 then 0x8000171dec5aa5f7aa98572417062a82a72 else 0) else (if j = 548 then 0x80001841e959e3d6deab56e476ce328127b else 0)) else (if j < 552 then (if j = 550 then 0x8000166e3e5da0b8aa7d5823e766038626f else 0) else (if j = 552 then 0x800018260a4d2217b6ab5264b71e2982e74 else 0))))) else (if j < 636 then (if j < 593 then (if j < 575 then (if j = 557 then 0x80001821f164e1777e80669e088e0b7ee5f else 0) else (if j < 576 then (if j = 575 then 0x80001882447bd537667ca4a3581d7f5c63d else 0) else (if j = 576 then 0x8000181e568254a83e3da1e2d85d8457a4b else 0))) else (if j < 631 then (if j < 630 then (if j = 593 then 0x8038f5adaca4c03ffe50566946baa991d6b else 0) else (if j = 630 then 0x803ff9a8a46f203b1e6295b4a512b43399a else 0)) else (if j < 632 then (if j = 631 then 0x803ffa14c161a02c56168e73f60a932e5ba else 0) else (if j = 632 then 0x803ff7ec8f779f3dae279a33d4cadd2f994 else 0)))) else (if j < 658 then (if j < 639 then (if j < 638 then (if j = 636 then 0x80001955877f1c89e9e3a31938f57885616 else 0) else (if j = 638 then 0x80001981cd6b225a9d5b9f988931938460b else 0)) else (if j < 645 then (if j = 639 then 0x80001911ad67a47aa57d9b98a9418986e14 else 0) else (if j = 645 then 0x80001a2d8c76591a35f2a8d908c17585a13 else 0))) else (if j < 710 then (if j < 707 then (if j = 658 then 0x80001619ec798d3cb6a1a76057d16963a69 else 0) else (if j = 707 then 0x800018c96c9316f98644a59938c16b87e1b else 0)) else (if j < 761 then (if j = 710 then 0x8000195533998da8fef8b09838353394229 else 0) else (if j = 761 then 0x8036675fba74561a88a0893ff3f60c5bd6c else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 478 oHint uHint (478+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 478 oHint uHint (478+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 478 oHint uHint (478+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 478 oHint uHint (478+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 478 oHint uHint (478+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 478 oHint uHint (478+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 478 oHint uHint (478+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 478 oHint uHint (478+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 478 oHint uHint (478+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 478 oHint uHint (478+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 478 oHint uHint (478+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 478 oHint uHint (478+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 478 oHint uHint (478+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 478 oHint uHint (478+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 478 oHint uHint (478+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 478 oHint uHint (478+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 478 oHint uHint (478+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 478 oHint uHint (478+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 478 oHint uHint (478+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 478 oHint uHint (478+k)) 304 1 := by
  decide +kernel


theorem checked : Rows 478 479 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304)))))

end Row478

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
