import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row490

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 653 then (if j < 583 then (if j < 544 then (if j < 519 then (if j = 510 then 0x8000181d7165dc8af26c94ea8585ba65652 else 0) else (if j < 531 then (if j = 519 then 0x803ff729fea18f5afdfd9594f89afb62db0 else 0) else (if j = 531 then 0x800017f6e49753bae8cd7ea9bb20eaabd0e else 0))) else (if j < 581 then (if j < 551 then (if j = 544 then 0x800018764f97588a8d0c81e8da64ffa7d39 else 0) else (if j = 551 then 0x80001b12928e4c19f13676abaaa0f5a852d else 0)) else (if j < 582 then (if j = 581 then 0x800017fe288a0cfce5a37de6c9bd30a1d7e else 0) else (if j = 582 then 0x800018261f8d0c7c99af7d65c9b93da5576 else 0)))) else (if j < 648 then (if j < 631 then (if j < 630 then (if j = 583 then 0x80001796398fc5ddd5c97ba739c138a456d else 0) else (if j = 630 then 0x80001666718752569b1b5f2fa8f1137aa4c else 0)) else (if j < 632 then (if j = 631 then 0x800018266b6458086a6d676f68a5217963b else 0) else (if j = 632 then 0x8000134a89a2060aef035cf02904ea82a54 else 0))) else (if j < 650 then (if j < 649 then (if j = 648 then 0x800017062d87cc0d91c87ea6e97d3aa317a else 0) else (if j = 649 then 0x8000172e278dc55ef9bb7ea7c99122a3d7d else 0)) else (if j < 651 then (if j = 650 then 0x8000176dfe904d3d6db07f26099538a497c else 0) else (if j = 651 then 0x8000176a0d978d1c49d07a6619e153a256a else 0))))) else (if j < 663 then (if j < 657 then (if j < 655 then (if j < 654 then (if j = 653 then 0x8000172a2a97c1cf0dc47ce6b9a13aa8d66 else 0) else (if j = 654 then 0x8000170a139a864e0dd17aa749dd3da2d6c else 0)) else (if j < 656 then (if j = 655 then 0x8007a7022296001f45ea7de659315a9dd8f else 0) else (if j = 656 then 0x800756621c9e401f51f37c2619496e9e57e else 0))) else (if j < 661 then (if j < 659 then (if j = 657 then 0x800b26fa049e401f61e27ea4f909749b999 else 0) else (if j = 659 then 0x80352685a9df55360a615d212ffd5a6f168 else 0)) else (if j < 662 then (if j = 661 then 0x8035264592e0d8854e7d5b61affd5c6fd61 else 0) else (if j = 662 then 0x803587b1a7e512b58a4859e0cffd597396b else 0)))) else (if j < 668 then (if j < 665 then (if j < 664 then (if j = 663 then 0x8035b691ace1d265be915de03ffd697115d else 0) else (if j = 664 then 0x8034d749ace2559566435a611ffd5873167 else 0)) else (if j < 666 then (if j = 665 then 0x8035a7f1bfe314d59dff58a18ffd4873577 else 0) else (if j = 666 then 0x80356775d3e350c5ce415d203ffd5c73167 else 0))) else (if j < 710 then (if j < 669 then (if j = 668 then 0x803596b9c8df5695c6305c618ffd4f6f96f else 0) else (if j = 669 then 0x8035f6a99ce315b502915b60dffd6271d5f else 0)) else (if j < 743 then (if j = 710 then 0x803ff269d49cdb65e7f2cadc08c2319505f else 0) else (if j = 743 then 0x80368e519a7c1814a638ffdf56798f6a535 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 490 oHint uHint (490+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 490 oHint uHint (490+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 490 oHint uHint (490+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 490 oHint uHint (490+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 490 oHint uHint (490+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 490 oHint uHint (490+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 490 oHint uHint (490+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 490 oHint uHint (490+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 490 oHint uHint (490+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 490 oHint uHint (490+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 490 oHint uHint (490+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 490 oHint uHint (490+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 490 oHint uHint (490+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 490 oHint uHint (490+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 490 oHint uHint (490+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 490 oHint uHint (490+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 490 oHint uHint (490+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 490 oHint uHint (490+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 490 oHint uHint (490+k)) 288 5 := by
  decide +kernel


theorem checked : Rows 490 491 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288)))))

end Row490

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
