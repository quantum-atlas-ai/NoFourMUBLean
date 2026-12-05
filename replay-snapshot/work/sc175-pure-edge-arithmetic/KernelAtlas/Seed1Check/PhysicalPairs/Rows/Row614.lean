import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row614

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 657 then (if j < 645 then (if j < 640 then (if j < 638 then (if j < 637 then (if j = 636 then 0x800018ca3a8ce28671a08224a9d18d8bd7b else 0) else (if j = 637 then 0x800019421e98ddc6d1a4802499b58c88d97 else 0)) else (if j < 639 then (if j = 638 then 0x8000194e5881a3771d5584e5b9e16a8b183 else 0) else (if j = 639 then 0x800018b23d7ba54755828224a9c97590584 else 0))) else (if j < 642 then (if j < 641 then (if j = 640 then 0x8000199216871bc8619d7f24f95563905b9 else 0) else (if j = 641 then 0x80001865f98d9f27a1e17c23c97d85925a4 else 0)) else (if j < 643 then (if j = 642 then 0x800018fdfb8e1b774a097ea3e9218b929a7 else 0) else (if j < 644 then (if j = 643 then 0x800018fdd696d8f7ea0c7aa3992986919c3 else 0) else (if j = 644 then 0x8000196dde98d5278e377d63c8c58d915c8 else 0))))) else (if j < 652 then (if j < 648 then (if j < 647 then (if j = 645 then 0x8000199e35845f0709a683e4b969838d992 else 0) else (if j = 647 then 0x8000155a7b8c190976146ea88920e99ce16 else 0)) else (if j < 649 then (if j = 648 then 0x8000151e798991ba22786ca85900dda6a10 else 0) else (if j < 651 then (if j = 649 then 0x800014e28491d06ac6476be8f95cd2a4a05 else 0) else (if j = 651 then 0x80001602569393a8d2706ee7c958f49c60c else 0)))) else (if j < 654 then (if j < 653 then (if j = 652 then 0x800015c6578c120922a16ea768f8f2a2e13 else 0) else (if j = 653 then 0x800015aa558e46ab42cd6b671904efacdff else 0)) else (if j < 655 then (if j = 654 then 0x8000153a6e97903a16606da8a988d8a0a02 else 0) else (if j < 656 then (if j = 655 then 0x800014d67196436c3ebb6aa8b968c9ac9f6 else 0) else (if j = 656 then 0x8001d4ae5699001cbaea6c67993cdbae9f5 else 0)))))) else (if j < 747 then (if j < 710 then (if j < 707 then (if j < 672 then (if j = 657 then 0x8002a54a3f9a801ca2d96ce6e964f1aa5ef else 0) else (if j = 672 then 0x803ffb4dd5286c873a2358a4fe014083581 else 0)) else (if j < 708 then (if j = 707 then 0x8000180e359adf1639e17da459ada28b186 else 0) else (if j < 709 then (if j = 708 then 0x800018a5fba21207b64f772388bda18f9d8 else 0) else (if j = 709 then 0x80001799f09ad9e74e5077e359219d939b3 else 0)))) else (if j < 742 then (if j < 741 then (if j = 710 then 0x800017d60d92d876de7974608869f194dc6 else 0) else (if j = 741 then 0x800019f11d66a5f85e559e9a74de1983682 else 0)) else (if j < 743 then (if j = 742 then 0x80001a38ea4d65895aa19f99847a2780ea0 else 0) else (if j < 746 then (if j = 743 then 0x80001a6137666448da1ba01a94ea0a83685 else 0) else (if j = 746 then 0x8031bdb4017adcf5637d58a235e9917539f else 0))))) else (if j < 753 then (if j < 750 then (if j < 749 then (if j = 747 then 0x80330e0001749d455f7f58a225c97678fb3 else 0) else (if j = 749 then 0x80313ffc16551f54f3655b22a6258078b82 else 0)) else (if j < 751 then (if j = 750 then 0x802ecffc9d2da2458f2860a336a58279b3c else 0) else (if j < 752 then (if j = 751 then 0x8034bffcf5122354cf5b5764760548787b5 else 0) else (if j = 752 then 0x8000195d4358a489f23f9bdac4da0f8129b else 0)))) else (if j < 756 then (if j < 755 then (if j = 753 then 0x800019796661248a1de79c9b54fa028268e else 0) else (if j = 755 then 0x80001981554e608b0e4599dac4d1ff80ab7 else 0)) else (if j < 758 then (if j = 756 then 0x800018cd9a4a213ae23f975af536017e6ab else 0) else (if j < 760 then (if j = 758 then 0x800019e5395f61d8e2799b9a54fe1182294 else 0) else (if j = 760 then 0x800019117d47a32baa059a9b34e1ff7eeae else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 614 oHint uHint (614+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 614 oHint uHint (614+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 614 oHint uHint (614+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 614 oHint uHint (614+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 614 oHint uHint (614+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 614 oHint uHint (614+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 614 oHint uHint (614+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 614 oHint uHint (614+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 614 oHint uHint (614+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 614 oHint uHint (614+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 614 oHint uHint (614+k)) 160 9 := by
  decide +kernel


theorem checked : Rows 614 615 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160))))

end Row614

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
