import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row480

private def oHint (j : Nat) : Nat := (if j < 696 then (if j = 691 then 0x1ed3f7b9e996d37223ffa399affcef096ab else 0) else (if j < 702 then (if j = 696 then 0x309206de099cd6429fb595d7bffcfd18eba else 0) else (if j = 702 then 0x428fc58a1bab56f3738289153ffd1a22ad5 else 0)))

private def uHint (j : Nat) : Nat := (if j < 557 then (if j < 540 then (if j < 506 then (if j < 504 then (if j = 503 then 0x800018cd426929483a476f5e974e8b8e1c6 else 0) else (if j < 505 then (if j = 504 then 0x8000190d846924e89225732036d281915b9 else 0) else (if j = 505 then 0x800017b15a7ce7982a47699f271e9f8edc8 else 0))) else (if j < 533 then (if j = 506 then 0x80001855a971a5f71259745fd6b6978cdbd else 0) else (if j < 537 then (if j = 533 then 0x800014fa725ca1b9ce515b231749fb93a46 else 0) else (if j = 537 then 0x80001a4d8b6fdf27565f72dbe8f9fe8c212 else 0)))) else (if j < 545 then (if j < 541 then (if j = 540 then 0x80001969a97be2f6a239759a3901ff8ba1e else 0) else (if j < 543 then (if j = 541 then 0x8000193934732497c67b765bd83e148fa0e else 0) else (if j = 543 then 0x800016d6214fa438a27f5523a6ea2b8fa52 else 0))) else (if j < 548 then (if j = 545 then 0x8000173dea5b2637b68758a366963f8d655 else 0) else (if j < 552 then (if j = 548 then 0x80001861e65aa426e69b5823b662478be5e else 0) else (if j = 552 then 0x8000183e074da267c69b53a3f6b63d8da59 else 0))))) else (if j < 638 then (if j < 631 then (if j < 593 then (if j = 557 then 0x80001821df672227ba706b5c7846148da35 else 0) else (if j < 630 then (if j = 593 then 0x803895b1b8a3c01ff24b5567e6ceba9fd3b else 0) else (if j = 630 then 0x803ff988a7775f2aea6688b50606913d588 else 0))) else (if j < 632 then (if j = 631 then 0x803ffa00c26a9f1c0a1c81b436ee6f381ac else 0) else (if j < 636 then (if j = 632 then 0x803ff7e8907d9e8d76298df435aabd3a17d else 0) else (if j = 636 then 0x8000192d927d9d2a25d3a39818d19394dd6 else 0)))) else (if j < 658 then (if j < 639 then (if j = 638 then 0x80001959d36a62cad94fa1172909aa949cd else 0) else (if j < 645 then (if j = 639 then 0x800018e9b566e4eadd709d174919a1969d8 else 0) else (if j = 645 then 0x80001a059674d9ca6de3a95808ad8d931d8 else 0))) else (if j < 707 then (if j = 658 then 0x80001651e17bce7c26a5a2e057a5826be4c else 0) else (if j < 710 then (if j = 707 then 0x8000189d779197a9be33a5d8489d88969db else 0) else (if j = 710 then 0x800019294098ce192ae7b09838613e93a14 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 480 oHint uHint (480+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 480 oHint uHint (480+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 480 oHint uHint (480+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 480 oHint uHint (480+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 480 oHint uHint (480+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 480 oHint uHint (480+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 480 oHint uHint (480+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 480 oHint uHint (480+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 480 oHint uHint (480+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 480 oHint uHint (480+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 480 oHint uHint (480+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 480 oHint uHint (480+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 480 oHint uHint (480+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 480 oHint uHint (480+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 480 oHint uHint (480+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 480 oHint uHint (480+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 480 oHint uHint (480+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 480 oHint uHint (480+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 480 oHint uHint (480+k)) 288 15 := by
  decide +kernel


theorem checked : Rows 480 481 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288)))))

end Row480

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
