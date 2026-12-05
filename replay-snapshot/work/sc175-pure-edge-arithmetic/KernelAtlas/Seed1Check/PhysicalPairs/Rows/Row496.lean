import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row496

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 657 then (if j < 631 then (if j < 544 then (if j < 519 then (if j = 510 then 0x8000182d65669c0b0674942d95d58b57a74 else 0) else (if j < 531 then (if j = 519 then 0x803ff736079dd18b21d383d788f6da4ba34 else 0) else (if j = 531 then 0x80001826d496d4fa9cd3782b9ad0ce9d171 else 0))) else (if j < 583 then (if j < 551 then (if j = 544 then 0x800018a64496198a4d127c6a6a20ed9c984 else 0) else (if j = 551 then 0x80001b3a848dcd69a13b716daa4cdc9a186 else 0)) else (if j < 630 then (if j = 583 then 0x80001792378f07bdd1b179a7e989179c5ba else 0) else (if j = 630 then 0x80001642668952c65f3058b19998eb6fe6f else 0)))) else (if j < 653 then (if j < 632 then (if j = 631 then 0x8000182a606458b8427861714944f76ee5c else 0) else (if j < 649 then (if j = 632 then 0x800013127ea4862acf1956b1d9a4c379275 else 0) else (if j = 649 then 0x8000172a278d466f15a67c28b960fb9bdca else 0))) else (if j < 655 then (if j < 654 then (if j = 653 then 0x8000172e2996044ee1ad79e7796d169fdba else 0) else (if j = 654 then 0x80001712139987be21b8786829a1199a9ba else 0)) else (if j < 656 then (if j = 655 then 0x800666ee2596401fadd17b27692130981ce else 0) else (if j = 656 then 0x8005964e209ec01fb9da78a749394298dbf else 0))))) else (if j < 666 then (if j < 662 then (if j < 659 then (if j = 657 then 0x8009d6ea079f401fc1c77ba608fd4d969d2 else 0) else (if j < 661 then (if j = 659 then 0x80365675a2e395762e505e632ffd305edac else 0) else (if j = 661 then 0x803636318be4d8e56e6d5ca3affd335f9a5 else 0))) else (if j < 664 then (if j < 663 then (if j = 662 then 0x8036b7a99fe992d5aa375b22cffd2f641ae else 0) else (if j = 663 then 0x8036e67da4e65285da845f222ffd3f615a0 else 0)) else (if j < 665 then (if j = 664 then 0x8035e73da5e695d586315ba2fffd2f631ac else 0) else (if j = 665 then 0x8036c7e9b9e75515c1ea5a238ffd1e639ba else 0)))) else (if j < 669 then (if j < 667 then (if j = 666 then 0x80368765cee790e5ee2f5ea21ffd32635ab else 0) else (if j < 668 then (if j = 667 then 0x803627a5d2e754d561ff5ca29ffd2c64dac else 0) else (if j = 668 then 0x8036a6a5c4e356f5ea1b5e636ffd275f9af else 0))) else (if j < 710 then (if j < 670 then (if j = 669 then 0x8037269594e755e51e835ca2dffd3a625a1 else 0) else (if j = 670 then 0x80380725b1ec164436645ce24ffd3a6619a else 0)) else (if j < 743 then (if j = 710 then 0x803ff25dd79f5a65fbf2c75ba8da0c8fca7 else 0) else (if j = 743 then 0x80379ead9a7ad864ba1bffe0e6c9545a982 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 496 oHint uHint (496+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 496 oHint uHint (496+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 496 oHint uHint (496+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 496 oHint uHint (496+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 496 oHint uHint (496+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 496 oHint uHint (496+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 496 oHint uHint (496+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 496 oHint uHint (496+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 496 oHint uHint (496+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 496 oHint uHint (496+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 496 oHint uHint (496+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 496 oHint uHint (496+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 496 oHint uHint (496+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 496 oHint uHint (496+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 496 oHint uHint (496+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 496 oHint uHint (496+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 496 oHint uHint (496+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 496 oHint uHint (496+k)) 272 15 := by
  decide +kernel


theorem checked : Rows 496 497 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272)))))

end Row496

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
