import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row431

private def oHint (j : Nat) : Nat := (if j < 683 then (if j < 676 then (if j = 674 then 0x9bf41589edb0d533dba08b0f6ffd1526b21 else 0) else (if j = 676 then 0x9bb46511e2b593349fa18690affd1f1c740 else 0)) else (if j < 687 then (if j = 683 then 0x9a334469ddc754b487787e0ddffd2a2d740 else 0) else (if j = 687 then 0x97f20435b9ce95b5035e76ce6ffd382f740 else 0)))

private def uHint (j : Nat) : Nat := (if j < 601 then (if j < 494 then (if j < 488 then (if j < 466 then (if j = 464 then 0x803a5575d248bff44ea454a67513d664d9a else 0) else (if j < 487 then (if j = 466 then 0x8000191e0155ed2372a78896db31a755a9b else 0) else (if j = 487 then 0x800018d97496e3e731f25b6047c68a80219 else 0))) else (if j < 491 then (if j < 489 then (if j = 488 then 0x80001959d580623701f366a0a74e7d81a0b else 0) else (if j = 489 then 0x800019f976806437b1de609ff7da6f81a19 else 0)) else (if j < 493 then (if j = 491 then 0x800019616881a84769dd5f5e1832808021b else 0) else (if j = 493 then 0x80001931bc6fe2f7da14661ef78e688521e else 0)))) else (if j < 537 then (if j < 499 then (if j < 495 then (if j = 494 then 0x800018e13d86e7f71e295b9dc83a7d7fa30 else 0) else (if j = 495 then 0x800017e96e8ca79736205b9d980e8e81227 else 0)) else (if j < 520 then (if j = 499 then 0x80001839398566783a2e599d583a7184639 else 0) else (if j = 520 then 0x80001566bb562258f6364c23d7363085282 else 0))) else (if j < 576 then (if j < 575 then (if j = 537 then 0x80001ae2089850f4b2a589a21a454b51697 else 0) else (if j = 575 then 0x803ff56dd0750cdc57203c34b6eaa19ad02 else 0)) else (if j < 577 then (if j = 576 then 0x803ff569d0810b9c53073f734722b391d11 else 0) else (if j = 577 then 0x803ff609a77106cd674d3bf24752a999d0c else 0))))) else (if j < 627 then (if j < 621 then (if j < 605 then (if j < 603 then (if j = 601 then 0x800018a60c52e516d6764c2436be657f67d else 0) else (if j = 603 then 0x800018360c4d64973e974b6366da5380292 else 0)) else (if j < 620 then (if j = 605 then 0x8000188e1059e715ee744e64b66a717d67e else 0) else (if j = 620 then 0x8035f80e37e6ce57bd6a79922ffd505f228 else 0))) else (if j < 624 then (if j < 622 then (if j = 621 then 0x8035e88a29e311d7813d7a11fffd4c5e62f else 0) else (if j = 622 then 0x8034f7a9ece3d358d53e7c121ffd515c62a else 0)) else (if j < 626 then (if j = 624 then 0x803507ca05e70e090d597812cffd5d5b228 else 0) else (if j = 626 then 0x803617f5f3e48fe8b5617ad24ffd515ea24 else 0)))) else (if j < 667 then (if j < 647 then (if j < 629 then (if j = 627 then 0x8035b7b5efeb0e49c52e79126ffd5d5aa2e else 0) else (if j = 629 then 0x8034d731b9e94ffa59497a52cffd6059624 else 0)) else (if j < 658 then (if j = 647 then 0x803ff5698b8089fd2f2d3fb147aab08f119 else 0) else (if j = 658 then 0x803ff5652a8541cda7df48b186b2ae9acff else 0))) else (if j < 762 then (if j < 668 then (if j = 667 then 0x80001995a479d7c9a22ba497f8898289227 else 0) else (if j = 668 then 0x8000189993809aaa4e08a016a8c57c8f22d else 0)) else (if j < 779 then (if j = 762 then 0x803ff412da9a9e970a108e7383c9c4789fe else 0) else (if j = 779 then 0x803507579c779539f4e06f3ff5de195316b else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 431 oHint uHint (431+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 431 oHint uHint (431+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 431 oHint uHint (431+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 431 oHint uHint (431+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 431 oHint uHint (431+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 431 oHint uHint (431+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 431 oHint uHint (431+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 431 oHint uHint (431+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 431 oHint uHint (431+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 431 oHint uHint (431+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 431 oHint uHint (431+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 431 oHint uHint (431+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 431 oHint uHint (431+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 431 oHint uHint (431+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 431 oHint uHint (431+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 431 oHint uHint (431+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 431 oHint uHint (431+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 431 oHint uHint (431+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 431 oHint uHint (431+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 431 oHint uHint (431+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 431 oHint uHint (431+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 431 oHint uHint (431+k)) 336 16 := by
  decide +kernel


theorem checked : Rows 431 432 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 pass192) (append_segment pass208 (append_segment pass224 pass240))) (append_segment (append_segment pass256 (append_segment pass272 pass288)) (append_segment pass304 (append_segment pass320 pass336)))))

end Row431

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
