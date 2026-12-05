import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row460

private def oHint (j : Nat) : Nat := (if j < 625 then (if j < 622 then (if j < 620 then (if j = 619 then 0x8ff646d104ffe1e8c4dbd58b07976a754e7 else 0) else (if j < 621 then (if j = 620 then 0x87f7068ce6ffdf0a1cdae10a67df437f0b4 else 0) else (if j = 621 then 0x91b54730fcffe348b0b8d1cb679b7273ced else 0))) else (if j < 623 then (if j = 622 then 0x97341670fcffe48898dec28ca7efa46c4ec else 0) else (if j < 624 then (if j = 623 then 0x9475d6a8f5ffe1d8c4f6cb0cd7eb936c0da else 0) else (if j = 624 then 0x8d34c634f8ffe079190fc90bd7c382794d9 else 0)))) else (if j < 628 then (if j < 626 then (if j = 625 then 0x8ff5261ccfffe089b116c60d983b9b6f8b9 else 0) else (if j < 627 then (if j = 626 then 0x8cf596e8c8ffe009cce8d14c57f777760bc else 0) else (if j = 627 then 0x8e33d69ce7ffe19938ebc64c57c782784e0 else 0))) else (if j < 629 then (if j = 628 then 0x99b3e708e8ffe3f7e506b74e37dbce664f0 else 0) else (if j < 632 then (if j = 629 then 0x92b30610ebffe208f517b90da803ac714e2 else 0) else (if j = 632 then 0x7b7a26d0c8ffd43b0558f50967ef5882c4e else 0)))))

private def uHint (j : Nat) : Nat := (if j < 557 then (if j < 542 then (if j < 539 then (if j < 538 then (if j = 537 then 0x803966f5ca52da9f05c44cd73579f9ffdfd else 0) else (if j = 538 then 0x8039a60d8b4d202f11f64cd735b9f7ffdea else 0)) else (if j < 541 then (if j = 539 then 0x803946015f615f8ef5e64a981589fbffdee else 0) else (if j = 541 then 0x803a75752c5d22df220d4a5805a1f9ffde7 else 0))) else (if j < 555 then (if j < 554 then (if j = 542 then 0x80395489915e22df25dd4f1785b5f7ffddc else 0) else (if j = 554 then 0x8039b5f6054c5d7f4da25056c599f3ffdf2 else 0)) else (if j < 556 then (if j = 555 then 0x803935563d5b5b3f3d7d52d6c565faffdef else 0) else (if j = 556 then 0x803a44f1954ca43f89d84e9745d1ecffde2 else 0)))) else (if j < 561 then (if j < 559 then (if j < 558 then (if j = 557 then 0x8039d45df85ade0f35d85196c57a04ffde1 else 0) else (if j = 558 then 0x803943e1f8649fef3daf5297157dfeffddc else 0)) else (if j < 560 then (if j = 559 then 0x803a7309d360631f85d651d71595fdffdd7 else 0) else (if j = 560 then 0x803a547e244ee0afad8c5316a5a5f0ffde4 else 0))) else (if j < 714 then (if j < 595 then (if j = 561 then 0x803a7559b359a04f4db94d97858df4ffdef else 0) else (if j = 595 then 0x803b7721319a292ffc0b911409aed8a28b0 else 0)) else (if j < 723 then (if j = 714 then 0x80108ffd0e302865e242851e06fa0a7aa52 else 0) else (if j = 723 then 0x800b4ffcf939a735ee40871de66e167a664 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 460 oHint uHint (460+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 460 oHint uHint (460+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 460 oHint uHint (460+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 460 oHint uHint (460+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 460 oHint uHint (460+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 460 oHint uHint (460+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 460 oHint uHint (460+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 460 oHint uHint (460+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 460 oHint uHint (460+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 460 oHint uHint (460+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 460 oHint uHint (460+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 460 oHint uHint (460+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 460 oHint uHint (460+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 460 oHint uHint (460+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 460 oHint uHint (460+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 460 oHint uHint (460+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 460 oHint uHint (460+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 460 oHint uHint (460+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 460 oHint uHint (460+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 460 oHint uHint (460+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 460 oHint uHint (460+k)) 320 3 := by
  decide +kernel


theorem checked : Rows 460 461 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320)))))

end Row460

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
