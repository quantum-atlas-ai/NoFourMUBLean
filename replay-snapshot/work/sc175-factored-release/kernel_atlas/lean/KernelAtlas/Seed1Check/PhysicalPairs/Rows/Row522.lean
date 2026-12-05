import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row522

private def oHint (j : Nat) : Nat := (if j < 555 then (if j < 540 then (if j < 538 then (if j = 537 then 0xb41a197ad19596f20e870068198f0e70e2f else 0) else (if j < 539 then (if j = 538 then 0xb75a98faf48c18e1e2960067093f1570a4f else 0) else (if j = 539 then 0xb79c5976f8919831c2720067792af973a5d else 0))) else (if j < 542 then (if j < 541 then (if j = 540 then 0xb55b8996e995591156760067196f0673e44 else 0) else (if j = 541 then 0xbb5c78feff859772529f006728f7056fe71 else 0)) else (if j < 554 then (if j = 542 then 0xb8dd592b068a5a716a850066790b0573e67 else 0) else (if j = 554 then 0xb55aa92ec39119021298006749a7226fe26 else 0)))) else (if j < 559 then (if j < 557 then (if j < 556 then (if j = 555 then 0xb51bc992b996d9c1aa81006719c31772624 else 0) else (if j = 556 then 0xba9d38ceff80d9d216a800667907176fa67 else 0)) else (if j < 558 then (if j = 557 then 0xb85ad92ed58c58d1e2a80066798f206fe3b else 0) else (if j = 558 then 0xb79d396eda909ac162850066696b0f73a47 else 0))) else (if j < 561 then (if j < 560 then (if j = 559 then 0xbb9d88e2e682da11feb6006609371c6fe5c else 0) else (if j = 560 then 0xb89c48eeb88b5b021aa8006649a7306ee2c else 0)) else (if j < 710 then (if j = 561 then 0xb91c794ac48c97a272a10067596b166ea44 else 0) else (if j = 710 then 0x932c73ce3c9d6db45264006569c3a28a175 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 627 then (if j < 578 then (if j < 575 then (if j = 544 then 0x80001639b569abd74a856aa376726670254 else 0) else (if j = 575 then 0x800017d668965e0819675dafe97d3fb0d35 else 0)) else (if j < 624 then (if j = 578 then 0x80001822569617d889aa5e6fb99d4bb1122 else 0) else (if j < 625 then (if j = 624 then 0x8036d5bd8b6b52cffe2c49e8063dbaead64 else 0) else (if j = 625 then 0x8036d551636cd54ffe404ca8162db8e8567 else 0)))) else (if j < 741 then (if j < 629 then (if j = 627 then 0x8035162d597ed31ffdec4628d62dcde496d else 0) else (if j < 658 then (if j = 629 then 0x8035b5a95879147ffe0f48e87645c9e316a else 0) else (if j = 658 then 0x80001781b593d03b2e4b6ce6b9c563a8d76 else 0))) else (if j < 742 then (if j = 741 then 0x80001900f8ae6af45a4880d919de82619f0 else 0) else (if j < 743 then (if j = 742 then 0x8000194cdd9e6914ee8a80d9d98e88611f5 else 0) else (if j = 743 then 0x800019791aaae9f541ec85d8c9ce77635e8 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 522 oHint uHint (522+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 522 oHint uHint (522+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 522 oHint uHint (522+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 522 oHint uHint (522+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 522 oHint uHint (522+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 522 oHint uHint (522+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 522 oHint uHint (522+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 522 oHint uHint (522+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 522 oHint uHint (522+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 522 oHint uHint (522+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 522 oHint uHint (522+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 522 oHint uHint (522+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 522 oHint uHint (522+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 522 oHint uHint (522+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 522 oHint uHint (522+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 522 oHint uHint (522+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 522 oHint uHint (522+k)) 256 5 := by
  decide +kernel


theorem checked : Rows 522 523 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256)))))

end Row522

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
