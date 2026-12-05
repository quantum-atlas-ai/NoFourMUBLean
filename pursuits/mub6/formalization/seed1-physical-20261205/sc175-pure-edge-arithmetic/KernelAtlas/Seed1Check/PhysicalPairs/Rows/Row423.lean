import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row423

private def oHint (j : Nat) : Nat := (if j = 474 then 0x346456222eec066fe0544e3ff1674bbac5b else 0)

private def uHint (j : Nat) : Nat := (if j < 627 then (if j < 495 then (if j < 487 then (if j < 452 then (if j < 450 then (if j = 449 then 0x803efffd2a6622a1c2a0f2aee2221f69d03 else 0) else (if j = 450 then 0x803eaffd3958e113d65af9ec62861769cfd else 0)) else (if j < 453 then (if j = 452 then 0x803fffe91257ec03ade2f6ed42760c6c906 else 0) else (if j < 455 then (if j = 453 then 0x803f0ffd2c60ab31ee1df32ed212196e4ff else 0) else (if j = 455 then 0x803e2ffd3a63593292fdf36ed24229664f9 else 0)))) else (if j < 491 then (if j < 488 then (if j = 487 then 0x800019b5bc93e026a5e273ec757286791ad else 0) else (if j < 489 then (if j = 488 then 0x80001a32187e1e5685e27e2ce4f27a7b59f else 0) else (if j = 489 then 0x80001ad9be7ca0573dcb79ac6572697b9aa else 0))) else (if j < 493 then (if j = 491 then 0x80001a35ae802496f1c378aab5c27b79daa else 0) else (if j < 494 then (if j = 493 then 0x80001a1e026ddec765fe7e2b5526647f5b2 else 0) else (if j = 494 then 0x800019c18985e3c68e13752a35d277791c2 else 0))))) else (if j < 603 then (if j < 575 then (if j < 499 then (if j = 495 then 0x800018b5b78c63c6a20a7429f5ae8b7a5ba else 0) else (if j < 537 then (if j = 499 then 0x8000192585832227c21772a9a5d66c7ddcb else 0) else (if j = 537 then 0x80001aaa0397d2d49ea091697929564fa48 else 0))) else (if j < 576 then (if j = 575 then 0x803ff561c97bce4b2347587f05e6b18786d else 0) else (if j < 577 then (if j = 576 then 0x803ff55dc7880d8aff2d5bbd262ac27e87e else 0) else (if j = 577 then 0x803ff6199d7708bbf77b57fc7646bb87475 else 0)))) else (if j < 620 then (if j < 605 then (if j = 603 then 0x8000186a0755a496fa7e5b28d6026d76a41 else 0) else (if j < 618 then (if j = 605 then 0x800018be0e616735a25c5cea85928f7222d else 0) else (if j = 618 then 0x803ffab8508f206cc98e7f7967429323983 else 0))) else (if j < 621 then (if j = 620 then 0x8039f82637f80af7616888166ffd1568dc0 else 0) else (if j < 626 then (if j = 621 then 0x803a08be28f30f37213388160ffd10685cc else 0) else (if j = 626 then 0x803a3801e5f50cf88d5f89163ffd1968dbd else 0)))))) else (if j < 716 then (if j < 670 then (if j < 658 then (if j < 647 then (if j = 627 then 0x803967b1e2fbcb19dd2186961ffd2a635cf else 0) else (if j = 647 then 0x803ff57982870c5bc3515bfb36a6c07d083 else 0)) else (if j < 667 then (if j = 658 then 0x803f15ad2c87046c17ff5d3316caad8c8c7 else 0) else (if j < 668 then (if j = 667 then 0x80001999cb779738ae51ace945d9b57d5a0 else 0) else (if j = 668 then 0x8000186dbb7dda996a2fa827f605b1839a5 else 0)))) else (if j < 684 then (if j < 678 then (if j = 670 then 0x80001995d58818563694ae23c6759281ddc else 0) else (if j < 680 then (if j = 678 then 0x80001e3e072fe498615381fa23e272804ef else 0) else (if j = 680 then 0x80001e42022ea138319f84f974425d7e8f3 else 0))) else (if j < 713 then (if j = 684 then 0x80028ffe090ee4f8117882f9f416647f4f0 else 0) else (if j < 714 then (if j = 713 then 0x80027ffe041f23c7298785794442587d0fd else 0) else (if j = 714 then 0x800b4f2e80006607c56e8274c4d2507e529 else 0))))) else (if j < 767 then (if j < 723 then (if j < 717 then (if j = 716 then 0x80001e69d732e2688586853944125c81cf5 else 0) else (if j < 718 then (if j = 717 then 0x80001e7dde396397f57285b894125a80904 else 0) else (if j = 718 then 0x80021ffdf414e287e9a38639444a517ecf8 else 0))) else (if j < 762 then (if j = 723 then 0x8001dffe2c10a497c1668639e402567f0f8 else 0) else (if j < 766 then (if j = 762 then 0x803ff3b2f2931e57ae0c8e7d82320074d9d else 0) else (if j = 766 then 0x8033972b5f6f566975567afff5f20f52944 else 0)))) else (if j < 780 then (if j < 778 then (if j = 767 then 0x8033e78b5476d9b8b12879fff60e0554d42 else 0) else (if j < 779 then (if j = 778 then 0x803377934474d7c801877cbff5e60d56134 else 0) else (if j = 779 then 0x8034372b6d791689991578fff5f6105214a else 0))) else (if j < 781 then (if j = 780 then 0x803397cb408099b721697b7ff5fa0957531 else 0) else (if j < 782 then (if j = 781 then 0x803397fb4e7b5738593d78bff6120e52d43 else 0) else (if j = 782 then 0x8033b8374785d9578d1d77fff6220854141 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 423 oHint uHint (423+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 423 oHint uHint (423+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 423 oHint uHint (423+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 423 oHint uHint (423+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 423 oHint uHint (423+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 423 oHint uHint (423+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 423 oHint uHint (423+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 423 oHint uHint (423+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 423 oHint uHint (423+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 423 oHint uHint (423+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 423 oHint uHint (423+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 423 oHint uHint (423+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 423 oHint uHint (423+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 423 oHint uHint (423+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 423 oHint uHint (423+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 423 oHint uHint (423+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 423 oHint uHint (423+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 423 oHint uHint (423+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 423 oHint uHint (423+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 423 oHint uHint (423+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 423 oHint uHint (423+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 423 oHint uHint (423+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 423 oHint uHint (423+k)) 352 8 := by
  decide +kernel


theorem checked : Rows 423 424 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160)))) (append_segment (append_segment (append_segment pass176 (append_segment pass192 pass208)) (append_segment pass224 (append_segment pass240 pass256))) (append_segment (append_segment pass272 (append_segment pass288 pass304)) (append_segment pass320 (append_segment pass336 pass352)))))

end Row423

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
