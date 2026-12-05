import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row657

private def oHint (j : Nat) : Nat := (if j < 714 then (if j = 684 then 0x93678ffd1136e5e5367d9c18d8ac3abfe95 else 0) else (if j = 714 then 0x9166cffd652466e522659b59a8a46fb228e else 0))

private def uHint (j : Nat) : Nat := (if j < 744 then (if j < 665 then (if j < 662 then (if j < 661 then (if j = 659 then 0x8005c8a96887d5a83ae987d5897001e8686 else 0) else (if j = 661 then 0x8007684d598857e7db0085d6696001e6e89 else 0)) else (if j < 663 then (if j = 662 then 0x8006d969719352e7b6cd8c54f99801e0694 else 0) else (if j < 664 then (if j = 663 then 0x8007c8b5708b93e7d7038855097001e5a97 else 0) else (if j = 664 then 0x800619156f8b9527ded68a15898001e4e88 else 0)))) else (if j < 741 then (if j < 666 then (if j = 665 then 0x800369a584961357ce938d14e9cc01e0285 else 0) else (if j < 669 then (if j = 666 then 0x8004d95d939250d7d6cb8b5459b001e3a8e else 0) else (if j = 669 then 0x80081899699015975f0387d5998001e1e9b else 0))) else (if j < 742 then (if j = 741 then 0x8003f9220aa2a7b4898488220afc01be9fb else 0) else (if j < 743 then (if j = 742 then 0x80001959fc8ea6551dc58aa22afc02bc1fa else 0) else (if j = 743 then 0x8003199a2aa36714bd3f8ca24b0001badf2 else 0))))) else (if j < 756 then (if j < 753 then (if j < 752 then (if j = 744 then 0x8000fa0a0599676345c98ca2dafc01bb9e8 else 0) else (if j = 752 then 0x8002287a3a96e6762d5a87223afc01bf1fa else 0)) else (if j < 754 then (if j = 753 then 0x8004387a589d672698fb87a1faf001bee00 else 0) else (if j < 755 then (if j = 754 then 0x8002b7ae7b98e527211d8422db0401c25ee else 0) else (if j = 755 then 0x8000189a4d8ce3b6fd5d89627af015ba5f1 else 0)))) else (if j < 759 then (if j < 757 then (if j = 756 then 0x8000182e7d862457115786e39aec1abc9de else 0) else (if j < 758 then (if j = 757 then 0x800328aa61a1a555c1278762eb1401bf1e8 else 0) else (if j = 758 then 0x800039521b9a24c4b5ac8962eb1801bcde8 else 0))) else (if j < 760 then (if j = 759 then 0x8000191a669124359d658ca43abc56ac5cd else 0) else (if j < 761 then (if j = 760 then 0x8000e81e8087a5b7ed0587627af401bf5f8 else 0) else (if j = 761 then 0x8003b86a989ba616fcbf87e30af801beded else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 657 oHint uHint (657+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 657 oHint uHint (657+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 657 oHint uHint (657+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 657 oHint uHint (657+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 657 oHint uHint (657+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 657 oHint uHint (657+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 657 oHint uHint (657+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 657 oHint uHint (657+k)) 112 14 := by
  decide +kernel


theorem checked : Rows 657 658 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112)))

end Row657

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
