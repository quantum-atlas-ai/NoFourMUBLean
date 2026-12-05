import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row584

private def oHint (j : Nat) : Nat := (if j < 745 then (if j < 730 then (if j < 706 then (if j = 701 then 0x5e208fc8436e62c512a899d7e8c001c1edc else 0) else (if j = 706 then 0x659f3ffc506a61f4d2b99d586894579df0b else 0)) else (if j < 731 then (if j = 730 then 0x651c8b2ab420a3293d874f27395ca3ffd50 else 0) else (if j = 731 then 0x661c0b6e7d1da2999daa5126296c92ffd67 else 0))) else (if j < 747 then (if j < 746 then (if j = 745 then 0x5adebdd93b45e185d2b190d978dc01dea6d else 0) else (if j = 746 then 0x5d1d8a8a3c3ea106ae73801be91820ffdd5 else 0)) else (if j < 748 then (if j = 747 then 0x5e9dcfa50438e20556bc9119291001d029b else 0) else (if j = 748 then 0x615dfab67f3262b686427add892472ffd7c else 0))))

private def uHint (j : Nat) : Nat := (if j < 632 then (if j < 624 then (if j < 621 then (if j < 620 then (if j = 619 then 0x8003865e5987d2bada1641e6098c13ffe1f else 0) else (if j = 620 then 0x8004e61a5493d0eb49fb4165b9ac0affe29 else 0)) else (if j < 622 then (if j = 621 then 0x8004166e4893521b1ded422569c00dffe23 else 0) else (if j < 623 then (if j = 622 then 0x8009a5e2178e150bb1fd48a489643affe01 else 0) else (if j = 623 then 0x8006060a2c8315db122846a5295039ffe04 else 0)))) else (if j < 627 then (if j < 625 then (if j = 624 then 0x8009d6022b8d126bf2024624d96032ffe0f else 0) else (if j < 626 then (if j = 625 then 0x800af5b1fe8855fbfa1649e4392c53ffdf6 else 0) else (if j = 626 then 0x8007562e199312ebb1f6452499902effe0f else 0))) else (if j < 628 then (if j = 627 then 0x800a561a179691dc31df46a449882effe11 else 0) else (if j < 629 then (if j = 628 then 0x8008761dfa8715dbaa1c4924393c4bffdfc else 0) else (if j = 629 then 0x800d05c5f78f148c59fc4a63e9404fffdf9 else 0))))) else (if j < 644 then (if j < 634 then (if j < 633 then (if j = 632 then 0x8001d4fe279c0a7dee044663f91001efea3 else 0) else (if j = 633 then 0x800010a3f66c9bda71cd326b5a55d5fd821 else 0)) else (if j < 642 then (if j = 634 then 0x800322a7ff4fdc49a9df3c2a09fde0ee457 else 0) else (if j < 643 then (if j = 642 then 0x800868ad548f14881aec7559e95035ffe00 else 0) else (if j = 643 then 0x800828ad4391143832f475d9a95036ffe02 else 0)))) else (if j < 691 then (if j < 689 then (if j = 644 then 0x8008b8fd4e9551a7d7057818f96429ffe0c else 0) else (if j < 690 then (if j = 689 then 0x80001247db70da3a5d8e34ea7a39d7f504d else 0) else (if j = 690 then 0x8000104fb38f5acab99f32aa9a61dff8835 else 0))) else (if j < 708 then (if j = 691 then 0x80036103ff669aea45df37a9fa31daf843c else 0) else (if j < 709 then (if j = 708 then 0x800648b957998f17d7257957c97017ffe29 else 0) else (if j = 709 then 0x8007e7bd3494d3c80f3d7618e95802ffe3d else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 584 oHint uHint (584+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 584 oHint uHint (584+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 584 oHint uHint (584+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 584 oHint uHint (584+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 584 oHint uHint (584+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 584 oHint uHint (584+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 584 oHint uHint (584+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 584 oHint uHint (584+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 584 oHint uHint (584+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 584 oHint uHint (584+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 584 oHint uHint (584+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 584 oHint uHint (584+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 584 oHint uHint (584+k)) 192 7 := by
  decide +kernel


theorem checked : Rows 584 585 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192))))

end Row584

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
