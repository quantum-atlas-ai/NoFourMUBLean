import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row606

private def oHint (j : Nat) : Nat := (if j = 710 then 0xa2edf271c0aeef1462dd1652dacfff6263c else 0)

private def uHint (j : Nat) : Nat := (if j < 670 then (if j < 616 then (if j < 612 then (if j < 610 then (if j < 609 then (if j = 608 then 0x803ff620d5847a3786126a6dab1d008d57b else 0) else (if j = 609 then 0x803ff7985e7abc78ddd960aedb110392d76 else 0)) else (if j < 611 then (if j = 610 then 0x803ff5c9269bf416ba0c67aceb6d189055b else 0) else (if j = 611 then 0x803ff6a8e687f5e819f161adab591591d67 else 0))) else (if j < 614 then (if j < 613 then (if j = 612 then 0x803ff634fd8ab377d6226bae4af9118817a else 0) else (if j = 613 then 0x803ff64551a96e5665fa6eed3b0d228c15c else 0)) else (if j < 615 then (if j = 614 then 0x803ff75938a26d6745c2656d1b392c91d57 else 0) else (if j = 615 then 0x803ff7713ca572c64598666beb6d1b97954 else 0)))) else (if j < 648 then (if j < 646 then (if j < 617 then (if j = 616 then 0x803ff7bce289b9c7499e6d6d1ae8fa9117f else 0) else (if j = 617 then 0x803ff72c9c8bbc3771d25aef5b15059bd61 else 0)) else (if j < 647 then (if j = 646 then 0x800017361ba258aa51717f6139e976945b7 else 0) else (if j = 647 then 0x800015fa6c99d6abc9538020d9d969921d3 else 0))) else (if j < 651 then (if j < 650 then (if j = 648 then 0x800015ce6496d0ac31b7836079d5718f9d0 else 0) else (if j = 650 then 0x800016f60aa40f7c3da0851f69f57a941b7 else 0)) else (if j < 652 then (if j = 651 then 0x8000172e15a70fdb39b882609a197d91dac else 0) else (if j < 658 then (if j = 652 then 0x800016e21e97d25a4e128560d9cd828e9b6 else 0) else (if j = 658 then 0x800016d9c896519b563773a2e985849f1ad else 0)))))) else (if j < 765 then (if j < 759 then (if j < 711 then (if j < 671 then (if j = 670 then 0x803ff7e9b263947707ba445d3862ad4d319 else 0) else (if j = 671 then 0x803ff715d74e1d57d362485f48ee984a2eb else 0)) else (if j < 712 then (if j = 711 then 0x800014e12399a6c982746f557955e191276 else 0) else (if j = 712 then 0x80001288d9c0e89a0e756e16a95dc396e76 else 0))) else (if j < 763 then (if j < 762 then (if j = 759 then 0x800019313ca327e4fe30b1cc29ea8144a67 else 0) else (if j = 762 then 0x8000177db097a6c96950b48d792a6b5264b else 0)) else (if j < 764 then (if j = 763 then 0x8000177dea53a6b8fe4275936965fd8b66e else 0) else (if j = 764 then 0x800019b62622e6f896517712197a0d87274 else 0)))) else (if j < 771 then (if j < 769 then (if j < 768 then (if j = 765 then 0x80029b0e76006987f6357dd1c9721383a6a else 0) else (if j = 768 then 0x800014ad988925a9e24a72d4d951de9266e else 0)) else (if j < 770 then (if j = 769 then 0x800016d9607624a93a7d70542959f38da7e else 0) else (if j = 770 then 0x800014e94f952399e2737014e951d69367d else 0))) else (if j < 773 then (if j < 772 then (if j = 771 then 0x800013016a9f268a12717214f94dcf93280 else 0) else (if j = 772 then 0x800015c1f259e5f9ce6975927951f18ea80 else 0)) else (if j < 774 then (if j = 773 then 0x80001451c682e33a525973d3f945d693e7b else 0) else (if j < 775 then (if j = 774 then 0x8000126187a5a51a9e577015d939bf99277 else 0) else (if j = 775 then 0x8000155da67ea669225d73d4b959e68d677 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 606 oHint uHint (606+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 606 oHint uHint (606+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 606 oHint uHint (606+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 606 oHint uHint (606+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 606 oHint uHint (606+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 606 oHint uHint (606+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 606 oHint uHint (606+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 606 oHint uHint (606+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 606 oHint uHint (606+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 606 oHint uHint (606+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 606 oHint uHint (606+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 606 oHint uHint (606+k)) 176 1 := by
  decide +kernel


theorem checked : Rows 606 607 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176))))

end Row606

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
