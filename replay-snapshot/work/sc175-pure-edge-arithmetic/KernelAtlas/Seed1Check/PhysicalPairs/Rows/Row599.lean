import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row599

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 726 then (if j < 617 then (if j < 612 then (if j < 610 then (if j < 609 then (if j = 608 then 0x803ff690bd83fb679df6687469d097aa566 else 0) else (if j = 609 then 0x803ff800447a3d9909bd5f35d9b89ab015e else 0)) else (if j < 611 then (if j = 610 then 0x803ff641159c3506adf265f3da18adae145 else 0) else (if j = 611 then 0x803ff71cd18736f82dd55ff4f9f8a7b054e else 0))) else (if j < 614 then (if j < 613 then (if j = 612 then 0x803ff6a8e88b3467ee03693549a0a5a6d64 else 0) else (if j = 613 then 0x803ff6c144ab2ee655db6db3b9b8b7a994a else 0)) else (if j < 615 then (if j = 614 then 0x803ff7d92ca32de73da364b419ccbcb0942 else 0) else (if j < 616 then (if j = 615 then 0x803ff7f130a57376317c66f2ba04abb5141 else 0) else (if j = 616 then 0x803ff830d089ba97617e6db3898c90ad56e else 0))))) else (if j < 629 then (if j < 624 then (if j < 618 then (if j = 617 then 0x803ff78c818a7d8795ba5bb4ca08afb154f else 0) else (if j = 618 then 0x803ff708bfb2ec97960757b6e99ce7a9142 else 0)) else (if j < 625 then (if j = 624 then 0x8037456d9b6a928ffe375ca0b631b4e59a9 else 0) else (if j = 625 then 0x803794f5766c54cffe4d5fe0d61db1e35aa else 0))) else (if j < 711 then (if j < 658 then (if j = 629 then 0x8036355d6878941ffe185b21663dc5dd9ac else 0) else (if j = 658 then 0x800016f1c19450bbb23778e3998561a09a9 else 0)) else (if j < 712 then (if j = 711 then 0x8000146cfaa626d9b6746d5a98b98ca166f else 0) else (if j < 724 then (if j = 712 then 0x80001210b5cc691a46706b5c18b96ba7e6d else 0) else (if j = 724 then 0x80001d54ea9a65a49dd5f61078ad9b53610 else 0)))))) else (if j < 768 then (if j < 759 then (if j < 740 then (if j < 737 then (if j = 726 then 0x80001c34ee95e675d1d0ebd19891ab55217 else 0) else (if j = 737 then 0x80001ba5339b6545b1b3ea5188ada756a16 else 0)) else (if j < 756 then (if j = 740 then 0x80001c456485e80505b0ed904895ab55224 else 0) else (if j = 756 then 0x800017959a946727a5d8ab1138963563254 else 0))) else (if j < 762 then (if j < 760 then (if j = 759 then 0x800018e95e9da6b5a21faa502916475b25d else 0) else (if j = 760 then 0x80001799979269f9ad33b54fa8463463a53 else 0)) else (if j < 763 then (if j = 762 then 0x8000172dce9225a9f94aab114862376724a else 0) else (if j < 765 then (if j = 763 then 0x800016c9cb62a6295642715898d1ad9ba66 else 0) else (if j = 765 then 0x80001a426a096918663878d5a8f5c993e6d else 0))))) else (if j < 772 then (if j < 770 then (if j < 769 then (if j = 768 then 0x800014017c96a58a32456e5a58bd8da2a65 else 0) else (if j = 769 then 0x800016793882a459667f6e58f8c1a39d277 else 0)) else (if j < 771 then (if j = 770 then 0x8000147530a063aa16706d1a08bd86a3274 else 0) else (if j = 771 then 0x800012654eab66ba526d6e5a58b17ca3a78 else 0))) else (if j < 774 then (if j < 773 then (if j = 772 then 0x800014eddb6925aa22657057e8b9a39ea78 else 0) else (if j = 773 then 0x800013a5b28f632a9a526e5978b989a3a70 else 0)) else (if j < 775 then (if j = 774 then 0x800011c973b0256ae64e6b9b18b973a766e else 0) else (if j < 776 then (if j = 775 then 0x800014c9898b6629665c7119b8c5949ce70 else 0) else (if j = 776 then 0x800015cdb77922b9be586f58d8cda49ce70 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 599 oHint uHint (599+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 599 oHint uHint (599+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 599 oHint uHint (599+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 599 oHint uHint (599+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 599 oHint uHint (599+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 599 oHint uHint (599+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 599 oHint uHint (599+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 599 oHint uHint (599+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 599 oHint uHint (599+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 599 oHint uHint (599+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 599 oHint uHint (599+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 599 oHint uHint (599+k)) 176 8 := by
  decide +kernel


theorem checked : Rows 599 600 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176))))

end Row599

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
