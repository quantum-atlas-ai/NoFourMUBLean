import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row476

private def oHint (j : Nat) : Nat := (if j < 613 then (if j < 610 then (if j < 609 then (if j = 608 then 0x667249689a66e5affd23dd9b5884e9a253f else 0) else (if j = 609 then 0x6370b9a4756e241ffd35dc5bc831119b947 else 0)) else (if j < 611 then (if j = 610 then 0x66b2e9b4bd6b232ffd04e359a898d6ab12e else 0) else (if j < 612 then (if j = 611 then 0x647259b0a36ce30ffd1ae2199854f9a6d33 else 0) else (if j = 612 then 0x63b3aa288767a52ffd0be1d9f834e1af52b else 0)))) else (if j < 616 then (if j < 614 then (if j = 613 then 0x64341abcb66d223ffccee8597830bbb5128 else 0) else (if j < 615 then (if j = 614 then 0x62334aa0b673207ffcd9ea5867f4e2b1529 else 0) else (if j = 615 then 0x61f27a10ce77a04ffcd6ead8c834eba6934 else 0))) else (if j < 617 then (if j = 616 then 0x61b229f49f71242ffcebe41ad810f19fd4b else 0) else (if j < 618 then (if j = 617 then 0x5f71f9a49b71a2bffd17e89a8865029b12e else 0) else (if j = 618 then 0x58b66be4c77e992f90d8ffd99794b1b5cf7 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 676 then (if j < 644 then (if j < 642 then (if j = 641 then 0x803ff6f3147a5777c5e1767175aa4f51e0d else 0) else (if j < 643 then (if j = 642 then 0x803ff7c31380942749ea6f6ff5ce655e9f1 else 0) else (if j = 643 then 0x803ff7f6da940dd8020272ef55327b57e16 else 0))) else (if j < 672 then (if j = 644 then 0x803ff88ae19cca678e0a6bede55a91649fa else 0) else (if j < 674 then (if j = 672 then 0x803ff5f5d8bdd519a600af1fb6ea766b56e else 0) else (if j = 674 then 0x803ff7719cc7d318462db1dec6ae5577570 else 0)))) else (if j < 743 then (if j < 708 then (if j = 676 then 0x803ff64579d312e93a35b0a0071a6a6b563 else 0) else (if j < 709 then (if j = 708 then 0x803ff7c2e8a94537ca4872edf4c69e61202 else 0) else (if j = 709 then 0x803ff5dee59590574678796f052e725c1fa else 0))) else (if j < 745 then (if j = 743 then 0x8000199d72a15947b61f949d5a355398193 else 0) else (if j < 758 then (if j = 745 then 0x80077ffc286622959eb1909a36e6196d67f else 0) else (if j = 758 then 0x80001991559d58b76a6b921cea71559b188 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 476 oHint uHint (476+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 476 oHint uHint (476+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 476 oHint uHint (476+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 476 oHint uHint (476+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 476 oHint uHint (476+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 476 oHint uHint (476+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 476 oHint uHint (476+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 476 oHint uHint (476+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 476 oHint uHint (476+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 476 oHint uHint (476+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 476 oHint uHint (476+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 476 oHint uHint (476+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 476 oHint uHint (476+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 476 oHint uHint (476+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 476 oHint uHint (476+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 476 oHint uHint (476+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 476 oHint uHint (476+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 476 oHint uHint (476+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 476 oHint uHint (476+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 476 oHint uHint (476+k)) 304 3 := by
  decide +kernel


theorem checked : Rows 476 477 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304)))))

end Row476

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
