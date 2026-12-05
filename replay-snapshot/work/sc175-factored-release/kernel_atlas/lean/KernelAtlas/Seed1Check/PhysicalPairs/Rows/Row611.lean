import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row611

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 742 then (if j < 691 then (if j < 672 then (if j < 656 then (if j < 655 then (if j = 637 then 0x80001922059bdb86d9db75a29861dd8edce else 0) else (if j = 655 then 0x80001532639043fc1ec864a548652bb260f else 0)) else (if j < 671 then (if j = 656 then 0x800204f64993801cd6f265e4384137b4e0f else 0) else (if j = 671 then 0x800014d567922e67fe364a54e9c6229c287 else 0))) else (if j < 675 then (if j < 674 then (if j = 672 then 0x803ffba5d6326b66f60b4e1fdbe5e695998 else 0) else (if j = 674 then 0x803ffce1da4ee9a4c1f04c200b4a049c58c else 0)) else (if j < 676 then (if j = 675 then 0x803ffd21724b6e1659ab4a605b79d9a01a0 else 0) else (if j = 676 then 0x803ffbe9a64466d6ee2c4c61bb65e897198 else 0)))) else (if j < 703 then (if j < 699 then (if j < 696 then (if j = 691 then 0x8036959e136b98b6d394545f1509ae72bff else 0) else (if j = 696 then 0x803656dd9c7a59b67f8754208505a6703ff else 0)) else (if j < 702 then (if j = 699 then 0x8036788904815ac6978353a1b525976e3ff else 0) else (if j = 702 then 0x803658a1168a58660b9052218501a86e3ff else 0))) else (if j < 708 then (if j < 705 then (if j = 703 then 0x803619788891d9669b965122a531a568bff else 0) else (if j = 705 then 0x80365a94788b99160fa1506275259a6dbff else 0)) else (if j < 710 then (if j = 708 then 0x8000187de8a41047ae826d224795e294e0a else 0) else (if j < 741 then (if j = 710 then 0x800017be00939766ea996f210801ec98de2 else 0) else (if j = 741 then 0x80001a18fc62a6e852709cd763827783eb1 else 0)))))) else (if j < 752 then (if j < 747 then (if j < 745 then (if j < 743 then (if j = 742 then 0x80001a64c748a6694ec29e5673268880ecb else 0) else (if j = 743 then 0x80001a8918632508c6369e97a39a6783eb1 else 0)) else (if j < 746 then (if j = 745 then 0x8035dc48018d5a0587b5506315299f6bff6 else 0) else (if j = 746 then 0x80330d5c01811be54f9155a33589ae6d7b2 else 0))) else (if j < 749 then (if j < 748 then (if j = 747 then 0x80345db001799c354f9354e3156995717c9 else 0) else (if j = 748 then 0x80323e4001729d64cb9a56636599a071fa5 else 0)) else (if j < 750 then (if j = 749 then 0x8032bfe8015a9e64cb8156e355b1a371b9c else 0) else (if j < 751 then (if j = 750 then 0x802f8ffc8932219577395d63663dab74b4a else 0) else (if j = 751 then 0x8036cffcdc15a2549f8151e575816a6f3dd else 0))))) else (if j < 757 then (if j < 755 then (if j < 754 then (if j = 752 then 0x8000197d2354e569de5b9a58038e6b80ac6 else 0) else (if j = 754 then 0x8000189d8b5c223a761e951974264b7fac3 else 0)) else (if j < 756 then (if j = 755 then 0x800019a5354b214afa6298d8639e567f2dd else 0) else (if j = 756 then 0x800018e98045e20ad65996988406577cad3 else 0))) else (if j < 759 then (if j < 758 then (if j = 757 then 0x800019817566a189621f9759142a4d81eb4 else 0) else (if j = 758 then 0x80001a15195b2298d6959a1783b66b822c0 else 0)) else (if j < 761 then (if j = 759 then 0x800019c16a53e1499e5b9957f436597eebb else 0) else (if j < 762 then (if j = 761 then 0x8000194da360a27a41cf9859944643806b1 else 0) else (if j = 762 then 0x800018c5ae509efbb20394d9d486337c2cb else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 611 oHint uHint (611+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 611 oHint uHint (611+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 611 oHint uHint (611+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 611 oHint uHint (611+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 611 oHint uHint (611+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 611 oHint uHint (611+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 611 oHint uHint (611+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 611 oHint uHint (611+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 611 oHint uHint (611+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 611 oHint uHint (611+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 611 oHint uHint (611+k)) 160 12 := by
  decide +kernel


theorem checked : Rows 611 612 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160))))

end Row611

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
