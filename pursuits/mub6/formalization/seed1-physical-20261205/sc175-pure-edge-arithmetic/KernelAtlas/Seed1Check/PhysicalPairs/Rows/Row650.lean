import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row650

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 683 then (if j < 666 then (if j < 663 then (if j < 662 then (if j = 659 then 0x800018d56687944876e794d448c90ab7e4d else 0) else (if j = 662 then 0x800019c564955017fad69b12e908fab2661 else 0)) else (if j < 664 then (if j = 663 then 0x800018f15d8d50880b29971288e0e7bce6a else 0) else (if j = 664 then 0x80001959708a93d812cf975428dd08b4a50 else 0))) else (if j < 672 then (if j < 669 then (if j = 666 then 0x8000199999924f4816bd9853290d1aafa53 else 0) else (if j = 669 then 0x800018cd5691d307772495d358f8dfbaa6d else 0)) else (if j < 675 then (if j = 672 then 0x800011af9f739b2a75c666e3785ae058dd8 else 0) else (if j < 682 then (if j = 675 then 0x800011ab2e981e6a358764e3b847045dda9 else 0) else (if j = 682 then 0x8000117ec5b4dd8a199d64a2e872f85fdb1 else 0))))) else (if j < 744 then (if j < 687 then (if j < 686 then (if j = 683 then 0x80001216c6b31b09a5c46622288adb5d5d8 else 0) else (if j = 686 then 0x80001399e1d1dfb915a96722384efe639a8 else 0)) else (if j < 741 then (if j = 687 then 0x8000121e4cca5d49b5b765a20896ee609bc else 0) else (if j < 743 then (if j = 741 then 0x800019aa1e9b66e44d8797a389998e77d93 else 0) else (if j = 743 then 0x80001a1a3d9c2614814a9c63c98d977258c else 0)))) else (if j < 757 then (if j < 753 then (if j = 744 then 0x80001a561c8fa62389cb9a64096dac73580 else 0) else (if j = 753 then 0x8000191664962686310c97e369918f751a1 else 0)) else (if j < 761 then (if j = 757 then 0x800019466a9aa465653c97e4399d9274d8f else 0) else (if j < 777 then (if j = 761 then 0x80001912a194a5667cd598e469899272996 else 0) else (if j = 777 then 0x800018726d8061d5bdef96d91797783e1c1 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 650 oHint uHint (650+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 650 oHint uHint (650+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 650 oHint uHint (650+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 650 oHint uHint (650+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 650 oHint uHint (650+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 650 oHint uHint (650+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 650 oHint uHint (650+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 650 oHint uHint (650+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 650 oHint uHint (650+k)) 128 5 := by
  decide +kernel


theorem checked : Rows 650 651 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128))))

end Row650

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
