import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row589

private def oHint (j : Nat) : Nat := (if j < 748 then (if j = 638 then 0x7733e3970d36fff8c4f339f756d66161e03 else 0) else (if j < 749 then (if j = 748 then 0x511e9cc6bf006595ba498cdc38790efd8de else 0) else (if j = 749 then 0x591db787891e62877e187dde587946ffcbb else 0)))

private def uHint (j : Nat) : Nat := (if j < 626 then (if j < 622 then (if j < 620 then (if j = 619 then 0x8000165a6084129ae61f50a4a90451d2e95 else 0) else (if j < 621 then (if j = 620 then 0x800015f65d92500b76044de4a93041d6a96 else 0) else (if j = 621 then 0x8000166e4d90d1eb29f24fe4393c4dd468f else 0))) else (if j < 624 then (if j < 623 then (if j = 622 then 0x800015421d8d124ce20349e439101bef279 else 0) else (if j = 623 then 0x800015ca357f14eb723750a418d84edce83 else 0)) else (if j < 625 then (if j = 624 then 0x80001562398b0e5d5e0a45a4c90411f1e83 else 0) else (if j = 625 then 0x800014c5fd85d2bd962947a408d41df7a70 else 0)))) else (if j < 629 then (if j < 627 then (if j = 626 then 0x800015e21c93112c49fd4c23d93040e1e7f else 0) else (if j < 628 then (if j = 627 then 0x800015821a994d7dc9d744a449440bf5279 else 0) else (if j = 628 then 0x800015b1f98393ec8e2d4c63a8d43feba70 else 0))) else (if j < 644 then (if j < 632 then (if j = 629 then 0x800204d1ee8ed00e760144e3f8f00fffe63 else 0) else (if j = 632 then 0x8000150617900e1d9a1d4aa4a8689cde25d else 0)) else (if j < 708 then (if j = 644 then 0x80001981289fcd57a7378e154938b9d860c else 0) else (if j = 708 then 0x8000191945a14c37b33d8d15192cd1d2a14 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 589 oHint uHint (589+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 589 oHint uHint (589+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 589 oHint uHint (589+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 589 oHint uHint (589+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 589 oHint uHint (589+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 589 oHint uHint (589+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 589 oHint uHint (589+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 589 oHint uHint (589+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 589 oHint uHint (589+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 589 oHint uHint (589+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 589 oHint uHint (589+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 589 oHint uHint (589+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 589 oHint uHint (589+k)) 192 2 := by
  decide +kernel


theorem checked : Rows 589 590 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192))))

end Row589

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
