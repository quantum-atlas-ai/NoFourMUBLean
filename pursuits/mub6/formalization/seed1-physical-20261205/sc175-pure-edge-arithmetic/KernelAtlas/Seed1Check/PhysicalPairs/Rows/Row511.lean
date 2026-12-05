import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row511

private def oHint (j : Nat) : Nat := (if j < 749 then (if j < 639 then (if j = 638 then 0x7f72e3b32944bff794ea4c3506432a38de3 else 0) else (if j < 747 then (if j = 639 then 0x7df3338b4a3e3ff7c0e54fb4663b44385c9 else 0) else (if j = 747 then 0x599daffd402821655ab7a41b07f0a0a6a83 else 0))) else (if j < 750 then (if j = 749 then 0x4b5c8b6f0b0062361677999d67f057eedae else 0) else (if j < 751 then (if j = 750 then 0x4e9ce6c3f71b203732248e5fd8187effd41 else 0) else (if j = 751 then 0x5a5f4633ff22e2e755ea8221a81117f78df else 0))))

private def uHint (j : Nat) : Nat := (if j < 635 then (if j < 627 then (if j < 624 then (if j = 620 then 0x800016167592108aa20f57272890f8b1650 else 0) else (if j < 625 then (if j = 624 then 0x8000158e568bcebc6e125227585cc0c5658 else 0) else (if j = 625 then 0x800015021c86934c922f55a6682cc3c8a53 else 0))) else (if j < 629 then (if j = 627 then 0x800015ae3798ce3ccde05126d898b9c9a4b else 0) else (if j < 633 then (if j = 629 then 0x800014d20c904f9dde074fe6c84c95d7252 else 0) else (if j = 633 then 0x800010dbe26fdcaa05d25aa888eab16bd76 else 0)))) else (if j < 691 then (if j < 689 then (if j = 635 then 0x80001257cc5b1f2965de5fe748b2b06ad87 else 0) else (if j < 690 then (if j = 689 then 0x80001297c074db19e9945a27d8e2a16d190 else 0) else (if j = 690 then 0x800010d382955bba39a55927a912af6d97d else 0))) else (if j < 692 then (if j = 691 then 0x800130f3ff6b1af9d9e85ba7a8fe9e6dd86 else 0) else (if j < 696 then (if j = 692 then 0x8000121b7192974a8da05926b91a867299d else 0) else (if j = 696 then 0x800011df7c839d0991c45de6c8eaa56ad95 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 511 oHint uHint (511+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 511 oHint uHint (511+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 511 oHint uHint (511+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 511 oHint uHint (511+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 511 oHint uHint (511+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 511 oHint uHint (511+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 511 oHint uHint (511+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 511 oHint uHint (511+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 511 oHint uHint (511+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 511 oHint uHint (511+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 511 oHint uHint (511+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 511 oHint uHint (511+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 511 oHint uHint (511+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 511 oHint uHint (511+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 511 oHint uHint (511+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 511 oHint uHint (511+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 511 oHint uHint (511+k)) 256 16 := by
  decide +kernel


theorem checked : Rows 511 512 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256)))))

end Row511

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
