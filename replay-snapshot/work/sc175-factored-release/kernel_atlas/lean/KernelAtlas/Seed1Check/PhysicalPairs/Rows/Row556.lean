import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row556

private def oHint (j : Nat) : Nat := (if j < 603 then (if j < 601 then (if j < 600 then (if j = 599 then 0x39568005d3a0bac51691832f594dc700ee2 else 0) else (if j = 600 then 0x44d7700600a176059691866e6919c114aa8 else 0)) else (if j < 602 then (if j = 601 then 0x3d5360fd95a47b449e9479adf9b5fb006d3 else 0) else (if j = 602 then 0x42526025d1ac3c4452767f2a8a61f5006d0 else 0))) else (if j < 605 then (if j < 604 then (if j = 603 then 0x4a1080cd82b17c94be6773a96ad233006b4 else 0) else (if j = 604 then 0x3fd1727968a3fc2362a7756bca5df5006e4 else 0)) else (if j < 606 then (if j = 605 then 0x4490808d99affc142a8e77ebfa621a006b0 else 0) else (if j < 607 then (if j = 606 then 0x405191156daabbf3fab977ae9a25f3006be else 0) else (if j = 607 then 0x4ecd22f14fadfd036e6968e73b9652006b3 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 666 then (if j < 645 then (if j < 641 then (if j < 637 then (if j < 636 then (if j = 575 then 0x80001a71da9157c51a8290d968859a712ab else 0) else (if j = 636 then 0x8037b5d5447e57a727ff794de4c23986bb7 else 0)) else (if j < 639 then (if j = 637 then 0x80368615418355b723ff768fd4be3a847ab else 0) else (if j = 639 then 0x803a15e9346b591827ff77cc24a238873e0 else 0))) else (if j < 643 then (if j < 642 then (if j = 641 then 0x8036456d217f1887d7ff78d0d4e63383b93 else 0) else (if j = 642 then 0x8036860d337f16876fff785065023482f96 else 0)) else (if j < 644 then (if j = 643 then 0x8035c5d9258156a7b3ff761224ea348178f else 0) else (if j = 644 then 0x8035d6693c8214973fff75d1e50e358078e else 0)))) else (if j < 662 then (if j < 660 then (if j < 659 then (if j = 645 then 0x8038f6c14b71950793ff760d34d63584fd4 else 0) else (if j = 659 then 0x803ff39e6765ee8b196bd41ad6792a8f9fe else 0)) else (if j < 661 then (if j = 660 then 0x803ff382bb49f6b9bd63d11a66611b91a21 else 0) else (if j = 661 then 0x803ff376ab5472ba4d67d31ce5e11298dfb else 0))) else (if j < 664 then (if j < 663 then (if j = 662 then 0x803ff5264b73296abd59cf1c8659358e5f9 else 0) else (if j = 663 then 0x803ff3d2656d677b11b4d6db86113792de8 else 0)) else (if j < 665 then (if j = 664 then 0x803ff4ca835b701a0959ce5bc64d249220e else 0) else (if j = 665 then 0x803ff4e27f78af4a20e8ce1c86812889216 else 0))))) else (if j < 711 then (if j < 707 then (if j < 668 then (if j < 667 then (if j = 666 then 0x803ff45290732a29d976d35a564d3c8a619 else 0) else (if j = 667 then 0x803ff4c2bf62f168a545ce9b365d228c22d else 0)) else (if j < 669 then (if j = 668 then 0x803ff302bd6ab3a9e524d4db8665178be1a else 0) else (if j = 669 then 0x803ff3be9a6c2b3a3584d61df58d1e97deb else 0))) else (if j < 709 then (if j < 708 then (if j = 707 then 0x8035450d648a9716cfff7d1044ea3484b85 else 0) else (if j = 708 then 0x8034f5956b8753a743ff78d2c4fe327f77f else 0)) else (if j < 710 then (if j = 709 then 0x803464c94c8897d75fff7c52951e2e81b67 else 0) else (if j = 710 then 0x8036b5a9907a96d69bff7ad275621f7d780 else 0)))) else (if j < 764 then (if j < 747 then (if j < 712 then (if j = 711 then 0x800019d56e946a26d56953ad26e66a9017c else 0) else (if j = 712 then 0x8000185569a36b077d5b52ec36d26f92187 else 0)) else (if j < 763 then (if j = 747 then 0x80088ffc26842555162e6ae8173a3d819bb else 0) else (if j = 763 then 0x80001aa1bc7b2b06d5414e2dc6ea6d9217d else 0))) else (if j < 768 then (if j < 765 then (if j = 764 then 0x80001cc9c956a946218654ada72e568c581 else 0) else (if j = 765 then 0x80001c32174aebd669534fad4722668fd82 else 0)) else (if j < 769 then (if j = 768 then 0x800018b1b0946ae7a5334cad06c67295587 else 0) else (if j < 775 then (if j = 769 then 0x80001b957a7ba6f655a458ad372e558a97e else 0) else (if j = 775 then 0x80001999b78d2a168162512d07026e91179 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 556 oHint uHint (556+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 556 oHint uHint (556+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 556 oHint uHint (556+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 556 oHint uHint (556+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 556 oHint uHint (556+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 556 oHint uHint (556+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 556 oHint uHint (556+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 556 oHint uHint (556+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 556 oHint uHint (556+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 556 oHint uHint (556+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 556 oHint uHint (556+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 556 oHint uHint (556+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 556 oHint uHint (556+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 556 oHint uHint (556+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 556 oHint uHint (556+k)) 224 3 := by
  decide +kernel


theorem checked : Rows 556 557 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224))))

end Row556

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
