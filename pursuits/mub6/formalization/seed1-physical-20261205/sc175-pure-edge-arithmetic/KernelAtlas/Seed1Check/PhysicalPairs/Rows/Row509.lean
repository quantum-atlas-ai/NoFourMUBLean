import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row509

private def oHint (j : Nat) : Nat := (if j < 626 then (if j < 622 then (if j < 620 then (if j = 619 then 0x8bf697791fffde8938aed80826b7b178cee else 0) else (if j < 621 then (if j = 620 then 0x83776744ffffdb7ab4a6e2c726eb8f83cc0 else 0) else (if j = 621 then 0x8cf5d7b515ffdfe9548bd5c856bfb4780f2 else 0))) else (if j < 624 then (if j < 623 then (if j = 622 then 0x92f496e912ffe18928b3c649b70fe6704f4 else 0) else (if j = 623 then 0x9176273d14ffdec918cecc8a070fe06e8e0 else 0)) else (if j < 625 then (if j = 624 then 0x877556d503ffdd69d0ddcf0876c3c27f4e1 else 0) else (if j = 625 then 0x8c3596a0e3ffdd7a40ecc88a874be4738c4 else 0)))) else (if j < 629 then (if j < 627 then (if j = 626 then 0x87b63774dbffdc8a90b6d589270fba7acc4 else 0) else (if j < 628 then (if j = 627 then 0x86f4b730e9ffde8a30b4cec8f6c7b87ece6 else 0) else (if j = 628 then 0x95b3b7750bfb21284cedb84c2717ff6a0ff else 0))) else (if j < 631 then (if j < 630 then (if j = 629 then 0x8cf3b68cf0ffdf59c0eabf8a5703e8770ea else 0) else (if j = 630 then 0x773c4ac4fbf192990504ffc6d6db947dc63 else 0)) else (if j < 632 then (if j = 631 then 0x887a6b6d29e81be85871e6463657ff71cb2 else 0) else (if j = 632 then 0x72faf7ccd6ffcf1c1d14f846f70f9686c54 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 681 then (if j < 673 then (if j < 670 then (if j < 618 then (if j = 537 then 0x8037d6bdf3585a8e59bf5f52f4b20affe17 else 0) else (if j = 618 then 0x803ffd61c4858b48a5fbc5935086c67dad3 else 0)) else (if j < 671 then (if j = 670 then 0x803ff89aeeaecea521fa6becb3b2da815c3 else 0) else (if j = 671 then 0x803ff71f118ddb3589da702f0426aa795b6 else 0))) else (if j < 678 then (if j < 677 then (if j = 673 then 0x80001c954c50e7b62a559f56358e6977274 else 0) else (if j = 677 then 0x80001cf13b51e496327c9f96b536637967e else 0)) else (if j < 679 then (if j = 678 then 0x80006ffcab40e9855e78a096050a6b78a8a else 0) else (if j < 680 then (if j = 679 then 0x80001d54f94ce6c6e66ba05705126b77e7e else 0) else (if j = 680 then 0x80028ffcc13fe5a5829a9e9734e65e7b68c else 0))))) else (if j < 716 then (if j < 685 then (if j < 684 then (if j = 681 then 0x80001df1055726a592659dd6e52a657ae7d else 0) else (if j = 684 then 0x800beffcb3406745f66d94d9c5b2447d667 else 0)) else (if j < 713 then (if j = 685 then 0x80001dc8df4fe4d6e27c9f57b4c2677aa83 else 0) else (if j < 715 then (if j = 713 then 0x800aeffce04826250e6c9459d5a2407f269 else 0) else (if j = 715 then 0x8000affcb1446366029b9e5824625f7e691 else 0)))) else (if j < 718 then (if j < 717 then (if j = 716 then 0x80033ffc8446a6164e849d9894b2597e27f else 0) else (if j = 717 then 0x80041ffca64ca715aa609958f4da577f67b else 0)) else (if j < 719 then (if j = 718 then 0x800caffcd53c6516326f92db057a3a80266 else 0) else (if j < 723 then (if j = 719 then 0x80001f28e04ae1d64a8b9e9a34724c7b289 else 0) else (if j = 723 then 0x800dbffce63de696064990dbb59e3280e5c else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 509 oHint uHint (509+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 509 oHint uHint (509+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 509 oHint uHint (509+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 509 oHint uHint (509+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 509 oHint uHint (509+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 509 oHint uHint (509+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 509 oHint uHint (509+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 509 oHint uHint (509+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 509 oHint uHint (509+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 509 oHint uHint (509+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 509 oHint uHint (509+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 509 oHint uHint (509+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 509 oHint uHint (509+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 509 oHint uHint (509+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 509 oHint uHint (509+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 509 oHint uHint (509+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 509 oHint uHint (509+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 509 oHint uHint (509+k)) 272 2 := by
  decide +kernel


theorem checked : Rows 509 510 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272)))))

end Row509

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
