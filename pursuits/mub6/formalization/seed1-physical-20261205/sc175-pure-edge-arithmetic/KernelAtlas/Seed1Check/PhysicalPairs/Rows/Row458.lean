import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row458

private def oHint (j : Nat) : Nat := (if j < 626 then (if j < 622 then (if j < 620 then (if j = 619 then 0x8eb5671914ffe0b8acd1dac9f737a87c4a1 else 0) else (if j < 621 then (if j = 620 then 0x86f626e0f6ffdde9f8d0e38987738586474 else 0) else (if j = 621 then 0x8e35475900ffe21900a9db89f747a47c0a1 else 0))) else (if j < 624 then (if j < 623 then (if j = 622 then 0x94f3e68d05ffe378c4d3cc8b179bdb730a1 else 0) else (if j = 623 then 0x93b506d908ffe0d8a4eed14b978fd572093 else 0)) else (if j < 625 then (if j = 624 then 0x8b74367502ffdf692902d18a7763b980c90 else 0) else (if j = 625 then 0x8e74a648d9ffdf89c10cce0c57d7d776071 else 0)))) else (if j < 629 then (if j < 627 then (if j = 626 then 0x88f5b718c5ffdeca30d6dbcaf79fa77e86e else 0) else (if j < 628 then (if j = 627 then 0x897426d0deffe089b4d7d38ab767ab81491 else 0) else (if j = 628 then 0x96f4170cebffe2f838fac40c679fff6d09e else 0))) else (if j < 631 then (if j < 630 then (if j = 629 then 0x8ff3162cebffe109450ac5cbf7abdc78894 else 0) else (if j = 630 then 0x79fb7a50ddf515387929ffc837338787c1d else 0)) else (if j < 632 then (if j = 631 then 0x8bba7b1508ec5e67f486eb4626cbff7bc5d else 0) else (if j = 632 then 0x77f9374ccdffd23b3d45f3098787878cc18 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 685 then (if j < 678 then (if j < 670 then (if j < 618 then (if j = 486 then 0x800018b9afc3d575625d9a5a9516f750260 else 0) else (if j = 618 then 0x803ffd65c485497911fed252f0e2cd7b294 else 0)) else (if j < 671 then (if j = 670 then 0x803ff85f06ac8f850df27b2c8486de7b967 else 0) else (if j = 671 then 0x803ff6df248bdbc58dd57faea4f6b174159 else 0))) else (if j < 680 then (if j < 679 then (if j = 678 then 0x80003ffcc03ca9a5a262ab58252a726fa51 else 0) else (if j = 679 then 0x80001d410e49a6c7225aa958d53a7170a49 else 0)) else (if j < 681 then (if j = 680 then 0x8001dffcd73ae5b5ca88a89914fe6573258 else 0) else (if j < 684 then (if j = 681 then 0x80001dd51b546695de51a698d5526873a4a else 0) else (if j = 684 then 0x800b7ffcc73be766265e9d1b25ca4a76a3d else 0))))) else (if j < 718 then (if j < 715 then (if j < 713 then (if j = 685 then 0x80001d9cf94d24b7266aa7d974f26c73a4f else 0) else (if j = 713 then 0x800a5ffcf1446645465c9c5b45b64478a42 else 0)) else (if j < 716 then (if j = 715 then 0x80001fd4ca41a3465288a7d9f4866576a5c else 0) else (if j < 717 then (if j = 716 then 0x80027ffc9a4226168a72a79a34ca6076a4d else 0) else (if j = 717 then 0x80033ffcb948e725ea4da35a94f25e77a4a else 0)))) else (if j < 757 then (if j < 723 then (if j = 718 then 0x800bfffce538a52662629adc358e407a23f else 0) else (if j = 723 then 0x800d1ffcf53ae6a6363a985cd5ae387b638 else 0)) else (if j < 758 then (if j = 757 then 0x800019920c959866e5faa2a3a756356d978 else 0) else (if j < 766 then (if j = 758 then 0x800019ade08ed966165c9ee2d6ee4d6e990 else 0) else (if j = 766 then 0x80001931ce85d6e9121ea220e8f9b48d943 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 458 oHint uHint (458+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 458 oHint uHint (458+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 458 oHint uHint (458+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 458 oHint uHint (458+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 458 oHint uHint (458+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 458 oHint uHint (458+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 458 oHint uHint (458+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 458 oHint uHint (458+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 458 oHint uHint (458+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 458 oHint uHint (458+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 458 oHint uHint (458+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 458 oHint uHint (458+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 458 oHint uHint (458+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 458 oHint uHint (458+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 458 oHint uHint (458+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 458 oHint uHint (458+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 458 oHint uHint (458+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 458 oHint uHint (458+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 458 oHint uHint (458+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 458 oHint uHint (458+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 458 oHint uHint (458+k)) 320 5 := by
  decide +kernel


theorem checked : Rows 458 459 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320)))))

end Row458

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
