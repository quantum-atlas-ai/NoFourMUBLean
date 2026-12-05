import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row398

private def oHint (j : Nat) : Nat := (if j < 695 then (if j < 690 then (if j < 635 then (if j < 634 then (if j = 633 then 0x1d955865988e15f2e7efabdeef94d60068d else 0) else (if j = 634 then 0x1ed4092d91871791f7ffb75caf68cb05a83 else 0)) else (if j < 688 then (if j = 635 then 0x2311e8f9ab85980217eaad1c9ffcac04eab else 0) else (if j < 689 then (if j = 688 then 0x361167f1c9915a324bb2a059dffcda17696 else 0) else (if j = 689 then 0x2dd32751b695977313d5a15b7ffcf20a694 else 0)))) else (if j < 692 then (if j < 691 then (if j = 690 then 0x2d924699dd9c15e393bf975d1ffcff072a3 else 0) else (if j = 691 then 0x21116815cb8c55727ff8ac9d4f94e000699 else 0)) else (if j < 693 then (if j = 692 then 0x3b10b599f3a2553453aa8fdadffd2309eb9 else 0) else (if j < 694 then (if j = 693 then 0x3d113699dd979893a3a19599fffcfa13ab1 else 0) else (if j = 694 then 0x419036e1ef999a53038393996ffcec1dea8 else 0))))) else (if j < 701 then (if j < 697 then (if j < 696 then (if j = 695 then 0x4c90751e05ac58c45b598498affd2520ab1 else 0) else (if j = 696 then 0x2f8f4749f5929752afc29e1bbffcde0aeb0 else 0)) else (if j < 698 then (if j = 697 then 0x2c901765c08fd58363e8a45b7fecdf006c5 else 0) else (if j < 699 then (if j = 698 then 0x3c4f67f5c287d9b2ebba9e58effcd5122c6 else 0) else (if j = 699 then 0x3a8e66cdf591d7d377aa965adffcdd0d6d5 else 0)))) else (if j < 704 then (if j < 702 then (if j = 701 then 0x490ec795bf9a9b62df7b91183ffcd722ac6 else 0) else (if j < 703 then (if j = 702 then 0x42cd75e2179f97e38f888f19affcfd156c8 else 0) else (if j = 703 then 0x4fcef4720fb217f4d3547fd8cffd231b6da else 0))) else (if j < 705 then (if j = 704 then 0x584f34f5f2b559c463428116affd1e29ec2 else 0) else (if j < 745 then (if j = 705 then 0x4f8da5e1d1a858143f7b8917bffd06192e8 else 0) else (if j = 745 then 0x5f0e449dbdc35974cb407ad5bffd21282f0 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 552 then (if j < 505 then (if j < 447 then (if j < 445 then (if j < 444 then (if j = 443 then 0x80001981867025e79e1578a107ce54815c4 else 0) else (if j = 444 then 0x800019a18b82e2b7d5e57522c7925b821bb else 0)) else (if j < 446 then (if j = 445 then 0x800019fda3766187421d7b62d7524d81dbf else 0) else (if j = 446 then 0x80001949447ca4d8521a6fe187ea5482dcf else 0))) else (if j < 503 then (if j < 457 then (if j = 447 then 0x800019c5b96f22680df27c62175e48855bc else 0) else (if j = 457 then 0x800018d5a181e1f75630752247625f825c9 else 0)) else (if j < 504 then (if j = 503 then 0x800019413866a8d83246735f88324c821db else 0) else (if j = 504 then 0x800019797b66a49882257760c7ba41861d0 else 0)))) else (if j < 540 then (if j < 533 then (if j < 506 then (if j = 505 then 0x800018315379a7281e456ea0080261829db else 0) else (if j = 506 then 0x800018c59f6f2587165678a0779659819d3 else 0)) else (if j < 537 then (if j = 533 then 0x800014828b5c609a22565c2368d99b8c254 else 0) else (if j = 537 then 0x80001ac58f721d96fe63735cea59ba7e622 else 0))) else (if j < 543 then (if j < 541 then (if j = 540 then 0x800019e9b07da186423b759b5a61bb7da2f else 0) else (if j = 541 then 0x800019ad3f74e2f7727b76dcd991d28221c else 0)) else (if j < 545 then (if j = 543 then 0x80001666334f6339068556241885ce8665e else 0) else (if j = 545 then 0x800016bdf95b2548268f5923c841e083e64 else 0))))) else (if j < 636 then (if j < 593 then (if j < 575 then (if j < 557 then (if j = 552 then 0x800017da164de168269f54e4584de383e65 else 0) else (if j = 557 then 0x80001899e668a0a762726c5da999d37fa41 else 0)) else (if j < 576 then (if j = 575 then 0x8000189a507bd597067da5a39951365e229 else 0) else (if j = 576 then 0x8000182e63829537ea37a2a339993a59237 else 0))) else (if j < 631 then (if j < 630 then (if j = 593 then 0x80399595a3a1c24ffe4956a987f67f9253d else 0) else (if j = 630 then 0x803ffa24a16aa00afe629cb3a536bb3bd5b else 0)) else (if j < 632 then (if j = 631 then 0x803ffa8cbf5c203c521095b3161e983697d else 0) else (if j = 632 then 0x803ff84089759e3dc22aa0b2e506e436955 else 0)))) else (if j < 658 then (if j < 639 then (if j < 638 then (if j = 636 then 0x8000196576811d09fdd9a1984a712e89605 else 0) else (if j = 638 then 0x8000198dc06ca2fab14c9e17caa94c87df7 else 0)) else (if j < 645 then (if j = 639 then 0x800019199c69a51abd729a57dab1418aa01 else 0) else (if j = 645 then 0x80001a417c78599a41e8a7180a1d3289a05 else 0))) else (if j < 710 then (if j < 707 then (if j = 658 then 0x80001615f7790dac969aa6e03845466526a else 0) else (if j = 707 then 0x800018d1599597499a3ca4182a3d208be0c else 0)) else (if j < 761 then (if j = 710 then 0x80001969169dcd6922faaed688c51298a36 else 0) else (if j = 761 then 0x80383763d272966a90888c3ff485ee6313d else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 398 oHint uHint (398+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 398 oHint uHint (398+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 398 oHint uHint (398+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 398 oHint uHint (398+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 398 oHint uHint (398+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 398 oHint uHint (398+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 398 oHint uHint (398+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 398 oHint uHint (398+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 398 oHint uHint (398+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 398 oHint uHint (398+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 398 oHint uHint (398+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 398 oHint uHint (398+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 398 oHint uHint (398+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 398 oHint uHint (398+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 398 oHint uHint (398+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 398 oHint uHint (398+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 398 oHint uHint (398+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 398 oHint uHint (398+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 398 oHint uHint (398+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 398 oHint uHint (398+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 398 oHint uHint (398+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 398 oHint uHint (398+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 398 oHint uHint (398+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 398 oHint uHint (398+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 398 oHint uHint (398+k)) 384 1 := by
  decide +kernel


theorem checked : Rows 398 399 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384)))))

end Row398

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
