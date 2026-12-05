import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row579

private def oHint (j : Nat) : Nat := (if j < 750 then (if j = 634 then 0x7ab1c6dcd5dfeba645b29465b62541227ff else 0) else (if j = 750 then 0xa76787e855ffd5ca35c45ce6da4826e41d8 else 0))

private def uHint (j : Nat) : Nat := (if j < 715 then (if j < 673 then (if j < 610 then (if j < 605 then (if j < 603 then (if j = 601 then 0x800017fe278e58d961c26727f93d5fa7999 else 0) else (if j = 603 then 0x8000173a1c8f17d9560d61e8793970a958e else 0)) else (if j < 606 then (if j = 605 then 0x8000170a3f971a5891de64e8994962a45a0 else 0) else (if j = 606 then 0x800017d2299e16e8e9c9636829815ca699b else 0))) else (if j < 613 then (if j < 612 then (if j = 610 then 0x800016427f8e93a912365e6838c97e85e40 else 0) else (if j = 612 then 0x800015e6528c931b2e065a67f88d3d95665 else 0)) else (if j < 614 then (if j = 613 then 0x80001622959bcf39ae1259a89909618ca40 else 0) else (if j < 672 then (if j = 614 then 0x800016ce9391ce09da185728a8e1668d64b else 0) else (if j = 672 then 0x800010d3e7709b2a91b5562928d3203edcc else 0))))) else (if j < 682 then (if j < 677 then (if j < 675 then (if j = 673 then 0x8000122fc56ddefa05795768889731441b8 else 0) else (if j = 675 then 0x800010cf7596de5a4d7453e908bb3d455a5 else 0)) else (if j < 679 then (if j = 677 then 0x800011cb7b841baa29b05827b8cb12441d5 else 0) else (if j < 681 then (if j = 679 then 0x80001237318b9e3a259958a7a89b214a9b7 else 0) else (if j = 681 then 0x80001246e2aa1e39919257a798ab244a5b8 else 0)))) else (if j < 685 then (if j < 683 then (if j = 682 then 0x8000109308b51d8a358a542838e73047dab else 0) else (if j = 683 then 0x8000110f09b45b09d1af55a7a8ff17451cc else 0)) else (if j < 686 then (if j = 685 then 0x8000128e8fb11d59c5b859e6c8bb0f4c9c4 else 0) else (if j < 687 then (if j = 686 then 0x800012a61bd51fb9359656e718b72d4e5a7 else 0) else (if j = 687 then 0x8000113288cc9d49cda655a7490b21491b5 else 0)))))) else (if j < 754 then (if j < 742 then (if j < 717 then (if j < 716 then (if j = 715 then 0x80001509bcc71d287dec5ee588b2f54e5da else 0) else (if j = 716 then 0x80001545c0be9ee905bf5ca5f8870552dc4 else 0)) else (if j < 741 then (if j = 717 then 0x800016890cd6a1f819cf5e65c86b1b539b0 else 0) else (if j = 741 then 0x800019ba3d9826242d869c679945d15f975 else 0))) else (if j < 744 then (if j < 743 then (if j = 742 then 0x800019aa2c8064953dd19b26e91dfa5c973 else 0) else (if j = 743 then 0x80001a265e98e5445d4aa167e939dc5956c else 0)) else (if j < 752 then (if j = 744 then 0x80001a5a3d8ce56371c69ea7c921e85dd62 else 0) else (if j < 753 then (if j = 752 then 0x800019165d88e505d9769a274935ee5bd7a else 0) else (if j = 753 then 0x8000192a819265e6010f9d678941dc5a57e else 0))))) else (if j < 760 then (if j < 757 then (if j < 756 then (if j = 754 then 0x8000187e948be3f6814198e7f941e95ad79 else 0) else (if j = 756 then 0x800018de8b76e336998a98e7e922145656b else 0)) else (if j < 758 then (if j = 757 then 0x80001966879763b52d3d9d286951db5a16e else 0) else (if j < 759 then (if j = 758 then 0x800019c6448ce2e4b1bc9b27a939e85d56e else 0) else (if j = 759 then 0x800019ae7f8522a545879e27b935f959164 else 0)))) else (if j < 766 then (if j < 761 then (if j = 760 then 0x800018c68f7864775d429a2739260756d7c else 0) else (if j = 761 then 0x80001932bc9164c63cd99ee8993de355d71 else 0)) else (if j < 777 then (if j = 766 then 0x803f187a3d0f89cf0f0c72a5a49c01e371e else 0) else (if j < 778 then (if j = 777 then 0x800017e29a7862f5f1e78cde976b6d2c1f0 else 0) else (if j = 778 then 0x803e487e3315cc4d93337465a4a401e8702 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 579 oHint uHint (579+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 579 oHint uHint (579+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 579 oHint uHint (579+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 579 oHint uHint (579+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 579 oHint uHint (579+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 579 oHint uHint (579+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 579 oHint uHint (579+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 579 oHint uHint (579+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 579 oHint uHint (579+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 579 oHint uHint (579+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 579 oHint uHint (579+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 579 oHint uHint (579+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 579 oHint uHint (579+k)) 192 12 := by
  decide +kernel


theorem checked : Rows 579 580 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192))))

end Row579

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
