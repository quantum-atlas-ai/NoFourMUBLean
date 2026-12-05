import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row578

private def oHint (j : Nat) : Nat := (if j = 634 then 0x863344493fea2a077d8e7eaa3618715afff else 0)

private def uHint (j : Nat) : Nat := (if j < 686 then (if j < 663 then (if j < 604 then (if j < 601 then (if j < 600 then (if j = 599 then 0x800017ea6a93933a05a37a2519518090db2 else 0) else (if j = 600 then 0x80001656a5a35409b5957965c98d7a8c5b2 else 0)) else (if j < 602 then (if j = 601 then 0x80001806278e19d975ac7aa4892d72941c1 else 0) else (if j = 602 then 0x800017528e93d2492de974266941918c5ba else 0))) else (if j < 613 then (if j < 606 then (if j = 604 then 0x800019323c915268f1d9742509497f925c7 else 0) else (if j = 606 then 0x800017de299cd7f905b377a4a96d6e92dc4 else 0)) else (if j < 631 then (if j = 613 then 0x8000163a869b91094a18696689018179a50 else 0) else (if j < 662 then (if j = 631 then 0x800018461a45deca563d5be4363722805a2 else 0) else (if j = 662 then 0x800019d970979197fea4a1d6d8d5678964f else 0))))) else (if j < 679 then (if j < 673 then (if j < 672 then (if j = 663 then 0x8000190d689091b802f79e9688a95594251 else 0) else (if j = 672 then 0x8000112fd06d9aca59d56925e8a6ca2f651 else 0)) else (if j < 675 then (if j = 673 then 0x800012c3a36b5ec9b19969a5687ae134636 else 0) else (if j < 677 then (if j = 675 then 0x8000112b5c941e1a0d936765d89eef33a27 else 0) else (if j = 677 then 0x8000125f5582db49d1d06a6478a6c234257 else 0)))) else (if j < 682 then (if j < 681 then (if j = 679 then 0x800012c70c895e09ddb96b24887ed639636 else 0) else (if j = 681 then 0x800012dabba89e0931b269e46896dd38a33 else 0)) else (if j < 683 then (if j = 682 then 0x800010eaeeb39d39f5a9672508cae535a2e else 0) else (if j < 685 then (if j = 683 then 0x8000117aeab35ab989ce682478decc3424d else 0) else (if j = 685 then 0x8000130e6baf9d1981d76ba3a8a2c93ae40 else 0)))))) else (if j < 754 then (if j < 742 then (if j < 717 then (if j < 687 then (if j = 686 then 0x80001305fdd41f88e9b468e418aaef3b21f else 0) else (if j = 687 then 0x8000117a6fcb5cf991c467e428eedb36a35 else 0)) else (if j < 741 then (if j = 717 then 0x800016e8efd561c7d9ec6ea3086ae840e19 else 0) else (if j = 741 then 0x800019e23a976614597aa6265949df4d59b else 0))) else (if j < 744 then (if j < 743 then (if j = 742 then 0x800019ce287f649555c9a5258922084959f else 0) else (if j = 743 then 0x80001a4e5b986544853dab66a941e547196 else 0)) else (if j < 752 then (if j = 744 then 0x80001a7e388c65639dbaa8668925fa4a989 else 0) else (if j < 753 then (if j = 752 then 0x8000193e588764f5f571a425f939f6495a7 else 0) else (if j = 753 then 0x8000195a7d9125d62506a7264945df48dac else 0))))) else (if j < 760 then (if j < 757 then (if j < 756 then (if j = 754 then 0x800018aa8e8a23c69d3ea2e6a945ec489ab else 0) else (if j = 756 then 0x8000190a8474e326a98ba3a6892218425a2 else 0)) else (if j < 758 then (if j = 757 then 0x80001992839663955134a7271955e147d9c else 0) else (if j < 759 then (if j = 758 then 0x800019ea408be2d4d1b5a5266939f54ad98 else 0) else (if j = 759 then 0x800019da7983e2955984a566d936014958b else 0)))) else (if j < 766 then (if j < 761 then (if j = 760 then 0x800018f68a76a4777140a4a5d92a08441b1 else 0) else (if j = 761 then 0x80001962b88fe4a660d2a8e75941e2441a5 else 0)) else (if j < 777 then (if j = 766 then 0x803fc85a500c494f57057d6434ac01e0b12 else 0) else (if j < 778 then (if j = 777 then 0x800018128c79e2e5adf79b9ba75b5d1664f else 0) else (if j = 778 then 0x803f385e45118b9de7317fa414ac01e52f8 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 578 oHint uHint (578+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 578 oHint uHint (578+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 578 oHint uHint (578+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 578 oHint uHint (578+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 578 oHint uHint (578+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 578 oHint uHint (578+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 578 oHint uHint (578+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 578 oHint uHint (578+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 578 oHint uHint (578+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 578 oHint uHint (578+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 578 oHint uHint (578+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 578 oHint uHint (578+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 578 oHint uHint (578+k)) 192 13 := by
  decide +kernel


theorem checked : Rows 578 579 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192))))

end Row578

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
