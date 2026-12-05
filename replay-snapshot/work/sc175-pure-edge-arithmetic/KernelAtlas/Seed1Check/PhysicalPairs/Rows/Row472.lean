import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row472

private def oHint (j : Nat) : Nat := (if j < 613 then (if j < 610 then (if j < 609 then (if j = 608 then 0x69b229f0a159e3dffd4bd89d785cb4bad10 else 0) else (if j = 609 then 0x68b0aa24845e229ffd5cd71e080cd3b391e else 0)) else (if j < 611 then (if j = 610 then 0x67f2aa30bf61e12ffd27dedb5878b0c24f8 else 0) else (if j < 612 then (if j = 611 then 0x67721a2cac60a13ffd3fdd1ba834cabdd02 else 0) else (if j = 612 then 0x65735ab08d5e62effd2ddd1bd810b9c6cf5 else 0)))) else (if j < 616 then (if j < 614 then (if j = 613 then 0x6433cb34b6669feffcefe39af8149ecc0ed else 0) else (if j < 615 then (if j = 614 then 0x62b2eb0cba6b5e4ffcfae55a27dcc3c70f2 else 0) else (if j = 615 then 0x63321a80d26e5e3ffcfce55a9818c9bccff else 0))) else (if j < 617 then (if j = 616 then 0x64f1ea74a764a22ffd14de5d17e4c0b811c else 0) else (if j < 618 then (if j = 617 then 0x63f1ca20a462e10ffd43e21cf840cab2d03 else 0) else (if j = 618 then 0x56376c94b07616dffceffedb97787bcf8b2 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 744 then (if j < 741 then (if j < 672 then (if j = 551 then 0x80365ffd1e8496f4ca2cd15f78b59266d72 else 0) else (if j < 710 then (if j = 672 then 0x803ff5321cbe94297a05b9df168e888c0cf else 0) else (if j = 710 then 0x803ff5f2eca78a25b2ef876e43f6a071199 else 0))) else (if j < 742 then (if j = 741 then 0x800019493fa15b577a55999b1aa943a7d58 else 0) else (if j < 743 then (if j = 742 then 0x8000197d1e979aa7aa8f9a9afa9544aad4f else 0) else (if j = 743 then 0x800019c56da01887fe199d5bfa654da3d53 else 0)))) else (if j < 755 then (if j < 745 then (if j = 744 then 0x800019ad43981a670a879b1b3a9147a515c else 0) else (if j < 752 then (if j = 745 then 0x80096ffc1f6de155d2a4971a367a0984a35 else 0) else (if j = 752 then 0x80001901689c1b08222e991bca5953a8951 else 0))) else (if j < 758 then (if j < 757 then (if j = 755 then 0x8000197d74981728ce279c1c2a4d5ba893e else 0) else (if j = 757 then 0x8000195dac9e97884df79a1cea3963a214e else 0)) else (if j < 761 then (if j = 758 then 0x800019ad4e9b57d7ae709a5b8aa94fa6548 else 0) else (if j = 761 then 0x8000191df2991898fd9b9a1e49a5769ed59 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 472 oHint uHint (472+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 472 oHint uHint (472+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 472 oHint uHint (472+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 472 oHint uHint (472+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 472 oHint uHint (472+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 472 oHint uHint (472+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 472 oHint uHint (472+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 472 oHint uHint (472+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 472 oHint uHint (472+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 472 oHint uHint (472+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 472 oHint uHint (472+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 472 oHint uHint (472+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 472 oHint uHint (472+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 472 oHint uHint (472+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 472 oHint uHint (472+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 472 oHint uHint (472+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 472 oHint uHint (472+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 472 oHint uHint (472+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 472 oHint uHint (472+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 472 oHint uHint (472+k)) 304 7 := by
  decide +kernel


theorem checked : Rows 472 473 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304)))))

end Row472

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
