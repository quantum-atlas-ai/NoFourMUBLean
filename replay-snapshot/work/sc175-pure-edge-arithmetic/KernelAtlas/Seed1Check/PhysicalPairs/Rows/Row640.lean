import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row640

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 746 then (if j < 695 then (if j < 690 then (if j < 671 then (if j = 670 then 0x80001b1a93869751f692adef9529ed72566 else 0) else (if j < 689 then (if j = 671 then 0x800018c6925fe7535270ac6f753dea6f96c else 0) else (if j = 689 then 0x803c63d64785592f95398458d6c907ffdb4 else 0))) else (if j < 692 then (if j = 690 then 0x803d42f5e89eda0f895f8899a6b106ffda2 else 0) else (if j < 693 then (if j = 692 then 0x803d54c1b9a315ef3d5f8659769d27ffd93 else 0) else (if j = 693 then 0x803bf4fdbc94992f295b8659e6a921ffd8c else 0)))) else (if j < 703 then (if j < 699 then (if j = 695 then 0x803c9638fdb9d76ed5668b9a667929ffd7b else 0) else (if j < 700 then (if j = 699 then 0x803bd57d18a619aebdad8a5af6a531ffd5f else 0) else (if j = 700 then 0x803ba78ccbae576e8186891ac67144ffd63 else 0))) else (if j < 712 then (if j < 705 then (if j = 703 then 0x803d383418c6180e0dc28e5bb66941ffd48 else 0) else (if j = 705 then 0x803c18e42dbc560dd1d98b9b767158ffd3b else 0)) else (if j < 745 then (if j = 712 then 0x803c527577ad59af95c0825e05d20dffc9a else 0) else (if j = 745 then 0x80331ad001b359eb32158c9de6d593d5560 else 0))))) else (if j < 770 then (if j < 750 then (if j < 748 then (if j = 746 then 0x802f0c3401a05c49da358e1ef711a7c1171 else 0) else (if j < 749 then (if j = 748 then 0x802e9c88019c5c39be3a8c5ee701b2c1d6d else 0) else (if j = 749 then 0x802d0e3c01815de9024b8fdf8731b3b8d67 else 0))) else (if j < 766 then (if j = 750 then 0x802d9ffc1f5360d8e24e931f574da3b915d else 0) else (if j < 768 then (if j = 766 then 0x8000142e9742e4baf24d64a9842280a69c0 else 0) else (if j = 768 then 0x803c43c61b89d75f6188845ce5e5f5ffcbd else 0)))) else (if j < 773 then (if j < 771 then (if j = 770 then 0x803bf3fdd49854bf5db3835d05ea05ffcad else 0) else (if j < 772 then (if j = 771 then 0x803c522dfb96d84f91c186dd65f602ffc99 else 0) else (if j = 772 then 0x803c43d28066d80f3dad88dc6639dcffcbb else 0))) else (if j < 776 then (if j < 774 then (if j = 773 then 0x803d13b65a83941f759885dc65fdfeffcb4 else 0) else (if j = 774 then 0x803dc28e1c98d5cfada2841cc5e60dffca7 else 0)) else (if j < 779 then (if j = 776 then 0x803bf4a64d7b539f6198859c2601f5ffcbf else 0) else (if j = 779 then 0x800013ceb25425fafdee6329741e7fa45cf else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 640 oHint uHint (640+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 640 oHint uHint (640+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 640 oHint uHint (640+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 640 oHint uHint (640+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 640 oHint uHint (640+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 640 oHint uHint (640+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 640 oHint uHint (640+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 640 oHint uHint (640+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 640 oHint uHint (640+k)) 128 15 := by
  decide +kernel


theorem checked : Rows 640 641 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128))))

end Row640

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
