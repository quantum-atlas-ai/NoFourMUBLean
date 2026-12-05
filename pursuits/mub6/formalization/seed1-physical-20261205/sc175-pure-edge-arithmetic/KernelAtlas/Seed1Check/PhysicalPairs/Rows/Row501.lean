import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row501

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 655 then (if j < 630 then (if j < 531 then (if j < 519 then (if j = 510 then 0x800018215f675cbaea789b2a2521c66524e else 0) else (if j = 519 then 0x803ff78e0ba2cdcaf1ef809646834861e27 else 0)) else (if j < 544 then (if j = 531 then 0x8000181eca9394daacec766a39b52da395c else 0) else (if j < 551 then (if j = 544 then 0x8000189a3b93194a5d287be9495d35a0172 else 0) else (if j = 551 then 0x80001b467b8a8cd9b952716cb94d319ed6d else 0)))) else (if j < 649 then (if j < 631 then (if j = 630 then 0x800016ba6b84d2365b27626fa905217723a else 0) else (if j < 632 then (if j = 631 then 0x800018726761d7f832776a2f58c52b76a29 else 0) else (if j = 632 then 0x8000138281a1053ac31760afe914fb7fa40 else 0))) else (if j < 653 then (if j = 649 then 0x800017261d8d861ec1cd7a2728a151a09b2 else 0) else (if j < 654 then (if j = 653 then 0x800017222096c2ced9d1782648a167a4da2 else 0) else (if j = 654 then 0x800017020b99071de5df7626b8e16b9f1a4 else 0))))) else (if j < 665 then (if j < 657 then (if j < 656 then (if j = 655 then 0x800736fa1b95c01f3df879a608697d9bdbb else 0) else (if j = 656 then 0x8006c65a159e001f55fe77a5e8798f9c5ad else 0)) else (if j < 662 then (if j = 657 then 0x800ad6f1fc9e001f59f07aa4c84d93999c3 else 0) else (if j < 663 then (if j = 662 then 0x803677a99ced51c5624d4fa10ffd766d58a else 0) else (if j = 663 then 0x8036a671a3e991759a9c54606ffd866a57c else 0)))) else (if j < 730 then (if j < 669 then (if j = 665 then 0x803677f1b7eb141579fe4f21cffd646cd95 else 0) else (if j < 710 then (if j = 669 then 0x8036c68992ea9514d29b52612ffd7e6b57b else 0) else (if j = 710 then 0x803ff2b1c3a21b05fbdcc099887e2fa0496 else 0))) else (if j < 736 then (if j = 730 then 0x80001caedd0c27b46237a3602432526d660 else 0) else (if j < 743 then (if j = 736 then 0x80001b62ce1e65850e48a0a0d47e436d65d else 0) else (if j = 743 then 0x8036ee95947dd7a4ae2affde05f19b6d156 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 501 oHint uHint (501+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 501 oHint uHint (501+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 501 oHint uHint (501+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 501 oHint uHint (501+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 501 oHint uHint (501+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 501 oHint uHint (501+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 501 oHint uHint (501+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 501 oHint uHint (501+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 501 oHint uHint (501+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 501 oHint uHint (501+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 501 oHint uHint (501+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 501 oHint uHint (501+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 501 oHint uHint (501+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 501 oHint uHint (501+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 501 oHint uHint (501+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 501 oHint uHint (501+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 501 oHint uHint (501+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 501 oHint uHint (501+k)) 272 10 := by
  decide +kernel


theorem checked : Rows 501 502 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272)))))

end Row501

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
