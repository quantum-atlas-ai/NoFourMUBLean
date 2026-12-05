import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row660

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 726 then (if j < 686 then (if j < 679 then (if j < 675 then (if j = 672 then 0x803d62867284974ffd5d779765893dfd618 else 0) else (if j < 676 then (if j = 675 then 0x803e225e0fa2d90ff9387ad7d54d30ffe14 else 0) else (if j = 676 then 0x803ee279fea4956fe17b79d7c53d48ffe05 else 0))) else (if j < 682 then (if j = 679 then 0x803d843d90a3183f51787cd8a5494cffde5 else 0) else (if j < 685 then (if j = 682 then 0x803f22dd72c217ff91667d5875113effdff else 0) else (if j = 685 then 0x803ea5a0c2c396ee99b28019650d5cffdc9 else 0)))) else (if j < 716 then (if j < 687 then (if j = 686 then 0x803f55f43fe1989e49a28499b4c949ffdd6 else 0) else (if j < 715 then (if j = 687 then 0x803ff45cc3d8573ec59f80d944e14ffdde6 else 0) else (if j = 715 then 0x803b698c01c7d61c3614865b054583efda2 else 0))) else (if j < 718 then (if j < 717 then (if j = 716 then 0x803cc90801c5585d41d8831aa52573f79ac else 0) else (if j = 717 then 0x80345a5001b99cfaf1ff875d05e595d25ba else 0)) else (if j < 723 then (if j = 718 then 0x80326c3c019fdc9a1a2b87dd8629adcb9a3 else 0) else (if j = 723 then 0x802fcd5c018d60296a1e8a9e268da7bedae else 0))))) else (if j < 754 then (if j < 738 then (if j < 729 then (if j = 726 then 0x803b0301f793566f5dc2825b955ddcffd0a else 0) else (if j < 737 then (if j = 729 then 0x803af43a367a94ef51b2825ad571cfffd1d else 0) else (if j = 737 then 0x803b73565f8a52cfa990841b252dedffd05 else 0))) else (if j < 739 then (if j = 738 then 0x803c431ab768151fadaa859a957dcdffd12 else 0) else (if j < 752 then (if j = 739 then 0x803b14f29b63d6ff5159841aa54dc1ffd2f else 0) else (if j = 752 then 0x80001492795d25f97e335f6ac352a99e5de else 0)))) else (if j < 758 then (if j < 756 then (if j = 754 then 0x80001372b65de4ea56185c6bd2f2b0a15de else 0) else (if j < 757 then (if j = 756 then 0x800013c6af4ba3fa6a5c5c2c52faafa41cc else 0) else (if j = 757 then 0x800014fa8e6963a9220f5faa7396969c5ee else 0))) else (if j < 761 then (if j < 759 then (if j = 758 then 0x8000158e5d626278966d63a9b3d2829e1e8 else 0) else (if j = 759 then 0x8000154a8459e2990a5a5fea63e6829e9e5 else 0)) else (if j < 762 then (if j = 761 then 0x80001492b763259a05c15aab7356b09c5e7 else 0) else (if j = 762 then 0x800013d6be52e2fae21f5aeb63769ba29da else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 660 oHint uHint (660+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 660 oHint uHint (660+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 660 oHint uHint (660+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 660 oHint uHint (660+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 660 oHint uHint (660+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 660 oHint uHint (660+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 660 oHint uHint (660+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 660 oHint uHint (660+k)) 112 11 := by
  decide +kernel


theorem checked : Rows 660 661 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112)))

end Row660

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
