import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row613

private def oHint (j : Nat) : Nat := (if j < 732 then (if j < 726 then (if j = 724 then 0x872cf089e2ffdda86a024a2add596c78976 else 0) else (if j = 726 then 0x856c100623f9ddc8c5e34caa4d0d6d7b97b else 0)) else (if j < 737 then (if j = 732 then 0x846c10064af45ba8d5ef4d6a8ce57b7b573 else 0) else (if j = 737 then 0x842c000698e61b5931cb49aa3d197f78583 else 0)))

private def uHint (j : Nat) : Nat := (if j < 656 then (if j < 645 then (if j < 640 then (if j < 638 then (if j < 637 then (if j = 636 then 0x800018923c9223a6419276e53aadb186d58 else 0) else (if j = 637 then 0x8000190e219ddef6a19473a53a9db383174 else 0)) else (if j < 639 then (if j = 638 then 0x80001912598724a6e54779a64abd8d8655e else 0) else (if j = 639 then 0x800018723f80a667257677a53a9d988bd60 else 0))) else (if j < 642 then (if j < 641 then (if j = 640 then 0x8000195a178c5cf8318e72e59a418b8a994 else 0) else (if j = 641 then 0x8000182dfc92a04775d36fe45a61ad8cd80 else 0)) else (if j < 643 then (if j = 642 then 0x800018c5fd931c9719fb72248a0db38c585 else 0) else (if j < 644 then (if j = 643 then 0x800018c9d89bda17c1fc6d244a19b18b1a1 else 0) else (if j = 644 then 0x8000193ddf9e163762286fe469c1b88a1a7 else 0))))) else (if j < 651 then (if j < 648 then (if j < 647 then (if j = 645 then 0x8000196a3889a046d1977a255a35a68856e else 0) else (if j = 647 then 0x8000157a7c8e58997a0b63e899bcfa9ae10 else 0)) else (if j < 649 then (if j = 648 then 0x8000153e798b914a2a6e6268699cf1a4206 else 0) else (if j = 649 then 0x800014fe84940faade3e61e919f4e5a29fb else 0))) else (if j < 653 then (if j < 652 then (if j = 651 then 0x8000162a55961358b26a64a7e9f90499606 else 0) else (if j = 652 then 0x800015f6548e51d9029a6467899d059f20d else 0)) else (if j < 654 then (if j = 653 then 0x800015ca5490464b36c7616749a903a9df4 else 0) else (if j < 655 then (if j = 654 then 0x8000155a6e99cfaa1a576368ca24ea9e1f9 else 0) else (if j = 655 then 0x800014ee7198827c5ab460a8ea04ddaa9e9 else 0)))))) else (if j < 743 then (if j < 707 then (if j < 671 then (if j < 657 then (if j = 656 then 0x800274de539a801caade63e7a9c8f4ab1e8 else 0) else (if j = 657 then 0x800365723e9bc01c92cf64e6f9e908a71e3 else 0)) else (if j < 672 then (if j = 671 then 0x800014c16094eeb81a2c4414fa2a329d670 else 0) else (if j = 672 then 0x803ffbc9df242b875e104326beb94f8a560 else 0))) else (if j < 709 then (if j < 708 then (if j = 707 then 0x800017da389fa0360dd271650a8dc885d65 else 0) else (if j = 708 then 0x80001875fca713278e3e6ae4399dcb88db8 else 0)) else (if j < 710 then (if j = 709 then 0x80001761f39f9b072a406aa40a0dc78d592 else 0) else (if j < 742 then (if j = 710 then 0x800017be1197d976b26173a138ae0d8f5a7 else 0) else (if j = 742 then 0x800019fd034f24e9529d8dd9d5a6237d2aa else 0))))) else (if j < 750 then (if j < 746 then (if j < 745 then (if j = 743 then 0x80001a2550682378d21b8e5b060e0a7f68d else 0) else (if j = 745 then 0x80336c98018a9ae5cb8f4721c65da270fcd else 0)) else (if j < 747 then (if j = 746 then 0x80312db0017cdc958b744c2236a1ab71797 else 0) else (if j < 749 then (if j = 747 then 0x80327de401789cc587754b22268d9474fa8 else 0) else (if j = 749 then 0x8030bffc1157dee5135e4e22a6e59b74b79 else 0)))) else (if j < 752 then (if j < 751 then (if j = 750 then 0x802e4ffc983061e5ab2054a3375d9a76733 else 0) else (if j = 751 then 0x8033bffceb1722c4ff4e49e456e96974fa1 else 0)) else (if j < 755 then (if j = 752 then 0x80001929585a23d9e2418a5b15f60e7dea3 else 0) else (if j < 760 then (if j = 755 then 0x8000195569501fcaf24a875b15f1fe7d2c1 else 0) else (if j = 760 then 0x800018e58c49627b7e10889b65fdfe7c2b8 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 613 oHint uHint (613+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 613 oHint uHint (613+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 613 oHint uHint (613+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 613 oHint uHint (613+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 613 oHint uHint (613+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 613 oHint uHint (613+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 613 oHint uHint (613+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 613 oHint uHint (613+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 613 oHint uHint (613+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 613 oHint uHint (613+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 613 oHint uHint (613+k)) 160 10 := by
  decide +kernel


theorem checked : Rows 613 614 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 (append_segment pass096 pass112)) (append_segment pass128 (append_segment pass144 pass160))))

end Row613

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
