import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row727

private def oHint (j : Nat) : Nat := (if j < 768 then (if j < 764 then (if j = 763 then 0xb8712ffdd511179c0172f317726183ca184 else 0) else (if j < 765 then (if j = 764 then 0xb36fbfba0b00585bf587f7975271a7bf576 else 0) else (if j = 765 then 0xabef7ffdcd0c589b31adf214b36d8db9da6 else 0))) else (if j < 773 then (if j < 772 then (if j = 768 then 0xbcf1affdd31a969c0d5be018e27989d9570 else 0) else (if j = 772 then 0xb4f0bffde20a176bb994ddd693a992cd977 else 0)) else (if j < 777 then (if j = 773 then 0xba719ffdee14957c016cd897d2ddacdd154 else 0) else (if j = 777 then 0xb1731f81a82a93dc1d8affd3822985cb197 else 0))))

private def uHint (j : Nat) : Nat := (if j < 757 then (if j < 743 then (if j < 742 then (if j = 741 then 0x8039a5ae788ad8f98a01ffdab33e5545624 else 0) else (if j = 742 then 0x803a95a65c74585a9e3effda63c24e3fe24 else 0)) else (if j < 755 then (if j = 743 then 0x803a768ab08656d991c2ffd9331a6742a3f else 0) else (if j = 755 then 0x803b251eba6e550ba60effda03565f3d241 else 0))) else (if j < 759 then (if j < 758 then (if j = 757 then 0x80399586d48a94ba25ceffd8e32e614563a else 0) else (if j = 758 then 0x803a45ce8d84d369c646ffd963b65d41a22 else 0)) else (if j < 762 then (if j = 759 then 0x803ab5ceca7c52eab9f7ffd6e4224f42e38 else 0) else (if j = 762 then 0x803bb4631470943ce19bffd7f37a4c42658 else 0))))

private theorem pass000 :
    segment (fun k => checkPair 727 oHint uHint (727+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 727 oHint uHint (727+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 727 oHint uHint (727+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 727 oHint uHint (727+k)) 48 8 := by
  decide +kernel


theorem checked : Rows 727 728 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048))

end Row727

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
