import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row502

private def oHint (j : Nat) : Nat := (if j = 575 then 0xaa6588a5ee79fb00065c7258665b504e686 else 0)

private def uHint (j : Nat) : Nat := (if j < 721 then (if j < 631 then (if j < 544 then (if j < 519 then (if j = 510 then 0x8000186144639c5b2e87aa6a24a5a25e66e else 0) else (if j < 531 then (if j = 519 then 0x803ff76e1ba6906ab9bd8297d65f534a262 else 0) else (if j = 531 then 0x8000183eb29296aa60f580a9490d1e999a2 else 0))) else (if j < 551 then (if j = 544 then 0x800018c22a921aaa1d2f82a888e52c991a6 else 0) else (if j < 630 then (if j = 551 then 0x80001b5e65890ed975587c2bf8ad22951ab else 0) else (if j = 630 then 0x800016de658352761b376c7088f8fd6fa48 else 0)))) else (if j < 656 then (if j < 632 then (if j = 631 then 0x800018b2615e5858227973b058bd076f236 else 0) else (if j < 655 then (if j = 632 then 0x8000136278a144ead7286af06900d97964f else 0) else (if j = 655 then 0x8005c6fa1793801fcde186a4a7dd529adf0 else 0))) else (if j < 710 then (if j < 657 then (if j = 656 then 0x80049656129bc01fede58424a7e5639b1e5 else 0) else (if j = 657 then 0x800966f1fa9c801fd9d88623a7c96d989f3 else 0)) else (if j < 720 then (if j = 710 then 0x803ff289c8a65b062bc4c417185e0fa10d5 else 0) else (if j = 720 then 0x80001929eb6664358a8a98a1242a4b69e8d else 0))))) else (if j < 732 then (if j < 727 then (if j < 722 then (if j = 721 then 0x80001ada44422524fa6da2dfe3e65669682 else 0) else (if j < 725 then (if j = 722 then 0x80001a92593c63f52689a42033de4c6728e else 0) else (if j = 725 then 0x800018a62163a505a26c9821042a516be82 else 0))) else (if j < 730 then (if j = 727 then 0x80001a92803425b53e62a29fb3ee5a69680 else 0) else (if j < 731 then (if j = 730 then 0x80010d26f10067942e44af5ee3ae5668676 else 0) else (if j = 731 then 0x80046c82d30065e5a247a7dee4824a69666 else 0)))) else (if j < 735 then (if j < 733 then (if j = 732 then 0x8000186e406222e5aa849a61c42e3b69e8a else 0) else (if j < 734 then (if j = 733 then 0x80001a068b3923556a80a4a083fe4167688 else 0) else (if j = 734 then 0x8000184e665664160a6a9a61244a476a680 else 0))) else (if j < 740 then (if j < 736 then (if j = 735 then 0x8000194e8a4d21a5c664a32144523169676 else 0) else (if j = 736 then 0x80001c0add116564ba5aae9fb3da4467677 else 0)) else (if j < 743 then (if j = 740 then 0x800019aeb5372425ca50a3e094523f69a6f else 0) else (if j = 743 then 0x8037bea9947e9824d60fffddb60d7b65d92 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 502 oHint uHint (502+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 502 oHint uHint (502+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 502 oHint uHint (502+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 502 oHint uHint (502+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 502 oHint uHint (502+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 502 oHint uHint (502+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 502 oHint uHint (502+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 502 oHint uHint (502+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 502 oHint uHint (502+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 502 oHint uHint (502+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 502 oHint uHint (502+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 502 oHint uHint (502+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 502 oHint uHint (502+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 502 oHint uHint (502+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 502 oHint uHint (502+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 502 oHint uHint (502+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 502 oHint uHint (502+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 502 oHint uHint (502+k)) 272 9 := by
  decide +kernel


theorem checked : Rows 502 503 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272)))))

end Row502

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
