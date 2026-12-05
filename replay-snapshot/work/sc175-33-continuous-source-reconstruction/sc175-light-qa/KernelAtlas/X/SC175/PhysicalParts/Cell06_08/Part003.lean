import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_08.Part002

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_08
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_9 : run_root T3_9 suffix3941 = some suffix4005 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_9 ([0, 2702166144670730250, 0, 0, 0, 0, 4607486519310402706, 4553250372727530946, 0, 3591031372127184490, 4283217922344176002, 4158133081731024802, 3371158110333517830, 0, 0, 4573917325279424518, 0, 4420256653892470522, 3970944473826858674, 3745474800911390602, 0, 3200662580020386114, 2381379464361478306, 3611471199864000670, 0, 0, 522414654527647598, 2768980588130998962, 2562343386759948146, 3021912636117248826, 1008803819008268994, 0, 359503067256807422, 1327394709299010806, 1152040008178211878, 2948774273124640106, 0, 8178932551626166, 8161040627862558, 8663176683695566, 9, 0, 7950702712155074, 0, 7805168369659334, 7647010142268574, 7822623594818750, 7559032535280618, 8038689935138430, 484923246299323934, 7788000802712878, 7532975068503462, 0, 7743638760435086, 385993562501684558, 7708793648925742, 7559355109825734, 0, 7933281687710682, 0, 7568064541232066, 7453698671733746, 0, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix4005
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix4005 = some suffix4024 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_10 ([1543806691415107818, 1300841009939032202, 17, 17, 0, 0, 3521171393660870678, 0, 17, 7814329501756154, 0, 8064894419688494, 7612097107364786, 7515477908372550, 0, 0, 21, 21, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix4024
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix4024 = some suffix4031 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([8563828693108674, 21, 21, 7083289271601466, 7056136882907514, 7294086391966322, 628464164781026390] ++ tail) = some tail from by
      intro tail
      rfl) suffix4031
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_6.v).add T2_8.v) T1_6 T2_8 L3 L4 L5 suffix0 = some suffix4031 := by
  have h12 : allH [] run_root suffix4031 = some suffix4031 := rfl
  have h11 := prepend (f := run_root) ok_root_11 h12
  have h10 := prepend (f := run_root) ok_root_10 h11
  have h9 := prepend (f := run_root) ok_root_9 h10
  have h8 := prepend (f := run_root) ok_root_8 h9
  have h7 := prepend (f := run_root) ok_root_7 h8
  have h6 := prepend (f := run_root) ok_root_6 h7
  have h5 := prepend (f := run_root) ok_root_5 h6
  have h4 := prepend (f := run_root) ok_root_4 h5
  have h3 := prepend (f := run_root) ok_root_3 h4
  have h2 := prepend (f := run_root) ok_root_2 h3
  have h1 := prepend (f := run_root) ok_root_1 h2
  have h0 := prepend (f := run_root) ok_root_0 h1
  exact h0

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_08
