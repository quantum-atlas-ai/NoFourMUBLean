import MUB6Joint.PilotBox.MixedChannelData2598
import MUB6Joint.PilotBox.FrobeniusRowDataMixed2598
import Init.Data.Fin.Lemmas
import Init.Data.List.OfFn
import Lean.Elab.Tactic.Decide
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace MUB6Joint.PilotBox.SplitMixedProjectionLiteral2598
open MixedChannelData2598 (entry midpointData widthData)

/-- Numerators of the released approximate left inverse in Gram channel order. -/
def inverseData : Array (Array Int) := #[
  #[-26417, -45574, -1068, 21734, 4553, -38482, 1350, 304, -2109, 28848, 24298, 295, 20259, 190, 11821, 77738, -75876, 5304, -35175, 34004, 62014, 2378, 2364, 3084, -36675, 39454, 5702, -36902, 1863, -33055],
  #[17310, -1304, -440, 4308, -3485, 8380, -3870, 55, 4836, -7698, -4660, 205, -7504, -349, -5783, -6677, 16858, -830, 4719, 4108, -15722, -3004, -4173, -2947, 15968, -11624, 1081, 11344, -925, -1530],
  #[-10591, -7507, 129, 8420, 3586, -4580, -1483, 500, 2201, 4109, -1422, -223, 6516, -81, 425, -1085, -13808, 1682, -652, 865, 8284, 927, 4464, -638, 3239, 13335, 1111, 5930, -1407, -14434],
  #[-83507, -92853, -817, 44309, 44284, -97414, -1553, 128, -226, 46385, 48571, 679, 48947, 473, 42595, 180159, -144198, 3253, -72997, 75145, 135636, 1217, -7265, 1407, -83680, 71364, 10658, -76590, 687, -79888],
  #[-5041, -6244, 102, 4021, 8877, -19002, 4865, 54, -148, 3085, 1673, -385, 5937, -2303, 4508, -271, -5603, 4872, 573, 21300, 29735, -3166, 11059, -2972, -1912, 6545, -5066, -3131, -341, -3719],
  #[10844, 7832, -498, -4906, -1038, -1095, -5254, 83, 8977, 4956, -2708, 483, -5987, -3683, -8005, -5185, 8016, -1830, 6990, 60, 9826, 4000, 22, 3672, -5514, -1455, 2073, 2720, -1145, -3158],
  #[35662, 50120, 634, -17149, -27470, 43986, 9031, -115, -9203, -22746, -32938, -350, -14550, -1043, -13870, -64824, 76908, -1057, 38425, -37785, -76227, -193, -3774, 2245, 33767, -38287, 2999, 37284, 3270, 33365],
  #[-16325, -9819, 316, 6197, -711, -6967, 1437, 423, 4471, 6636, 3157, -614, 16948, -6111, 963, -626, -14272, -7103, -13980, 784, 4525, 3630, 6993, 8720, -684, -489, 5456, -3234, 5728, 913],
  #[-74328, -82947, -1210, 37097, 42863, -95272, -2838, -19, 4571, 44618, 45268, 412, 46396, -2515, 37904, 176896, -157306, -4979, -79191, 81028, 128645, -2653, 1314, -515, -77612, 78011, 299, -70325, 2087, -78098],
  #[42168, 47709, 47, -26259, -31684, 56469, 2337, 460, 220, -20687, -20512, -79, -13596, -2359, -34237, -78939, 86703, 957, 49898, -41192, -68821, -3836, -1316, -8097, 36771, -38750, -5602, 31896, -3607, 37391],
  #[-48395, -49765, -442, 24264, 28455, -61424, -2230, 227, 4487, 29823, 24719, 321, 31892, -3340, 21408, 119654, -99851, 14478, -54113, 53615, 72074, 2904, -13876, -833, -44231, 45664, 8472, -46987, -3841, -46971],
  #[18348, 30640, -467, -13914, -24350, 36577, -842, 916, 3994, -8499, -17349, -274, -14725, -238, -9817, -64253, 46740, -5211, 25099, -15553, -19388, -6726, 2650, -8332, 32643, -22170, 1461, 18606, -638, 17399],
  #[21773, 26531, 59, -16870, -17932, 42065, 3154, 472, -3586, -17425, -10634, -48, -14027, 490, -14023, -44639, 46438, 6294, 20273, -10025, -33123, 2723, 252, 4581, 15883, -26694, -5631, 33051, 2731, 20130],
  #[40534, 47192, 363, -21551, -21723, 57723, 900, -79, 2516, -18465, -24856, -16, -32223, -3331, -26984, -84958, 82992, 3495, 45914, -42599, -81283, -12541, -2194, -567, 38907, -37245, 856, 40181, 12210, 45182],
  #[33854, 36639, 638, -19481, -15162, 47739, 10923, -529, -183, -22614, -16905, 83, -28820, -11321, -14861, -74917, 66299, -3837, 32439, -39548, -73267, 2424, 3938, -4799, 33973, -33364, 6245, 37820, -6910, 37900],
  #[-23758, -16941, -79, 5332, -2687, -23422, -793, 448, 3765, 21996, 11151, -869, 14532, -3391, 14716, 37171, -25038, 5694, -14708, 13874, 22922, 932, -1556, -589, -15117, 9226, -8532, -13084, -469, -19062],
  #[-28116, -37399, -92, 11561, 19129, -46494, 4425, 511, 137, 17196, 24993, -465, 20548, -3175, 17241, 42559, -62503, -6955, -27583, 30720, 49368, -2226, -10566, 1728, -14444, 34563, 4194, -18941, 3638, -28675],
  #[10727, 15070, -726, -4771, -7077, 28338, 7374, 637, -10329, 5548, -11363, 128, -14710, 3046, -21893, -27622, 25276, -4429, 6483, -10797, -22718, 4326, 1827, 1676, 17566, -19472, -2615, 14541, -826, 8820],
  #[25304, 36937, 1120, -16354, -24087, 42500, -3166, 338, -1523, -11613, -20186, -1333, -15482, 4963, -17419, -95169, 65508, -9729, 36912, -35131, -82148, -325, -584, -4943, 37252, -29288, 6712, 50704, -4065, 54352],
  #[4166, 12147, 19, -12481, -3803, 11842, -2066, 33, -3838, -4052, -739, -128, -4383, 5319, -2038, -8240, 19886, 1177, 10804, -3304, -27752, 5213, 2723, 6186, 22026, -9519, 8182, 8832, 1208, 1506],
  #[-7310, -15554, 208, 1585, 9364, -29528, -4348, -87, 1800, 8201, 13672, 39, 11125, 4226, 6607, 11029, -29283, 474, -17647, 6818, 30140, -13102, 4049, -11271, -14433, 11125, 6570, -7040, 722, -14384]]

/-- The released projection coefficient at this output and Gram channel. -/
def weight (i : Fin 21) (p : Fin 30) : Int := entry inverseData i.val p.val

/-- Common scale of the projected mixed-derivative center and radius. -/
def denominator : Int := 10559994501317975871215622448714216386890812152764213523297752089453112657973137484854731997184

/-- The two cross-multiplied entries for the exact projected interval. -/
def Matches (i : Fin 21) (j : Fin 84) : Prop :=
  (List.ofFn fun p : Fin 30 => weight i p * entry midpointData p.val j.val).sum *
      FrobeniusRowDataMixed2598.scale =
    FrobeniusRowDataMixed2598.entry FrobeniusRowDataMixed2598.midpointData i.val j.val * denominator ∧
  (List.ofFn fun p : Fin 30 =>
      Int.ofNat (weight i p).natAbs * entry widthData p.val j.val).sum *
      FrobeniusRowDataMixed2598.scale =
    FrobeniusRowDataMixed2598.entry FrobeniusRowDataMixed2598.widthData i.val j.val * denominator

private instance (i : Fin 21) (j : Fin 84) : Decidable (Matches i j) := by
  unfold Matches
  infer_instance

private def rowOK (i : Fin 21) : Bool :=
  (List.ofFn (fun j : Fin 84 => j)).all (fun j => decide (Matches i j))

private theorem row00 : rowOK 0 = true := by
  decide +kernel


private theorem row01 : rowOK 1 = true := by
  decide +kernel


private theorem row02 : rowOK 2 = true := by
  decide +kernel


private theorem row03 : rowOK 3 = true := by
  decide +kernel


private theorem row04 : rowOK 4 = true := by
  decide +kernel


private theorem row05 : rowOK 5 = true := by
  decide +kernel


private theorem row06 : rowOK 6 = true := by
  decide +kernel


private theorem row07 : rowOK 7 = true := by
  decide +kernel


private theorem row08 : rowOK 8 = true := by
  decide +kernel


private theorem row09 : rowOK 9 = true := by
  decide +kernel


private theorem row10 : rowOK 10 = true := by
  decide +kernel


private theorem row11 : rowOK 11 = true := by
  decide +kernel


private theorem row12 : rowOK 12 = true := by
  decide +kernel


private theorem row13 : rowOK 13 = true := by
  decide +kernel


private theorem row14 : rowOK 14 = true := by
  decide +kernel


private theorem row15 : rowOK 15 = true := by
  decide +kernel


private theorem row16 : rowOK 16 = true := by
  decide +kernel


private theorem row17 : rowOK 17 = true := by
  decide +kernel


private theorem row18 : rowOK 18 = true := by
  decide +kernel


private theorem row19 : rowOK 19 = true := by
  decide +kernel


private theorem row20 : rowOK 20 = true := by
  decide +kernel

private theorem checked_rows : ∀ i : Fin 21, rowOK i = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, True.intro⟩

/-- In every original column the released center and outward radius are preserved exactly. -/
theorem checked (i : Fin 21) (j : Fin 84) : Matches i j := by
  have h := checked_rows i
  unfold rowOK at h
  exact of_decide_eq_true ((List.all_eq_true.mp h) j (List.mem_ofFn.mpr ⟨j, rfl⟩))

#print axioms checked
run_cmd do
  for ax in ← Lean.collectAxioms ``checked do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.SplitMixedProjectionLiteral2598
