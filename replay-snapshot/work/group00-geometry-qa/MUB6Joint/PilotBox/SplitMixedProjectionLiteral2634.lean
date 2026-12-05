import MUB6Joint.PilotBox.MixedChannelData2634
import MUB6Joint.PilotBox.FrobeniusRowDataMixed2634
import Init.Data.Fin.Lemmas
import Init.Data.List.OfFn
import Lean.Elab.Tactic.Decide
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace MUB6Joint.PilotBox.SplitMixedProjectionLiteral2634
open MixedChannelData2634 (entry midpointData widthData)

/-- Numerators of the released approximate left inverse in Gram channel order. -/
def inverseData : Array (Array Int) := #[
  #[89056, 5129, 110296, -40160, -54727, -42618, 103484, -48609, -4863, 7508, -59767, -7579, -180, -163, -56808, -5014, -254, -956, -446, -3281, -2949, 8237, 1370, 6784, 1145, 4304, 3282, 1192, 1189, 3625],
  #[-79771, -2585, -68944, 36326, 20804, 49429, -71228, 43377, 3584, -2901, 41583, 3118, -778, -291, 28279, 9886, 432, 365, 5181, 3963, 6860, -5975, -1122, 73, 3107, -2649, 355, -2860, -1358, -3246],
  #[102304, 4680, 100099, -49161, -53884, -43529, 100176, -52399, -4480, 2123, -44272, -3026, -1130, 469, -57971, 1201, 22671, 9777, 10087, 9144, 2961, 2410, 6277, 2728, -10845, 7362, -12609, 2564, -2547, -11220],
  #[-61311, -1180, -58806, 29598, 26788, 36478, -55218, 31106, 1689, 5876, 23034, -5177, -27, -413, 27563, -10864, -11431, 9785, -5480, 6639, -1245, -13053, 7443, 6030, -1632, -9002, -1627, -2506, 913, -3947],
  #[259923, 12556, 258853, -127171, -127597, -151004, 255941, -130945, -11571, -7371, -117126, 8525, -787, -2191, -120035, -484, 8973, 15678, 4641, 14172, 5239, 5649, -3615, -1149, -6989, 1849, 998, 6348, 4725, -9542],
  #[-33820, -1666, -36919, 17920, 14614, 16263, -35360, 16288, 2716, 9083, 19766, -4650, -452, -5131, 21348, -2, -8342, -11939, 3372, 5329, 13277, 6186, 4447, 1439, -1814, 6922, -5925, 607, -3254, 3913],
  #[-74464, -3352, -77746, 38408, 39033, 28776, -65024, 35845, 2948, -3049, 44893, -4165, -379, 7412, 30863, 1204, -12306, -7359, -1161, -3336, -870, -4977, -54, 3202, 3067, 2081, 4877, -3550, 2318, -2968],
  #[-2382, -595, -10316, 5075, -3271, 8136, -4408, -2985, 832, -4530, 10509, -2203, 175, 6541, -575, -6710, -15, -5198, -4538, 1564, 1829, 5026, 2723, 5753, 814, -3406, 588, 7256, 38, 13658],
  #[-54258, -3194, -56328, 25142, 23478, 26350, -54947, 28318, 2551, 2625, 29370, -1209, 680, -1033, 32456, 16997, 3418, 509, 11196, 1733, -14166, -8425, -4003, -4098, -1757, 1558, -1013, 5748, 1586, 6592],
  #[4532, 98, -1756, 8644, 2178, -8876, 3910, -13826, -696, -8557, -269, 7699, 310, 1072, 5536, 10903, 5662, 7387, 12465, -3173, -1308, -5881, 468, -3870, -1988, -11379, -5196, -2596, -3490, -5380],
  #[15272, -639, 7795, -6737, -9136, -13453, 8293, -9062, -316, -861, 6049, 4057, 136, -2901, 1503, -7006, -2057, -817, -3963, -6014, -9964, 9317, 2649, 6772, 2051, 1664, 420, -11866, -1562, 10826],
  #[-28571, -1384, -32527, 13697, 10958, 20258, -42410, 14385, 1814, -1572, 21866, -2349, 369, 4025, 21443, -16520, -24145, -7935, -9201, -11464, -4593, 666, 8700, 1897, 9860, 4511, 6828, 2651, -2799, -124],
  #[93569, 5062, 89519, -51169, -53213, -27148, 97411, -42395, -3742, 2096, -50153, -1049, -1061, -991, -56736, -839, 1212, -569, 6854, 639, 698, 4544, 5853, -2556, -8685, 729, 846, -3242, 9414, 3442],
  #[22747, 1069, 22720, -8298, -5226, -12747, 12977, -13369, -408, -2648, -9781, 704, -1287, 455, -6909, 3698, 5080, -11402, 976, 16308, 9813, -14396, -3699, 2717, -1441, 5874, -910, -4534, -174, -2858],
  #[4207, 798, -6942, -6963, -11930, 10325, 14866, 2915, -356, 820, -4721, 629, -802, -1938, -909, -1674, -730, -2938, -2725, -1102, 2030, -4354, -397, 8011, 4683, -673, -3032, 2280, -6538, -4450],
  #[76032, 4235, 73193, -42169, -45124, -28312, 73978, -33686, -3479, 11190, -36506, -14470, -704, 3039, -37217, 11309, 17577, 11429, 8871, 2842, 4147, -8420, -4067, -7780, -357, -12794, -499, -1964, -446, -8895],
  #[-278264, -13813, -275864, 136995, 139128, 129347, -267368, 139690, 12864, -5054, 131660, 1734, 756, 3495, 144694, -11113, -12636, -21554, -2560, -1845, 1341, -8784, 16592, -2540, 15275, 5236, 9611, -3749, -2990, 9371],
  #[-45983, -1917, -43686, 22870, 27001, 22592, -43007, 22315, 1642, 4469, 25954, 4862, 295, -9513, 12105, -4159, -7965, -4312, -1698, -3676, -4640, -6618, 4088, -2633, 10743, -5546, 4219, 1869, -5805, 4153],
  #[-155036, -7770, -164568, 81397, 75605, 80714, -157687, 72947, 7072, 4232, 82247, 3106, 304, -6517, 83954, -3893, -5535, -8370, -4424, -5588, 2690, -6911, 4338, 5425, 5564, -1072, 11913, 1017, 8707, -3533],
  #[68660, 3082, 69113, -37978, -21315, -35881, 58268, -30655, -3616, -641, -37760, -1097, 529, 1700, -32408, 4787, 1815, 8320, 8950, 1478, 714, 6781, 1804, 9292, 3547, -1011, 4328, 977, -705, -616],
  #[73175, 3200, 81696, -40138, -32321, -49314, 71319, -33315, -4452, -2113, -36118, 2712, 499, -426, -34402, -568, 15077, 3099, 6027, -5736, 3330, -2229, 3910, 7365, -15770, -12376, -11709, 3295, 2549, -4015]]

/-- The released projection coefficient at this output and Gram channel. -/
def weight (i : Fin 21) (p : Fin 30) : Int := entry inverseData i.val p.val

/-- Common scale of the projected mixed-derivative center and radius. -/
def denominator : Int := 21119989002635951742431244897428432773781624305528427046595504178906225315946274969709463994368

/-- The two cross-multiplied entries for the exact projected interval. -/
def Matches (i : Fin 21) (j : Fin 84) : Prop :=
  (List.ofFn fun p : Fin 30 => weight i p * entry midpointData p.val j.val).sum *
      FrobeniusRowDataMixed2634.scale =
    FrobeniusRowDataMixed2634.entry FrobeniusRowDataMixed2634.midpointData i.val j.val * denominator ∧
  (List.ofFn fun p : Fin 30 =>
      Int.ofNat (weight i p).natAbs * entry widthData p.val j.val).sum *
      FrobeniusRowDataMixed2634.scale =
    FrobeniusRowDataMixed2634.entry FrobeniusRowDataMixed2634.widthData i.val j.val * denominator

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

end MUB6Joint.PilotBox.SplitMixedProjectionLiteral2634
