import MUB6Joint.PilotBox.TangentMatrixBounds
import MUB6Joint.PilotBox.Seed2598
import MUB6Joint.PilotBox.Group00FrameData
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.TangentArithmetic.Seed2598
open QatlibOpenQuestions.MUB6.FourierSeedReuse

private def u := Group00.seed2598.frame
private def m := MUB6Joint.PilotBox.Group00FrameData.frame2598
private def h := MUB6Joint.PilotBox.Seed2598.tables

/-- The released product-box coordinates equal the integer coefficients in the arithmetic checks. -/
theorem scaled_weights : TangentIntervals.BoundWeights h := by
  intro p
  fin_cases p <;> decide +kernel

/-- Dyadic numerator of the left approximate inverse for the published center. -/
def inverse : Inverse := Matrix.of ![
    ![-26417, -45574, -1068, 21734, 4553, -38482, 1350, 304, -2109, 28848, 24298, 295, 20259, 190, 11821, 77738, -75876, 5304, -35175, 34004, 62014, 2378, 2364, 3084, -36675, 39454, 5702, -36902, 1863, -33055],
    ![17310, -1304, -440, 4308, -3485, 8380, -3870, 55, 4836, -7698, -4660, 205, -7504, -349, -5783, -6677, 16858, -830, 4719, 4108, -15722, -3004, -4173, -2947, 15968, -11624, 1081, 11344, -925, -1530],
    ![-10591, -7507, 129, 8420, 3586, -4580, -1483, 500, 2201, 4109, -1422, -223, 6516, -81, 425, -1085, -13808, 1682, -652, 865, 8284, 927, 4464, -638, 3239, 13335, 1111, 5930, -1407, -14434],
    ![-83507, -92853, -817, 44309, 44284, -97414, -1553, 128, -226, 46385, 48571, 679, 48947, 473, 42595, 180159, -144198, 3253, -72997, 75145, 135636, 1217, -7265, 1407, -83680, 71364, 10658, -76590, 687, -79888],
    ![-5041, -6244, 102, 4021, 8877, -19002, 4865, 54, -148, 3085, 1673, -385, 5937, -2303, 4508, -271, -5603, 4872, 573, 21300, 29735, -3166, 11059, -2972, -1912, 6545, -5066, -3131, -341, -3719],
    ![10844, 7832, -498, -4906, -1038, -1095, -5254, 83, 8977, 4956, -2708, 483, -5987, -3683, -8005, -5185, 8016, -1830, 6990, 60, 9826, 4000, 22, 3672, -5514, -1455, 2073, 2720, -1145, -3158],
    ![35662, 50120, 634, -17149, -27470, 43986, 9031, -115, -9203, -22746, -32938, -350, -14550, -1043, -13870, -64824, 76908, -1057, 38425, -37785, -76227, -193, -3774, 2245, 33767, -38287, 2999, 37284, 3270, 33365],
    ![-16325, -9819, 316, 6197, -711, -6967, 1437, 423, 4471, 6636, 3157, -614, 16948, -6111, 963, -626, -14272, -7103, -13980, 784, 4525, 3630, 6993, 8720, -684, -489, 5456, -3234, 5728, 913],
    ![-74328, -82947, -1210, 37097, 42863, -95272, -2838, -19, 4571, 44618, 45268, 412, 46396, -2515, 37904, 176896, -157306, -4979, -79191, 81028, 128645, -2653, 1314, -515, -77612, 78011, 299, -70325, 2087, -78098],
    ![42168, 47709, 47, -26259, -31684, 56469, 2337, 460, 220, -20687, -20512, -79, -13596, -2359, -34237, -78939, 86703, 957, 49898, -41192, -68821, -3836, -1316, -8097, 36771, -38750, -5602, 31896, -3607, 37391],
    ![-48395, -49765, -442, 24264, 28455, -61424, -2230, 227, 4487, 29823, 24719, 321, 31892, -3340, 21408, 119654, -99851, 14478, -54113, 53615, 72074, 2904, -13876, -833, -44231, 45664, 8472, -46987, -3841, -46971],
    ![18348, 30640, -467, -13914, -24350, 36577, -842, 916, 3994, -8499, -17349, -274, -14725, -238, -9817, -64253, 46740, -5211, 25099, -15553, -19388, -6726, 2650, -8332, 32643, -22170, 1461, 18606, -638, 17399],
    ![21773, 26531, 59, -16870, -17932, 42065, 3154, 472, -3586, -17425, -10634, -48, -14027, 490, -14023, -44639, 46438, 6294, 20273, -10025, -33123, 2723, 252, 4581, 15883, -26694, -5631, 33051, 2731, 20130],
    ![40534, 47192, 363, -21551, -21723, 57723, 900, -79, 2516, -18465, -24856, -16, -32223, -3331, -26984, -84958, 82992, 3495, 45914, -42599, -81283, -12541, -2194, -567, 38907, -37245, 856, 40181, 12210, 45182],
    ![33854, 36639, 638, -19481, -15162, 47739, 10923, -529, -183, -22614, -16905, 83, -28820, -11321, -14861, -74917, 66299, -3837, 32439, -39548, -73267, 2424, 3938, -4799, 33973, -33364, 6245, 37820, -6910, 37900],
    ![-23758, -16941, -79, 5332, -2687, -23422, -793, 448, 3765, 21996, 11151, -869, 14532, -3391, 14716, 37171, -25038, 5694, -14708, 13874, 22922, 932, -1556, -589, -15117, 9226, -8532, -13084, -469, -19062],
    ![-28116, -37399, -92, 11561, 19129, -46494, 4425, 511, 137, 17196, 24993, -465, 20548, -3175, 17241, 42559, -62503, -6955, -27583, 30720, 49368, -2226, -10566, 1728, -14444, 34563, 4194, -18941, 3638, -28675],
    ![10727, 15070, -726, -4771, -7077, 28338, 7374, 637, -10329, 5548, -11363, 128, -14710, 3046, -21893, -27622, 25276, -4429, 6483, -10797, -22718, 4326, 1827, 1676, 17566, -19472, -2615, 14541, -826, 8820],
    ![25304, 36937, 1120, -16354, -24087, 42500, -3166, 338, -1523, -11613, -20186, -1333, -15482, 4963, -17419, -95169, 65508, -9729, 36912, -35131, -82148, -325, -584, -4943, 37252, -29288, 6712, 50704, -4065, 54352],
    ![4166, 12147, 19, -12481, -3803, 11842, -2066, 33, -3838, -4052, -739, -128, -4383, 5319, -2038, -8240, 19886, 1177, 10804, -3304, -27752, 5213, 2723, 6186, 22026, -9519, 8182, 8832, 1208, 1506],
    ![-7310, -15554, 208, 1585, 9364, -29528, -4348, -87, 1800, 8201, 13672, 39, 11125, 4226, 6607, 11029, -29283, 474, -17647, 6818, 30140, -13102, 4049, -11271, -14433, 11125, 6570, -7040, 722, -14384]]

/-- Squared Frobenius bounds for individual rows, scaled by 2 to the power 40. -/
def caps : Fin 21 → ℤ := ![3632, 2590, 3145, 4484, 4231, 2530, 2312, 3508, 3178, 3912, 3505, 3863, 3260, 2527, 3630, 3343, 3132, 2436, 1568, 2863, 3925]

/-- The exact four coordinate readings admit the chosen integer scale. -/
theorem chart_scale : ∀ a k, (chartScaled m a k).den = 1 := by decide +kernel

/-- The common scale of the integer frame is positive. -/
theorem scale_pos : 0 < correctedScale u := by decide +kernel

/-- All row and column sums of the corrected integer columns vanish. -/
theorem centered : (∀ i k, (∑ j : Fin 6, corrected u m i j k) = 0) ∧
    (∀ j k, (∑ i : Fin 6, corrected u m i j k) = 0) := by
  constructor <;> decide +kernel

/-- The released parameter readings of each corrected frame column are preserved exactly. -/
theorem readings : ∀ a k,
    (reading (corrected u m) (corners a).1 (corners a).2 k : ℚ) =
      (correctedScale u : ℚ) * m a k := by
  decide +kernel

/-- The checked integer tangent is realized by the original chart's normal coordinates. -/
theorem chart_tangent :
    ∃ a : QatlibOpenQuestions.MUB6.SeedAtlas.SourceChartCoordinates.TangentNormal,
      ∀ j, QatlibOpenQuestions.MUB6.SeedAtlas.SourceChartCoordinates.tangentColumn
        (fun i k => (m i k : ℝ)) a j =
          TangentCoordinates.ofScaled (corrected u m) (correctedScale u) j := by
  apply TangentCoordinates.realize
  · exact TangentCoordinates.scaled_horizontal _ _ centered.1 centered.2
  · exact TangentCoordinates.scaled_reads _ _ scale_pos.ne' _ readings

/-- The centered correction changes the released frame by at most 2 to the power -30. -/
theorem adjustment :
    (∑ k : Fin 4, correctionColumn u m k) * (2^30 : ℤ)^2 ≤ (correctedScale u)^2 := by
  decide +kernel

/-- The full Gram derivative residual is bounded throughout the physical center box. -/
theorem residual :
    (∑ k : Fin 4, residualColumn h u m k) * (2^20 : ℤ)^2 ≤
      (productScale * correctedScale u)^2 := by
  decide +kernel

/-- The proposed left inverse has squared Frobenius norm at most 256. -/
theorem inverse_norm :
    (∑ i : Fin 21, inverseRow inverse i) ≤ 16^2 * inverseScale^2 := by
  decide +kernel

/-- Each row fits its exact integer bound throughout the physical center box. -/
theorem defect_rows : ∀ i : Fin 21,
    defectRow h inverse i * 2^40 ≤ caps i * defectScale^2 := by
  intro i
  fin_cases i <;> decide +kernel

/-- The row bounds sum to a squared Frobenius defect of at most 1 over 2048 squared. -/
theorem defect_total : (∑ i : Fin 21, caps i) * (2048 : ℤ)^2 ≤ 2^40 := by
  decide +kernel


/-- The certified defect is small as a linear operator on the original normal coordinates. -/
theorem physical_defect (actual : Matrix (Fin 6) (Fin 6) ℂ)
    (inside : ∀ i k, (box h (1/2^26) i k).Mem (actual i k))
    (x : EuclideanSpace ℝ (Fin 21)) :
    ‖x - Matrix.toEuclideanLin (TangentDefect.leftMatrix inverse)
      (Matrix.toEuclideanLin (TangentDefect.physicalNormal actual) x)‖ ≤ ‖x‖ / 2048 :=
  TangentMatrixBounds.defect_bound h actual inside scaled_weights inverse
    (TangentMatrixBounds.aggregate_rows h inverse caps defect_rows defect_total) x

run_cmd do
  for nm in [``scaled_weights, ``chart_scale, ``scale_pos, ``centered, ``readings, ``chart_tangent,
      ``adjustment, ``residual, ``inverse_norm, ``defect_rows,
      ``defect_total, ``physical_defect] do
    for ax in ← Lean.collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.TangentArithmetic.Seed2598
