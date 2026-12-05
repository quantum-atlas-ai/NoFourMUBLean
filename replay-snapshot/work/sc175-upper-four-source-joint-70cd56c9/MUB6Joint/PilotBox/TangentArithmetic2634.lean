import MUB6Joint.PilotBox.TangentMatrixBounds
import MUB6Joint.PilotBox.Seed2634
import MUB6Joint.PilotBox.Group00FrameData
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.TangentArithmetic.Seed2634
open QatlibOpenQuestions.MUB6.FourierSeedReuse

private def u := Group00.seed2634.frame
private def m := MUB6Joint.PilotBox.Group00FrameData.frame2634
private def h := MUB6Joint.PilotBox.Seed2634.tables

/-- The released product-box coordinates equal the integer coefficients in the arithmetic checks. -/
theorem scaled_weights : TangentIntervals.BoundWeights h := by
  intro p
  fin_cases p <;> decide +kernel

/-- Dyadic numerator of the left approximate inverse for the published center. -/
def inverse : Inverse := Matrix.of ![
    ![89056, 5129, 110296, -40160, -54727, -42618, 103484, -48609, -4863, 7508, -59767, -7579, -180, -163, -56808, -5014, -254, -956, -446, -3281, -2949, 8237, 1370, 6784, 1145, 4304, 3282, 1192, 1189, 3625],
    ![-79771, -2585, -68944, 36326, 20804, 49429, -71228, 43377, 3584, -2901, 41583, 3118, -778, -291, 28279, 9886, 432, 365, 5181, 3963, 6860, -5975, -1122, 73, 3107, -2649, 355, -2860, -1358, -3246],
    ![102304, 4680, 100099, -49161, -53884, -43529, 100176, -52399, -4480, 2123, -44272, -3026, -1130, 469, -57971, 1201, 22671, 9777, 10087, 9144, 2961, 2410, 6277, 2728, -10845, 7362, -12609, 2564, -2547, -11220],
    ![-61311, -1180, -58806, 29598, 26788, 36478, -55218, 31106, 1689, 5876, 23034, -5177, -27, -413, 27563, -10864, -11431, 9785, -5480, 6639, -1245, -13053, 7443, 6030, -1632, -9002, -1627, -2506, 913, -3947],
    ![259923, 12556, 258853, -127171, -127597, -151004, 255941, -130945, -11571, -7371, -117126, 8525, -787, -2191, -120035, -484, 8973, 15678, 4641, 14172, 5239, 5649, -3615, -1149, -6989, 1849, 998, 6348, 4725, -9542],
    ![-33820, -1666, -36919, 17920, 14614, 16263, -35360, 16288, 2716, 9083, 19766, -4650, -452, -5131, 21348, -2, -8342, -11939, 3372, 5329, 13277, 6186, 4447, 1439, -1814, 6922, -5925, 607, -3254, 3913],
    ![-74464, -3352, -77746, 38408, 39033, 28776, -65024, 35845, 2948, -3049, 44893, -4165, -379, 7412, 30863, 1204, -12306, -7359, -1161, -3336, -870, -4977, -54, 3202, 3067, 2081, 4877, -3550, 2318, -2968],
    ![-2382, -595, -10316, 5075, -3271, 8136, -4408, -2985, 832, -4530, 10509, -2203, 175, 6541, -575, -6710, -15, -5198, -4538, 1564, 1829, 5026, 2723, 5753, 814, -3406, 588, 7256, 38, 13658],
    ![-54258, -3194, -56328, 25142, 23478, 26350, -54947, 28318, 2551, 2625, 29370, -1209, 680, -1033, 32456, 16997, 3418, 509, 11196, 1733, -14166, -8425, -4003, -4098, -1757, 1558, -1013, 5748, 1586, 6592],
    ![4532, 98, -1756, 8644, 2178, -8876, 3910, -13826, -696, -8557, -269, 7699, 310, 1072, 5536, 10903, 5662, 7387, 12465, -3173, -1308, -5881, 468, -3870, -1988, -11379, -5196, -2596, -3490, -5380],
    ![15272, -639, 7795, -6737, -9136, -13453, 8293, -9062, -316, -861, 6049, 4057, 136, -2901, 1503, -7006, -2057, -817, -3963, -6014, -9964, 9317, 2649, 6772, 2051, 1664, 420, -11866, -1562, 10826],
    ![-28571, -1384, -32527, 13697, 10958, 20258, -42410, 14385, 1814, -1572, 21866, -2349, 369, 4025, 21443, -16520, -24145, -7935, -9201, -11464, -4593, 666, 8700, 1897, 9860, 4511, 6828, 2651, -2799, -124],
    ![93569, 5062, 89519, -51169, -53213, -27148, 97411, -42395, -3742, 2096, -50153, -1049, -1061, -991, -56736, -839, 1212, -569, 6854, 639, 698, 4544, 5853, -2556, -8685, 729, 846, -3242, 9414, 3442],
    ![22747, 1069, 22720, -8298, -5226, -12747, 12977, -13369, -408, -2648, -9781, 704, -1287, 455, -6909, 3698, 5080, -11402, 976, 16308, 9813, -14396, -3699, 2717, -1441, 5874, -910, -4534, -174, -2858],
    ![4207, 798, -6942, -6963, -11930, 10325, 14866, 2915, -356, 820, -4721, 629, -802, -1938, -909, -1674, -730, -2938, -2725, -1102, 2030, -4354, -397, 8011, 4683, -673, -3032, 2280, -6538, -4450],
    ![76032, 4235, 73193, -42169, -45124, -28312, 73978, -33686, -3479, 11190, -36506, -14470, -704, 3039, -37217, 11309, 17577, 11429, 8871, 2842, 4147, -8420, -4067, -7780, -357, -12794, -499, -1964, -446, -8895],
    ![-278264, -13813, -275864, 136995, 139128, 129347, -267368, 139690, 12864, -5054, 131660, 1734, 756, 3495, 144694, -11113, -12636, -21554, -2560, -1845, 1341, -8784, 16592, -2540, 15275, 5236, 9611, -3749, -2990, 9371],
    ![-45983, -1917, -43686, 22870, 27001, 22592, -43007, 22315, 1642, 4469, 25954, 4862, 295, -9513, 12105, -4159, -7965, -4312, -1698, -3676, -4640, -6618, 4088, -2633, 10743, -5546, 4219, 1869, -5805, 4153],
    ![-155036, -7770, -164568, 81397, 75605, 80714, -157687, 72947, 7072, 4232, 82247, 3106, 304, -6517, 83954, -3893, -5535, -8370, -4424, -5588, 2690, -6911, 4338, 5425, 5564, -1072, 11913, 1017, 8707, -3533],
    ![68660, 3082, 69113, -37978, -21315, -35881, 58268, -30655, -3616, -641, -37760, -1097, 529, 1700, -32408, 4787, 1815, 8320, 8950, 1478, 714, 6781, 1804, 9292, 3547, -1011, 4328, 977, -705, -616],
    ![73175, 3200, 81696, -40138, -32321, -49314, 71319, -33315, -4452, -2113, -36118, 2712, 499, -426, -34402, -568, 15077, 3099, 6027, -5736, 3330, -2229, 3910, 7365, -15770, -12376, -11709, 3295, 2549, -4015]]

/-- Squared Frobenius bounds for individual rows, scaled by 2 to the power 40. -/
def caps : Fin 21 → ℤ := ![4219, 3694, 3341, 2821, 6027, 5050, 3343, 3372, 4789, 3291, 1700, 2331, 4116, 3086, 4647, 2903, 2979, 3702, 3233, 3657, 2766]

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

end MUB6Joint.PilotBox.TangentArithmetic.Seed2634
