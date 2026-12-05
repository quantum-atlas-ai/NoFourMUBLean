import MUB6Joint.PilotBox.TangentMatrixBounds
import MUB6Joint.PilotBox.Seed2346
import MUB6Joint.PilotBox.Group00FrameData
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.TangentArithmetic.Seed2346
open QatlibOpenQuestions.MUB6.FourierSeedReuse

private def u := Group00.seed2346.frame
private def m := MUB6Joint.PilotBox.Group00FrameData.frame2346
private def h := MUB6Joint.PilotBox.Seed2346.tables

/-- The released product-box coordinates equal the integer coefficients in the arithmetic checks. -/
theorem scaled_weights : TangentIntervals.BoundWeights h := by
  intro p
  fin_cases p <;> decide +kernel

/-- Dyadic numerator of the left approximate inverse for the published center. -/
def inverse : Inverse := Matrix.of ![
    ![-36921, -55451, -818, 27747, 9699, -49812, 1014, 292, -2443, 33584, 30249, 63, 25710, 196, 16892, 97879, -95068, 5617, -44343, 43381, 79323, 2500, 2018, 3038, -46517, 48666, 6079, -46195, 1751, -42650],
    ![19743, 1232, -436, 3000, -4854, 11111, -3810, 18, 4839, -8874, -5943, 250, -8852, -411, -7012, -11577, 21536, -903, 7069, 1748, -19944, -3009, -4097, -2987, 18303, -13820, 993, 13557, -881, 914],
    ![-11160, -7987, 152, 8847, 3891, -5135, -1501, 454, 2127, 4360, -1064, -228, 6738, -202, 708, 80, -15038, 1694, -1157, 1470, 9295, 986, 4450, -643, 2561, 13844, 1127, 5367, -1451, -15006],
    ![-107603, -115498, -247, 57998, 56029, -123381, -2291, 79, -983, 57314, 62240, 135, 61521, 505, 54183, 225871, -188147, 3999, -93697, 96836, 175207, 1640, -8031, 1005, -106050, 91952, 11449, -97702, 598, -101879],
    ![-6003, -7055, 159, 4642, 9217, -19880, 4682, 10, -417, 3570, 2310, -382, 6533, -2421, 5036, 1791, -7689, 4900, -332, 22376, 31641, -3106, 11031, -3072, -2921, 7401, -5044, -4084, -308, -4749],
    ![11263, 8204, -494, -5178, -1269, -628, -5245, 72, 9002, 4840, -2892, 447, -6171, -3706, -8245, -5802, 8686, -1846, 7233, -249, 9322, 4001, 19, 3606, -5161, -1656, 2069, 3097, -1183, -2742],
    ![45341, 59138, 360, -22802, -32187, 54380, 9494, -57, -8746, -27064, -38495, -155, -19602, -979, -18627, -83541, 94963, -1363, 46826, -46694, -92511, -403, -3448, 2521, 43007, -46795, 2689, 45959, 3319, 42258],
    ![-17631, -11070, 339, 7032, 21, -8386, 1453, 421, 4445, 7193, 3867, -622, 17511, -6158, 1583, 1824, -16683, -7090, -15186, 1992, 6572, 3751, 6967, 8761, -1972, 599, 5504, -4267, 5608, -264],
    ![-97143, -104184, -619, 50223, 53906, -119795, -3560, -67, 3799, 54785, 58187, -56, 58129, -2503, 48896, 220104, -198815, -4282, -98828, 101553, 166079, -2229, 591, -943, -98701, 97491, 1048, -90188, 1983, -98840],
    ![52908, 57591, -238, -32615, -36911, 67955, 2654, 514, 606, -25377, -26593, 142, -18943, -2295, -39399, -99290, 106508, 614, 58918, -50937, -86595, -4053, -985, -7827, 46814, -47795, -5914, 41455, -3685, 47255],
    ![-63143, -63415, -100, 32719, 35501, -77198, -2596, 183, 3998, 36376, 33037, 0, 39430, -3266, 28475, 147257, -126388, 14919, -66686, 66763, 95987, 3196, -14339, -1119, -57713, 58105, 8952, -59641, -3935, -60218],
    ![25413, 37236, -576, -17896, -27788, 44221, -851, 863, 4006, -11586, -21190, -143, -18195, -405, -13107, -77402, 59443, -5432, 30981, -21848, -30869, -6884, 2869, -8097, 39086, -28060, 1247, 24711, -680, 23715],
    ![28781, 33341, -115, -20795, -21533, 49808, 3486, 465, -3366, -20656, -14631, 114, -17868, 476, -17508, -58263, 59582, 6076, 26373, -16486, -44960, 2505, 473, 4780, 22564, -32773, -5857, 39309, 2719, 26629],
    ![53084, 58826, 40, -28757, -27698, 71078, 1227, -29, 3005, -24100, -31983, 241, -38635, -3326, -32972, -108819, 105860, 3107, 56732, -53869, -101905, -12876, -1812, -334, 50499, -47875, 456, 51091, 12169, 56661],
    ![44763, 46947, 354, -25736, -20534, 59530, 11389, -462, 247, -27629, -23207, 286, -34593, -11207, -20147, -96029, 86397, -4168, 42045, -49384, -91374, 2050, 4285, -4632, 44222, -42821, 5874, 47371, -6917, 47947],
    ![-29341, -22212, 20, 8459, 20, -29418, -896, 436, 3592, 24568, 14302, -942, 17439, -3393, 17365, 47696, -35045, 5845, -19588, 18765, 31896, 1082, -1722, -548, -20229, 13964, -8343, -17804, -561, -24091],
    ![-34827, -43598, 118, 15606, 22438, -53659, 4118, 401, -236, 20168, 28859, -577, 23965, -3336, 20560, 55668, -75197, -6758, -33518, 37006, 60823, -2023, -10772, 1557, -20879, 40415, 4403, -24967, 3630, -34991],
    ![14973, 19224, -793, -7134, -9252, 33007, 7550, 631, -10200, 3566, -13726, 222, -17049, 3006, -24024, -36077, 33344, -4576, 10289, -14748, -30032, 4001, 1934, 1886, 21602, -23085, -2739, 18240, -962, 12820],
    ![37813, 48789, 789, -23435, -30279, 56158, -2598, 361, -1159, -17376, -27520, -1027, -22163, 5063, -23416, -119046, 88396, -10141, 47762, -46541, -102955, -383, -166, -4615, 48785, -40111, 6286, 61758, -4057, 65852],
    ![6495, 14445, -22, -13834, -5056, 14433, -1874, 45, -3744, -5092, -2015, -79, -5689, 5274, -3288, -12907, 24436, 1099, 12864, -5543, -31830, 5195, 2805, 6265, 24368, -11659, 8093, 11046, 1239, 3722],
    ![-10340, -18446, 285, 3481, 11014, -32913, -4663, -130, 1600, 9519, 15449, -54, 12788, 4148, 8261, 17337, -35253, 566, -20495, 9718, 35582, -12885, 3950, -11399, -17453, 13908, 6671, -9809, 781, -17317]]

/-- Squared Frobenius bounds for individual rows, scaled by 2 to the power 40. -/
def caps : Fin 21 → ℤ := ![3070, 2347, 2663, 3562, 3826, 4777, 3136, 2251, 3995, 3093, 2457, 4273, 4286, 3424, 3774, 2234, 1986, 3252, 3475, 4593, 2998]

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

end MUB6Joint.PilotBox.TangentArithmetic.Seed2346
