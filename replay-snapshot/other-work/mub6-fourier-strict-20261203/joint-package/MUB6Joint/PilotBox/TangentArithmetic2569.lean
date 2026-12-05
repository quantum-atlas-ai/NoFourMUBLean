import MUB6Joint.PilotBox.TangentMatrixBounds
import MUB6Joint.PilotBox.Seed2569
import MUB6Joint.PilotBox.Group00FrameData
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 60000
set_option maxHeartbeats 0

namespace MUB6Joint.PilotBox.TangentArithmetic.Seed2569
open QatlibOpenQuestions.MUB6.FourierSeedReuse

private def u := Group00.seed2569.frame
private def m := MUB6Joint.PilotBox.Group00FrameData.frame2569
private def h := MUB6Joint.PilotBox.Seed2569.tables

/-- The released product-box coordinates equal the integer coefficients in the arithmetic checks. -/
theorem scaled_weights : TangentIntervals.BoundWeights h := by
  intro p
  fin_cases p <;> decide +kernel

/-- Dyadic numerator of the left approximate inverse for the published center. -/
def inverse : Inverse := Matrix.of ![
    ![-10554, -27855, 3457, -1159, -4146, 23028, 14005, -10254, 3463, -2632, -11724, 6435, 8400, -553, 10088, -30049, 46557, -2626, 2396, -1056, 32793, 29743, 12389, 4186, 2618, -20547, -6664, 23454, 237, 14895],
    ![-44687, -46207, 2111, 237, -649, 41114, 26893, -25630, 7085, -7144, -17270, 19501, 26039, 601, 18007, -92153, 81997, 5101, -2568, 5307, 84056, 39349, 46323, -3402, -1953, -37592, -47267, 41216, -435, 45584],
    ![-22236, -8306, 3967, -634, -5951, 15137, 7256, -5585, 2360, -1720, -9683, 9621, 12327, 508, 2938, -8594, 35678, -2314, 6903, -5034, 21053, 18005, 20216, -5303, -785, -1136, -6220, 16097, -2516, 4570],
    ![-75353, -42174, 9389, 921, -7334, 57694, 23206, -34656, 7785, -7810, -23474, 34490, 27878, -793, 30232, -93031, 80889, -85, 1909, -318, 95061, 44803, 43254, -1398, -994, -50446, -37622, 46295, 736, 46610],
    ![-66584, -48575, -5465, -680, 6808, 67641, 23057, -35149, 8712, -8291, -32023, 29684, 28918, -930, 32877, -95367, 111072, 5806, -487, 10181, 109810, 63940, 53332, 1859, -1471, -55587, -46341, 59348, 5661, 37842],
    ![97422, 71313, 5843, 33, -7283, -79386, -34305, 45152, -12344, 12879, 35671, -47745, -41958, 285, -45577, 143519, -163582, -6085, 5529, 972, -130597, -77310, -59463, -6604, 4965, 69409, 76606, -78835, 5323, -74795],
    ![-58377, -36853, -4817, 914, 1789, 55745, 17090, -27510, 7548, -7876, -29639, 24715, 29969, 4495, 22806, -109222, 80011, -5836, -1661, -9377, 86671, 46501, 46218, 6932, -2644, -40213, -43580, 48378, -2320, 52438],
    ![49051, 32933, -3217, -1262, -5138, -45922, -14820, 26947, -5430, 5870, 20398, -29430, -9501, 7683, -28163, 70855, -67253, 3682, -7094, 6627, -72422, -37614, -39615, 2900, 1467, 31042, 41931, -27670, 1858, -31714],
    ![77317, 55742, 2993, 187, -3530, -65701, -26526, 33608, -9197, 9282, 32624, -41923, -30246, 986, -35617, 93589, -123904, -1508, 1410, 4423, -131429, -62554, -63080, -352, 86, 67009, 50267, -51375, 4404, -53941],
    ![-48917, -41941, -5735, 198, 4613, 40830, 20324, -19271, 6246, -6125, -21533, 22213, 28044, 1229, 19823, -59930, 82008, 2600, 15023, -1066, 76080, 37651, 29534, -7172, -1762, -46485, -39488, 35852, -2968, 29586],
    ![82157, 53415, -1339, -909, 248, -63389, -25054, 36097, -9584, 10776, 28107, -45602, -27071, -825, -37026, 133162, -112033, 5356, 1557, 8644, -122305, -55723, -60902, -7194, 305, 59367, 60669, -75764, 1723, -53400],
    ![1830, -10099, -4861, -459, 1960, -2183, 15407, 2389, -504, 1249, -48, -13257, 1938, 2944, 3694, 18196, -19961, 2253, -240, -1235, -6705, -11460, -396, -2226, 1107, 5203, 10856, -6257, -4581, -8476],
    ![8516, 2807, -250, -73, 2001, -18421, -5407, 3895, -2004, 2150, 14622, -7031, 5241, -2366, -3680, 22534, -26908, -7019, 2136, -789, -25476, -7752, -9645, 8716, -5910, 15871, 12047, -16031, 6233, -14422],
    ![-36779, -18007, -4998, 368, -474, 27514, 19468, -12587, 4939, -4581, -15745, 21171, 3853, 5559, 10299, -62337, 68602, -6549, 3373, 891, 52841, 34912, 26294, 1867, -10095, -26100, -30567, 32701, 8098, 34794],
    ![-63496, -44336, -5460, 306, 916, 48060, 14981, -29751, 7285, -7401, -18434, 31949, 25155, 4692, 35534, -76186, 72863, -7306, -3209, -4238, 86616, 42592, 42645, -12399, 12036, -42021, -30628, 40957, 4715, 35439],
    ![17318, 24077, 4766, 223, -8443, -20196, -1913, 6240, -2489, 2562, 13818, -23653, -6445, 3587, -9452, 16588, -33431, -7010, -315, -7045, -30606, -9808, -13863, 5114, 2077, 15946, 4130, -18759, -1045, -15932],
    ![-5416, -6705, -4757, 280, -266, 13901, 2443, -13343, 1036, -1851, -1572, 5861, 1717, 4704, 3969, 449, 33652, 2526, 11710, 4135, 18543, -2673, 9798, 1193, 1949, -8099, -11106, 8315, 1809, 15575],
    ![-58321, -42580, -1225, 105, 7161, 57064, 35151, -32665, 7026, -7585, -25156, 30595, 24418, -4613, 10624, -92315, 79808, -4069, -5223, -2634, 93981, 43135, 45391, 495, 10652, -48690, -44492, 44097, 1873, 41016],
    ![-20773, -11559, 3609, -71, 6329, 11603, 7847, -2909, 3258, -3104, -9124, -77, 12794, -10150, 12326, -28331, 40956, -3847, 3930, 500, 26527, 11541, 13366, -99, 746, -13497, -11764, 23465, 4415, 23872],
    ![59029, 51005, -1630, -412, 1963, -55717, -21986, 25465, -6526, 7487, 31734, -29175, -29413, -1299, -30524, 73778, -85561, 6323, 3772, 844, -89741, -32054, -41628, 3397, 2028, 47656, 53151, -36147, -5933, -37681],
    ![15942, 12468, 818, -851, 576, -5538, -2026, -3408, -656, 1987, 9685, -10896, -4716, -2866, -10517, 21280, -5336, -5619, 463, -6804, -14758, -6353, -8317, -8167, -11211, 6213, 12379, -712, -1728, -7223]]

/-- Squared Frobenius bounds for individual rows, scaled by 2 to the power 40. -/
def caps : Fin 21 → ℤ := ![3939, 2940, 1697, 3107, 3507, 3003, 4313, 2416, 3769, 2210, 2337, 2244, 3610, 3400, 3640, 4187, 3251, 3624, 4027, 4622, 4528]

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

end MUB6Joint.PilotBox.TangentArithmetic.Seed2569
