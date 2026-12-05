import MUB6Joint.PilotBox.MixedChannelData2569
import MUB6Joint.PilotBox.FrobeniusRowDataMixed2569
import Init.Data.Fin.Lemmas
import Init.Data.List.OfFn
import Lean.Elab.Tactic.Decide
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace MUB6Joint.PilotBox.SplitMixedProjectionLiteral2569
open MixedChannelData2569 (entry midpointData widthData)

/-- Numerators of the released approximate left inverse in Gram channel order. -/
def inverseData : Array (Array Int) := #[
  #[-10554, -27855, 3457, -1159, -4146, 23028, 14005, -10254, 3463, -2632, -11724, 6435, 8400, -553, 10088, -30049, 46557, -2626, 2396, -1056, 32793, 29743, 12389, 4186, 2618, -20547, -6664, 23454, 237, 14895],
  #[-44687, -46207, 2111, 237, -649, 41114, 26893, -25630, 7085, -7144, -17270, 19501, 26039, 601, 18007, -92153, 81997, 5101, -2568, 5307, 84056, 39349, 46323, -3402, -1953, -37592, -47267, 41216, -435, 45584],
  #[-22236, -8306, 3967, -634, -5951, 15137, 7256, -5585, 2360, -1720, -9683, 9621, 12327, 508, 2938, -8594, 35678, -2314, 6903, -5034, 21053, 18005, 20216, -5303, -785, -1136, -6220, 16097, -2516, 4570],
  #[-75353, -42174, 9389, 921, -7334, 57694, 23206, -34656, 7785, -7810, -23474, 34490, 27878, -793, 30232, -93031, 80889, -85, 1909, -318, 95061, 44803, 43254, -1398, -994, -50446, -37622, 46295, 736, 46610],
  #[-66584, -48575, -5465, -680, 6808, 67641, 23057, -35149, 8712, -8291, -32023, 29684, 28918, -930, 32877, -95367, 111072, 5806, -487, 10181, 109810, 63940, 53332, 1859, -1471, -55587, -46341, 59348, 5661, 37842],
  #[97422, 71313, 5843, 33, -7283, -79386, -34305, 45152, -12344, 12879, 35671, -47745, -41958, 285, -45577, 143519, -163582, -6085, 5529, 972, -130597, -77310, -59463, -6604, 4965, 69409, 76606, -78835, 5323, -74795],
  #[-58377, -36853, -4817, 914, 1789, 55745, 17090, -27510, 7548, -7876, -29639, 24715, 29969, 4495, 22806, -109222, 80011, -5836, -1661, -9377, 86671, 46501, 46218, 6932, -2644, -40213, -43580, 48378, -2320, 52438],
  #[49051, 32933, -3217, -1262, -5138, -45922, -14820, 26947, -5430, 5870, 20398, -29430, -9501, 7683, -28163, 70855, -67253, 3682, -7094, 6627, -72422, -37614, -39615, 2900, 1467, 31042, 41931, -27670, 1858, -31714],
  #[77317, 55742, 2993, 187, -3530, -65701, -26526, 33608, -9197, 9282, 32624, -41923, -30246, 986, -35617, 93589, -123904, -1508, 1410, 4423, -131429, -62554, -63080, -352, 86, 67009, 50267, -51375, 4404, -53941],
  #[-48917, -41941, -5735, 198, 4613, 40830, 20324, -19271, 6246, -6125, -21533, 22213, 28044, 1229, 19823, -59930, 82008, 2600, 15023, -1066, 76080, 37651, 29534, -7172, -1762, -46485, -39488, 35852, -2968, 29586],
  #[82157, 53415, -1339, -909, 248, -63389, -25054, 36097, -9584, 10776, 28107, -45602, -27071, -825, -37026, 133162, -112033, 5356, 1557, 8644, -122305, -55723, -60902, -7194, 305, 59367, 60669, -75764, 1723, -53400],
  #[1830, -10099, -4861, -459, 1960, -2183, 15407, 2389, -504, 1249, -48, -13257, 1938, 2944, 3694, 18196, -19961, 2253, -240, -1235, -6705, -11460, -396, -2226, 1107, 5203, 10856, -6257, -4581, -8476],
  #[8516, 2807, -250, -73, 2001, -18421, -5407, 3895, -2004, 2150, 14622, -7031, 5241, -2366, -3680, 22534, -26908, -7019, 2136, -789, -25476, -7752, -9645, 8716, -5910, 15871, 12047, -16031, 6233, -14422],
  #[-36779, -18007, -4998, 368, -474, 27514, 19468, -12587, 4939, -4581, -15745, 21171, 3853, 5559, 10299, -62337, 68602, -6549, 3373, 891, 52841, 34912, 26294, 1867, -10095, -26100, -30567, 32701, 8098, 34794],
  #[-63496, -44336, -5460, 306, 916, 48060, 14981, -29751, 7285, -7401, -18434, 31949, 25155, 4692, 35534, -76186, 72863, -7306, -3209, -4238, 86616, 42592, 42645, -12399, 12036, -42021, -30628, 40957, 4715, 35439],
  #[17318, 24077, 4766, 223, -8443, -20196, -1913, 6240, -2489, 2562, 13818, -23653, -6445, 3587, -9452, 16588, -33431, -7010, -315, -7045, -30606, -9808, -13863, 5114, 2077, 15946, 4130, -18759, -1045, -15932],
  #[-5416, -6705, -4757, 280, -266, 13901, 2443, -13343, 1036, -1851, -1572, 5861, 1717, 4704, 3969, 449, 33652, 2526, 11710, 4135, 18543, -2673, 9798, 1193, 1949, -8099, -11106, 8315, 1809, 15575],
  #[-58321, -42580, -1225, 105, 7161, 57064, 35151, -32665, 7026, -7585, -25156, 30595, 24418, -4613, 10624, -92315, 79808, -4069, -5223, -2634, 93981, 43135, 45391, 495, 10652, -48690, -44492, 44097, 1873, 41016],
  #[-20773, -11559, 3609, -71, 6329, 11603, 7847, -2909, 3258, -3104, -9124, -77, 12794, -10150, 12326, -28331, 40956, -3847, 3930, 500, 26527, 11541, 13366, -99, 746, -13497, -11764, 23465, 4415, 23872],
  #[59029, 51005, -1630, -412, 1963, -55717, -21986, 25465, -6526, 7487, 31734, -29175, -29413, -1299, -30524, 73778, -85561, 6323, 3772, 844, -89741, -32054, -41628, 3397, 2028, 47656, 53151, -36147, -5933, -37681],
  #[15942, 12468, 818, -851, 576, -5538, -2026, -3408, -656, 1987, 9685, -10896, -4716, -2866, -10517, 21280, -5336, -5619, 463, -6804, -14758, -6353, -8317, -8167, -11211, 6213, 12379, -712, -1728, -7223]]

/-- The released projection coefficient at this output and Gram channel. -/
def weight (i : Fin 21) (p : Fin 30) : Int := entry inverseData i.val p.val

/-- Common scale of the projected mixed-derivative center and radius. -/
def denominator : Int := 21119989002635951742431244897428432773781624305528427046595504178906225315946274969709463994368

/-- The two cross-multiplied entries for the exact projected interval. -/
def Matches (i : Fin 21) (j : Fin 84) : Prop :=
  (List.ofFn fun p : Fin 30 => weight i p * entry midpointData p.val j.val).sum *
      FrobeniusRowDataMixed2569.scale =
    FrobeniusRowDataMixed2569.entry FrobeniusRowDataMixed2569.midpointData i.val j.val * denominator ∧
  (List.ofFn fun p : Fin 30 =>
      Int.ofNat (weight i p).natAbs * entry widthData p.val j.val).sum *
      FrobeniusRowDataMixed2569.scale =
    FrobeniusRowDataMixed2569.entry FrobeniusRowDataMixed2569.widthData i.val j.val * denominator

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

end MUB6Joint.PilotBox.SplitMixedProjectionLiteral2569
