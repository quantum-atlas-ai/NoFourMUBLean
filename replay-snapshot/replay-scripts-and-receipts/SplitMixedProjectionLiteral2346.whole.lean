import MUB6Joint.PilotBox.MixedChannelData2346
import MUB6Joint.PilotBox.FrobeniusRowDataMixed2346
import Init.Data.Fin.Lemmas
import Init.Data.List.OfFn
import Lean.Elab.Tactic.Decide
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346
open MixedChannelData2346 (entry midpointData widthData)

/-- Numerators of the released approximate left inverse in Gram channel order. -/
def inverseData : Array (Array Int) := #[
  #[-36921, -55451, -818, 27747, 9699, -49812, 1014, 292, -2443, 33584, 30249, 63, 25710, 196, 16892, 97879, -95068, 5617, -44343, 43381, 79323, 2500, 2018, 3038, -46517, 48666, 6079, -46195, 1751, -42650],
  #[19743, 1232, -436, 3000, -4854, 11111, -3810, 18, 4839, -8874, -5943, 250, -8852, -411, -7012, -11577, 21536, -903, 7069, 1748, -19944, -3009, -4097, -2987, 18303, -13820, 993, 13557, -881, 914],
  #[-11160, -7987, 152, 8847, 3891, -5135, -1501, 454, 2127, 4360, -1064, -228, 6738, -202, 708, 80, -15038, 1694, -1157, 1470, 9295, 986, 4450, -643, 2561, 13844, 1127, 5367, -1451, -15006],
  #[-107603, -115498, -247, 57998, 56029, -123381, -2291, 79, -983, 57314, 62240, 135, 61521, 505, 54183, 225871, -188147, 3999, -93697, 96836, 175207, 1640, -8031, 1005, -106050, 91952, 11449, -97702, 598, -101879],
  #[-6003, -7055, 159, 4642, 9217, -19880, 4682, 10, -417, 3570, 2310, -382, 6533, -2421, 5036, 1791, -7689, 4900, -332, 22376, 31641, -3106, 11031, -3072, -2921, 7401, -5044, -4084, -308, -4749],
  #[11263, 8204, -494, -5178, -1269, -628, -5245, 72, 9002, 4840, -2892, 447, -6171, -3706, -8245, -5802, 8686, -1846, 7233, -249, 9322, 4001, 19, 3606, -5161, -1656, 2069, 3097, -1183, -2742],
  #[45341, 59138, 360, -22802, -32187, 54380, 9494, -57, -8746, -27064, -38495, -155, -19602, -979, -18627, -83541, 94963, -1363, 46826, -46694, -92511, -403, -3448, 2521, 43007, -46795, 2689, 45959, 3319, 42258],
  #[-17631, -11070, 339, 7032, 21, -8386, 1453, 421, 4445, 7193, 3867, -622, 17511, -6158, 1583, 1824, -16683, -7090, -15186, 1992, 6572, 3751, 6967, 8761, -1972, 599, 5504, -4267, 5608, -264],
  #[-97143, -104184, -619, 50223, 53906, -119795, -3560, -67, 3799, 54785, 58187, -56, 58129, -2503, 48896, 220104, -198815, -4282, -98828, 101553, 166079, -2229, 591, -943, -98701, 97491, 1048, -90188, 1983, -98840],
  #[52908, 57591, -238, -32615, -36911, 67955, 2654, 514, 606, -25377, -26593, 142, -18943, -2295, -39399, -99290, 106508, 614, 58918, -50937, -86595, -4053, -985, -7827, 46814, -47795, -5914, 41455, -3685, 47255],
  #[-63143, -63415, -100, 32719, 35501, -77198, -2596, 183, 3998, 36376, 33037, 0, 39430, -3266, 28475, 147257, -126388, 14919, -66686, 66763, 95987, 3196, -14339, -1119, -57713, 58105, 8952, -59641, -3935, -60218],
  #[25413, 37236, -576, -17896, -27788, 44221, -851, 863, 4006, -11586, -21190, -143, -18195, -405, -13107, -77402, 59443, -5432, 30981, -21848, -30869, -6884, 2869, -8097, 39086, -28060, 1247, 24711, -680, 23715],
  #[28781, 33341, -115, -20795, -21533, 49808, 3486, 465, -3366, -20656, -14631, 114, -17868, 476, -17508, -58263, 59582, 6076, 26373, -16486, -44960, 2505, 473, 4780, 22564, -32773, -5857, 39309, 2719, 26629],
  #[53084, 58826, 40, -28757, -27698, 71078, 1227, -29, 3005, -24100, -31983, 241, -38635, -3326, -32972, -108819, 105860, 3107, 56732, -53869, -101905, -12876, -1812, -334, 50499, -47875, 456, 51091, 12169, 56661],
  #[44763, 46947, 354, -25736, -20534, 59530, 11389, -462, 247, -27629, -23207, 286, -34593, -11207, -20147, -96029, 86397, -4168, 42045, -49384, -91374, 2050, 4285, -4632, 44222, -42821, 5874, 47371, -6917, 47947],
  #[-29341, -22212, 20, 8459, 20, -29418, -896, 436, 3592, 24568, 14302, -942, 17439, -3393, 17365, 47696, -35045, 5845, -19588, 18765, 31896, 1082, -1722, -548, -20229, 13964, -8343, -17804, -561, -24091],
  #[-34827, -43598, 118, 15606, 22438, -53659, 4118, 401, -236, 20168, 28859, -577, 23965, -3336, 20560, 55668, -75197, -6758, -33518, 37006, 60823, -2023, -10772, 1557, -20879, 40415, 4403, -24967, 3630, -34991],
  #[14973, 19224, -793, -7134, -9252, 33007, 7550, 631, -10200, 3566, -13726, 222, -17049, 3006, -24024, -36077, 33344, -4576, 10289, -14748, -30032, 4001, 1934, 1886, 21602, -23085, -2739, 18240, -962, 12820],
  #[37813, 48789, 789, -23435, -30279, 56158, -2598, 361, -1159, -17376, -27520, -1027, -22163, 5063, -23416, -119046, 88396, -10141, 47762, -46541, -102955, -383, -166, -4615, 48785, -40111, 6286, 61758, -4057, 65852],
  #[6495, 14445, -22, -13834, -5056, 14433, -1874, 45, -3744, -5092, -2015, -79, -5689, 5274, -3288, -12907, 24436, 1099, 12864, -5543, -31830, 5195, 2805, 6265, 24368, -11659, 8093, 11046, 1239, 3722],
  #[-10340, -18446, 285, 3481, 11014, -32913, -4663, -130, 1600, 9519, 15449, -54, 12788, 4148, 8261, 17337, -35253, 566, -20495, 9718, 35582, -12885, 3950, -11399, -17453, 13908, 6671, -9809, 781, -17317]]

/-- The released projection coefficient at this output and Gram channel. -/
def weight (i : Fin 21) (p : Fin 30) : Int := entry inverseData i.val p.val

/-- Common scale of the projected mixed-derivative center and radius. -/
def denominator : Int := 21119989002635951742431244897428432773781624305528427046595504178906225315946274969709463994368

/-- The two cross-multiplied entries for the exact projected interval. -/
def Matches (i : Fin 21) (j : Fin 84) : Prop :=
  (List.ofFn fun p : Fin 30 => weight i p * entry midpointData p.val j.val).sum *
      FrobeniusRowDataMixed2346.scale =
    FrobeniusRowDataMixed2346.entry FrobeniusRowDataMixed2346.midpointData i.val j.val * denominator ∧
  (List.ofFn fun p : Fin 30 =>
      Int.ofNat (weight i p).natAbs * entry widthData p.val j.val).sum *
      FrobeniusRowDataMixed2346.scale =
    FrobeniusRowDataMixed2346.entry FrobeniusRowDataMixed2346.widthData i.val j.val * denominator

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

end MUB6Joint.PilotBox.SplitMixedProjectionLiteral2346
