import MUB6Joint.FirstArithmetic.Parts.Slab06_06.Part001

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab06_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_10_9_6 : run_root_10_9 T5_6 suffix1898 = some suffix1906 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_6 ([0, 21, 6933780021931230, 240161970588418046, 21, 16072017350491886, 176332873416851454, 21] ++ tail) = some tail from by
      intro tail
      rfl) suffix1906
  | decide +kernel

theorem ok_root_10_9_7 : run_root_10_9 T5_7 suffix1906 = some suffix1906 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1906
  | decide +kernel

theorem ok_root_10_9_8 : run_root_10_9 T5_8 suffix1906 = some suffix1906 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1906
  | decide +kernel

theorem ok_root_10_9_9 : run_root_10_9 T5_9 suffix1906 = some suffix1906 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1906
  | decide +kernel

theorem ok_root_10_9_10 : run_root_10_9 T5_10 suffix1906 = some suffix1906 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1906
  | decide +kernel

theorem ok_root_10_9_11 : run_root_10_9 T5_11 suffix1906 = some suffix1906 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_9 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1906
  | decide +kernel

theorem ok_root_10_9 : run_root_10 T4_9 suffix1164 = some suffix1906 := by
  have h12 : allH [] run_root_10_9 suffix1906 = some suffix1906 := rfl
  have h11 := prepend (f := run_root_10_9) ok_root_10_9_11 h12
  have h10 := prepend (f := run_root_10_9) ok_root_10_9_10 h11
  have h9 := prepend (f := run_root_10_9) ok_root_10_9_9 h10
  have h8 := prepend (f := run_root_10_9) ok_root_10_9_8 h9
  have h7 := prepend (f := run_root_10_9) ok_root_10_9_7 h8
  have h6 := prepend (f := run_root_10_9) ok_root_10_9_6 h7
  have h5 := prepend (f := run_root_10_9) ok_root_10_9_5 h6
  have h4 := prepend (f := run_root_10_9) ok_root_10_9_4 h5
  have h3 := prepend (f := run_root_10_9) ok_root_10_9_3 h4
  have h2 := prepend (f := run_root_10_9) ok_root_10_9_2 h3
  have h1 := prepend (f := run_root_10_9) ok_root_10_9_1 h2
  have h0 := prepend (f := run_root_10_9) ok_root_10_9_0 h1
  exact h0

theorem ok_root_10_10 : run_root_10 T4_10 suffix1906 = some suffix1915 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_10 ([3607390356941562734, 0, 2882310377699326610, 2134712761278185102, 0, 17, 1252375846245629830, 0, 1208901550005460758] ++ tail) = some tail from by
      intro tail
      rfl) suffix1915
  | decide +kernel

theorem ok_root_10_11 : run_root_10 T4_11 suffix1915 = some suffix1915 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1915
  | decide +kernel

theorem ok_root_10 : run_root T3_10 suffix1157 = some suffix1915 := by
  have h12 : allH [] run_root_10 suffix1915 = some suffix1915 := rfl
  have h11 := prepend (f := run_root_10) ok_root_10_11 h12
  have h10 := prepend (f := run_root_10) ok_root_10_10 h11
  have h9 := prepend (f := run_root_10) ok_root_10_9 h10
  have h8 := prepend (f := run_root_10) ok_root_10_8 h9
  have h7 := prepend (f := run_root_10) ok_root_10_7 h8
  have h6 := prepend (f := run_root_10) ok_root_10_6 h7
  have h5 := prepend (f := run_root_10) ok_root_10_5 h6
  have h4 := prepend (f := run_root_10) ok_root_10_4 h5
  have h3 := prepend (f := run_root_10) ok_root_10_3 h4
  have h2 := prepend (f := run_root_10) ok_root_10_2 h3
  have h1 := prepend (f := run_root_10) ok_root_10_1 h2
  have h0 := prepend (f := run_root_10) ok_root_10_0 h1
  exact h0

theorem ok_root_11 : run_root T3_11 suffix1915 = some suffix1992 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([0, 0, 8724112715170526, 54041730153660750, 8565714262565870, 8812151038477006, 8143209823888658, 0, 40528585502882274, 0, 8653477640562226, 99077219520373778, 504401263359869846, 1116889446672787402, 1526717193285752706, 8556720600516266, 8882322179749530, 9005209717572826, 0, 90070509724058438, 252200388735803918, 621494664344749426, 8407624950580826, 8873508764211058, 8785891260122218, 8830237187023702, 396314811707803178, 603480618261009866, 8591973650547938, 117091171311191626, 324256806086825442, 8354556301616594, 8293198687954234, 8829012849166098, 8908298385299154, 990788931829180330, 1274515906030548866, 8503162627483138, 8740588637553970, 8371410051294858, 0, 21, 9, 8441727087871978, 8397755547936754, 13, 765607967479646426, 0, 0, 0, 2624784951216769850, 2607131192545917850, 2795922858033814218, 0, 297233970283145294, 8072830548347546, 1098875450367663166, 2436197871544966206, 0, 458597510013696658, 0, 854571718067354774, 700309988811210102, 0, 8080449812831090, 341078330054802798, 21, 8116621586369498, 405322077036170454, 1796934388366269526, 0, 3224583417138572302, 0, 0, 0, 0, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix1992
  | decide +kernel

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_6.v).add T2_6.v) T1_6 T2_6 L3 L4 L5 suffix0 = some suffix1992 := by
  have h12 : allH [] run_root suffix1992 = some suffix1992 := rfl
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


end MUB6Joint.Seed0Native.Slab06_06
