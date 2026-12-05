import MUB6Joint.FirstArithmetic.Parts.Slab00_04.Part001

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab00_04
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_11_4_10 : run_root_11_4 T5_10 suffix1810 = some suffix1810 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1810
  | decide +kernel

theorem ok_root_11_4_11 : run_root_11_4 T5_11 suffix1810 = some suffix1810 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11_4 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1810
  | decide +kernel

theorem ok_root_11_4 : run_root_11 T4_4 suffix1054 = some suffix1810 := by
  have h12 : allH [] run_root_11_4 suffix1810 = some suffix1810 := rfl
  have h11 := prepend (f := run_root_11_4) ok_root_11_4_11 h12
  have h10 := prepend (f := run_root_11_4) ok_root_11_4_10 h11
  have h9 := prepend (f := run_root_11_4) ok_root_11_4_9 h10
  have h8 := prepend (f := run_root_11_4) ok_root_11_4_8 h9
  have h7 := prepend (f := run_root_11_4) ok_root_11_4_7 h8
  have h6 := prepend (f := run_root_11_4) ok_root_11_4_6 h7
  have h5 := prepend (f := run_root_11_4) ok_root_11_4_5 h6
  have h4 := prepend (f := run_root_11_4) ok_root_11_4_4 h5
  have h3 := prepend (f := run_root_11_4) ok_root_11_4_3 h4
  have h2 := prepend (f := run_root_11_4) ok_root_11_4_2 h3
  have h1 := prepend (f := run_root_11_4) ok_root_11_4_1 h2
  have h0 := prepend (f := run_root_11_4) ok_root_11_4_0 h1
  exact h0

theorem ok_root_11_5 : run_root_11 T4_5 suffix1810 = some suffix1873 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_5 ([0, 2589099202060675274, 0, 0, 17, 3574974103461812706, 4349610831010596898, 4610731992391923434, 0, 4611119857290679394, 4610723281360250482, 21, 21, 3701955404491584134, 3557805448186560518, 0, 17, 3837063118073984186, 3084152112982378818, 3944401213907937034, 3683297989457877002, 4584070690970371402, 17, 3274113328029844230, 13, 3602259583774475722, 3264516000788481794, 4232939453743162286, 17, 17, 17, 17, 17, 17, 17, 17, 0, 4584661050625229126, 21, 4611048496334595234, 21, 4610864182569042830, 21, 3927003791527690246, 1, 4548367348564083270, 4611225010527936646, 4611198279569326382, 1, 17, 17, 21, 17, 17, 17, 4611638503714202014, 17, 4610600171767669742, 4611233275683733790, 17, 3873091905673642878, 0, 3467768403025584254] ++ tail) = some tail from by
      intro tail
      rfl) suffix1873
  | decide +kernel

theorem ok_root_11_6 : run_root_11 T4_6 suffix1873 = some suffix1873 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_6 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1873
  | decide +kernel

theorem ok_root_11_7 : run_root_11 T4_7 suffix1873 = some suffix1873 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1873
  | decide +kernel

theorem ok_root_11_8 : run_root_11 T4_8 suffix1873 = some suffix1873 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1873
  | decide +kernel

theorem ok_root_11_9 : run_root_11 T4_9 suffix1873 = some suffix1873 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1873
  | decide +kernel

theorem ok_root_11_10 : run_root_11 T4_10 suffix1873 = some suffix1873 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1873
  | decide +kernel

theorem ok_root_11_11 : run_root_11 T4_11 suffix1873 = some suffix1873 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix1873
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix1044 = some suffix1873 := by
  have h12 : allH [] run_root_11 suffix1873 = some suffix1873 := rfl
  have h11 := prepend (f := run_root_11) ok_root_11_11 h12
  have h10 := prepend (f := run_root_11) ok_root_11_10 h11
  have h9 := prepend (f := run_root_11) ok_root_11_9 h10
  have h8 := prepend (f := run_root_11) ok_root_11_8 h9
  have h7 := prepend (f := run_root_11) ok_root_11_7 h8
  have h6 := prepend (f := run_root_11) ok_root_11_6 h7
  have h5 := prepend (f := run_root_11) ok_root_11_5 h6
  have h4 := prepend (f := run_root_11) ok_root_11_4 h5
  have h3 := prepend (f := run_root_11) ok_root_11_3 h4
  have h2 := prepend (f := run_root_11) ok_root_11_2 h3
  have h1 := prepend (f := run_root_11) ok_root_11_1 h2
  have h0 := prepend (f := run_root_11) ok_root_11_0 h1
  exact h0

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_0.v).add T2_4.v) T1_0 T2_4 L3 L4 L5 suffix0 = some suffix1873 := by
  have h12 : allH [] run_root suffix1873 = some suffix1873 := rfl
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


end MUB6Joint.Seed0Native.Slab00_04
