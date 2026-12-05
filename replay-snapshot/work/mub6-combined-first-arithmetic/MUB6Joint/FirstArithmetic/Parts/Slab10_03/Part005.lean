import MUB6Joint.FirstArithmetic.Parts.Slab10_03.Part004

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace MUB6Joint.Seed0Native.Slab10_03
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.Seed0Check

theorem ok_root_11_5 : run_root_11 T4_5 suffix5412 = some suffix5510 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_5 ([0, 0, 13, 2101018535714278106, 0, 0, 4366934737857386002, 0, 13, 13, 2345632143940765682, 3174285678957102346, 3443811163191773378, 3880660326820464410, 13, 13, 2705876133513918706, 3462454482260141690, 4168345345460995530, 13, 13, 3736597915743413442, 0, 13, 21, 4205706750065165142, 13, 3165823837812888794, 0, 4609654575178717034, 4609804143161964010, 0, 3772591528074819930, 4177906698193741794, 3191609583715297818, 3565390760341170434, 3156209707828828618, 3845216469936551834, 3844182929388415154, 4384597292248024786, 13, 3673107715633989746, 3209711943871748330, 4033826694817343050, 21, 3529397147828005498, 3862645927790791034, 4349602035830929562, 4141570038237395290, 4609909257759823794, 3493069283755641362, 3898366861680085234, 3655629879430764986, 4385160242075039610, 0, 21, 21, 21, 21, 21, 4610340412204901238, 21, 21, 21, 21, 21, 4079535592663332394, 4286938669883495222, 4609074393720571514, 4609303178093265978, 0, 4608933106632336778, 13, 13, 4546322259087369298, 4231079081112746162, 4609293780532962986, 3546690266987071930, 4042033449179850842, 3772063763034642658, 4609645392493258274, 4608467368901641618, 13, 4383532964967982994, 4608669541711242498, 0, 4465160707887113658, 4609478876301713982, 21, 21, 21, 21, 21, 4608766100482893242, 4608863562014769966, 4610111731799970946, 4610591170309120278, 0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5510
  | decide +kernel

theorem ok_root_11_6 : run_root_11 T4_6 suffix5510 = some suffix5511 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_6 ([0] ++ tail) = some tail from by
      intro tail
      rfl) suffix5511
  | decide +kernel

theorem ok_root_11_7 : run_root_11 T4_7 suffix5511 = some suffix5511 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_7 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5511
  | decide +kernel

theorem ok_root_11_8 : run_root_11 T4_8 suffix5511 = some suffix5511 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_8 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5511
  | decide +kernel

theorem ok_root_11_9 : run_root_11 T4_9 suffix5511 = some suffix5511 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_9 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5511
  | decide +kernel

theorem ok_root_11_10 : run_root_11 T4_10 suffix5511 = some suffix5511 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5511
  | decide +kernel

theorem ok_root_11_11 : run_root_11 T4_11 suffix5511 = some suffix5511 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_11 T4_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5511
  | decide +kernel

theorem ok_root_11 : run_root T3_11 suffix5199 = some suffix5511 := by
  have h12 : allH [] run_root_11 suffix5511 = some suffix5511 := rfl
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

theorem ok_root : top3L cfg t2cfg MUB6Joint.HintOwners.hinted ((cfg.W0.add T1_10.v).add T2_3.v) T1_10 T2_3 L3 L4 L5 suffix0 = some suffix5511 := by
  have h12 : allH [] run_root suffix5511 = some suffix5511 := rfl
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


end MUB6Joint.Seed0Native.Slab10_03
