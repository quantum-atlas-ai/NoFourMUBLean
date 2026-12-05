import Lean.Elab.Command
import KernelAtlas.X.SC175.PhysicalParts.Cell06_06.Part005

local notation "ℕ" => Nat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace NoFourMUBs.KernelAtlas.X.SC175.Replay06_06
open NoFourMUBs.KernelAtlas NoFourMUBs.KernelAtlas.X.SC175

theorem ok_root_10_11_9 : run_root_10_11 T5_9 suffix5887 = some suffix5953 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_9 ([0, 0, 58554408350186242, 2397480712831217662, 2549042310233681334, 0, 17, 0, 159, 17, 159, 17, 159, 159, 407, 159, 407, 407, 17, 0, 3860636021781490130, 13, 0, 159, 159, 159, 159, 159, 159, 159, 159, 159, 407, 407, 3834076218149940194, 13, 3509843433510030290, 0, 0, 159, 407, 407, 407, 159, 159, 159, 159, 159, 159, 407, 159, 407, 407, 407, 407, 4328385860540631802, 4183884521006458898, 17, 4293557729874749970, 4221385786501892722, 4608198590610757842, 3905293786281470770, 3985708261748345242, 13, 4291934902026177790, 3517834684486413590] ++ tail) = some tail from by
      intro tail
      rfl) suffix5953
  | decide +kernel

theorem ok_root_10_11_10 : run_root_10_11 T5_10 suffix5953 = some suffix5953 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_10 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5953
  | decide +kernel

theorem ok_root_10_11_11 : run_root_10_11 T5_11 suffix5953 = some suffix5953 := by
  first
  | exact (show ∀ tail : List ℕ, run_root_10_11 T5_11 ([] ++ tail) = some tail from by
      intro tail
      rfl) suffix5953
  | decide +kernel

theorem ok_root_10_11 : run_root_10 T4_11 suffix5036 = some suffix5953 := by
  have h12 : allH [] run_root_10_11 suffix5953 = some suffix5953 := rfl
  have h11 := prepend (f := run_root_10_11) ok_root_10_11_11 h12
  have h10 := prepend (f := run_root_10_11) ok_root_10_11_10 h11
  have h9 := prepend (f := run_root_10_11) ok_root_10_11_9 h10
  have h8 := prepend (f := run_root_10_11) ok_root_10_11_8 h9
  have h7 := prepend (f := run_root_10_11) ok_root_10_11_7 h8
  have h6 := prepend (f := run_root_10_11) ok_root_10_11_6 h7
  have h5 := prepend (f := run_root_10_11) ok_root_10_11_5 h6
  have h4 := prepend (f := run_root_10_11) ok_root_10_11_4 h5
  have h3 := prepend (f := run_root_10_11) ok_root_10_11_3 h4
  have h2 := prepend (f := run_root_10_11) ok_root_10_11_2 h3
  have h1 := prepend (f := run_root_10_11) ok_root_10_11_1 h2
  have h0 := prepend (f := run_root_10_11) ok_root_10_11_0 h1
  exact h0

theorem ok_root_10 : run_root T3_10 suffix4998 = some suffix5953 := by
  have h12 : allH [] run_root_10 suffix5953 = some suffix5953 := rfl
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

theorem ok_root_11 : run_root T3_11 suffix5953 = some suffix5971 := by
  first
  | exact (show ∀ tail : List ℕ, run_root T3_11 ([0, 0, 2345161552256378882, 2047836016003803194, 0, 0, 0, 0, 3263271353990769146, 3407122658995145394, 3790051773524728162, 3861643174247045770, 13, 13, 3100851496662780578, 3352718824034339650, 0, 3870272141208677178] ++ tail) = some tail from by
      intro tail
      rfl) suffix5971
  | decide +kernel

theorem ok_root : top3L cfg t2cfg (leafLH labs2 labT2 408) ((cfg.W0.add T1_6.v).add T2_6.v) T1_6 T2_6 L3 L4 L5 suffix0 = some suffix5971 := by
  have h12 : allH [] run_root suffix5971 = some suffix5971 := rfl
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

end NoFourMUBs.KernelAtlas.X.SC175.Replay06_06
