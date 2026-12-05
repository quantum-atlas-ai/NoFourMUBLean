import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row186
private def orth (j : Nat) : Nat := (if j = 335 then 0x8038b6ef34dc9a0408fd4a3a1d600162656 else 0)
private def unbiased (j : Nat) : Nat := (if j < 398 then (if j < 397 then (if j = 316 then 0x80001a2fb4991891e15da675f8fd52311b2 else 0) else (if j = 397 then 0x8000182f6ba9c76ac0bea563c864cf4e70e else 0)) else (if j < 400 then (if j = 398 then 0x800019c2769261ba8016855f7926b560975 else 0) else (if j < 403 then (if j = 400 then 0x803ff058fbdc618a56d080e25c90a527f70 else 0) else (if j = 403 then 0x80337793ff7da29169a4813659216049dc6 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 186 orth unbiased (186 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 186 orth unbiased (186 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 186 orth unbiased (186 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 186 orth unbiased (186 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 186 orth unbiased (186 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 186 orth unbiased (186 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 186 orth unbiased (186 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 186 orth unbiased (186 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 186 orth unbiased (186 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 186 orth unbiased (186 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 186 orth unbiased (186 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 186 orth unbiased (186 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 186 orth unbiased (186 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 14 (fun d => checkPair 186 orth unbiased (186 + (208 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 186 pass both released edge tests. -/
theorem checked : Rows 186 187 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 14)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
  · exact window128
  · exact window144
  · exact window160
  · exact window176
  · exact window192
  · exact window208
end Row186

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
