import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row240
private def orth (j : Nat) : Nat := (if j < 300 then (if j < 257 then (if j < 249 then (if j = 242 then 0x3cb9affd592ef62664f2d6cf65c7fc35d6c else 0) else (if j = 249 then 0x17f40ec96e404e2e097ad9d464ed37ffce2 else 0)) else (if j < 285 then (if j = 257 then 0x81bff2d9805c3844bbaa651154b39b3d39c else 0) else (if j = 285 then 0x783ff1f3b7443746cd9562b813ffcf39542 else 0))) else (if j < 327 then (if j < 320 then (if j = 300 then 0x883ff3c755227628f594447495b7da3c16f else 0) else (if j = 320 then 0x723ff2875d4ff546b9c1617694879a50915 else 0)) else (if j < 356 then (if j = 327 then 0x62844eed19f80a13e9b1ffccbe1557578fc else 0) else (if j < 372 then (if j = 356 then 0x61c01e9913fd110628b8e5d20e3601408b8 else 0) else (if j = 372 then 0x8b7ff239434fb96597f654d4f483f027fae else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 376 then (if j = 372 then 0x80001a61b44da3b84a3097a0c9856a851b6 else 0) else (if j < 406 then (if j = 376 then 0x80001951629bddd9fd809b1ac9b15689202 else 0) else (if j = 406 then 0x8039a6c989ffc5a9f5ef54a16dce234d9cc else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 240 orth unbiased (240 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 240 orth unbiased (240 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 240 orth unbiased (240 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 240 orth unbiased (240 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 240 orth unbiased (240 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 240 orth unbiased (240 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 240 orth unbiased (240 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 240 orth unbiased (240 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 240 orth unbiased (240 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 240 orth unbiased (240 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 8 (fun d => checkPair 240 orth unbiased (240 + (160 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 240 pass both released edge tests. -/
theorem checked : Rows 240 241 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row240

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
