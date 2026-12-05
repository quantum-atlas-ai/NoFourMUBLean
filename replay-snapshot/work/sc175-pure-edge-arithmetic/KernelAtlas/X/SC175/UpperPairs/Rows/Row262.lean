import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row262
private def orth (j : Nat) : Nat := (if j < 314 then (if j < 308 then (if j < 282 then (if j = 272 then 0xc53475a2dc5893efc12c4bfff4d95db2576 else 0) else (if j = 282 then 0x74be3f093b4899ae98a0d652363083ffd75 else 0)) else (if j < 311 then (if j = 308 then 0xdab9b4ffa44fd1dfe8c64479e4e4f0ffd29 else 0) else (if j = 311 then 0xdeb9f7ff3c327e62b16935bff3b36d475b5 else 0))) else (if j < 355 then (if j < 335 then (if j = 314 then 0xd7b4b4db2f5d504ffd23457eb4e181d38f9 else 0) else (if j = 335 then 0x733ffefd5c4d518f44c6eb1a14b49ad9986 else 0)) else (if j < 396 then (if j = 355 then 0x723eeffcf23719aec0e9ea8f4640bdff918 else 0) else (if j = 396 then 0x84bff4ed2de74e4f1d5044d5bee962df0fa else 0))))
private def unbiased (j : Nat) : Nat := (if j < 377 then (if j = 314 then 0x800018fe2277dc26027f9750c8c5fc87a4c else 0) else (if j < 401 then (if j = 377 then 0x800015e69b93df76d5f174dbc89e5876a18 else 0) else (if j = 401 then 0x803f3f20019be1b5824dfba1b4e19b4b9f5 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 262 orth unbiased (262 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 262 orth unbiased (262 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 262 orth unbiased (262 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 262 orth unbiased (262 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 262 orth unbiased (262 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 262 orth unbiased (262 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 262 orth unbiased (262 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 262 orth unbiased (262 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 262 orth unbiased (262 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 2 (fun d => checkPair 262 orth unbiased (262 + (144 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 262 pass both released edge tests. -/
theorem checked : Rows 262 263 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 2)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row262

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
