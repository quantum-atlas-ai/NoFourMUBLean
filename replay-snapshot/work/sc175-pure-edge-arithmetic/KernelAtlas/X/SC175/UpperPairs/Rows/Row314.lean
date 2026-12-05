import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row314
private def orth (j : Nat) : Nat := (if j < 343 then (if j = 317 then 0x80fff2c7a667167367cd4bffb2215c62b68 else 0) else (if j < 356 then (if j = 343 then 0x93401de87b5b629e14f0f00fd4313bfd107 else 0) else (if j = 356 then 0x1171a5689aedd47e35815216ae68a5ffd10 else 0)))
private def unbiased (j : Nat) : Nat := (if j < 365 then (if j < 346 then (if j < 333 then (if j = 332 then 0x8000162e3e92a3386da06663f9022187da8 else 0) else (if j = 333 then 0x803ffb4639826305795fb9a0956d4094a24 else 0)) else (if j < 362 then (if j = 346 then 0x8000184a6a9f5765ca2066e6c8ed9768e84 else 0) else (if j = 362 then 0x800015566877e9c6363d6b25f7fe1c60658 else 0))) else (if j < 394 then (if j < 379 then (if j = 365 then 0x80001871f839eab656c688dd96ca0d70a83 else 0) else (if j = 379 then 0x8000178adf37a07c115668e1d92e167fddf else 0)) else (if j < 401 then (if j = 394 then 0x803ffc4201739588f98b58a91656bd6f9fd else 0) else (if j = 401 then 0x803e293401c764186e3977ace6211c71ee9 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 314 orth unbiased (314 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 314 orth unbiased (314 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 314 orth unbiased (314 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 314 orth unbiased (314 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 314 orth unbiased (314 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 14 (fun d => checkPair 314 orth unbiased (314 + (80 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 314 pass both released edge tests. -/
theorem checked : Rows 314 315 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 14)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
end Row314

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
