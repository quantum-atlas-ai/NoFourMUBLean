import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row302
private def orth (j : Nat) : Nat := (if j < 373 then (if j < 322 then (if j = 304 then 0x7c7ff6c9822d3315eb6d529246838e45350 else 0) else (if j = 322 then 0xf66ed404e6f6509ffd395d086eccd1e29f7 else 0)) else (if j < 374 then (if j = 373 then 0xd43b04c916ffd1f4a7724350be2564433f0 else 0) else (if j < 395 then (if j = 374 then 0x68c01dd4dbf71e6490caff53fe813a448d8 else 0) else (if j = 395 then 0x76801c946bf2a1f50944df9a3f14f6568c9 else 0))))
private def unbiased (j : Nat) : Nat := (if j < 403 then (if j = 355 then 0x803ffc8e3761541a953b455c49ae9875e4d else 0) else (if j < 405 then (if j = 403 then 0x803f9c3fff665be2acf0412d0b7888bc1d7 else 0) else (if j = 405 then 0x8038c5150f8de7d3ebffb55e59c96c7d174 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 302 orth unbiased (302 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 302 orth unbiased (302 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 302 orth unbiased (302 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 302 orth unbiased (302 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 302 orth unbiased (302 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 302 orth unbiased (302 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 10 (fun d => checkPair 302 orth unbiased (302 + (96 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 302 pass both released edge tests. -/
theorem checked : Rows 302 303 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 10)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
end Row302

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
