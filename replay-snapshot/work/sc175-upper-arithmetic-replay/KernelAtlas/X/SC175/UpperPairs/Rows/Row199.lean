import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row199
private def orth (_ : Nat) : Nat := 0
private def unbiased (j : Nat) : Nat := (if j < 294 then (if j < 255 then (if j < 233 then (if j = 222 then 0x800017316faa92aa924c77683a1d416763a else 0) else (if j = 233 then 0x803ffb7c9f183ad98614ef62c8d2dd080e6 else 0)) else (if j < 276 then (if j = 255 then 0x800015223649ae696a1daf6346e1f35bdf5 else 0) else (if j < 286 then (if j = 276 then 0x803d92ac34c3e53a133ba26c3d105700718 else 0) else (if j = 286 then 0x80001f2a6d4f8a45668df2ac4680923ba53 else 0)))) else (if j < 342 then (if j < 327 then (if j = 294 then 0x800019f7919cd6f2b563a5fe09a93215199 else 0) else (if j = 327 then 0x80001cf328ac4780266ab82d9ad4781ee9e else 0)) else (if j < 401 then (if j = 342 then 0x803ffaf1a48fb973d4d7db1f2746ed2e52b else 0) else (if j < 407 then (if j = 401 then 0x803d1005a875a20affa2cfa186015a26b35 else 0) else (if j = 407 then 0x8029c81707a75b1a940198a3a611ca6de5f else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 199 orth unbiased (199 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 199 orth unbiased (199 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 199 orth unbiased (199 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 199 orth unbiased (199 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 199 orth unbiased (199 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 199 orth unbiased (199 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 199 orth unbiased (199 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 199 orth unbiased (199 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 199 orth unbiased (199 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 199 orth unbiased (199 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 199 orth unbiased (199 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 199 orth unbiased (199 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 199 orth unbiased (199 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 1 (fun d => checkPair 199 orth unbiased (199 + (208 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 199 pass both released edge tests. -/
theorem checked : Rows 199 200 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 1)] (by decide +kernel)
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
end Row199

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
