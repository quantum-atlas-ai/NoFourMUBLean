import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row181
private def orth (j : Nat) : Nat := (if j < 334 then (if j < 242 then (if j < 207 then (if j = 198 then 0x897ff68d21ff96cdfc524667fdf0d3c6cfe else 0) else (if j < 227 then (if j = 207 then 0xe66e73bb6d525633e7ff3c3a52ad877eb3f else 0) else (if j = 227 then 0x88bffcfd0959daee0921da1595690be0d57 else 0))) else (if j < 300 then (if j < 285 then (if j = 242 then 0x8dbffdd50d42e50e08a1d9cc7714bbf8d6f else 0) else (if j = 285 then 0xe2b96467b440540ffcf449ff2424c6f254e else 0)) else (if j < 320 then (if j = 300 then 0xe9350537ca2e184f20e533796664d3ffd31 else 0) else (if j = 320 then 0xddbcb413af49127ff9043e3ff46d35ec508 else 0)))) else (if j < 356 then (if j < 343 then (if j = 334 then 0x823ff52cddfb522e49365515ce5cd4fa8fa else 0) else (if j < 347 then (if j = 343 then 0x89401877653c7563f53939bcc4fb3e459bc else 0) else (if j = 347 then 0x7e3ff5ad1bf1906dd9385a5abd7916e64df else 0))) else (if j < 376 then (if j < 362 then (if j = 356 then 0xe2b473b75d65d92327c33c7ff3d1495a36a else 0) else (if j = 362 then 0x594228af914ff8f155215dbb6403ff26d39 else 0)) else (if j < 399 then (if j = 376 then 0xea33454fe04195deccb646b924ccbcffd66 else 0) else (if j = 399 then 0xe735e57b8c38952fa8f9317ff58114e0d45 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 391 then (if j = 378 then 0x80001a2e636722b52203831e2779ef70e82 else 0) else (if j < 393 then (if j = 391 then 0x8000194ecf096b88d1cd8ea3b64d6c89668 else 0) else (if j = 393 then 0x803ffd6902883325f8d478ecf6c0b7846d6 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 181 orth unbiased (181 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 181 orth unbiased (181 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 181 orth unbiased (181 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 181 orth unbiased (181 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 181 orth unbiased (181 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 181 orth unbiased (181 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 181 orth unbiased (181 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 181 orth unbiased (181 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 181 orth unbiased (181 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 181 orth unbiased (181 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 181 orth unbiased (181 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 181 orth unbiased (181 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 181 orth unbiased (181 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 181 orth unbiased (181 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 3 (fun d => checkPair 181 orth unbiased (181 + (224 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 181 pass both released edge tests. -/
theorem checked : Rows 181 182 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 3)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window224
end Row181

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
