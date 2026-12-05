import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row157
private def orth (j : Nat) : Nat := (if j < 251 then (if j < 208 then (if j < 177 then (if j < 163 then (if j = 160 then 0x8783f4cf36261729c31d4674d2f99751bff else 0) else (if j = 163 then 0x117355215635bff4b7603a97e6a386263d1 else 0)) else (if j < 191 then (if j = 177 then 0x80fc2ffcffdf94b544e9dc102ef8b6581ba else 0) else (if j = 191 then 0x787e4ffd3be44da670bfec101d950b389fd else 0))) else (if j < 237 then (if j < 229 then (if j = 208 then 0x893ff4e5bbe0d6bc9cf752565cd950ecd19 else 0) else (if j = 229 then 0x2373f38d3ee3d255dfb35dd0dffd3c3d74b else 0)) else (if j < 245 then (if j = 237 then 0x8ec0143b1439d728af5a5736d445564f393 else 0) else (if j = 245 then 0x274f3f5712efff49bb243cd67fbe62eb7d else 0)))) else (if j < 302 then (if j < 279 then (if j < 266 then (if j = 251 then 0x1cbae3e0d7fdd15517e043162f64e6353ff else 0) else (if j = 266 then 0xa401139f3624550ab7554d3a91955959bff else 0)) else (if j < 287 then (if j = 279 then 0x837cdf7cded59815d0f9d5d1cffcc65e14f else 0) else (if j = 287 then 0xf6b93695d473ff50f6b3597ba474229738 else 0))) else (if j < 339 then (if j < 336 then (if j = 302 then 0x1373d21178f0ce468bbc60c9bffd8d33f87 else 0) else (if j = 336 then 0x52c33058833fff5a78041d129f39c27732 else 0)) else (if j < 358 then (if j = 339 then 0x1175b3b939ffca05bbcd404aaf998d3f7e5 else 0) else (if j = 358 then 0x75ffff8551d609973910d451bd6cd143e59 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j < 339 then (if j < 333 then (if j = 319 then 0x800019e9335a22e93a70b1d9497a775158b else 0) else (if j = 333 then 0x80001cc19989d25921a3b4a00701ed711bd else 0)) else (if j < 348 then (if j = 339 then 0x80001a9a56739c9611e9a3a4c712306599b else 0) else (if j < 376 then (if j = 348 then 0x803ff82e1d08f9e98db3bece2a570f10e3c else 0) else (if j = 376 then 0x803ff67657705e9b09a08ed6daa60694957 else 0)))) else (if j < 393 then (if j < 385 then (if j = 379 then 0x803ff71f3097154b0c96c90d7e56af358ea else 0) else (if j < 392 then (if j = 385 then 0x8000123abba685f8f38288db681e7c771c9 else 0) else (if j = 392 then 0x80001b1dbc4aa474b6df9521266a4f5b246 else 0))) else (if j < 398 then (if j = 393 then 0x803ffe499e1bf735fd6fdf5819b9d4a4430 else 0) else (if j < 405 then (if j = 398 then 0x803ff516de4dea3c2cf8bb5fab91dd205d7 else 0) else (if j = 405 then 0x803fb23b446c1ca5bb47943ff99d90454a5 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 157 orth unbiased (157 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 157 orth unbiased (157 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 157 orth unbiased (157 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 157 orth unbiased (157 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 157 orth unbiased (157 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 157 orth unbiased (157 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 157 orth unbiased (157 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 157 orth unbiased (157 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 157 orth unbiased (157 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 157 orth unbiased (157 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 157 orth unbiased (157 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 157 orth unbiased (157 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 157 orth unbiased (157 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 157 orth unbiased (157 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 157 orth unbiased (157 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 11 (fun d => checkPair 157 orth unbiased (157 + (240 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 157 pass both released edge tests. -/
theorem checked : Rows 157 158 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 11)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window240
end Row157

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
