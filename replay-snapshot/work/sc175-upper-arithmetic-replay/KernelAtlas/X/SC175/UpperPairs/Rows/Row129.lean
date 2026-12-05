import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row129
private def orth (j : Nat) : Nat := (if j < 240 then (if j < 174 then (if j < 134 then (if j < 131 then (if j = 130 then 0x75fff8796e32b6d293984792534bab563e7 else 0) else (if j < 132 then (if j = 131 then 0x976d598d1ff937277f82951efa8d160fff else 0) else (if j = 132 then 0x163a9505d6e54c1f80b34d4d0ffceff9d27 else 0))) else (if j < 139 then (if j = 134 then 0x2231b599b3d2900f0cdb654b3ffceed417b else 0) else (if j < 159 then (if j = 139 then 0x1bfb345142ffcd137ffb434a7fd9254d3fd else 0) else (if j = 159 then 0x79fff44fb54a1634bb7f4131b789972ffa8 else 0)))) else (if j < 196 then (if j < 183 then (if j = 174 then 0x84801ccd74d598e59510dc917d254356593 else 0) else (if j < 189 then (if j = 183 then 0x7d3ff6c99122b7949f9459ce9433b647fcf else 0) else (if j = 189 then 0x1bf8c3ed41ffcda40fe953ce9fb8e73fff4 else 0))) else (if j < 217 then (if j < 205 then (if j = 196 then 0x14f3258134dccfdffcfd5f473e64fddb60c else 0) else (if j = 205 then 0x7d7ff31f844756467798533505f15d377af else 0)) else (if j < 218 then (if j = 217 then 0x7ffff6496231bad3c3a83412f627ab4c79b else 0) else (if j = 218 then 0x753ff45b883396a63b9d43fa545d204e7dc else 0))))) else (if j < 296 then (if j < 269 then (if j < 253 then (if j = 240 then 0x71fff89d8043b43293633c98836b515cbea else 0) else (if j < 264 then (if j = 253 then 0x2134454921e5d373ffc152127ffcd458b5d else 0) else (if j = 264 then 0x112f7579abde964f6c3e3d566f80aaffd1d else 0))) else (if j < 280 then (if j < 272 then (if j = 269 then 0x7586052cea932ff47a340faf3cbffbdb8 else 0) else (if j = 272 then 0x707ff5c3b02c573447ab37fcf61cf454386 else 0)) else (if j < 284 then (if j = 280 then 0x162e8571cae0105f647d4cceaffcdde796a else 0) else (if j = 284 then 0x97811db957dca0d4d487ee0d1ffd4f560d1 else 0)))) else (if j < 314 then (if j < 311 then (if j = 296 then 0x823e87dd471ffab42b8e4ed48313bc3ffff else 0) else (if j < 313 then (if j = 311 then 0x82401e2189e09654e4d0f58ddcb9314e5b4 else 0) else (if j = 313 then 0x72fff5bd7a48f943379321d6174b515d380 else 0))) else (if j < 369 then (if j < 328 then (if j = 314 then 0x7c3ff483c93a92d563a839f9a6995f36ba0 else 0) else (if j = 328 then 0x73bff75933417b429b9819dac58f5b53fe0 else 0)) else (if j < 396 then (if j = 369 then 0x2ab4253144f2123457714ad32ca9494c7ff else 0) else (if j = 396 then 0x26f545653bddd1d42bcd47902ffd1c5f348 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j < 296 then (if j = 139 then 0x8000188e8d7297d8f9cb79a21692079fdcf else 0) else (if j = 296 then 0x80001541b4a1e567d62a779fb93db99e9a5 else 0)) else (if j < 397 then (if j = 379 then 0x8000176a582d617c25f96a54c9165c95215 else 0) else (if j < 403 then (if j = 397 then 0x803ff95ea432dd0f808ab516d9518dcf8a0 else 0) else (if j = 403 then 0x803ffc538f9fd43360c46cad76194e7deab else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 129 orth unbiased (129 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 129 orth unbiased (129 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 129 orth unbiased (129 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 129 orth unbiased (129 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 129 orth unbiased (129 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 129 orth unbiased (129 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 129 orth unbiased (129 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 129 orth unbiased (129 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 129 orth unbiased (129 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 129 orth unbiased (129 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 129 orth unbiased (129 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 129 orth unbiased (129 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 129 orth unbiased (129 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 129 orth unbiased (129 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 129 orth unbiased (129 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 129 orth unbiased (129 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 129 orth unbiased (129 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 7 (fun d => checkPair 129 orth unbiased (129 + (272 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 129 pass both released edge tests. -/
theorem checked : Rows 129 130 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 7)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window256
  · exact window272
end Row129

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
