import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row193
private def orth (j : Nat) : Nat := (if j < 287 then (if j < 237 then (if j < 231 then (if j < 204 then (if j = 200 then 0x7d3f15c937303ff487763d96a57fa3313da else 0) else (if j = 204 then 0xf0b5d31d70fd0bc6338e568abe31ac313ff else 0)) else (if j < 235 then (if j = 231 then 0xf97332798df6c8b64fdc694adffd7c20fb0 else 0) else (if j = 235 then 0xdb39a43d0dfd1274b79d45535e451a433ff else 0))) else (if j < 247 then (if j < 245 then (if j = 237 then 0x8dc014fd91df158dacf15e503e1510df173 else 0) else (if j = 245 then 0xea6a4ffd2fda0ff51526d58ddde4b46460f else 0)) else (if j < 266 then (if j = 247 then 0x843ff4ad8a3f7c146b724111d8077b44b51 else 0) else (if j = 266 then 0x8d40142a24db8f5d2926744d6f0157d34f5 else 0)))) else (if j < 336 then (if j < 325 then (if j < 289 then (if j = 287 then 0xf772affd2fe44ff61cbbf6cd9eb51339da4 else 0) else (if j = 289 then 0x83bff33b334453aa4b215a32d2bdff35fe6 else 0)) else (if j < 333 then (if j = 325 then 0x81bff336f03d155b13365c76214d98593de else 0) else (if j = 333 then 0xf5ad8ffd06ee57d51c7efe4d5f2d213b559 else 0))) else (if j < 366 then (if j < 348 then (if j = 336 then 0xf02f8ffd42d3cc66311edc0edd28bc5863c else 0) else (if j = 348 then 0x873ff50d3e313d7553903e52883fb52f35e else 0)) else (if j < 384 then (if j = 366 then 0xe07814b112facd057fa83ccffe8965423ff else 0) else (if j < 401 then (if j = 384 then 0xd23954d8f2eb11c553bd48120ffd2b4df5f else 0) else (if j = 401 then 0xeab632dcd4ffd0c5cff74fd52f84df2dff8 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 394 then (if j = 393 then 0x803c3b19ff65bff5205d746a31ff3f5a664 else 0) else (if j < 404 then (if j = 394 then 0x803ffa532f61d90918dfc7c89a0f1a1825b else 0) else (if j = 404 then 0x803fa2cfff430c9c466891bee98d963c4e1 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 193 orth unbiased (193 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 193 orth unbiased (193 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 193 orth unbiased (193 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 193 orth unbiased (193 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 193 orth unbiased (193 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 193 orth unbiased (193 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 193 orth unbiased (193 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 193 orth unbiased (193 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 193 orth unbiased (193 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 193 orth unbiased (193 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 193 orth unbiased (193 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 193 orth unbiased (193 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 193 orth unbiased (193 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 7 (fun d => checkPair 193 orth unbiased (193 + (208 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 193 pass both released edge tests. -/
theorem checked : Rows 193 194 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 7)] (by decide +kernel)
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
end Row193

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
