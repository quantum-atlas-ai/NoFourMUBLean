import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row189
private def orth (j : Nat) : Nat := (if j < 262 then (if j < 242 then (if j < 227 then (if j = 216 then 0xd439858d0febd0e397ec34118ffd0f5b79d else 0) else (if j < 232 then (if j = 227 then 0x887ffccd32e260e4f8c6df0f6fe1135fd03 else 0) else (if j = 232 then 0x83bff57134eb4f5fc0de5486ff0cebdda1c else 0))) else (if j < 249 then (if j < 244 then (if j = 242 then 0x80bffd3d60e554751d2de092fc30e654e0a else 0) else (if j = 244 then 0x7d3ff6811ddd950e90d844d01e40e7e1dee else 0)) else (if j < 257 then (if j = 249 then 0xb1c0133faf40d55567d03db637e54627fc9 else 0) else (if j = 257 then 0xc938955d33f6d582b3973a94bdbcff57fff else 0)))) else (if j < 346 then (if j < 317 then (if j < 293 then (if j = 262 then 0x7e7ff62948ebd45f1c7230135fa0c4f518b else 0) else (if j = 293 then 0x843ff5cdc6e28ebe24c947107fe0faea143 else 0)) else (if j < 343 then (if j = 317 then 0xd4b624b13fe5d2c413cf544ffffd0a5335a else 0) else (if j = 343 then 0xe9fcb6ad5b2df8434fec2a91d59fc2447ff else 0))) else (if j < 363 then (if j < 362 then (if j = 346 then 0xc8fac929663e31c2d3883d97f39364513ff else 0) else (if j = 362 then 0xdeb258095715b6c4f3a9600ea417ff40392 else 0)) else (if j < 372 then (if j = 363 then 0x798015338c24d7958bba327d95f0cc52fcc else 0) else (if j = 372 then 0xccb905d8e0f2d4e3c3a33bda4d74e34bbff else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j < 362 then (if j = 327 then 0x803fff99dd30e596897fc3d5e9e163cf07c else 0) else (if j = 362 then 0x800015ba6186a8e7a1a263e3d9a581a11c7 else 0)) else (if j < 385 then (if j = 379 then 0x80001966d829d8b9ee24852759196272207 else 0) else (if j = 385 then 0x803c61fa8effcf46925c3e22bde106b7980 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 189 orth unbiased (189 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 189 orth unbiased (189 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 189 orth unbiased (189 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 189 orth unbiased (189 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 189 orth unbiased (189 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 189 orth unbiased (189 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 189 orth unbiased (189 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 189 orth unbiased (189 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 189 orth unbiased (189 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 189 orth unbiased (189 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 189 orth unbiased (189 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 189 orth unbiased (189 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 189 orth unbiased (189 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 11 (fun d => checkPair 189 orth unbiased (189 + (208 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 189 pass both released edge tests. -/
theorem checked : Rows 189 190 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 11)] (by decide +kernel)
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
end Row189

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
