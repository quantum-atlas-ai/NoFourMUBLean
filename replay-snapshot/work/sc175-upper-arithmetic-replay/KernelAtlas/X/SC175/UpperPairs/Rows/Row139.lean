import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row139
private def orth (j : Nat) : Nat := (if j < 244 then (if j < 216 then (if j < 173 then (if j < 148 then (if j = 140 then 0x79fffed50de05cb4c8bfe34f9f8c9d65d63 else 0) else (if j = 148 then 0xbdc5b41bff369764b77e373617ad6025be3 else 0)) else (if j < 192 then (if j = 173 then 0xf63de608ae3efe73bbff1a1a062bcb32bd9 else 0) else (if j = 192 then 0x52c34e1b93006408b879d6783754c03c59e else 0))) else (if j < 232 then (if j < 227 then (if j = 216 then 0xd3bb34b4d1ec9464a3e33891effd00583a1 else 0) else (if j = 227 then 0x7ffcbd2d07d32355b0c1d8921ffd125f4f0 else 0)) else (if j < 242 then (if j = 232 then 0x7dfff4d0f4e5137f5d355f4b7d00ced426e else 0) else (if j = 242 then 0x78bffe3d0ce3586564fae394ad8ca2575c6 else 0)))) else (if j < 293 then (if j < 257 then (if j < 249 then (if j = 244 then 0x76bff630d0d3da4e2d2653534c6ccdd9a32 else 0) else (if j = 249 then 0xb383b297c33898768b8c48f5569154247ff else 0)) else (if j < 262 then (if j = 257 then 0xc579e47d08f4d8d3a7914055cd94e057fff else 0) else (if j = 262 then 0x777ff5ad03e6194ea0be42d52e48aaef1ac else 0))) else (if j < 362 then (if j < 317 then (if j = 293 then 0x7dbff54989dc938dc90a57125e60fbe056b else 0) else (if j = 317 then 0xd23853d91fe69524cbce558feffd124cb69 else 0)) else (if j < 363 then (if j = 362 then 0xdc737709332c3555bf985bd1b46fff42354 else 0) else (if j < 372 then (if j = 363 then 0x8041041fc018d9c68f963cfcb528b4513ff else 0) else (if j = 372 then 0xc73a8534c9f65664838b3f5a1d5cd64d7ff else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 379 then (if j = 327 then 0x803fffadbe3427f64577ced909a15cc3863 else 0) else (if j < 385 then (if j = 379 then 0x800019eefb2216a9aa2d8ee889b91b68a12 else 0) else (if j = 385 then 0x803a220673ffd076f6495aa1aeb8e3b1924 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 139 orth unbiased (139 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 139 orth unbiased (139 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 139 orth unbiased (139 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 139 orth unbiased (139 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 139 orth unbiased (139 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 139 orth unbiased (139 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 139 orth unbiased (139 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 139 orth unbiased (139 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 139 orth unbiased (139 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 139 orth unbiased (139 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 139 orth unbiased (139 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 139 orth unbiased (139 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 139 orth unbiased (139 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 139 orth unbiased (139 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 139 orth unbiased (139 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 139 orth unbiased (139 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 13 (fun d => checkPair 139 orth unbiased (139 + (256 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 139 pass both released edge tests. -/
theorem checked : Rows 139 140 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 13)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row139

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
