import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row229
private def orth (j : Nat) : Nat := (if j < 292 then (if j < 271 then (if j < 268 then (if j = 259 then 0xa1802f6925ffcf842501f58cdeb0b8489d6 else 0) else (if j < 270 then (if j = 268 then 0x88fde4532f2b9819034f40b564496d4abff else 0) else (if j = 270 then 0x7b3da889792477048344521354139f387ff else 0))) else (if j < 275 then (if j = 271 then 0x917fe67387095726f78a2f7ff4e0ea60fa0 else 0) else (if j < 288 then (if j = 275 then 0x85801d6930f350a59938e2d33e0110419ac else 0) else (if j = 288 then 0xf1f125195df9918ec4ae3e509ffcf1fad24 else 0)))) else (if j < 373 then (if j < 304 then (if j = 292 then 0xd7355471e5eb8b2de52662cadffd4be14f8 else 0) else (if j < 322 then (if j = 304 then 0x7cbff571c122b8f57b6b4a4e5827853cf71 else 0) else (if j = 322 then 0xf032f38d64fc0d9f6d1560c5bffcfeee56c else 0))) else (if j < 374 then (if j = 373 then 0xc4fa54c95effcec51f3e570ead8d853ffd4 else 0) else (if j < 395 then (if j = 374 then 0x7d401e5906fd55446103ffd16db5083e57d else 0) else (if j = 395 then 0x89001db4a3fb9874b94de696de5cd24a967 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 403 then (if j = 395 then 0x800016857e7066c8d67f6c1e68925b8e1b2 else 0) else (if j < 405 then (if j = 403 then 0x803daba3ff6b191378fd3fea8bb8cfac5ea else 0) else (if j = 405 then 0x803a95755f88a4736fffb4d98ae59f6fd7d else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 229 orth unbiased (229 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 229 orth unbiased (229 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 229 orth unbiased (229 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 229 orth unbiased (229 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 229 orth unbiased (229 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 229 orth unbiased (229 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 229 orth unbiased (229 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 229 orth unbiased (229 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 229 orth unbiased (229 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 229 orth unbiased (229 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 229 orth unbiased (229 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 3 (fun d => checkPair 229 orth unbiased (229 + (176 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 229 pass both released edge tests. -/
theorem checked : Rows 229 230 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 3)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row229

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
