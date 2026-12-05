import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row229

private def orth (j : Nat) : Nat := (if j < 172 then (if j < 83 then (if j < 69 then (if j < 22 then (if j < 12 then (if j = 6 then 0x7dfff7b59530f74403473f1515ef75437b6 else 0) else (if j = 12 then 0x7abef7f55523bc63fb5d319825778d343ff else 0)) else (if j < 45 then (if j = 22 then 0x8d801e6512f416244d0fee4f6f5ce654942 else 0) else (if j = 45 then 0xf9f1d55ccbffcfbf3d1541077f7114eb5e7 else 0))) else (if j < 71 then (if j < 70 then (if j = 69 then 0x8f7ff80e5a1d7c4d281f414d583363ded3d else 0) else (if j = 70 then 0xe877244584ffcbde890d4c4aef653af9129 else 0)) else (if j < 72 then (if j = 71 then 0xe77064e99ef54cae78ec4b4b2ffd2ce8d52 else 0) else (if j = 72 then 0x8dfff60b3230d9a69b493ef756a53455f5c else 0)))) else (if j < 145 then (if j < 118 then (if j < 104 then (if j = 83 then 0xd7b7b52d22ffd074bf5d5054deb50c413b4 else 0) else (if j = 104 then 0x893ff5f3a61394975373283d24b9514ebd4 else 0)) else (if j < 122 then (if j = 118 then 0x737ff695840ffd7533754411d617c02a3e6 else 0) else (if j = 122 then 0xba42cefcc0ffd2c3717bd7944e704e621ec else 0))) else (if j < 157 then (if j < 151 then (if j = 145 then 0x75bff7cd8d1ab724f7675dcd04fbde3abb4 else 0) else (if j = 151 then 0x88fff4df8d2b16e6b375387707056439ba4 else 0)) else (if j < 158 then (if j = 157 then 0xdcf3f5dd0dffd3c3d74b38d3ee3d255dfb3 else 0) else (if j < 168 then (if j = 158 then 0xadc01f1d23f90ca43d58e74f8ddc8f56a0a else 0) else (if j = 168 then 0xd4f395b513ffd0b4ab4d3e940d8d494bbec else 0)))))) else (if j < 271 then (if j < 225 then (if j < 182 then (if j < 180 then (if j = 172 then 0xe2b764b924ffc9fef1545b41cfdd65d75be else 0) else (if j = 180 then 0xc6ba947159ffcac5c76f61507f214d32795 else 0)) else (if j < 224 then (if j = 182 then 0xc83574d554ff8f255f2f4f129cc5723e3ff else 0) else (if j = 224 then 0xcff7e56d20ffcbb52783434f7f395e49faa else 0))) else (if j < 268 then (if j < 259 then (if j = 225 then 0x75fff565af2cfbb54b363a16581f5f33381 else 0) else (if j = 259 then 0xa1802f6925ffcf842501f58cdeb0b8489d6 else 0)) else (if j < 270 then (if j = 268 then 0x88fde4532f2b9819034f40b564496d4abff else 0) else (if j = 270 then 0x7b3da889792477048344521354139f387ff else 0)))) else (if j < 304 then (if j < 288 then (if j < 275 then (if j = 271 then 0x917fe67387095726f78a2f7ff4e0ea60fa0 else 0) else (if j = 275 then 0x85801d6930f350a59938e2d33e0110419ac else 0)) else (if j < 292 then (if j = 288 then 0xf1f125195df9918ec4ae3e509ffcf1fad24 else 0) else (if j = 292 then 0xd7355471e5eb8b2de52662cadffd4be14f8 else 0))) else (if j < 373 then (if j < 322 then (if j = 304 then 0x7cbff571c122b8f57b6b4a4e5827853cf71 else 0) else (if j = 322 then 0xf032f38d64fc0d9f6d1560c5bffcfeee56c else 0)) else (if j < 374 then (if j = 373 then 0xc4fa54c95effcec51f3e570ead8d853ffd4 else 0) else (if j < 395 then (if j = 374 then 0x7d401e5906fd55446103ffd16db5083e57d else 0) else (if j = 395 then 0x89001db4a3fb9874b94de696de5cd24a967 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 403 then (if j = 395 then 0x800016857e7066c8d67f6c1e68925b8e1b2 else 0) else (if j < 405 then (if j = 403 then 0x803daba3ff6b191378fd3fea8bb8cfac5ea else 0) else (if j = 405 then 0x803a95755f88a4736fffb4d98ae59f6fd7d else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 229 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 229 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 229 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 229 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 229 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 229 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 229 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 229 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 229 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 229 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 229 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 229 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 229 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 229 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 229 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 229 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 229 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 229 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 229 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 229 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 229 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 229 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 229 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 229 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 229 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 229 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 229. -/
theorem checked : Rows 229 230 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row229

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
