import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row380

private def orth (j : Nat) : Nat := (if j < 198 then (if j < 87 then (if j < 50 then (if j < 15 then (if j = 8 then 0x8ac0149d0b5bbb4477906595534f7d493a1 else 0) else (if j = 15 then 0xa1801db4e652fdf49160ea161313ad54d33 else 0)) else (if j < 73 then (if j = 50 then 0x22b2e4bfff4078d4114078b9144b822316e else 0) else (if j = 73 then 0x1b6ce4bfff3238658921693604ebbd1b599 else 0))) else (if j < 138 then (if j < 121 then (if j = 87 then 0x8c801e30fb4dbc2385a1e7d6f3e3b05a4e1 else 0) else (if j = 121 then 0xdb3a6e3904638b5ffd2ded908449deea4aa else 0)) else (if j < 153 then (if j = 138 then 0x8b401de90d4b7ab4e568dd95847bab49543 else 0) else (if j < 173 then (if j = 153 then 0x6b4013bce58578c4df552dd7c50f874d7ce else 0) else (if j = 173 then 0x94c2fcb0e1577ee4cd75ffd704c7234d508 else 0))))) else (if j < 300 then (if j < 232 then (if j < 216 then (if j = 198 then 0x6d001550e1823922ff73465cf24bad65744 else 0) else (if j = 216 then 0xb802adbd04ecc5e5fdfcffd00e2d214fd16 else 0)) else (if j < 244 then (if j = 232 then 0x19edf393ff4238c515435efa63d7c736949 else 0) else (if j < 293 then (if j = 244 then 0x10ef3403f92b79e56d605bb784f3ff2a138 else 0) else (if j = 293 then 0x1e76148fff39ba83896f79f8b4eb9a2811a else 0)))) else (if j < 346 then (if j < 343 then (if j = 300 then 0xdc760dad4356cafffd4af0d195c96cec096 else 0) else (if j = 343 then 0xa501bced1748fff4b95efbd344a74b4dd32 else 0)) else (if j < 360 then (if j = 346 then 0xa7c30ca0fb58bf93dd8bffd6440b21608f8 else 0) else (if j < 362 then (if j = 360 then 0x6cc013fcc575ba7443af4758f33bbe453b5 else 0) else (if j = 362 then 0x80c19eed0b4cb8e4795dd6d543fbff4613c else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 343 then (if j < 244 then (if j < 50 then (if j < 15 then (if j = 8 then 0x8000169e5f839bd999c964ec4869eb9594d else 0) else (if j = 15 then 0x8000169a82995ba801ba5c2be885bf911ae else 0)) else (if j < 138 then (if j = 50 then 0x8000174db49ad8f966285ee5474de9addbd else 0) else (if j = 138 then 0x800015de777edb598dfe5cab57f9bf97dbd else 0))) else (if j < 317 then (if j < 300 then (if j = 244 then 0x800019d98f75e0280e206f65b7ddc39c5bd else 0) else (if j = 300 then 0x800017e5ea6e65976a30556c875a2d7e1e8 else 0)) else (if j < 332 then (if j = 317 then 0x8000162638856649816558a9f5ba6f985c2 else 0) else (if j = 332 then 0x800019ed937ee715da10746076a21a94a14 else 0)))) else (if j < 391 then (if j < 378 then (if j < 372 then (if j = 343 then 0x80001802748b156939bc52ec0811e9925bf else 0) else (if j = 372 then 0x800016de02512a88be2b4fa7968e838b9f3 else 0)) else (if j < 379 then (if j = 378 then 0x800019ee5d7c1a3805948b26b8099f9297f else 0) else (if j = 379 then 0x80001b31e52766e9edc981d97596549be3b else 0))) else (if j < 399 then (if j < 397 then (if j = 391 then 0x800019d2445b30d5956a8fe6189e1768d7f else 0) else (if j = 397 then 0x800018a6605c99cbed6e8de256a59673299 else 0)) else (if j < 400 then (if j = 399 then 0x800017727477a274fe6b5b6ba7ce0377606 else 0) else (if j < 401 then (if j = 400 then 0x8000173246806d17e52395e8587dde71d5f else 0) else (if j = 401 then 0x803ff3ad249163e8475e9920dc0db36294f else 0))))))

private theorem window0 : allNat 16 (fun d => checkPair 380 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 380 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 380 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 380 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 380 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 380 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 380 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 380 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 380 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 380 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 380 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 380 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 380 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 380 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 380 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 380 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 380 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 380 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 380 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 380 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 380 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 380 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 380 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 380 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 380 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 380 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 380. -/
theorem checked : Rows 380 381 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row380

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
