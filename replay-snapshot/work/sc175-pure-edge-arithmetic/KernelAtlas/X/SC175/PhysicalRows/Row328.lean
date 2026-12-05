import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row328

private def orth (j : Nat) : Nat := (if j < 133 then (if j < 48 then (if j < 28 then (if j < 10 then (if j = 3 then 0x6f001fe0fee79393f536ec905ef58c500c0 else 0) else (if j < 20 then (if j = 10 then 0x723ff1137361f837317355bed3478858103 else 0) else (if j = 20 then 0x2a759ffd2b59785494c8f8cfd4afa14d51f else 0))) else (if j < 37 then (if j < 34 then (if j = 28 then 0x4f839ffcefedd60448e8e710ade22e4f078 else 0) else (if j = 34 then 0x73fda24f3c4a3588998a4873f3dfff4f56d else 0)) else (if j < 39 then (if j = 37 then 0x75bff18f845ef5e775634b3a22bfd452167 else 0) else (if j = 39 then 0x30382ffd5e4ef704e8befa11763f8d3a4fc else 0)))) else (if j < 81 then (if j < 52 then (if j = 48 then 0x837ff191c95fb7a50b987acb14ef853dfad else 0) else (if j < 74 then (if j = 52 then 0x67012ffce0e3d744d4e9d6954e220646ca9 else 0) else (if j = 74 then 0x23360ffd794ed3ddb0a4f70a14a14fe5976 else 0))) else (if j < 101 then (if j < 98 then (if j = 81 then 0x19f1fffdab48906e5498f98c64311ff5952 else 0) else (if j = 98 then 0x78fe8225a47b75c3bf9b61d383abff3bb6b else 0)) else (if j < 129 then (if j = 101 then 0x33f38ffd4f54b204f902cf93451bef44149 else 0) else (if j = 129 then 0x8cbff19dac58f5b53fe075933417b429b98 else 0))))) else (if j < 242 then (if j < 148 then (if j < 137 then (if j = 133 then 0x19b34ffd8a30940f1caeff82f6615aea538 else 0) else (if j < 140 then (if j = 137 then 0x17b06ffd2f49d4ce60c7ea4544a5d6e8563 else 0) else (if j = 140 then 0x35b46ffd64537114ad14cf8ec4cfe051d7c else 0))) else (if j < 216 then (if j < 207 then (if j = 148 then 0x14ed2f416b4c0e6ea506ffcb74e567e9505 else 0) else (if j = 207 then 0x69401fed4af411146cbfe78b3f71e0468d9 else 0)) else (if j < 227 then (if j = 216 then 0x817ff2c1bb7af3148757611234d7b63f372 else 0) else (if j = 227 then 0x2d74cffd375c32248118d8935473c853538 else 0)))) else (if j < 285 then (if j < 249 then (if j = 242 then 0x3fb64ffd7b4a32c5bcc4d34fc5dbda3b57a else 0) else (if j < 257 then (if j = 249 then 0xf705fe14f46cd6ea11fec8ff42949ffcfd else 0) else (if j = 257 then 0x7f3ff0f1a77ab89423a25acb24dbf439fd2 else 0))) else (if j < 356 then (if j < 327 then (if j = 285 then 0x6c3ff1eb7d5d3706219c70b813079e4893c else 0) else (if j = 327 then 0x61c11ffd01f150e36155f6ccfee5a1538ae else 0)) else (if j < 363 then (if j = 356 then 0x6bc01f595be41575b879d6d07e2e333f4e4 else 0) else (if j = 363 then 0x1eb6fffd2143d5fed8bbf1c2a5edaae1965 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 372 then (if j = 365 then 0x800016d6452da96796d57ade2701c989684 else 0) else (if j < 376 then (if j = 372 then 0x80001b8db73ea397c242ad1e282146995b7 else 0) else (if j = 376 then 0x800019714a9b9c5a9183a695c9414993a22 else 0))) else (if j < 393 then (if j = 392 then 0x803ffca4f36054a54bc88dadb736325ed75 else 0) else (if j < 401 then (if j = 393 then 0x803c887d7c627ff31219b5d6fb857c7099a else 0) else (if j = 401 then 0x803ff464a7e298f9d2b395d0563a0d7732d else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 328 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 328 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 328 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 328 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 328 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 328 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 328 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 328 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 328 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 328 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 328 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 328 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 328 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 328 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 328 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 328 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 328 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 328 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 328 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 328 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 328 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 328 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 328 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 328 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 328 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 328 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 328. -/
theorem checked : Rows 328 329 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row328

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
