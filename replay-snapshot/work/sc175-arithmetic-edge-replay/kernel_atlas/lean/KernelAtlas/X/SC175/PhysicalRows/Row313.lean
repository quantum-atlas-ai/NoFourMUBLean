import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row313

private def orth (j : Nat) : Nat := (if j < 129 then (if j < 48 then (if j < 28 then (if j < 10 then (if j = 3 then 0x81401f44d2d5522431d9f295ce9507580ce else 0) else (if j < 20 then (if j = 10 then 0x73fff11bd9567895dd886c3ee2bf9d4cce2 else 0) else (if j = 20 then 0x1eb4bfd4c35a3af43d23ffd343979e554f4 else 0))) else (if j < 37 then (if j < 34 then (if j = 28 then 0x5e00effcbde313e45166f3554e19b65205a else 0) else (if j = 34 then 0x767c125fa44774b719965bf5b373ff45547 else 0)) else (if j < 39 then (if j = 37 then 0x77bff18ff354b6a5e9745fbbc217ee44941 else 0) else (if j = 39 then 0x22f76ffcee513954a112ff55651f9642cc5 else 0)))) else (if j < 81 then (if j < 52 then (if j = 48 then 0x84bff22984793775a32f5d90656366463af else 0) else (if j < 74 then (if j = 52 then 0x78801ff0a5d2d684b57edfdaae117e4d89e else 0) else (if j = 74 then 0x11f52ffcfa56124ef0cff70b93f9a7e8d24 else 0))) else (if j < 101 then (if j < 98 then (if j = 81 then 0xeeffffd484e0f0f28c6f7ce63a564f810e else 0) else (if j = 98 then 0x787ff2ad6195f5d40f3e481883e7f04535a else 0)) else (if j < 121 then (if j = 101 then 0x28326ffcf8573374c945d257140bfc4bd1a else 0) else (if j = 121 then 0x7abff2fbb553b2c5b9a5737752f78d43166 else 0))))) else (if j < 242 then (if j < 140 then (if j < 133 then (if j = 129 then 0x8d7ff21d6174b515d3805bd7a48f9433793 else 0) else (if j < 137 then (if j = 133 then 0xeb11ff1223653cffccff90635f5aee84ee else 0) else (if j = 137 then 0x7eeeffcbd51d32f88e8e908340a2dea102 else 0))) else (if j < 207 then (if j < 148 then (if j = 140 then 0x2633dffd114fb444455dd6d2635ff45a54b else 0) else (if j = 148 then 0x92abf78f1508e7fbd1affcc7481b1ea0c0 else 0)) else (if j < 227 then (if j = 207 then 0x7c401f8128e54dd48166ed10af595b4a4e8 else 0) else (if j = 227 then 0x1df45ffcca5d35442965e156b30fd65d102 else 0)))) else (if j < 285 then (if j < 249 then (if j = 242 then 0x33758ffd2b497485710cd61354cfeb41151 else 0) else (if j < 257 then (if j = 249 then 0x3adafa8d4504d9f5d52e9d063dda6ffcb6 else 0) else (if j = 257 then 0x80fff18d68963794b7373d11d54fd6433bb else 0))) else (if j < 320 then (if j < 300 then (if j = 285 then 0x6d3ff1dbf251f724dda883b89273b73b129 else 0) else (if j = 300 then 0x7c3ff3279a36f5f7159e67b64433c53b140 else 0)) else (if j < 356 then (if j = 320 then 0x66fff2539f6374347ddd857742e782510f9 else 0) else (if j = 356 then 0x7f001f4523d113158536df557e319f438f3 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 376 then (if j = 365 then 0x8000167635356be81a9671235682118b629 else 0) else (if j < 401 then (if j = 376 then 0x800019414f991f3aa562955d888d5f9edd6 else 0) else (if j = 401 then 0x803ff558a2e898685aca889b65121673aff else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 313 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 313 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 313 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 313 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 313 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 313 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 313 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 313 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 313 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 313 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 313 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 313 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 313 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 313 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 313 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 313 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 313 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 313 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 313 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 313 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 313 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 313 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 313 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 313 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 313 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 313 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 313. -/
theorem checked : Rows 313 314 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row313

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
