import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row140

private def orth (j : Nat) : Nat := (if j < 181 then (if j < 125 then (if j < 60 then (if j < 33 then (if j < 30 then (if j = 29 then 0xa7c0144ff9347ab449667ff8c4f7a616d35 else 0) else (if j = 30 then 0xfa3974f0f1363f1437ff89d6b1c38c337a6 else 0)) else (if j < 42 then (if j = 33 then 0xc97bad9ca555bff46d84fc19c3f7694c8dc else 0) else (if j = 42 then 0xa1045353e43db766494a607723e7ff2956f else 0))) else (if j < 96 then (if j < 79 then (if j = 60 then 0xe0fa2428d075bb44a7734095b4837c423ff else 0) else (if j = 79 then 0x83fffd64ced70c56b20cfe542d81104f518 else 0)) else (if j < 115 then (if j = 96 then 0xfff36330df487dd56bfe64d5c357d21d7f5 else 0) else (if j = 115 then 0x458870076ae30c19e1d167b7ece1cf3c0ed else 0)))) else (if j < 132 then (if j < 130 then (if j < 126 then (if j = 125 then 0xf2b8038095747e83d3de44d7a2bbf8337ff else 0) else (if j = 126 then 0xe675fd68f53cfff6851df49193b3983cd9e else 0)) else (if j < 131 then (if j = 130 then 0xd93a3f00d43dbff41d6ff31382cff54b128 else 0) else (if j = 131 then 0x81fcdd6cd1e34a864e0cffd35d6922550fc else 0))) else (if j < 139 then (if j < 134 then (if j = 132 then 0x7f401387b8343a66715558bc14d7b23b10a else 0) else (if j = 134 then 0x9040b24fff4d3954e16c667b9333e43b510 else 0)) else (if j < 152 then (if j = 139 then 0x867ffe34f9f8c9d65d63ed50de05cb4c8bf else 0) else (if j = 152 then 0x733ffe754a5a4a3e9967dcd4742185f7cdb else 0))))) else (if j < 254 then (if j < 196 then (if j < 189 then (if j < 183 then (if j = 181 then 0x76fffd54e36a502e3192cb1374ee27da4d3 else 0) else (if j = 183 then 0xddb6de48fc39fb560d53d5d4236bff4058d else 0)) else (if j < 194 then (if j = 189 then 0x7e3ffe04dee4cd565da2de155e4d93464f4 else 0) else (if j = 194 then 0x7d7ffdb175534e6ee134f010268162d88db else 0))) else (if j < 240 then (if j < 217 then (if j = 196 then 0x7ac20227df43b876dd4c45fca3a3ff4711c else 0) else (if j = 217 then 0xe5f5aec4f62ffff56d41f752b43fdc33d3d else 0)) else (if j < 253 then (if j = 240 then 0xd277fd74d04b7f951d67ffd3a37b5054149 else 0) else (if j = 253 then 0x853ffe20d9e187c6460cf7937f28f136d55 else 0)))) else (if j < 296 then (if j < 269 then (if j < 264 then (if j = 254 then 0xfffa0441252cfee587c9820ff38f5131ffd else 0) else (if j = 264 then 0xb402b463ff28fa3589416fb644f3ec0cd83 else 0)) else (if j < 280 then (if j = 269 then 0x8a01f3f39e2ef6e77d5f47f714cbff36d64 else 0) else (if j = 280 then 0xab82d3efff43b8153d287079139fb321190 else 0))) else (if j < 328 then (if j < 313 then (if j = 296 then 0xd7b9bf10b04c7d94c94fe9588343ff3f907 else 0) else (if j = 313 then 0xda33dd6d2635ff45a54bffd114fb444455d else 0)) else (if j < 361 then (if j = 328 then 0xcab46cf8ec4cfe051d7cffd64537114ad14 else 0) else (if j < 396 then (if j = 361 then 0xeab283711158fa561f8558d2654758343ff else 0) else (if j = 396 then 0x8dfe3e990ff30415f9c0ffceeea93140536 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 361 then (if j = 280 then 0x800017c99faad898f5fe792078b9ce895f3 else 0) else (if j < 386 then (if j = 361 then 0x800017c6905897f9125a8367488dd18457b else 0) else (if j = 386 then 0x8000151dbaace6879dfe67e3694e285b642 else 0))) else (if j < 393 then (if j = 392 then 0x803fd9f45fed10c61edd36a46ffe6f40971 else 0) else (if j < 406 then (if j = 393 then 0x803ff893754130e439478f3c781d1067947 else 0) else (if j = 406 then 0x8039b981c2b3801ca9e474abd792c755571 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 140 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 140 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 140 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 140 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 140 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 140 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 140 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 140 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 140 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 140 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 140 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 140 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 140 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 140 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 140 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 140 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 140 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 140 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 140 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 140 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 140 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 140 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 140 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 140 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 140 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 140 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 140. -/
theorem checked : Rows 140 141 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row140

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
