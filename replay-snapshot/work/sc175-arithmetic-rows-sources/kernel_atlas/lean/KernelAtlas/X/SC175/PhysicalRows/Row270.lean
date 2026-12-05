import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row270

private def orth (j : Nat) : Nat := (if j < 177 then (if j < 84 then (if j < 35 then (if j < 2 then (if j = 0 then 0x7bbe14dd6c29b94493ff92144333503c368 else 0) else (if j < 16 then (if j = 2 then 0xe1fa8dd21f4309ff0501ffccd700f9e4ce8 else 0) else (if j = 16 then 0x73bff49f5d3d79170d344b7865d3783a578 else 0))) else (if j < 67 then (if j < 43 then (if j = 35 then 0xba486cb942ffd08668efcf0d7cba55624e2 else 0) else (if j = 43 then 0x723ff393a03b7827f9103477b4dbf3341bc else 0)) else (if j < 77 then (if j = 67 then 0xe0fc4e8a314648ae010bead334ecd0ffd18 else 0) else (if j = 77 then 0xccb74cd94246feb53d32ffd1957f294f124 else 0)))) else (if j < 147 then (if j < 109 then (if j < 97 then (if j = 84 then 0x863ff4815553f8437fd85b975337be4c762 else 0) else (if j = 97 then 0xc1bd5ef9732f3b661cd6dbcde5b7ff2fd88 else 0)) else (if j < 128 then (if j = 109 then 0x793ff2b39a3dfae7ed19347ce4e3c643955 else 0) else (if j = 128 then 0x7c3ff3b1613dfa54abec61123437b33bbab else 0))) else (if j < 155 then (if j < 149 then (if j = 147 then 0x7cbff58dad0b371587f3a791e39ef542360 else 0) else (if j = 149 then 0xa2453ce948ffc9764157f5cb9d85a157910 else 0)) else (if j < 160 then (if j = 155 then 0xd9fccf2d6926fff4b504f88d759ff635515 else 0) else (if j = 160 then 0xf37bde65ac53c67f3937ffcea5894ceecae else 0))))) else (if j < 251 then (if j < 210 then (if j < 190 then (if j = 177 then 0xdc3abf053c35fff47511fb4b145bda4d93d else 0) else (if j < 191 then (if j = 190 then 0x74bff45f4828b948994632765647d23d17b else 0) else (if j = 191 then 0xbd781cd9a9393de5bcf0ffce36e3163f953 else 0))) else (if j < 230 then (if j < 229 then (if j = 210 then 0xab419d74c8ffceb5b982e4106de5bd5c0c3 else 0) else (if j = 229 then 0x853da521354139f387ff889792477048344 else 0)) else (if j < 250 then (if j = 230 then 0x8d801dc90cfac8b61189ee0e1f11893f11e else 0) else (if j = 250 then 0xd9761d8e454dc51e453effd535b0a4eb0f2 else 0)))) else (if j < 325 then (if j < 290 then (if j < 279 then (if j = 251 then 0x7fbd53d12f51f8d42fff61d7e317d53e369 else 0) else (if j = 279 then 0xe5fa4f5d25373e73f145ec105443ff508fa else 0)) else (if j < 299 then (if j = 290 then 0xa4822d454dffcc76e4e3d38d7de6404590d else 0) else (if j = 299 then 0x6a7ff4f38122f937fd2747b43673c51f5c0 else 0))) else (if j < 358 then (if j < 337 then (if j = 325 then 0x7c3ff40fa042f9f6192d5eb854a3ac2d179 else 0) else (if j = 337 then 0xc8f89ed53d417805c118cd12e4a7ff43569 else 0)) else (if j < 390 then (if j = 358 then 0xc0bf9e399f28bff58ccefe8ce72b8f2594a else 0) else (if j = 390 then 0x92c28d8961ffc7b5b955e9ca9ee18d4ed30 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 339 then (if j < 279 then (if j < 177 then (if j = 77 then 0x800018a5a8a613c80e584a5e6aa21169a93 else 0) else (if j = 177 then 0x800017a63fa79bc611fa585feaf9e664a6b else 0)) else (if j < 299 then (if j = 279 then 0x8000163de1aa1bd63e9c599cfafdd967296 else 0) else (if j < 327 then (if j = 299 then 0x80001951358a5c3a85eb7bd8b999b589a45 else 0) else (if j = 327 then 0x803ff93e547be0848e438edd4c2e1c459b4 else 0)))) else (if j < 391 then (if j < 371 then (if j = 339 then 0x800019563d9e55b7a9b06d5ffa95d97a5e4 else 0) else (if j < 385 then (if j = 371 then 0x800018ae4199d6e4a6978056ea41d56ca79 else 0) else (if j = 385 then 0x8000176eb49693865e4874a2aa1a5f559ca else 0))) else (if j < 397 then (if j = 391 then 0x803fffeab12a2b74ecbaee4cbcb12835254 else 0) else (if j < 401 then (if j = 397 then 0x803ce4dbff6397bb44f086fd5889544dd63 else 0) else (if j = 401 then 0x803ff218d7c6195a8f527f914b62aa1feed else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 270 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 270 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 270 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 270 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 270 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 270 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 270 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 270 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 270 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 270 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 270 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 270 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 270 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 270 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 270 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 270 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 270 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 270 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 270 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 270 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 270 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 270 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 270 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 270 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 270 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 270 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 270. -/
theorem checked : Rows 270 271 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row270

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
