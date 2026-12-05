import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row217

private def orth (j : Nat) : Nat := (if j < 137 then (if j < 52 then (if j < 34 then (if j < 20 then (if j < 10 then (if j = 3 then 0x8cc01e1525cbccb51e15ed914e751854d2f else 0) else (if j = 10 then 0x753ff2d3b5527d34e143707f130b85450f3 else 0)) else (if j < 28 then (if j = 20 then 0x25b20dd114567e940535ffd2e3df575bd16 else 0) else (if j = 28 then 0x69c01ed912dbcd457d95eb108de5c04f4d7 else 0))) else (if j < 39 then (if j < 37 then (if j = 34 then 0x76fde35fa4427a06394e5b37639fff39d50 else 0) else (if j = 37 then 0x793ff323d051fb450d2963bc127fd03c551 else 0)) else (if j < 48 then (if j = 39 then 0x28f4bdf92c4fbdc44929ffd4a54f5449ce8 else 0) else (if j = 48 then 0x77bff3455f633d44535b688ea3f77e4f3bc else 0)))) else (if j < 101 then (if j < 81 then (if j < 74 then (if j = 52 then 0x85001e850bc4117599c6d795ddd5854b51d else 0) else (if j = 74 then 0x13f6fed984678a5e78e5ffd0536585ec0ef else 0)) else (if j < 98 then (if j = 81 then 0x10717f01b95f065efce7ffd272e54ffc4e1 else 0) else (if j = 98 then 0x6cff73753383bad33b674ed6e2a3ff4c780 else 0))) else (if j < 129 then (if j < 121 then (if j = 101 then 0x1c338f5d0d4c3c33c538e7146397ff48d16 else 0) else (if j = 121 then 0x7c3ff44f9e51b8d4995778f8037b7939162 else 0)) else (if j < 133 then (if j = 129 then 0x807ff3412f627ab4c79b6496231bad3c3a8 else 0) else (if j = 133 then 0x10f2ae998651cb6fd8e2ffca65b18ee90bd else 0))))) else (if j < 257 then (if j < 216 then (if j < 148 then (if j < 140 then (if j = 137 then 0x725f852662c7ffecf4f7cbb33200f68bf else 0) else (if j = 140 then 0x1a75af752b43fdc33d3dec4f62ffff56d41 else 0)) else (if j < 207 then (if j = 148 then 0x10abbe356366c5af5944ffd164119ae84ab else 0) else (if j = 207 then 0x89401e7587df45f5859fe90bdf815945d50 else 0))) else (if j < 242 then (if j < 227 then (if j = 216 then 0x757ff4194b803953e3234cd5d3ebab5477b else 0) else (if j = 227 then 0x11360f20e251bff3154bfa93e27fd85b8f3 else 0)) else (if j < 249 then (if j = 242 then 0x23b82fb93d3b7ec450e8f20f947fff3953c else 0) else (if j = 249 then 0xbaece715b6184defd77edd5e35d79ffc9c else 0)))) else (if j < 356 then (if j < 300 then (if j < 285 then (if j = 257 then 0x743ff2954581fca3976046d0242fde4a7d0 else 0) else (if j = 285 then 0x6efff38bca4fbbf3e95b89b922d3a23212a else 0)) else (if j < 320 then (if j = 300 then 0x7cfff45788357bb609526b7724cfa73253e else 0) else (if j = 320 then 0x69bff3f7865ff9831d9e8bb7735b6d460ff else 0))) else (if j < 372 then (if j < 363 then (if j = 356 then 0x8d001e018bc30c36698dda907e35934016e else 0) else (if j = 363 then 0xb78ee8521640c4ffcebfb096539d9e54c2 else 0)) else (if j < 376 then (if j = 372 then 0x7ebe91d50d763bf507a73d13e4d3ff33bcc else 0) else (if j < 399 then (if j = 376 then 0x7f3ff3efc844bb25c10a77785367b023d86 else 0) else (if j = 399 then 0x753ff3ab7948bbc5815e633aa40fa547505 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 399 then (if j < 365 then (if j = 249 then 0x800016055093a3f94252722117924371a3a else 0) else (if j = 365 then 0x800016222532aef83a8c606495ce6e8c623 else 0)) else (if j < 401 then (if j = 399 then 0x80001a75e96d1b96ce5b8b9bb7bdd18e61e else 0) else (if j = 401 then 0x803ff594b4f013a86ad476db84f2696df10 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 217 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 217 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 217 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 217 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 217 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 217 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 217 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 217 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 217 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 217 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 217 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 217 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 217 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 217 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 217 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 217 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 217 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 217 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 217 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 217 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 217 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 217 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 217 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 217 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 217 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 217 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 217. -/
theorem checked : Rows 217 218 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row217

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
