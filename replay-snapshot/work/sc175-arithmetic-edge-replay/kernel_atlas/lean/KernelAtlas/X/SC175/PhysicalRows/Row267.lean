import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row267

private def orth (j : Nat) : Nat := (if j < 204 then (if j < 99 then (if j < 59 then (if j < 31 then (if j = 14 then 0x84fffec120ff92d490e2e88f6e6da8584c5 else 0) else (if j < 35 then (if j = 31 then 0x8efffe7cf94d56bedd11cfc80599dde5968 else 0) else (if j = 35 then 0x760012a5be60f1c55fa269114563623fb91 else 0))) else (if j < 75 then (if j = 59 then 0x32b9becd5550795554cdffd0759b394893a else 0) else (if j < 78 then (if j = 75 then 0x3fbb5ffd6c40f3f64cc0d64dd5a7dd3a99a else 0) else (if j = 78 then 0x8d3fff2d4d3fd3ef60d3e984a5c9b5e6d4f else 0)))) else (if j < 136 then (if j < 117 then (if j = 99 then 0x90bffe696748957f0cc4f504f6e96ad0d76 else 0) else (if j < 124 then (if j = 117 then 0x2cb90ffd3b4fb5a4ccfbe315658bce3b102 else 0) else (if j = 124 then 0x34b71ffd345870759102c153046bfe4b187 else 0))) else (if j < 169 then (if j < 144 then (if j = 136 then 0x85fffef17f4c907ea4e3ee0d94d936ec950 else 0) else (if j = 144 then 0x97fffec9eb3ed31ef07bfb878680f0e0d87 else 0)) else (if j < 200 then (if j = 169 then 0x7dfffe7d2cee14f580ced593ce11c54c0f5 else 0) else (if j = 200 then 0x25f4effd076233d48116d197e43fe84ad1a else 0))))) else (if j < 247 then (if j < 230 then (if j < 208 then (if j = 204 then 0x7dfdce192effd8e5047ed290acd26661c8b else 0) else (if j < 210 then (if j = 208 then 0x8f3faea5d33d8cef58ebffcf25eca5f2126 else 0) else (if j = 210 then 0x70c221197c6d34850fff4f13d4d7c930fc6 else 0))) else (if j < 235 then (if j = 230 then 0x4f83c3257b62b28437ff69dab36b9437f61 else 0) else (if j < 237 then (if j = 235 then 0x79fffe94c7f953a40175f4149ddd4565497 else 0) else (if j = 237 then 0x277692479f483318097d447423d3ff449a8 else 0)))) else (if j < 290 then (if j < 258 then (if j = 247 then 0x35b9dffd5a49b424d909dc4d44afe150d6c else 0) else (if j < 266 then (if j = 258 then 0x1afabfecfe573b6468dbffd433f7aa4acec else 0) else (if j = 266 then 0xbf9707be6543876e96a47fff2abeb4a924 else 0))) else (if j < 348 then (if j < 344 then (if j = 290 then 0x5082535dcb4270155bff87d7d4033636356 else 0) else (if j = 344 then 0x5d83b1fdb04e339587ff755494878f2fb74 else 0)) else (if j < 384 then (if j = 348 then 0x4134ef61494cb055d931ba54c56bff43565 else 0) else (if j = 384 then 0x7bffff00defe8f443967fe51ceb92653cc9 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 366 then (if j < 344 then (if j < 327 then (if j = 162 then 0x800014f2459da466123f76a2b951ad6a651 else 0) else (if j = 327 then 0x803ffdf1d0b6dde448e98351560e4c85af9 else 0)) else (if j < 365 then (if j = 344 then 0x800016f64073dd4a21d98c5f19a544905f0 else 0) else (if j = 365 then 0x803ff92dbe45aaf5feb38e8fc759c783720 else 0))) else (if j < 390 then (if j < 379 then (if j = 366 then 0x8000180e674edc277aba835c57fd42872d2 else 0) else (if j = 379 then 0x8035481e5d00734b9d8058d3f95b014c2d7 else 0)) else (if j < 407 then (if j = 390 then 0x8000199e2eb917b8c0dc8f1f0a11348fddd else 0) else (if j = 407 then 0x803bb64a7188d85ffc555798b54df0ee61b else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 267 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 267 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 267 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 267 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 267 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 267 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 267 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 267 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 267 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 267 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 267 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 267 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 267 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 267 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 267 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 267 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 267 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 267 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 267 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 267 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 267 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 267 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 267 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 267 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 267 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 267 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 267. -/
theorem checked : Rows 267 268 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row267

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
