import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row161

private def orth (j : Nat) : Nat := (if j < 186 then (if j < 89 then (if j < 52 then (if j < 28 then (if j < 8 then (if j = 3 then 0xa7c2e47d1a4d78b41fff74180307853a382 else 0) else (if j = 8 then 0x7afffc9917fa5097190bd791ad01ef5cce5 else 0)) else (if j < 50 then (if j = 28 then 0x93c014653441b6f55fe87016a42f3f347bb else 0) else (if j = 50 then 0x7e3ffd75b45d115d1d1ed15185a574d7169 else 0))) else (if j < 73 then (if j < 61 then (if j = 52 then 0xab8584bd1e3b36f56bff84d9639f322e785 else 0) else (if j = 61 then 0xc9ff0ecd48217ed6f4d6e90b945fff2e1d5 else 0)) else (if j < 74 then (if j = 73 then 0x767ffd463d54cedd24e9e8945650a9da573 else 0) else (if j < 81 then (if j = 74 then 0xe5b4e317d341f887590243ba13e3ff30999 else 0) else (if j = 81 then 0xddbad463ef27fa5834a83db9f4e3ff125eb else 0))))) else (if j < 137 then (if j < 108 then (if j < 106 then (if j = 89 then 0x73fd0da923ffca66812ee34f9e35ab4a519 else 0) else (if j = 106 then 0x7abffdd907fa0cf6fd0dd552ae4df239516 else 0)) else (if j < 133 then (if j = 108 then 0xc476ac7d5342fda5d134ffd3d62eef3c957 else 0) else (if j = 133 then 0xe0fa533bba203c78dcf926be852fff38552 else 0))) else (if j < 146 then (if j < 143 then (if j = 137 then 0xed39c38fe63abc06c0dd4afff463a728576 else 0) else (if j = 143 then 0xcbbeee9d4f22bff5e907f78f855fd126d68 else 0)) else (if j < 148 then (if j = 146 then 0xdcbceef50837be95591eeb8f934fff40d84 else 0) else (if j < 153 then (if j = 148 then 0xd27ff4879b21bb183cff30b9b5c7eb29d9f else 0) else (if j = 153 then 0x88fe0d90beffcf366554ec12ec8de35d8a6 else 0)))))) else (if j < 262 then (if j < 241 then (if j < 207 then (if j < 198 then (if j = 186 then 0x84fa154779c5c01722566b30ed75c240127 else 0) else (if j = 198 then 0x7f7e5d9ce8fc8a162d93ffd0be3d214c117 else 0)) else (if j < 219 then (if j = 207 then 0xb3c365b1513236944fff975862b70246754 else 0) else (if j = 219 then 0xd9b68d60fd4bbf25852bffd374374746d5b else 0))) else (if j < 246 then (if j < 244 then (if j = 241 then 0xcbba6dc95331bf25c911ffce34eb693f97d else 0) else (if j = 244 then 0x7e3ffcd5ff5accfdbd22f8928740d2c952f else 0)) else (if j < 249 then (if j = 246 then 0xe53a4e9cd745bff5850cf29623cfef2d13d else 0) else (if j < 255 then (if j = 249 then 0xe8fcd4affc1d7f2614ed68ba255be200583 else 0) else (if j = 255 then 0xcab7cec93e3c77e63116d113c467ff3ad7d else 0))))) else (if j < 356 then (if j < 334 then (if j < 293 then (if j = 262 then 0x8cbffd7de85fc76d8d61f5d84554b1e0d1c else 0) else (if j = 293 then 0x85bffd21715f8e9e1959ddd146498dd310a else 0)) else (if j < 347 then (if j = 334 then 0x76bedca566ffcee7a09cd24edd163251110 else 0) else (if j = 347 then 0x7c7cccb92dffd116ecdad6cfec4638630d2 else 0))) else (if j < 365 then (if j < 363 then (if j = 356 then 0xbac6c5d5721df44583ffa7d903230137f2a else 0) else (if j = 363 then 0xf0f5517bde437c974d1b3bfff39bff46d12 else 0)) else (if j < 378 then (if j = 365 then 0x9081a3352a4d7974fbff6054342bd12fba3 else 0) else (if j < 385 then (if j = 378 then 0x7ebc8d5921ffcb565141f98e8ce5985d4ec else 0) else (if j = 385 then 0x9b15c8638263001a4e47c2673680c4cf8e2 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 393 then (if j < 378 then (if j = 286 then 0x80001abdd1799ac52aa4649e2986534d2a4 else 0) else (if j = 378 then 0x800019265a63a6b62dd95ea35851fe6969a else 0)) else (if j < 402 then (if j = 393 then 0x803ffd711e87b354252970179632a36e6df else 0) else (if j = 402 then 0x8000166a636fd34b66387e5b56ba108d25f else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 161 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 161 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 161 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 161 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 161 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 161 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 161 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 161 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 161 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 161 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 161 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 161 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 161 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 161 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 161 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 161 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 161 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 161 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 161 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 161 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 161 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 161 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 161 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 161 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 161 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 161 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 161. -/
theorem checked : Rows 161 162 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row161

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
