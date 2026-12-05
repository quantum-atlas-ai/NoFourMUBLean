import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row146

private def orth (j : Nat) : Nat := (if j < 209 then (if j < 113 then (if j < 30 then (if j < 24 then (if j < 18 then (if j = 11 then 0x87bfd578fa393b743bff8f18d20f5c3c767 else 0) else (if j = 18 then 0x753ff45f7f2938c821322eb8c5cbe43a17e else 0)) else (if j < 29 then (if j = 24 then 0x7aff537fc636b987391b40b9d4afff2e57e else 0) else (if j = 29 then 0x7cc01cd57063c93e01b8d696a5597be90c7 else 0))) else (if j < 85 then (if j < 60 then (if j = 30 then 0xb330d954affc2c70166f90b8f856f3154f else 0) else (if j = 60 then 0x1aaf1d80e5ffca262990f30f8d75bb580c4 else 0)) else (if j < 96 then (if j = 85 then 0x7f7ef424f44cfb0487ff661832e7d735781 else 0) else (if j = 96 then 0x14fa2db8cdfa89170d88ffcf9e6d843f4ec else 0)))) else (if j < 135 then (if j < 125 then (if j < 116 then (if j = 113 then 0x22b70e7d412cfb858d51d41204c3ff3f564 else 0) else (if j = 116 then 0x3276ec952442ff54e97dffd3f58b134f110 else 0)) else (if j < 132 then (if j = 125 then 0x2175fd48bef3c9b621ffffd07e851f4ecff else 0) else (if j = 132 then 0x5f001d558d54cd4ebd49e48f869d91d9cd8 else 0))) else (if j < 159 then (if j < 156 then (if j = 135 then 0x8d3ff5f9392ef9c45fdc97d612baeb4ab7d else 0) else (if j = 156 then 0x27f3ccc9583d3f25e118ffd025bb2341d68 else 0)) else (if j < 161 then (if j = 159 then 0x71fff50f9d3438b5cd525cb525ffb21e991 else 0) else (if j < 205 then (if j = 161 then 0x23bceeb8f934fff40d84ef50837be95591e else 0) else (if j = 205 then 0x767ff4afcb33bbf5253476b8658ba10f95e else 0)))))) else (if j < 282 then (if j < 254 then (if j < 218 then (if j < 215 then (if j = 209 then 0x2975ad351f3ebfe59d36ffd435d75433d26 else 0) else (if j = 215 then 0x847ff4ed3355391437a15d97438f9a4bf6a else 0)) else (if j < 248 then (if j = 218 then 0x817ff32bcb45fb554d4c5cbbe46bb738d1d else 0) else (if j = 248 then 0x82fff545501f7945c7dc9093f3f6fc377a8 else 0))) else (if j < 269 then (if j < 264 then (if j = 254 then 0x146dfc9d4cffcc5760f1d90e2d1a3054cf1 else 0) else (if j = 264 then 0x9d801d55dc5a03ee09a8f099a500c0f64cc else 0)) else (if j < 272 then (if j = 269 then 0x80011d0df35cc93de54affd41658ebd30f3 else 0) else (if j < 278 then (if j = 272 then 0x82fff24bd13fbb66f52d31be5457f24a525 else 0) else (if j = 278 then 0x787ff3f52d343bd52ffe71d3d3cf9d2f3b0 else 0))))) else (if j < 314 then (if j < 307 then (if j < 283 then (if j = 282 then 0x19f71dd94c2ffff690dbed501587c325192 else 0) else (if j = 283 then 0x7739211b87ffce586d3446b61dd9d23e543 else 0)) else (if j < 308 then (if j = 307 then 0x84bff4b12e4c3c2417af67d1d40f504bbc3 else 0) else (if j = 308 then 0x76bff47fd62a396744fc4ff6c57fe3121cc else 0))) else (if j < 352 then (if j < 335 then (if j = 314 then 0x7ffff45b95347ab6ad2f4fbb35af8235d4b else 0) else (if j = 335 then 0x2d783da8f045bff51d49fb1093cb7c51557 else 0)) else (if j < 355 then (if j = 352 then 0x1d6e5d293ff60476b9aaffcdae254643d49 else 0) else (if j < 387 then (if j = 355 then 0x19f23d996b2d3fc5851effcfd697542fd4b else 0) else (if j = 387 then 0x28fbbeb8c841bfe5293bef54834bff42521 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 402 then (if j < 377 then (if j = 308 then 0x800019613794dcfad998789d4931be8961b else 0) else (if j < 397 then (if j = 377 then 0x8000169aaa9f16f83db66326e9cdcb70e04 else 0) else (if j = 397 then 0x800015e63aa0de4bccf357634a72097edcf else 0))) else (if j < 403 then (if j = 402 then 0x800016eaec8c8e79d9cb7ce439e24d521bd else 0) else (if j < 405 then (if j = 403 then 0x803ffa032eadc3c5cded5f2f57ba8d64982 else 0) else (if j = 405 then 0x8039b7f1c1a3c2b62bff23ab672e72622f8 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 146 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 146 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 146 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 146 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 146 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 146 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 146 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 146 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 146 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 146 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 146 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 146 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 146 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 146 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 146 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 146 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 146 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 146 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 146 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 146 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 146 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 146 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 146 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 146 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 146 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 146 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 146. -/
theorem checked : Rows 146 147 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row146

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
