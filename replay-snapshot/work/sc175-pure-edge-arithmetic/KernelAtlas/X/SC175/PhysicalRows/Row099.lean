import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row099

private def orth (j : Nat) : Nat := (if j < 168 then (if j < 94 then (if j < 46 then (if j < 7 then (if j = 4 then 0x6d801373d5584dd497ec4afaf29166517d8 else 0) else (if j < 22 then (if j = 7 then 0x7f7fff444c609ddd8523f7d044514ff00fa else 0) else (if j = 22 then 0xdf3331fe7343ff5d50e1039a4f79081156 else 0))) else (if j < 80 then (if j < 72 then (if j = 46 then 0x777ffe40bc7097acd144dd9cf47d34d1922 else 0) else (if j = 72 then 0x3a39f527ff3dd6ec75354f3594c0faf2179 else 0)) else (if j < 83 then (if j = 80 then 0x5442d357b5564ef523e64cfff1999e58769 else 0) else (if j = 83 then 0x8a7ff6bc91f895ecdd495c5b6d58cce6d1c else 0)))) else (if j < 111 then (if j < 100 then (if j = 94 then 0x3175c4afff53148b89615defd47142fad43 else 0) else (if j < 104 then (if j = 100 then 0x57001397c92a129617fa57f601495782f8e else 0) else (if j = 104 then 0x2437643bff4f917d5d47413b84416beb51c else 0))) else (if j < 151 then (if j < 122 then (if j = 111 then 0x498071fff445cf7607ff627c5029866d76d else 0) else (if j = 122 then 0xc6f948bde46bee3bd093d3a63ebff52922 else 0)) else (if j < 158 then (if j = 151 then 0x333763ffff44960cad654b73958143fb909 else 0) else (if j = 158 then 0xef33557f8293ff480f1213f94afc554143 else 0))))) else (if j < 267 then (if j < 203 then (if j < 178 then (if j = 168 then 0x89bff65cf9e9d24c8d82621d5d552dc8cfd else 0) else (if j < 180 then (if j = 178 then 0x803fffc091629a7d110ad8978640def68df else 0) else (if j = 180 then 0x83fe25fc74efd2dcf9e35ed10d78f2ffd26 else 0))) else (if j < 259 then (if j < 224 then (if j = 203 then 0x770012bfb96291c5779463b9f2f56649b8a else 0) else (if j = 224 then 0x86bff62cb8dc50bd02014f923e4138e4546 else 0)) else (if j < 265 then (if j = 259 then 0x15b0e50fd933bff5d0a30e3ba4ab836d5ac else 0) else (if j = 265 then 0x4f833427b6398ff577ff447a21b97d7937e else 0)))) else (if j < 275 then (if j < 268 then (if j = 267 then 0x6fbfff504f6e96ad0d76e696748957f0cc4 else 0) else (if j < 271 then (if j = 268 then 0x24f622dfff53535ce1915f76140d6bf14ef else 0) else (if j = 271 then 0x3139c4b3de3a14ddfd43453ff42121d596e else 0))) else (if j < 359 then (if j < 297 then (if j = 275 then 0x18bbf4bfff253ef529051e3f956fac4b15c else 0) else (if j = 297 then 0x27b9f41fff45543d894157bb333d08efd59 else 0)) else (if j < 395 then (if j = 359 then 0x41767597f14d575b652848acd6192bffd62 else 0) else (if j = 395 then 0xb7953b3f437bff550ef203684fbfe68d39 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 374 then (if j < 359 then (if j = 327 then 0x803a3af17c6e3ff3194b6315b7cf9e8257f else 0) else (if j = 359 then 0x80001af8fd7c2548f9c494e397865d3be47 else 0)) else (if j < 397 then (if j = 374 then 0x80001bf94d985577b211b01fb795cb58a33 else 0) else (if j < 405 then (if j = 397 then 0x803ff61e3f7f1f1ce1165f633c020d679a4 else 0) else (if j = 405 then 0x803ff934a6c2cfb7333b5f33077ab059560 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 99 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 99 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 99 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 99 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 99 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 99 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 99 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 99 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 99 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 99 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 99 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 99 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 99 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 99 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 99 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 99 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 99 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 99 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 99 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 99 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 99 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 99 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 99 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 99 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 99 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 99 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 99. -/
theorem checked : Rows 99 100 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row099

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
