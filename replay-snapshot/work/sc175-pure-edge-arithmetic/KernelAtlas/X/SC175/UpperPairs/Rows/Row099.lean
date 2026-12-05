import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row099
private def orth (j : Nat) : Nat := (if j < 224 then (if j < 158 then (if j < 111 then (if j < 104 then (if j = 100 then 0x57001397c92a129617fa57f601495782f8e else 0) else (if j = 104 then 0x2437643bff4f917d5d47413b84416beb51c else 0)) else (if j < 122 then (if j = 111 then 0x498071fff445cf7607ff627c5029866d76d else 0) else (if j < 151 then (if j = 122 then 0xc6f948bde46bee3bd093d3a63ebff52922 else 0) else (if j = 151 then 0x333763ffff44960cad654b73958143fb909 else 0)))) else (if j < 178 then (if j < 168 then (if j = 158 then 0xef33557f8293ff480f1213f94afc554143 else 0) else (if j = 168 then 0x89bff65cf9e9d24c8d82621d5d552dc8cfd else 0)) else (if j < 180 then (if j = 178 then 0x803fffc091629a7d110ad8978640def68df else 0) else (if j < 203 then (if j = 180 then 0x83fe25fc74efd2dcf9e35ed10d78f2ffd26 else 0) else (if j = 203 then 0x770012bfb96291c5779463b9f2f56649b8a else 0))))) else (if j < 271 then (if j < 265 then (if j < 259 then (if j = 224 then 0x86bff62cb8dc50bd02014f923e4138e4546 else 0) else (if j = 259 then 0x15b0e50fd933bff5d0a30e3ba4ab836d5ac else 0)) else (if j < 267 then (if j = 265 then 0x4f833427b6398ff577ff447a21b97d7937e else 0) else (if j < 268 then (if j = 267 then 0x6fbfff504f6e96ad0d76e696748957f0cc4 else 0) else (if j = 268 then 0x24f622dfff53535ce1915f76140d6bf14ef else 0)))) else (if j < 297 then (if j < 275 then (if j = 271 then 0x3139c4b3de3a14ddfd43453ff42121d596e else 0) else (if j = 275 then 0x18bbf4bfff253ef529051e3f956fac4b15c else 0)) else (if j < 359 then (if j = 297 then 0x27b9f41fff45543d894157bb333d08efd59 else 0) else (if j < 395 then (if j = 359 then 0x41767597f14d575b652848acd6192bffd62 else 0) else (if j = 395 then 0xb7953b3f437bff550ef203684fbfe68d39 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 374 then (if j < 359 then (if j = 327 then 0x803a3af17c6e3ff3194b6315b7cf9e8257f else 0) else (if j = 359 then 0x80001af8fd7c2548f9c494e397865d3be47 else 0)) else (if j < 397 then (if j = 374 then 0x80001bf94d985577b211b01fb795cb58a33 else 0) else (if j < 405 then (if j = 397 then 0x803ff61e3f7f1f1ce1165f633c020d679a4 else 0) else (if j = 405 then 0x803ff934a6c2cfb7333b5f33077ab059560 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 99 orth unbiased (99 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 99 orth unbiased (99 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 99 orth unbiased (99 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 99 orth unbiased (99 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 99 orth unbiased (99 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 99 orth unbiased (99 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 99 orth unbiased (99 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 99 orth unbiased (99 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 99 orth unbiased (99 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 99 orth unbiased (99 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 99 orth unbiased (99 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 99 orth unbiased (99 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 99 orth unbiased (99 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 99 orth unbiased (99 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 99 orth unbiased (99 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 99 orth unbiased (99 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 99 orth unbiased (99 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 99 orth unbiased (99 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 99 orth unbiased (99 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 5 (fun d => checkPair 99 orth unbiased (99 + (304 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 99 pass both released edge tests. -/
theorem checked : Rows 99 100 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 5)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
  · exact window128
  · exact window144
  · exact window160
  · exact window176
  · exact window192
  · exact window208
  · exact window224
  · exact window240
  · exact window256
  · exact window272
  · exact window288
  · exact window304
end Row099

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
