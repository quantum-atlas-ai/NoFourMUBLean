import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row143

private def orth (j : Nat) : Nat := (if j < 196 then (if j < 113 then (if j < 30 then (if j < 24 then (if j < 18 then (if j = 11 then 0x8cbff3d5176b39e397c5665951a7c14a780 else 0) else (if j = 18 then 0x82fff4479246f786393c55f8843b9a4356c else 0)) else (if j < 29 then (if j = 24 then 0x887ff38fe24bb9955d1d62fa230fc437170 else 0) else (if j = 29 then 0x5d406dccfe6cc85ffd59ead11429cfec8b8 else 0))) else (if j < 60 then (if j < 42 then (if j = 30 then 0xe3b3ef563e386457d8ff64cdffd0e3e953 else 0) else (if j = 42 then 0x73801d91ab688cae74e9f7d2847d39e2518 else 0)) else (if j < 85 then (if j = 60 then 0xaf96fd0befc8c341594ffceaea5855a080 else 0) else (if j < 96 then (if j = 85 then 0x853d32c1287cf7743fb04998634bff4277a else 0) else (if j = 96 then 0x253ffee0e9d2cff5a1acee147dd94e4f500 else 0))))) else (if j < 135 then (if j < 125 then (if j < 116 then (if j = 113 then 0x31f8df1d3c5078240938d1d503f3ff4894c else 0) else (if j = 116 then 0x3a3a6dad0c5bbe037160ffd7141f3e5a8e2 else 0)) else (if j < 132 then (if j = 125 then 0x23fe8ef0a3e00de44a32ffd3beacc45e4e0 else 0) else (if j < 134 then (if j = 132 then 0x4644bddd3c5e0d0ffd06f18b65b5d0db0db else 0) else (if j = 134 then 0x4c801d6907748f4f68ffee0c4505efd1110 else 0)))) else (if j < 159 then (if j < 156 then (if j = 135 then 0x903ff479326679e397936816827b575ab99 else 0) else (if j = 156 then 0x30b64d654955fe049103ffd2a48f2e51940 else 0)) else (if j < 161 then (if j = 159 then 0x817ff50ba851f5241d768373c42b4e37184 else 0) else (if j < 186 then (if j = 161 then 0x34beef78f855fd126d68e9d4f22bff5e907 else 0) else (if j = 186 then 0xb80a648a526a801d079f6bd1e3b1a4db736 else 0)))))) else (if j < 278 then (if j < 248 then (if j < 209 then (if j < 205 then (if j = 196 then 0x4b81ddd586624eef98a8ffca26097ad2d17 else 0) else (if j = 205 then 0x85fff49bd04e7933a9549837337f422e154 else 0)) else (if j < 215 then (if j = 209 then 0x30390e6503583e746106ffd6c49f77400f7 else 0) else (if j < 218 then (if j = 215 then 0x897ff3c54691f7034741365783ebed54377 else 0) else (if j = 218 then 0x8f7ff353d661398351667e3b62976f4811d else 0)))) else (if j < 264 then (if j < 254 then (if j = 248 then 0x84fff329435ff974f3a16093341f6146bca else 0) else (if j = 254 then 0x790ee54afe0d15c8c1e34b4eb6134d8ca else 0)) else (if j < 269 then (if j = 264 then 0x7e801e096c65c3ff9d55fa9663692dfb0be else 0) else (if j < 272 then (if j = 269 then 0x6684ed3595674a3f011dffd1d53149d78f1 else 0) else (if j = 272 then 0x8f7ff27fdb593b050133547ee2bfbd4e91c else 0))))) else (if j < 335 then (if j < 282 then (if j < 280 then (if j = 278 then 0x7c7ff1c53e6dba54b3c94b52f427ed3a3c6 else 0) else (if j = 280 then 0x6c001e49656bcbaeb8f1eb10f36db4e5d1f else 0)) else (if j < 307 then (if j = 282 then 0x1e3bcf512d4d7ff4d097f791943fee2d956 else 0) else (if j < 314 then (if j = 307 then 0x88bff3353684fa83576d3fd1c48fa3543cf else 0) else (if j = 314 then 0x8e3ff45f985178a50d3f727b24173842d3c else 0)))) else (if j < 355 then (if j < 352 then (if j = 335 then 0x35bb9e80e55bbff39129fe938237a35b930 else 0) else (if j = 352 then 0x1c353e5947e286f571cdffce5ec4f54e13e else 0)) else (if j < 377 then (if j = 355 then 0x20763ebd5d3dfe14a4f2ffd166177635d18 else 0) else (if j < 387 then (if j = 377 then 0x237e0f59184c3ff38901fb0ed32bee4954a else 0) else (if j = 387 then 0x3dfc6f24cc5efb94292ee0d832d3ff48d24 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 403 then (if j < 402 then (if j = 386 then 0x803fc3dd7bcb22cbdd3f8eedd006c9bcd2b else 0) else (if j = 402 then 0x80001666c188528a01de7f2508ce0a6b9c8 else 0)) else (if j < 405 then (if j = 403 then 0x803ffacb2dbf035429e66e2b56eeca7014e else 0) else (if j < 406 then (if j = 405 then 0x8038d7a5cab403f4ffff336cc5b64c72ae4 else 0) else (if j = 406 then 0x803ff666bda806b88a7d9c9cc34600bca00 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 143 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 143 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 143 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 143 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 143 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 143 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 143 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 143 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 143 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 143 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 143 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 143 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 143 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 143 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 143 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 143 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 143 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 143 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 143 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 143 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 143 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 143 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 143 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 143 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 143 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 143 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 143. -/
theorem checked : Rows 143 144 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row143

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
