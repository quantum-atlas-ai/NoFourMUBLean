import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row046

private def orth (j : Nat) : Nat := (if j < 170 then (if j < 78 then (if j < 58 then (if j < 31 then (if j < 14 then (if j = 2 then 0x2f3d132f431dfbc9596a2839e5bfff4b128 else 0) else (if j = 14 then 0x8a3dee0134ffcc758125f00c6e55c6514da else 0)) else (if j < 35 then (if j = 31 then 0x84fffdfd7449120d2182c110a595beea526 else 0) else (if j = 35 then 0x66c01401c530f6d5bf9c8c4ee50b3e3bb73 else 0))) else (if j < 67 then (if j < 59 then (if j = 58 then 0x83be8d8515ffd125cd06e2cfbd5a125fc92 else 0) else (if j = 59 then 0x3f78adcd5e3afb65f112ffcc066f374b542 else 0)) else (if j < 75 then (if j = 67 then 0x1afca317c0287d476d2b4c3ad493ff20180 else 0) else (if j = 75 then 0x42fe1fd5661c3a56a8e6e607a61bff35d93 else 0)))) else (if j < 136 then (if j < 117 then (if j < 99 then (if j = 78 then 0x857ffeb5a63e101ddd3dda4b75ddb0e9d11 else 0) else (if j = 99 then 0x88fffdd9cf47d34d1922e40bc7097acd144 else 0)) else (if j < 124 then (if j = 117 then 0x2e3c4ff52829bcd5211ef60f75dfff36ce0 else 0) else (if j = 124 then 0x39390f692b3b76060d2bcecd64f3ff4bd84 else 0))) else (if j < 149 then (if j < 144 then (if j = 136 then 0x7dfffe95e1480c6d1550e31305092cf0116 else 0) else (if j = 144 then 0x923ffe664138d1bd4cd4ed0bf6a909df15e else 0)) else (if j < 160 then (if j = 149 then 0x63401411b150f7243b886c134473b243342 else 0) else (if j < 169 then (if j = 160 then 0x213f628f4735fce78d8e413a24fbff490f9 else 0) else (if j = 169 then 0x84fffe2133f48d961515e60f2e81d63f902 else 0)))))) else (if j < 247 then (if j < 210 then (if j < 204 then (if j < 200 then (if j = 170 then 0x82bae45377da8016ca596db1fdf1ad3e50a else 0) else (if j = 200 then 0x25b7bfd8ed427a54e935e512149fff4a0fd else 0)) else (if j < 208 then (if j = 204 then 0x84bc2d693cffd1d5f8d0dc8e2ce2595eca1 else 0) else (if j = 208 then 0x87bffe5e2e35492e254bf8131620a8f54ea else 0))) else (if j < 231 then (if j < 230 then (if j = 210 then 0x6181128d6046fae4d7ff6a520457b229fc8 else 0) else (if j = 230 then 0x40c3c461583bf9543bff8857f32b7c30f57 else 0)) else (if j < 235 then (if j = 231 then 0x8c3efdc553ffd0865c9ecd4eedf26949cd0 else 0) else (if j < 237 then (if j = 235 then 0x7f7ede00d7fd0dd4e59fffcf7e21775bc9c else 0) else (if j = 237 then 0x303572e7533b7628758840f364ebff42186 else 0))))) else (if j < 344 then (if j < 266 then (if j < 258 then (if j = 247 then 0x383ccffd5126ba752d25ee05d537fd4f563 else 0) else (if j = 258 then 0x2d387e5d1944bcd53124ffcf95236a54106 else 0)) else (if j < 290 then (if j = 266 then 0x167841279a403c87817543bdc40bff468fa else 0) else (if j = 290 then 0x404274b1d0117545b7ffad54a3d31e2d33a else 0))) else (if j < 366 then (if j < 348 then (if j = 344 then 0x4d82935dab22f8e59bff95d204237227372 else 0) else (if j = 348 then 0x3df79fa14d32b605b932cd514587ff41d50 else 0)) else (if j < 384 then (if j = 366 then 0x817d5e2cf7ffccb52d6af40f5d7dec5b483 else 0) else (if j < 388 then (if j = 384 then 0x803d1e28fcfcca853591ffcebe716e4bcdd else 0) else (if j = 388 then 0x2bb5e13b7147b7f8b179253a8453ff6152c else 0)))))))
private def unbiased (j : Nat) : Nat := (if j = 407 then 0x803a170a838bd6dffc205095d5e612f4e04 else 0)

private theorem window0 : allNat 16 (fun d => checkPair 46 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 46 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 46 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 46 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 46 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 46 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 46 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 46 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 46 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 46 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 46 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 46 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 46 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 46 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 46 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 46 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 46 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 46 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 46 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 46 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 46 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 46 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 46 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 46 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 46 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 46 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 46. -/
theorem checked : Rows 46 47 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row046

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
