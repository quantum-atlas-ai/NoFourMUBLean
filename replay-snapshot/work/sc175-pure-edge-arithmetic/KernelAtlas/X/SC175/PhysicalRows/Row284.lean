import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row284

private def orth (j : Nat) : Nat := (if j < 198 then (if j < 87 then (if j < 37 then (if j < 15 then (if j < 10 then (if j = 8 then 0x72816301b33eb624cbff87d2f4377035f5e else 0) else (if j = 10 then 0xefb6bfd95b28585f50b6d94016e5b8e6d8e else 0)) else (if j < 34 then (if j = 15 then 0x7fc01fe1384cf485d8e0d74e64e3e347d84 else 0) else (if j = 34 then 0xf9ee9e961638d3be14a2ffcaa738a0d9184 else 0))) else (if j < 50 then (if j < 48 then (if j = 37 then 0xfcf2cffdb138958e8475f34526112ce21a8 else 0) else (if j = 48 then 0x69843dbd2affd8c4f89fc652bd026669471 else 0)) else (if j < 73 then (if j = 50 then 0x7fcc1abff3afa071d4546bef363e834565 else 0) else (if j = 73 then 0xc327307b72c36d891483ef5a4c3ff2edc1 else 0)))) else (if j < 129 then (if j < 106 then (if j < 98 then (if j = 87 then 0x6b016ffd5941f2d4e13cd1d18567f84c91f else 0) else (if j = 98 then 0x9300deb4e0ffd0d45552f5d16eb147584bf else 0)) else (if j < 121 then (if j = 106 then 0x7c0274bd98357284f7ffa05b136ef538f1b else 0) else (if j = 121 then 0xfa73affd763b501f20d5f54944f951f692e else 0))) else (if j < 153 then (if j < 138 then (if j = 129 then 0x68811ee0d1ffd4f560d1db957dca0d4d487 else 0) else (if j = 138 then 0x67c0effd753b318664eec94ef60ff63a988 else 0)) else (if j < 173 then (if j = 153 then 0x530012297d5a7684efee5211e537b52ebdf else 0) else (if j = 173 then 0x76401f3530457935ece0f75125eb833c524 else 0))))) else (if j < 320 then (if j < 257 then (if j < 232 then (if j < 216 then (if j = 198 then 0x528053917663b662cfff6219f2dfe641737 else 0) else (if j = 216 then 0x8003ae510affd254f102ea50ed89db584aa else 0)) else (if j < 244 then (if j = 232 then 0x103170bfb84c76a869652c3c639bff57149 else 0) else (if j = 244 then 0x12b2434b2c2cb5a959a032f3058bff4d170 else 0))) else (if j < 300 then (if j < 285 then (if j = 257 then 0x82032e44f1ffd633f51ee013ad41d46f465 else 0) else (if j = 285 then 0xf73a3ffd6135d3aee0d7e2c905813ff9162 else 0)) else (if j < 317 then (if j = 300 then 0xfdef4f45c8288cefb10bffccb658c0fc0f0 else 0) else (if j = 317 then 0x74411e6934ffd26554b7d60ffe71fc4dcda else 0)))) else (if j < 347 then (if j < 343 then (if j < 334 then (if j = 320 then 0xedfd8fecd13f139ffd00efc49579d9eed06 else 0) else (if j = 334 then 0x82c01469eb27729513f1a91513e71a3d703 else 0)) else (if j < 346 then (if j = 343 then 0x83c01f3d773eb64620d4ea4c761b9441172 else 0) else (if j = 346 then 0x8c801f25374ef744ed16f010c4e78954d1e else 0))) else (if j < 362 then (if j < 360 then (if j = 347 then 0x7340136dca4574553fb27ed0b51b513eb6a else 0) else (if j = 360 then 0x5843f2e5655776747fff649773e7bf3476d else 0)) else (if j < 399 then (if j = 362 then 0x65875f4d6b477046211ab6532563ff4857d else 0) else (if j = 399 then 0xfbf4bfc9762ad2cfecc6ffc3169169e911f else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 391 then (if j < 372 then (if j < 346 then (if j = 327 then 0x803ffbb22fad98135dd8abc77bddef40af2 else 0) else (if j = 346 then 0x800017d208a915f7064073dfea1d7779e4d else 0)) else (if j < 379 then (if j = 372 then 0x8000174df53028d886ca71de2835b97c6a0 else 0) else (if j = 379 then 0x80058b025600678b898e8bd6e65a379264d else 0))) else (if j < 399 then (if j < 392 then (if j = 391 then 0x80001ac6573139957d3d8b62f9620968d9f else 0) else (if j = 392 then 0x803ff78e946521b43ecca5d657bd7bbe5a1 else 0)) else (if j < 403 then (if j = 399 then 0x800017de3f76615572817722b991b766a44 else 0) else (if j = 403 then 0x803b468efc8293a1a3b68acd2841057c3ff else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 284 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 284 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 284 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 284 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 284 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 284 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 284 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 284 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 284 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 284 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 284 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 284 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 284 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 284 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 284 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 284 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 284 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 284 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 284 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 284 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 284 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 284 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 284 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 284 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 284 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 284 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 284. -/
theorem checked : Rows 284 285 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row284

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
