import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row134

private def orth (j : Nat) : Nat := (if j < 143 then (if j < 98 then (if j < 48 then (if j < 20 then (if j = 8 then 0x123452ebe3425264d7ff4f3a52d12c65ba9 else 0) else (if j < 39 then (if j = 20 then 0x878145a7bb2dbd4614ce0077f65b606d9d5 else 0) else (if j = 39 then 0x7a80168bab1ff9f5e91b153a774b414d5be else 0))) else (if j < 81 then (if j < 74 then (if j = 48 then 0xedf4c5a8cbffcbace9d765929e20fdf90d7 else 0) else (if j = 74 then 0x71c015fbd73e15ccf11b46b7550cf8e9d8e else 0)) else (if j < 89 then (if j = 81 then 0x8bc2864bf33e173c80f03e3165e8f9ffd7f else 0) else (if j = 89 then 0x2974538fb03c0e466bff53337155b390335 else 0)))) else (if j < 129 then (if j < 106 then (if j < 101 then (if j = 98 then 0xcd77a6f0bbffd54c9910535f7ddcd9d2922 else 0) else (if j = 101 then 0x7880169bbb30bb54491532fa45a7be45156 else 0)) else (if j < 108 then (if j = 106 then 0x15b482c3bc500e45cbff5ab701dda863f78 else 0) else (if j = 108 then 0xb2001f6c1f51ddfddd69fb4b653d62fd0b8 else 0))) else (if j < 137 then (if j < 133 then (if j = 129 then 0xde31b654b3ffceed417b599b3d2900f0cdb else 0) else (if j = 133 then 0x82c015b7d32317edf53836fbf5f103e255d else 0)) else (if j < 140 then (if j = 137 then 0x8480152ff047d0cd494746f804853ef4933 else 0) else (if j = 140 then 0x6fc0b667b9333e43b51024fff4d3954e16c else 0))))) else (if j < 242 then (if j < 216 then (if j < 148 then (if j = 143 then 0xb3801ee0c4505efd1110d6907748f4f68ff else 0) else (if j < 153 then (if j = 148 then 0xa10195b3ff3dd4ac653b3832765133fd53d else 0) else (if j = 153 then 0x277595379f2e1294cfff36f493d15f75bb2 else 0))) else (if j < 227 then (if j < 219 then (if j = 216 then 0xecb926a87fffcdfde18138969f14edf991d else 0) else (if j = 219 then 0x8b401d74db5fda8d095fe317b52553cd12a else 0)) else (if j < 241 then (if j = 227 then 0x804014cfa33bbc350139203a954b7069171 else 0) else (if j = 241 then 0xa8401dd8cf51215cf922e70d963549e192e else 0)))) else (if j < 334 then (if j < 257 then (if j < 249 then (if j = 242 then 0x600087ffb61efd3434f02b3ff5cbab2a191 else 0) else (if j = 249 then 0x95c424afda4116ec5574582f35b123ffd1f else 0)) else (if j < 317 then (if j = 257 then 0xd2b8a688fdffd11c41416a5e9d3102d34d4 else 0) else (if j = 317 then 0xe7f155b479fed11d8dab4b90bee0d1ffd40 else 0))) else (if j < 360 then (if j < 347 then (if j = 334 then 0x147202bfc64a91054fff547d81b18768743 else 0) else (if j = 347 then 0x1d71140fab429164cfff433b02d5706d36c else 0)) else (if j < 363 then (if j = 360 then 0x24ba945bb62494557fff493173092988fb6 else 0) else (if j = 363 then 0x6c8014cbae39558e2d594dbdc49922d614e else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 372 then (if j < 363 then (if j < 255 then (if j = 249 then 0x800017c4e1a05f398e58706139ca4544a64 else 0) else (if j = 255 then 0x80001356417170c68e77606458c67a51a49 else 0)) else (if j < 365 then (if j = 363 then 0x800016aa0397e4b54658709c4a423e57e4e else 0) else (if j = 365 then 0x803ff582172fe8277f6a0feb2c88d882b0a else 0))) else (if j < 401 then (if j < 378 then (if j = 372 then 0x800018fdc522ac66c2fb775ea7f62e56ab3 else 0) else (if j = 378 then 0x80001b5de8a762f539276da18b96244760d else 0)) else (if j < 402 then (if j = 401 then 0x803ff684b4956af517623be27bc20997593 else 0) else (if j = 402 then 0x8000124f2d90892e15e76423298e2b7e9b6 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 134 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 134 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 134 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 134 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 134 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 134 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 134 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 134 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 134 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 134 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 134 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 134 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 134 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 134 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 134 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 134 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 134 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 134 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 134 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 134 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 134 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 134 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 134 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 134 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 134 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 134 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 134. -/
theorem checked : Rows 134 135 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row134

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
