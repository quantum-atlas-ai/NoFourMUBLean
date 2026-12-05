import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row134
private def orth (j : Nat) : Nat := (if j < 241 then (if j < 153 then (if j < 143 then (if j < 140 then (if j = 137 then 0x8480152ff047d0cd494746f804853ef4933 else 0) else (if j = 140 then 0x6fc0b667b9333e43b51024fff4d3954e16c else 0)) else (if j < 148 then (if j = 143 then 0xb3801ee0c4505efd1110d6907748f4f68ff else 0) else (if j = 148 then 0xa10195b3ff3dd4ac653b3832765133fd53d else 0))) else (if j < 219 then (if j < 216 then (if j = 153 then 0x277595379f2e1294cfff36f493d15f75bb2 else 0) else (if j = 216 then 0xecb926a87fffcdfde18138969f14edf991d else 0)) else (if j < 227 then (if j = 219 then 0x8b401d74db5fda8d095fe317b52553cd12a else 0) else (if j = 227 then 0x804014cfa33bbc350139203a954b7069171 else 0)))) else (if j < 317 then (if j < 249 then (if j < 242 then (if j = 241 then 0xa8401dd8cf51215cf922e70d963549e192e else 0) else (if j = 242 then 0x600087ffb61efd3434f02b3ff5cbab2a191 else 0)) else (if j < 257 then (if j = 249 then 0x95c424afda4116ec5574582f35b123ffd1f else 0) else (if j = 257 then 0xd2b8a688fdffd11c41416a5e9d3102d34d4 else 0))) else (if j < 347 then (if j < 334 then (if j = 317 then 0xe7f155b479fed11d8dab4b90bee0d1ffd40 else 0) else (if j = 334 then 0x147202bfc64a91054fff547d81b18768743 else 0)) else (if j < 360 then (if j = 347 then 0x1d71140fab429164cfff433b02d5706d36c else 0) else (if j < 363 then (if j = 360 then 0x24ba945bb62494557fff493173092988fb6 else 0) else (if j = 363 then 0x6c8014cbae39558e2d594dbdc49922d614e else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 372 then (if j < 363 then (if j < 255 then (if j = 249 then 0x800017c4e1a05f398e58706139ca4544a64 else 0) else (if j = 255 then 0x80001356417170c68e77606458c67a51a49 else 0)) else (if j < 365 then (if j = 363 then 0x800016aa0397e4b54658709c4a423e57e4e else 0) else (if j = 365 then 0x803ff582172fe8277f6a0feb2c88d882b0a else 0))) else (if j < 401 then (if j < 378 then (if j = 372 then 0x800018fdc522ac66c2fb775ea7f62e56ab3 else 0) else (if j = 378 then 0x80001b5de8a762f539276da18b96244760d else 0)) else (if j < 402 then (if j = 401 then 0x803ff684b4956af517623be27bc20997593 else 0) else (if j = 402 then 0x8000124f2d90892e15e76423298e2b7e9b6 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 134 orth unbiased (134 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 134 orth unbiased (134 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 134 orth unbiased (134 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 134 orth unbiased (134 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 134 orth unbiased (134 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 134 orth unbiased (134 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 134 orth unbiased (134 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 134 orth unbiased (134 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 134 orth unbiased (134 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 134 orth unbiased (134 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 134 orth unbiased (134 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 134 orth unbiased (134 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 134 orth unbiased (134 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 134 orth unbiased (134 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 134 orth unbiased (134 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 134 orth unbiased (134 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 134 orth unbiased (134 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 2 (fun d => checkPair 134 orth unbiased (134 + (272 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 134 pass both released edge tests. -/
theorem checked : Rows 134 135 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 2)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row134

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
