import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row037
private def orth (j : Nat) : Nat := (if j < 217 then (if j < 130 then (if j < 103 then (if j < 86 then (if j < 85 then (if j = 60 then 0x8200159ce4d78edd9e035155ee3947dfd09 else 0) else (if j = 85 then 0x73fff4e79e48d78563365d7264752071364 else 0)) else (if j < 96 then (if j = 86 then 0xbf56ffcce4bd5de4916ef9e45b4bce2caa else 0) else (if j = 96 then 0x67c0158082f190edadde5b96de10d9ff8cb else 0))) else (if j < 125 then (if j < 120 then (if j = 103 then 0x21b5b47f9141110ed1895bbff4213acb524 else 0) else (if j = 120 then 0x9afcfdc6e4d56fe1173ffd885211ce8c73 else 0)) else (if j < 126 then (if j = 125 then 0x6c80158cacf0534da594551bfea8f5dace3 else 0) else (if j = 126 then 0x803e455f883cfdd3c55f327ff42f6e52576 else 0)))) else (if j < 181 then (if j < 152 then (if j < 135 then (if j = 130 then 0x78fff467ca3a3f435d692bfbb453ae72d07 else 0) else (if j = 135 then 0x757ff347bf6bcef4d39f53ba1259945c776 else 0)) else (if j < 174 then (if j = 152 then 0x29321493de4c109d297b5b72d5492cffcea else 0) else (if j = 174 then 0x11b23fa89b56979d9542e0d805fcf4ffc8b else 0))) else (if j < 194 then (if j < 183 then (if j = 181 then 0x1173d37fff48cc4e61a362ba33f541fb0aa else 0) else (if j = 183 then 0x757e650ba6443e02b97a46bff3ffaa4c90b else 0)) else (if j < 215 then (if j = 194 then 0x1b79f433ff24541f594d40be55dcedf7cd6 else 0) else (if j = 215 then 0x757ff4e39d375605439f473633056585745 else 0))))) else (if j < 296 then (if j < 254 then (if j < 240 then (if j < 221 then (if j = 217 then 0x873ff63bc127fd03c551323d051fb450d29 else 0) else (if j = 221 then 0x1df8a453ef32920eed57593ff3dcd4e6539 else 0)) else (if j < 248 then (if j = 240 then 0x7f7ff3aba93affd4995f183ba4735d81d66 else 0) else (if j = 248 then 0x7c3ff40fa77790f3a7814cfcc43d7034fae else 0))) else (if j < 278 then (if j < 256 then (if j = 254 then 0x91c08568bbce0e1cd29e5b8b7e291dffd35 else 0) else (if j = 256 then 0x12f44377f8444d3f257e5f3ff3190fedcf9 else 0)) else (if j < 284 then (if j = 278 then 0x773ff47bb2671563ff4053b945151b46ba3 else 0) else (if j = 284 then 0x372cf34526112ce21a8ffdb138958e8475 else 0)))) else (if j < 328 then (if j < 311 then (if j < 307 then (if j = 296 then 0x7bfff497af463b23a17a4477c48fbd678f6 else 0) else (if j = 307 then 0x7d7ff45fcf56d25397b442f9a38137627ba else 0)) else (if j < 313 then (if j = 311 then 0xe34efb07547dd1e511bffd1150112ff8a1 else 0) else (if j = 313 then 0x88bff5fbbc217ee4494118ff354b6a5e974 else 0))) else (if j < 349 then (if j < 341 then (if j = 328 then 0x8abff4b3a22bfd45216718f845ef5e77563 else 0) else (if j = 341 then 0x2bf6e47ff73cd4bdd9364e767578e0ffd23 else 0)) else (if j < 352 then (if j = 349 then 0x16f7843ffa3e8d7f614f443ff45d31f50d6 else 0) else (if j = 352 then 0x9b8015e855da14cdc60d39d18f50ebf0581 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 296 then (if j = 256 then 0x8000165e079b244719ec835eb9926162db8 else 0) else (if j < 391 then (if j = 296 then 0x800016754c8e64c84e7f8c5f590dcd71206 else 0) else (if j = 391 then 0x80001672cb2ff5a9253657e619625e85975 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 37 orth unbiased (37 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 37 orth unbiased (37 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 37 orth unbiased (37 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 37 orth unbiased (37 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 37 orth unbiased (37 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 37 orth unbiased (37 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 37 orth unbiased (37 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 37 orth unbiased (37 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 37 orth unbiased (37 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 37 orth unbiased (37 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 37 orth unbiased (37 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 37 orth unbiased (37 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 37 orth unbiased (37 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 37 orth unbiased (37 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 37 orth unbiased (37 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 37 orth unbiased (37 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 37 orth unbiased (37 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 37 orth unbiased (37 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 37 orth unbiased (37 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 37 orth unbiased (37 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 37 orth unbiased (37 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 37 orth unbiased (37 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 37 orth unbiased (37 + (352 + d))) = true :=
  by decide +kernel

private theorem window368 : allNat 3 (fun d => checkPair 37 orth unbiased (37 + (368 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 37 pass both released edge tests. -/
theorem checked : Rows 37 38 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 3)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window320
  · exact window336
  · exact window352
  · exact window368
end Row037

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
