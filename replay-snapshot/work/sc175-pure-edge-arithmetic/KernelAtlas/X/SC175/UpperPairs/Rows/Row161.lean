import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row161
private def orth (j : Nat) : Nat := (if j < 262 then (if j < 241 then (if j < 207 then (if j < 198 then (if j = 186 then 0x84fa154779c5c01722566b30ed75c240127 else 0) else (if j = 198 then 0x7f7e5d9ce8fc8a162d93ffd0be3d214c117 else 0)) else (if j < 219 then (if j = 207 then 0xb3c365b1513236944fff975862b70246754 else 0) else (if j = 219 then 0xd9b68d60fd4bbf25852bffd374374746d5b else 0))) else (if j < 246 then (if j < 244 then (if j = 241 then 0xcbba6dc95331bf25c911ffce34eb693f97d else 0) else (if j = 244 then 0x7e3ffcd5ff5accfdbd22f8928740d2c952f else 0)) else (if j < 249 then (if j = 246 then 0xe53a4e9cd745bff5850cf29623cfef2d13d else 0) else (if j < 255 then (if j = 249 then 0xe8fcd4affc1d7f2614ed68ba255be200583 else 0) else (if j = 255 then 0xcab7cec93e3c77e63116d113c467ff3ad7d else 0))))) else (if j < 356 then (if j < 334 then (if j < 293 then (if j = 262 then 0x8cbffd7de85fc76d8d61f5d84554b1e0d1c else 0) else (if j = 293 then 0x85bffd21715f8e9e1959ddd146498dd310a else 0)) else (if j < 347 then (if j = 334 then 0x76bedca566ffcee7a09cd24edd163251110 else 0) else (if j = 347 then 0x7c7cccb92dffd116ecdad6cfec4638630d2 else 0))) else (if j < 365 then (if j < 363 then (if j = 356 then 0xbac6c5d5721df44583ffa7d903230137f2a else 0) else (if j = 363 then 0xf0f5517bde437c974d1b3bfff39bff46d12 else 0)) else (if j < 378 then (if j = 365 then 0x9081a3352a4d7974fbff6054342bd12fba3 else 0) else (if j < 385 then (if j = 378 then 0x7ebc8d5921ffcb565141f98e8ce5985d4ec else 0) else (if j = 385 then 0x9b15c8638263001a4e47c2673680c4cf8e2 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 393 then (if j < 378 then (if j = 286 then 0x80001abdd1799ac52aa4649e2986534d2a4 else 0) else (if j = 378 then 0x800019265a63a6b62dd95ea35851fe6969a else 0)) else (if j < 402 then (if j = 393 then 0x803ffd711e87b354252970179632a36e6df else 0) else (if j = 402 then 0x8000166a636fd34b66387e5b56ba108d25f else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 161 orth unbiased (161 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 161 orth unbiased (161 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 161 orth unbiased (161 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 161 orth unbiased (161 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 161 orth unbiased (161 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 161 orth unbiased (161 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 161 orth unbiased (161 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 161 orth unbiased (161 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 161 orth unbiased (161 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 161 orth unbiased (161 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 161 orth unbiased (161 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 161 orth unbiased (161 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 161 orth unbiased (161 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 161 orth unbiased (161 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 161 orth unbiased (161 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 7 (fun d => checkPair 161 orth unbiased (161 + (240 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 161 pass both released edge tests. -/
theorem checked : Rows 161 162 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 7)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row161

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
