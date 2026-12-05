import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row172
private def orth (j : Nat) : Nat := (if j < 250 then (if j < 229 then (if j < 200 then (if j < 191 then (if j = 177 then 0x638133a7ef367ff5e4d70aba24fb937c174 else 0) else (if j = 191 then 0x7401855be9207eb674b7007b36db48631c2 else 0)) else (if j < 204 then (if j = 200 then 0x70401f28cc6f946c5151d76215a508cc4e0 else 0) else (if j = 204 then 0xeeed039bc7540fa4cfd84e7ff2457a4f381 else 0))) else (if j < 235 then (if j < 231 then (if j = 229 then 0x1db765b41cfdd65d75be4b924ffc9fef154 else 0) else (if j = 231 then 0xfb6c21bbea694cf593cf687ff0eda543773 else 0)) else (if j < 237 then (if j = 235 then 0xe2b8b3abf81b12f613ff567631512087bb1 else 0) else (if j = 237 then 0x790184ffff3bd89c413a5334f53ceaef96e else 0)))) else (if j < 358 then (if j < 279 then (if j < 266 then (if j = 250 then 0x5746755bf245d6bbc54548af063127ffd3c else 0) else (if j = 266 then 0x7c40137ffb4853bd3d7c5b7a93dd33e851f else 0)) else (if j < 337 then (if j = 279 then 0x554011bfe0403f55c94a1ab834ff9c88117 else 0) else (if j = 337 then 0x7b401437d948fde4191240f9e413f05012c else 0))) else (if j < 388 then (if j < 366 then (if j = 358 then 0x8a0015c3d3217c05791920bec66b6245980 else 0) else (if j = 366 then 0xeaf393ffe63a0dc567ff473911a16d70fbc else 0)) else (if j < 394 then (if j = 388 then 0x83c014d3de3c963d6d3e473ba4d90ce1165 else 0) else (if j = 394 then 0x7ec01513d82cfe8538fb0efea55b6467d82 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j < 348 then (if j = 250 then 0x80001ad52d74621909ea926497da5537647 else 0) else (if j < 366 then (if j = 348 then 0x8000153a5359ad2706666c26380a6e4ce4b else 0) else (if j = 366 then 0x80001a75be7e20467e0b85a3299a3d515d0 else 0))) else (if j < 398 then (if j < 397 then (if j = 385 then 0x800323477d7c001a971b93e45595718f659 else 0) else (if j = 397 then 0x803d2df979815beb3479ffe774a1e91f9fc else 0)) else (if j < 404 then (if j = 398 then 0x803ffce8cb86617d786d676ec6531347db1 else 0) else (if j = 404 then 0x803cc78d0bed064ae6425026cffe22209b1 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 172 orth unbiased (172 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 172 orth unbiased (172 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 172 orth unbiased (172 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 172 orth unbiased (172 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 172 orth unbiased (172 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 172 orth unbiased (172 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 172 orth unbiased (172 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 172 orth unbiased (172 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 172 orth unbiased (172 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 172 orth unbiased (172 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 172 orth unbiased (172 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 172 orth unbiased (172 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 172 orth unbiased (172 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 172 orth unbiased (172 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 12 (fun d => checkPair 172 orth unbiased (172 + (224 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 172 pass both released edge tests. -/
theorem checked : Rows 172 173 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 12)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row172

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
