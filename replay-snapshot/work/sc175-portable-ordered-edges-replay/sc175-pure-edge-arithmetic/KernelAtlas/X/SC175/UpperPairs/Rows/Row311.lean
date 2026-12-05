import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row311
private def orth (j : Nat) : Nat := (if j < 347 then (if j < 334 then (if j < 320 then (if j = 317 then 0x8bc01f1141d8ccc495a7e090bf793646945 else 0) else (if j = 320 then 0xd0ba8e605864133ffd4ee44aa4de73d88b9 else 0)) else (if j < 343 then (if j = 334 then 0x730013c9a16477350f277394544b684ef37 else 0) else (if j < 346 then (if j = 343 then 0x85801f310d5279b4652af412647f9d51908 else 0) else (if j = 346 then 0x8d001f00d760fa935168f755a3a38b62ccb else 0)))) else (if j < 362 then (if j < 360 then (if j = 347 then 0x618012c17c87f82506f34790f5df934d794 else 0) else (if j = 360 then 0x45c391a51d8db8e4b78935d6a4a3ff387b6 else 0)) else (if j < 376 then (if j = 362 then 0x69466f791a56f2c4bd52c1561453ff4ed4c else 0) else (if j < 399 then (if j = 376 then 0xf4b2dffd4d4b0eef6cbeefce13b97efb904 else 0) else (if j = 399 then 0xe4b49f18fa48123ffcfdf586c5ea03d98db else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 372 then (if j = 317 then 0x800015c2609760da3539792795921b9e1ac else 0) else (if j < 391 then (if j = 372 then 0x80001705dd3d2b68e2816e25664a39921e0 else 0) else (if j = 391 then 0x80001a8e642e3d44f5309726f87e0f6c557 else 0))) else (if j < 399 then (if j = 392 then 0x803ff7c24565a1e36f3dad1c951dc1c5166 else 0) else (if j < 401 then (if j = 399 then 0x80001816766e201522847d2bb775b384daf else 0) else (if j = 401 then 0x803ff1fc40ad69e80becb4dc9bb97574530 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 311 orth unbiased (311 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 311 orth unbiased (311 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 311 orth unbiased (311 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 311 orth unbiased (311 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 311 orth unbiased (311 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 311 orth unbiased (311 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 1 (fun d => checkPair 311 orth unbiased (311 + (96 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 311 pass both released edge tests. -/
theorem checked : Rows 311 312 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 1)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
end Row311

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
