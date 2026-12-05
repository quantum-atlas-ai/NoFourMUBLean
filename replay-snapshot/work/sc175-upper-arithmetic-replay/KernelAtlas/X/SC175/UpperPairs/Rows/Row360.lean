import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row360
private def orth (j : Nat) : Nat := (if j = 380 then 0x934014758f33bbe453b53fcc575ba7443af else 0)
private def unbiased (j : Nat) : Nat := (if j < 400 then (if j < 392 then (if j = 387 then 0x8000148dfe74ea27fe6b6f9c961eb185a2b else 0) else (if j = 392 then 0x803a4ffd59461dc5fe35f759e59e02499f7 else 0)) else (if j < 402 then (if j = 400 then 0x80001542189f2348ddb1935ed6da3073e10 else 0) else (if j < 406 then (if j = 402 then 0x800013e1e09dd63a52b963d489465a91e38 else 0) else (if j = 406 then 0x803ff85a24a00f0cc127632eb675fc512ac else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 360 orth unbiased (360 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 360 orth unbiased (360 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 360 orth unbiased (360 + (32 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 360 pass both released edge tests. -/
theorem checked : Rows 360 361 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
end Row360

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
