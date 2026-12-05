import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row203
private def orth (j : Nat) : Nat := (if j < 290 then (if j < 258 then (if j < 230 then (if j = 210 then 0x724115e10af412d3ab9738d61d91214dfff else 0) else (if j < 247 then (if j = 230 then 0x59c095fcf4ed10a3ffd13ad47ffd0052f84 else 0) else (if j = 247 then 0x187c1ffd37f71302fd00f849fe7cad61dad else 0))) else (if j < 281 then (if j < 279 then (if j = 258 then 0xf736e311eee9c6464bef3cf1ffd254f8de else 0) else (if j = 279 then 0xea6789218a2fb593633e4f14a35f6b4e7ff else 0)) else (if j < 289 then (if j = 281 then 0xddb1376a0f197e2f4001310c769798e9592 else 0) else (if j = 289 then 0x524455b9cbe38d9f6c843d121ffd0ef1917 else 0)))) else (if j < 337 then (if j < 299 then (if j = 290 then 0x6500152959ea0bc4fbbb4e4fbf89544737b else 0) else (if j < 325 then (if j = 299 then 0x6580157d6dec112fc08239521e98e7fc57c else 0) else (if j = 325 then 0x5705055da0dd8e1f98cc5aca7ffd0bdbd75 else 0))) else (if j < 358 then (if j < 344 then (if j = 337 then 0xf56c284d5010bbd46f8362cfb2bfff373f0 else 0) else (if j = 344 then 0x6800143951f310a4f78e5212ade5363ffe1 else 0)) else (if j < 390 then (if j = 358 then 0xe977f4e9762e3ff3c3a92192f7bf8f3b7df else 0) else (if j = 390 then 0x678215294fe11323bbc348d04ffd195cf4d else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 358 then (if j < 344 then (if j < 325 then (if j = 258 then 0x80001825cf8998182e775b23265e2897e45 else 0) else (if j = 325 then 0x80001691fd8ca336da446ce266b25589202 else 0)) else (if j < 348 then (if j = 344 then 0x800015d23651a60a9e096b9f471262a8597 else 0) else (if j = 348 then 0x800015c65738eeb986095ea0f7668992dcb else 0))) else (if j < 391 then (if j < 371 then (if j = 358 then 0x800018867d6bd6bae98e846207ddc99c59e else 0) else (if j = 371 then 0x800017da817ce173ae9675a586223c7e616 else 0)) else (if j < 398 then (if j = 391 then 0x803ff8ad6a9535e4b98c42279da0d7be148 else 0) else (if j < 404 then (if j = 398 then 0x803ffb8a0c90dacbe42a5d1247c30f75694 else 0) else (if j = 404 then 0x803916fe19564ddffdf34c5d95b618d8211 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 203 orth unbiased (203 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 203 orth unbiased (203 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 203 orth unbiased (203 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 203 orth unbiased (203 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 203 orth unbiased (203 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 203 orth unbiased (203 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 203 orth unbiased (203 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 203 orth unbiased (203 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 203 orth unbiased (203 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 203 orth unbiased (203 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 203 orth unbiased (203 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 203 orth unbiased (203 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 13 (fun d => checkPair 203 orth unbiased (203 + (192 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 203 pass both released edge tests. -/
theorem checked : Rows 203 204 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 13)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row203

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
