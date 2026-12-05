import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row224
private def orth (j : Nat) : Nat := (if j < 302 then (if j < 251 then (if j < 237 then (if j = 229 then 0x3077e434f7f395e49faa56d20ffcbb52783 else 0) else (if j < 245 then (if j = 237 then 0x70c01493662e9cf5fb6e487796f4db4b7a0 else 0) else (if j = 245 then 0x13fe0691682b7533d7ff4c4b752bee43fd0 else 0))) else (if j < 279 then (if j < 266 then (if j = 251 then 0x37ba64f8beffd674438d4618be44a0537e1 else 0) else (if j = 266 then 0x850053cf811b5a17f780407ca46cd152bff else 0)) else (if j < 287 then (if j = 279 then 0x897c7d98e7d761c4f8fdda129ffccb67d05 else 0) else (if j = 287 then 0x78347d592b3e2423f12892e82f9728feb else 0)))) else (if j < 339 then (if j < 336 then (if j = 302 then 0x21f832cd2eff52c4f7b7570bbffd0649fbd else 0) else (if j < 337 then (if j = 336 then 0x7724857c1ebaf51bf4408b9793f72e3b1 else 0) else (if j = 337 then 0x887ffeacafed9b94cd04da54dfc8426218e else 0))) else (if j < 388 then (if j < 358 then (if j = 339 then 0x2937a49519ffcff463ab3f4e3ec93954be3 else 0) else (if j = 358 then 0x7bfffdf52fea9445b4f8e552edd4f3435c9 else 0)) else (if j < 394 then (if j = 388 then 0x86c0154b950f9b266f8f37bde5a8a35dfc1 else 0) else (if j = 394 then 0x7d7ffebd33ee5704a0cdea8dded8ce501b5 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 388 then (if j < 348 then (if j = 333 then 0x80001c15bd9293d91572a123388162889a5 else 0) else (if j < 385 then (if j = 348 then 0x803ff8cddb193bf83dc1a50eab928331e54 else 0) else (if j = 385 then 0x8000118ebbb88738eb537a5b982e1b8ca06 else 0))) else (if j < 398 then (if j < 393 then (if j = 388 then 0x800018f23d8be86531869c9b89b5e27d991 else 0) else (if j = 393 then 0x803ffe11650939470d9bcd195a551ac6070 else 0)) else (if j < 405 then (if j = 398 then 0x803ff5d27e4f6dabb50abbdc6b116a4ede2 else 0) else (if j = 405 then 0x803fc30f91755d143af8843ff9e0cd728e2 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 224 orth unbiased (224 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 224 orth unbiased (224 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 224 orth unbiased (224 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 224 orth unbiased (224 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 224 orth unbiased (224 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 224 orth unbiased (224 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 224 orth unbiased (224 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 224 orth unbiased (224 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 224 orth unbiased (224 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 224 orth unbiased (224 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 224 orth unbiased (224 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 8 (fun d => checkPair 224 orth unbiased (224 + (176 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 224 pass both released edge tests. -/
theorem checked : Rows 224 225 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row224

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
