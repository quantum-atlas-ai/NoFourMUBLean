import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row278
private def orth (j : Nat) : Nat := (if j < 346 then (if j < 320 then (if j < 300 then (if j = 285 then 0x793ff3877e5191962fb75838f51d5a36f96 else 0) else (if j = 300 then 0x79bff41fd75c8f33abd4493699797115350 else 0)) else (if j < 334 then (if j = 320 then 0x78ff444ba243d14627a043f7c4757f367ff else 0) else (if j < 343 then (if j = 334 then 0x2475a3f5a6cc10f47fff5e8f6f994f47b3e else 0) else (if j = 343 then 0x337ffad87e194c6442bffc7ff31394057c else 0)))) else (if j < 360 then (if j < 347 then (if j = 346 then 0x2173ce556fd25de5e05bea4c9ffd59538e8 else 0) else (if j = 347 then 0x23b7e43d7dd95123fbff46cf8ea5634a7b7 else 0)) else (if j < 378 then (if j = 360 then 0x36b9d51916d65563dbff44578ea906467ad else 0) else (if j < 399 then (if j = 378 then 0x3639d53d52ccd413b3ff38d28fa53961f4d else 0) else (if j = 399 then 0x82fff4f7c749d0d42fbd3c79e7654f2fb8b else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 391 then (if j < 376 then (if j < 360 then (if j = 327 then 0x803ffc369e9cae23d00c50b270270e75ea9 else 0) else (if j = 360 then 0x800018757267aac8f1eb771f956283955fc else 0)) else (if j < 378 then (if j = 376 then 0x80001909508a268bc4ed799a75d653a760d else 0) else (if j = 378 then 0x80001a7e5c7621c7114d8522853a5588202 else 0))) else (if j < 402 then (if j < 399 then (if j = 391 then 0x800016a1b049f6972e4e53d638a66f9725a else 0) else (if j = 399 then 0x80001a41c662631809ed78dcb5ae509ea1e else 0)) else (if j < 406 then (if j = 402 then 0x800014aad6a2820a1ecf8ba5d8799b67220 else 0) else (if j = 406 then 0x803a7ee9c48b867a1967ffdd83c9f247229 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 278 orth unbiased (278 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 278 orth unbiased (278 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 278 orth unbiased (278 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 278 orth unbiased (278 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 278 orth unbiased (278 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 278 orth unbiased (278 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 278 orth unbiased (278 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 278 orth unbiased (278 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 2 (fun d => checkPair 278 orth unbiased (278 + (128 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 278 pass both released edge tests. -/
theorem checked : Rows 278 279 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 2)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
  · exact window128
end Row278

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
