import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row307
private def orth (j : Nat) : Nat := (if j < 347 then (if j < 343 then (if j < 334 then (if j = 320 then 0x72ba94276f3a96076b64483644bd673a3ff else 0) else (if j = 334 then 0x2133e31156d4541557ff5c50af61583af6a else 0)) else (if j < 346 then (if j = 343 then 0xb330f3539e5d9c6f809fb8b8ffd392a579 else 0) else (if j = 346 then 0x23706e2141d4a006a83ceace0ffd693f50f else 0))) else (if j < 378 then (if j < 360 then (if j = 347 then 0x1e36433134e39384efff42913eb15f3cfe5 else 0) else (if j = 360 then 0x2e78b438dbe3d5e4afff42175f20f9403c2 else 0)) else (if j < 399 then (if j = 378 then 0x2c7924ad09db957423ff36920fc9365877c else 0) else (if j = 399 then 0x7cbff41bd62dd355c3c9397ba649272c3f8 else 0))))
private def unbiased (j : Nat) : Nat := (if j < 391 then (if j < 362 then (if j < 346 then (if j = 327 then 0x803f7b5eba952d2520014e740156fa64aa7 else 0) else (if j = 346 then 0x80001861d78d55c71eb86f281589ef726aa else 0)) else (if j < 378 then (if j = 362 then 0x800014ee804c6d9856266be575da6d7224e else 0) else (if j = 378 then 0x80001a9a7872a066c5609e2636160a63e05 else 0))) else (if j < 394 then (if j < 392 then (if j = 391 then 0x800016e9b060aea71a626318f8965c8ba37 else 0) else (if j = 392 then 0x803ffba12b5ca43991d267b15751715b69b else 0)) else (if j < 402 then (if j = 394 then 0x803ffa96c7aa12390c8659d9a6caa15c73c else 0) else (if j < 406 then (if j = 402 then 0x800015ced4aa81587eda96e719b94047e67 else 0) else (if j = 406 then 0x803f2f917e820b0a9541ffe143fde42b65d else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 307 orth unbiased (307 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 307 orth unbiased (307 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 307 orth unbiased (307 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 307 orth unbiased (307 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 307 orth unbiased (307 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 307 orth unbiased (307 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 5 (fun d => checkPair 307 orth unbiased (307 + (96 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 307 pass both released edge tests. -/
theorem checked : Rows 307 308 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 5)] (by decide +kernel)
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
end Row307

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
