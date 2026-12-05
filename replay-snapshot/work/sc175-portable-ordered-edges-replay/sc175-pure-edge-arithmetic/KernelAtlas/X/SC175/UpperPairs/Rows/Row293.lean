import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row293
private def orth (j : Nat) : Nat := (if j < 352 then (if j < 314 then (if j < 311 then (if j = 308 then 0xc5f77553cc4e57ad7cce4932157107ffd59 else 0) else (if j = 311 then 0xe4bfb843d228fd43f4aa223ff467b63bdbb else 0)) else (if j < 335 then (if j = 314 then 0xe17a63ffe74d11afb8de307ff46142f710a else 0) else (if j = 335 then 0x793ffdacf75bdd4e5cc3e613d49905e117c else 0))) else (if j < 361 then (if j < 355 then (if j = 352 then 0xbcc7a4574445d7a463ff40f822619e86f2a else 0) else (if j = 355 then 0x76bd0ee4a04c217dc0f0e04ae6352cffd19 else 0)) else (if j < 380 then (if j = 361 then 0x868194a77a6755d18fff32fef4c9184cfc9 else 0) else (if j = 380 then 0xe1f6179f8b4eb9a2811a48fff39ba83896f else 0))))
private def unbiased (j : Nat) : Nat := (if j < 386 then (if j < 377 then (if j = 314 then 0x80001925fa799966aa9891da28619a6deae else 0) else (if j = 377 then 0x8000162ad7969b8671f16b26f8a1d35d676 else 0)) else (if j < 396 then (if j = 386 then 0x803ff61c29acaed85e986865a5dab417f7c else 0) else (if j < 401 then (if j = 396 then 0x800019de3688dc16e9b58ca006b6126c65e else 0) else (if j = 401 then 0x803ede2001a1a256be1df82614e1433f248 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 293 orth unbiased (293 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 293 orth unbiased (293 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 293 orth unbiased (293 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 293 orth unbiased (293 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 293 orth unbiased (293 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 293 orth unbiased (293 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 293 orth unbiased (293 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 3 (fun d => checkPair 293 orth unbiased (293 + (112 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 293 pass both released edge tests. -/
theorem checked : Rows 293 294 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 3)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact window0
  · exact window16
  · exact window32
  · exact window48
  · exact window64
  · exact window80
  · exact window96
  · exact window112
end Row293

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
