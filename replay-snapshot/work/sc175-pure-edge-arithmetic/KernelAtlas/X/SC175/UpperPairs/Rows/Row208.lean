import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row208
private def orth (j : Nat) : Nat := (if j < 271 then (if j < 265 then (if j < 236 then (if j = 224 then 0x72bff44139c9cd3f75e14e100edd90e14fd else 0) else (if j < 259 then (if j = 236 then 0x897f8fc11b4b553ee4bde41495c08fffd2a else 0) else (if j = 259 then 0x10ef857f5a4d3ff2ad6937fb520b7a7a189 else 0))) else (if j < 267 then (if j = 265 then 0x7b4015b7537e1840b7972dbde4e54851ba5 else 0) else (if j < 268 then (if j = 267 then 0x713faffcf25eca5f2126ea5d33d8cef58eb else 0) else (if j = 268 then 0x1b71b277356f105ffd6e5e3cc3a9abdd0b3 else 0)))) else (if j < 321 then (if j < 275 then (if j = 271 then 0x3231f4ab055ed31fb9374e7ff4256bbe95b else 0) else (if j < 297 then (if j = 275 then 0xf3ab603564d3bd221b1497ff23fa46311d else 0) else (if j = 297 then 0x2732e3ff1f6491bfdd3d57fff35d56c8953 else 0))) else (if j < 353 then (if j = 321 then 0x79bcbf68f85712ae610fde15d540dbffd02 else 0) else (if j < 359 then (if j = 353 then 0x7e7ffef9105ad27f00e0e7593448ccecd40 else 0) else (if j = 359 then 0x1eb824afaf59903fe8c33e7914f128ffd12 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 374 then (if j < 354 then (if j < 327 then (if j = 305 then 0x80001ae29c6ce2f6b51dab9706127ca614a else 0) else (if j = 327 then 0x803d3b0599703ff1c975734ef76bed9811d else 0)) else (if j < 373 then (if j = 354 then 0x800015e5768f67762ad480d657aaaf86de4 else 0) else (if j = 373 then 0x8000184ee66ade97e17a8ea3b63a3c721fa else 0))) else (if j < 403 then (if j < 397 then (if j = 374 then 0x80001c315590531925e5a815a80dbd939f9 else 0) else (if j = 397 then 0x803ff6a6c685172ac15c88950b89c5a0966 else 0)) else (if j < 404 then (if j = 403 then 0x802f99b34eb11480063983dac622926fe6d else 0) else (if j < 405 then (if j = 404 then 0x803ff43dcc7e1b193330c71a3481eaa619e else 0) else (if j = 405 then 0x803ff714f7ce10e69b586bab076eb093cc8 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 208 orth unbiased (208 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 208 orth unbiased (208 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 208 orth unbiased (208 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 208 orth unbiased (208 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 208 orth unbiased (208 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 208 orth unbiased (208 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 208 orth unbiased (208 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 208 orth unbiased (208 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 208 orth unbiased (208 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 208 orth unbiased (208 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 208 orth unbiased (208 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 208 orth unbiased (208 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 8 (fun d => checkPair 208 orth unbiased (208 + (192 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 208 pass both released edge tests. -/
theorem checked : Rows 208 209 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 8)] (by decide +kernel)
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
end Row208

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
