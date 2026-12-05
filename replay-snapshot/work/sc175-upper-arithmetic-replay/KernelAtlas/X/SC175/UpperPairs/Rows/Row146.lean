import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row146
private def orth (j : Nat) : Nat := (if j < 272 then (if j < 215 then (if j < 161 then (if j < 159 then (if j = 156 then 0x27f3ccc9583d3f25e118ffd025bb2341d68 else 0) else (if j = 159 then 0x71fff50f9d3438b5cd525cb525ffb21e991 else 0)) else (if j < 205 then (if j = 161 then 0x23bceeb8f934fff40d84ef50837be95591e else 0) else (if j < 209 then (if j = 205 then 0x767ff4afcb33bbf5253476b8658ba10f95e else 0) else (if j = 209 then 0x2975ad351f3ebfe59d36ffd435d75433d26 else 0)))) else (if j < 254 then (if j < 218 then (if j = 215 then 0x847ff4ed3355391437a15d97438f9a4bf6a else 0) else (if j < 248 then (if j = 218 then 0x817ff32bcb45fb554d4c5cbbe46bb738d1d else 0) else (if j = 248 then 0x82fff545501f7945c7dc9093f3f6fc377a8 else 0))) else (if j < 264 then (if j = 254 then 0x146dfc9d4cffcc5760f1d90e2d1a3054cf1 else 0) else (if j < 269 then (if j = 264 then 0x9d801d55dc5a03ee09a8f099a500c0f64cc else 0) else (if j = 269 then 0x80011d0df35cc93de54affd41658ebd30f3 else 0))))) else (if j < 308 then (if j < 282 then (if j < 278 then (if j = 272 then 0x82fff24bd13fbb66f52d31be5457f24a525 else 0) else (if j = 278 then 0x787ff3f52d343bd52ffe71d3d3cf9d2f3b0 else 0)) else (if j < 283 then (if j = 282 then 0x19f71dd94c2ffff690dbed501587c325192 else 0) else (if j < 307 then (if j = 283 then 0x7739211b87ffce586d3446b61dd9d23e543 else 0) else (if j = 307 then 0x84bff4b12e4c3c2417af67d1d40f504bbc3 else 0)))) else (if j < 352 then (if j < 314 then (if j = 308 then 0x76bff47fd62a396744fc4ff6c57fe3121cc else 0) else (if j < 335 then (if j = 314 then 0x7ffff45b95347ab6ad2f4fbb35af8235d4b else 0) else (if j = 335 then 0x2d783da8f045bff51d49fb1093cb7c51557 else 0))) else (if j < 355 then (if j = 352 then 0x1d6e5d293ff60476b9aaffcdae254643d49 else 0) else (if j < 387 then (if j = 355 then 0x19f23d996b2d3fc5851effcfd697542fd4b else 0) else (if j = 387 then 0x28fbbeb8c841bfe5293bef54834bff42521 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 402 then (if j < 377 then (if j = 308 then 0x800019613794dcfad998789d4931be8961b else 0) else (if j < 397 then (if j = 377 then 0x8000169aaa9f16f83db66326e9cdcb70e04 else 0) else (if j = 397 then 0x800015e63aa0de4bccf357634a72097edcf else 0))) else (if j < 403 then (if j = 402 then 0x800016eaec8c8e79d9cb7ce439e24d521bd else 0) else (if j < 405 then (if j = 403 then 0x803ffa032eadc3c5cded5f2f57ba8d64982 else 0) else (if j = 405 then 0x8039b7f1c1a3c2b62bff23ab672e72622f8 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 146 orth unbiased (146 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 146 orth unbiased (146 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 146 orth unbiased (146 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 146 orth unbiased (146 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 146 orth unbiased (146 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 146 orth unbiased (146 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 146 orth unbiased (146 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 146 orth unbiased (146 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 146 orth unbiased (146 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 146 orth unbiased (146 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 146 orth unbiased (146 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 146 orth unbiased (146 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 146 orth unbiased (146 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 146 orth unbiased (146 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 146 orth unbiased (146 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 146 orth unbiased (146 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 6 (fun d => checkPair 146 orth unbiased (146 + (256 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 146 pass both released edge tests. -/
theorem checked : Rows 146 147 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 6)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window256
end Row146

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
