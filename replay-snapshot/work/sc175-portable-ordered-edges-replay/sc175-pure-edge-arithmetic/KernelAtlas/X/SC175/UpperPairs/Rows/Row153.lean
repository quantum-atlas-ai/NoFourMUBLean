import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row153
private def orth (j : Nat) : Nat := (if j < 264 then (if j < 209 then (if j < 174 then (if j < 161 then (if j = 156 then 0x6b3fffb568df97c6182af84abea12d3d5aa else 0) else (if j = 161 then 0x777e0ec12ec8de35d8a6d90beffcf366554 else 0)) else (if j < 181 then (if j = 174 then 0xb88011c14c4fbf4477f52351b8d38a37fbb else 0) else (if j < 196 then (if j = 181 then 0x7f7ff53a6ecf522d1c9e6013ffecefe48c5 else 0) else (if j = 196 then 0xf2731407ab35d4c4cbff48bec54cde3dbcc else 0)))) else (if j < 221 then (if j < 215 then (if j = 209 then 0x753ffe3918d9de160092f2502e55393e16f else 0) else (if j = 215 then 0xd4b7c44932d215c46bff4a100f59205b775 else 0)) else (if j < 248 then (if j = 221 then 0x84fff5858fd3d67ea4b163cf0df0c1dd1d1 else 0) else (if j < 256 then (if j = 248 then 0xc93ab2b567e090758fff578dbe496f393e2 else 0) else (if j = 256 then 0x78bff49a10d811fe7cab690d5f14e2e3d51 else 0))))) else (if j < 284 then (if j < 278 then (if j < 269 then (if j = 264 then 0xdcf7e21bab5b12150fff6174b6bd7a077e9 else 0) else (if j = 269 then 0xf872e38be1531402cbff49f82851350dbd8 else 0)) else (if j < 280 then (if j = 278 then 0xcf3ae3154ce3d4c47ff556526dcd163e7ff else 0) else (if j < 282 then (if j = 280 then 0xdc3c52379849106717ed55bc133d76297ff else 0) else (if j = 282 then 0x7a7ffee152d1935700bad64efd44f14be46 else 0)))) else (if j < 335 then (if j < 307 then (if j = 284 then 0xad0015211e537b52ebdf2297d5a7684efee else 0) else (if j = 307 then 0xd3b8a33560e69443dbff480dce5140507ee else 0)) else (if j < 341 then (if j = 335 then 0x74ff8fed17df1d05604bed4b5ffcd652179 else 0) else (if j < 380 then (if j = 341 then 0x863ff5399edd98ae687a4bd43d88c1f8989 else 0) else (if j = 380 then 0x94c012dd7c50f874d7ce3bce58578c4df55 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 391 then (if j < 377 then (if j = 355 then 0x8000180669379dba8a3a6626156e058da72 else 0) else (if j = 377 then 0x8000157aa3799f48560f70a485464383a55 else 0)) else (if j < 402 then (if j = 391 then 0x8000194e5c4baca4ca2996a408019265a3e else 0) else (if j < 406 then (if j = 402 then 0x800012a26ea2097c1ac47098884e478da25 else 0) else (if j = 406 then 0x803ff91e32b1406ea9126872c5a9b957ab3 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 153 orth unbiased (153 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 153 orth unbiased (153 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 153 orth unbiased (153 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 153 orth unbiased (153 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 153 orth unbiased (153 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 153 orth unbiased (153 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 153 orth unbiased (153 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 153 orth unbiased (153 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 153 orth unbiased (153 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 153 orth unbiased (153 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 153 orth unbiased (153 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 153 orth unbiased (153 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 153 orth unbiased (153 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 153 orth unbiased (153 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 153 orth unbiased (153 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 15 (fun d => checkPair 153 orth unbiased (153 + (240 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 153 pass both released edge tests. -/
theorem checked : Rows 153 154 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 15)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row153

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
