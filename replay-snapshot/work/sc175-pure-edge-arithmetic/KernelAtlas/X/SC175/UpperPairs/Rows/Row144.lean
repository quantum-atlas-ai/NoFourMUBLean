import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row144
private def orth (j : Nat) : Nat := (if j < 265 then (if j < 182 then (if j < 168 then (if j < 158 then (if j = 151 then 0x20f5d30ff04951ae75715439a4f545ffc95 else 0) else (if j = 158 then 0xb2e34d3dc35bec3116a33fff397b36bceb else 0)) else (if j < 178 then (if j = 168 then 0x81fff4f8ebced24dedfd5b96ee3d47d70f1 else 0) else (if j < 180 then (if j = 178 then 0x773f2ffcad58d48e1125e0df1580c5f2c9c else 0) else (if j = 180 then 0x7cbda50c71d313dd86615e4dddf500ffd2e else 0)))) else (if j < 224 then (if j < 203 then (if j = 182 then 0x7b7ff484f3ce4f4d8a5d6e921d8145ed4cc else 0) else (if j = 203 then 0x9680130bb88d93a4dadf66ba24895936b6f else 0)) else (if j < 236 then (if j = 224 then 0x7f7ff508b3c2104e027f4d8d5ed947ea14f else 0) else (if j < 259 then (if j = 236 then 0x82ffff58d057594d790be05825fce0f78c0 else 0) else (if j = 259 then 0xe6ce463cd397ff4552220bd13637a7e961 else 0))))) else (if j < 297 then (if j < 268 then (if j < 267 then (if j = 265 then 0x6e0014d3bb5f53539b793ffb63715761394 else 0) else (if j = 267 then 0x687fffb878680f0e0d87ec9eb3ed31ef07b else 0)) else (if j < 271 then (if j = 268 then 0xe34f163ff56ceaf259b66bd734974fa460 else 0) else (if j < 275 then (if j = 271 then 0x2cf454138b4a52bed567533ff40950ccd31 else 0) else (if j = 275 then 0x1176742fcf367d13cd8833fff3f79368500 else 0)))) else (if j < 354 then (if j < 321 then (if j = 297 then 0x193692f7db4d113f2d565e3ff2d11ee8915 else 0) else (if j = 321 then 0x73bddf6ca35dd52da94fdf18454110ffca0 else 0)) else (if j < 359 then (if j = 354 then 0x6fbfff40e5678e8d3978d925756cf0da492 else 0) else (if j < 395 then (if j = 359 then 0x2df534a3f04fd30d19324d7315a121ffd11 else 0) else (if j = 395 then 0x74d347db463ec3896e3439c35bf07c4dd else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 374 then (if j < 354 then (if j < 353 then (if j = 327 then 0x803b2af9646e7ff2c17573562793af8b111 else 0) else (if j = 353 then 0x80001736b2935e9621c3746587f24d60e0b else 0)) else (if j < 373 then (if j = 354 then 0x80001589b88ea67612c17960b7c67f6adf6 else 0) else (if j = 373 then 0x800018af436e1c47a92b90ae85e6804fd9f else 0))) else (if j < 404 then (if j < 397 then (if j = 374 then 0x80001c3d5c95d51819e7b35e2751ea6f1d6 else 0) else (if j = 397 then 0x803ff6725f8018ec356a7f604c19ef78529 else 0)) else (if j < 405 then (if j = 404 then 0x803ff4c1be7e575a0f21c063b425d1911a6 else 0) else (if j = 405 then 0x803ff8acc5d0cf162353722fa70edb748ce else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 144 orth unbiased (144 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 144 orth unbiased (144 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 144 orth unbiased (144 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 144 orth unbiased (144 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 144 orth unbiased (144 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 144 orth unbiased (144 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 144 orth unbiased (144 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 144 orth unbiased (144 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 144 orth unbiased (144 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 144 orth unbiased (144 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 144 orth unbiased (144 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 144 orth unbiased (144 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 144 orth unbiased (144 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 144 orth unbiased (144 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 144 orth unbiased (144 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 144 orth unbiased (144 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 8 (fun d => checkPair 144 orth unbiased (144 + (256 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 144 pass both released edge tests. -/
theorem checked : Rows 144 145 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 8)] (by decide +kernel)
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
end Row144

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
