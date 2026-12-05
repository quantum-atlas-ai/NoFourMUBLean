import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row180
private def orth (j : Nat) : Nat := (if j < 266 then (if j < 237 then (if j < 208 then (if j = 191 then 0x81bffd9174e9d90444dffad1fcdd474e93e else 0) else (if j < 229 then (if j = 208 then 0x8fbf45f8dde4934ffce13f8ecda107ee9ed else 0) else (if j = 229 then 0x39ba961507f214d3279547159ffcac5c76f else 0))) else (if j < 245 then (if j = 237 then 0x5b801643a8429cb3133036f569a1224e30f else 0) else (if j < 251 then (if j = 245 then 0x313e09e5782973426f9b53909263b656fff else 0) else (if j = 251 then 0x3efe16fcabffd6a2778f375c3e3881567f8 else 0)))) else (if j < 302 then (if j < 279 then (if j = 266 then 0x70c01513b92ed815736b34bab6411c4e3a0 else 0) else (if j < 287 then (if j = 279 then 0x8d7ffc9cf8d526541522d1166f8cf878c98 else 0) else (if j = 287 then 0x23b797dd7528b943a7752e57a55b6145fff else 0))) else (if j < 339 then (if j < 336 then (if j = 302 then 0x2cba64e947f811b387a44b0efffcfc55f93 else 0) else (if j = 336 then 0x16fa07f17910ba53bbb6420f4493dd413ff else 0)) else (if j < 388 then (if j = 339 then 0x2c7b75dd0dffd082fbb7310fbf2125557fe else 0) else (if j = 388 then 0x720016d7b22a1a53c35c2bbb67d0f658751 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 385 then (if j < 251 then (if j = 197 then 0x80001429f0c055d78ac642ab183174b89e3 else 0) else (if j < 333 then (if j = 251 then 0x800018996c64aa7931ea71dfe7925aa017d else 0) else (if j = 333 then 0x80001af5cb9c15b8c57c8962a941959856b else 0))) else (if j < 394 then (if j < 393 then (if j = 385 then 0x800010babcbf869967556e9a38521e9561c else 0) else (if j = 393 then 0x803ffe253806f6f835a9b3de6a053dd6833 else 0)) else (if j < 405 then (if j = 394 then 0x8000171ad7659cf951a95be4a73a33975e9 else 0) else (if j = 405 then 0x803b852f938658231ac263bff8d1168a4ff else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 180 orth unbiased (180 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 180 orth unbiased (180 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 180 orth unbiased (180 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 180 orth unbiased (180 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 180 orth unbiased (180 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 180 orth unbiased (180 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 180 orth unbiased (180 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 180 orth unbiased (180 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 180 orth unbiased (180 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 180 orth unbiased (180 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 180 orth unbiased (180 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 180 orth unbiased (180 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 180 orth unbiased (180 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 180 orth unbiased (180 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 4 (fun d => checkPair 180 orth unbiased (180 + (224 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 180 pass both released edge tests. -/
theorem checked : Rows 180 181 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 4)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row180

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
