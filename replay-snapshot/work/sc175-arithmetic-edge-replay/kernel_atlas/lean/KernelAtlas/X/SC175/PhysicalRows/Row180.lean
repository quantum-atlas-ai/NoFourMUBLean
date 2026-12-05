import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row180

private def orth (j : Nat) : Nat := (if j < 160 then (if j < 84 then (if j < 67 then (if j < 25 then (if j < 2 then (if j = 0 then 0x2cfa056922ffd163cb7c47d49e80e14bbe9 else 0) else (if j = 2 then 0x4e8285bbff311873577323f8a9253644f55 else 0)) else (if j < 31 then (if j = 25 then 0x2638c9d54e0c390463655913f1d7ea3ffff else 0) else (if j = 31 then 0x837ce4e1a4db0dbfc4eb5e4bbffd12e1d33 else 0))) else (if j < 77 then (if j < 76 then (if j = 67 then 0x5040148be0431604db5c34f857f5743bf48 else 0) else (if j = 76 then 0x897b05f64559ba5cc8014b10977704ddd73 else 0)) else (if j < 78 then (if j = 77 then 0x803ffcf11fe3a37454cbea93bf754c5b486 else 0) else (if j = 78 then 0x7f7ff56582e789efdcf14b8a4f8140e896d else 0)))) else (if j < 144 then (if j < 128 then (if j < 99 then (if j = 84 then 0x3c3ff6ecc3fbd48233c025972fccb665bba else 0) else (if j = 99 then 0x7c7e25ed10d78f2ffd265fc74efd2dcf9e3 else 0)) else (if j < 136 then (if j = 128 then 0x3db9e6d90af714436f4536d88ca11358bff else 0) else (if j = 136 then 0x833e25bd46e50f5ffcc3434d8f810ce858e else 0))) else (if j < 150 then (if j < 147 then (if j = 144 then 0x83bda5e4dddf500ffd2e50c71d313dd8661 else 0) else (if j = 147 then 0x24b8650d40ffce245787458f3e1957493f6 else 0)) else (if j < 155 then (if j = 150 then 0x267ff87d472ef9b33b7632d873cfb54a3dd else 0) else (if j = 155 then 0x8dfffcd929ddde140d46df56ad50fd67d28 else 0))))) else (if j < 245 then (if j < 191 then (if j < 163 then (if j < 162 then (if j = 160 then 0x54c1352bff2c97c4776b237726e15f417e5 else 0) else (if j = 162 then 0x85bd550553ddd07ffcf062080f64fbd69c9 else 0)) else (if j < 177 then (if j = 163 then 0x4238ca698d34b0c3cf07511b025b30523ff else 0) else (if j = 177 then 0x8bfffe2528e65eb31d03e7d1ceb0ca6b522 else 0))) else (if j < 229 then (if j < 208 then (if j = 191 then 0x81bffd9174e9d90444dffad1fcdd474e93e else 0) else (if j = 208 then 0x8fbf45f8dde4934ffce13f8ecda107ee9ed else 0)) else (if j < 237 then (if j = 229 then 0x39ba961507f214d3279547159ffcac5c76f else 0) else (if j = 237 then 0x5b801643a8429cb3133036f569a1224e30f else 0)))) else (if j < 287 then (if j < 266 then (if j < 251 then (if j = 245 then 0x313e09e5782973426f9b53909263b656fff else 0) else (if j = 251 then 0x3efe16fcabffd6a2778f375c3e3881567f8 else 0)) else (if j < 279 then (if j = 266 then 0x70c01513b92ed815736b34bab6411c4e3a0 else 0) else (if j = 279 then 0x8d7ffc9cf8d526541522d1166f8cf878c98 else 0))) else (if j < 336 then (if j < 302 then (if j = 287 then 0x23b797dd7528b943a7752e57a55b6145fff else 0) else (if j = 302 then 0x2cba64e947f811b387a44b0efffcfc55f93 else 0)) else (if j < 339 then (if j = 336 then 0x16fa07f17910ba53bbb6420f4493dd413ff else 0) else (if j < 388 then (if j = 339 then 0x2c7b75dd0dffd082fbb7310fbf2125557fe else 0) else (if j = 388 then 0x720016d7b22a1a53c35c2bbb67d0f658751 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 333 then (if j < 197 then (if j < 162 then (if j = 112 then 0x80001919fe5a531a4e905e6519c17fb1582 else 0) else (if j = 162 then 0x8000167e678527259a0e6eeaf741ec8a9af else 0)) else (if j < 251 then (if j = 197 then 0x80001429f0c055d78ac642ab183174b89e3 else 0) else (if j = 251 then 0x800018996c64aa7931ea71dfe7925aa017d else 0))) else (if j < 393 then (if j < 385 then (if j = 333 then 0x80001af5cb9c15b8c57c8962a941959856b else 0) else (if j = 385 then 0x800010babcbf869967556e9a38521e9561c else 0)) else (if j < 394 then (if j = 393 then 0x803ffe253806f6f835a9b3de6a053dd6833 else 0) else (if j < 405 then (if j = 394 then 0x8000171ad7659cf951a95be4a73a33975e9 else 0) else (if j = 405 then 0x803b852f938658231ac263bff8d1168a4ff else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 180 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 180 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 180 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 180 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 180 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 180 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 180 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 180 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 180 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 180 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 180 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 180 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 180 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 180 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 180 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 180 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 180 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 180 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 180 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 180 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 180 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 180 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 180 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 180 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 180 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 180 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 180. -/
theorem checked : Rows 180 181 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row180

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
