import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row197

private def orth (j : Nat) : Nat := (if j < 191 then (if j < 109 then (if j < 43 then (if j < 25 then (if j < 16 then (if j = 14 then 0x81fd8648e4ffd37d1d0d525cfddcefe0900 else 0) else (if j = 16 then 0xfb9a5b7f82c111f9cf234bfd504d0ffd22 else 0)) else (if j < 35 then (if j = 25 then 0x968018eb793cf6c2c93b52fa8567b726962 else 0) else (if j = 35 then 0x182a94d3683e56541bff33f8c409757934b else 0))) else (if j < 77 then (if j < 58 then (if j = 43 then 0x136173bf31e143fa89a33bff5303cfa5c2 else 0) else (if j = 58 then 0x877b05ed20ffd1cc95256c1f9c8908ddcb7 else 0)) else (if j < 97 then (if j = 77 then 0x8abffd20af4d9e9df56ced90d53559dad2d else 0) else (if j = 97 then 0x73fffc993f4825bd48cec54eb798d5e9d9e else 0)))) else (if j < 163 then (if j < 150 then (if j < 149 then (if j = 109 then 0x21f2967b7229d67f052146bff55cc0cd99a else 0) else (if j = 149 then 0x16a9756b3a17da55a7ff33f0d3c18cadef0 else 0)) else (if j < 155 then (if j = 150 then 0x6f40191b5e2c37b4551c307de5c7432f1f0 else 0) else (if j = 155 then 0x87fffd710b40216d4531dc10c724f8de549 else 0))) else (if j < 177 then (if j < 169 then (if j = 163 then 0x700017235b40b5645d6e3b79159f4151195 else 0) else (if j = 169 then 0x7cb9c600e1ffd42ce5245d9c6cfce7e98f7 else 0)) else (if j < 190 then (if j = 177 then 0x867ffc514146219d5924df90d6592dc559c else 0) else (if j = 190 then 0xbf79657d70ed7ef9cf42efff64883f455f else 0))))) else (if j < 290 then (if j < 235 then (if j < 210 then (if j < 204 then (if j = 191 then 0x8d7ffdbc8b3d67ada52eee84066568f3539 else 0) else (if j = 204 then 0x85ffa620eaffce3d1d6458582d9510f6ccd else 0)) else (if j < 231 then (if j = 210 then 0xb6ec54f7d2998d3fbff33f1c4a115883b9 else 0) else (if j = 231 then 0x867bd568c8ffd06d45885a558db8fff94ed else 0))) else (if j < 287 then (if j < 245 then (if j = 235 then 0x837af6d54effd4cc2ca763e94c5d10bc4c4 else 0) else (if j = 245 then 0x7780c86f833b78d239593ffff4d3753b56c else 0)) else (if j < 289 then (if j = 287 then 0x80c019177c1cf15541683d7c170f15329a8 else 0) else (if j = 289 then 0x2ab4c5e7bf44130d712b4e3235b8faffd3e else 0)))) else (if j < 344 then (if j < 325 then (if j < 299 then (if j = 290 then 0x1ab24423654695d477ff39f98399916e352 else 0) else (if j = 299 then 0x20f2762fc22b193d9d0c45b3d678b2ffd5e else 0)) else (if j < 336 then (if j = 325 then 0x133b157fe22e90ffe8fc4abff44470fa96c else 0) else (if j = 336 then 0x8f0049a38321f4e37d60493ff6036122175 else 0))) else (if j < 371 then (if j < 358 then (if j = 344 then 0xc3523fba245d76353ff39fcb42d085f3be else 0) else (if j = 358 then 0x7e7edd94c24524fd3d27d388d7192fffd30 else 0)) else (if j < 384 then (if j = 371 then 0x2b7696135a40538ef92c4b3ff4a935c8d53 else 0) else (if j = 384 then 0x7b7c66f10affd4cd00b14aa60d590cc5cfd else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 392 then (if j < 333 then (if j = 180 then 0x8000142ab183174b89e3429f0c055d78ac6 else 0) else (if j < 375 then (if j = 333 then 0x80001bad09a314e80e2e9158e9818183a3f else 0) else (if j = 375 then 0x80001705bd7169e7ee2480209825be6c67e else 0))) else (if j < 394 then (if j = 392 then 0x80397c40014968c767665466586e881b33a else 0) else (if j < 398 then (if j = 394 then 0x8000173f0b99973619c65f2a9931d057263 else 0) else (if j = 398 then 0x803bd85a058b71da6801a61b98d53286a2d else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 197 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 197 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 197 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 197 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 197 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 197 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 197 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 197 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 197 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 197 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 197 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 197 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 197 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 197 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 197 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 197 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 197 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 197 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 197 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 197 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 197 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 197 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 197 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 197 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 197 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 197 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 197. -/
theorem checked : Rows 197 198 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row197

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
