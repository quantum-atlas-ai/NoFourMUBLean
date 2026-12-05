import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row395

private def orth (j : Nat) : Nat := (if j < 169 then (if j < 84 then (if j < 25 then (if j < 16 then (if j = 14 then 0x960013c5964cfb72b3e57350d26be64f36b else 0) else (if j = 16 then 0x3b2ef71c34c488f88c7ffc9049179f8cf1 else 0)) else (if j < 43 then (if j = 25 then 0x9d826f515a47792494ffdbce84cfff47d58 else 0) else (if j < 58 then (if j = 43 then 0x22d7ee245530c6de079ffcd84ad0aea14c else 0) else (if j = 58 then 0x99c012519c48fc53b3fd6e4b13d3f43cfbb else 0)))) else (if j < 144 then (if j < 99 then (if j = 84 then 0x69001ea12bf9cc849d58f8c9de69a7560e7 else 0) else (if j < 109 then (if j = 99 then 0xf4f95203684fbfe68d393b3f437bff550ef else 0) else (if j = 109 then 0x71cf45fe404e8f4079f94546493bed944 else 0))) else (if j < 150 then (if j = 144 then 0xfff4d3439c35bf07c4dd347db463ec3896e else 0) else (if j < 163 then (if j = 150 then 0x7e401e657d44bea4fcafffca35739046558 else 0) else (if j = 163 then 0x87c01e51504f7cd41d0bf250049b9b5651e else 0))))) else (if j < 287 then (if j < 229 then (if j < 190 then (if j = 169 then 0x9042c45590397903a3ff8b943207bd46739 else 0) else (if j < 204 then (if j = 190 then 0xaed1dfa194c4a2ecce3ffcca5ed1fe88fb else 0) else (if j = 204 then 0x8e401371b1457ab40fb0770b843ba84a78d else 0))) else (if j < 235 then (if j = 229 then 0x77001e696de5cd24a967db4a3fb9874b94d else 0) else (if j < 245 then (if j = 235 then 0xaec4c2f97d69f91313ca55d0f3afff47793 else 0) else (if j = 245 then 0x83801f718b3fba13e501e489b517e951d5d else 0)))) else (if j < 333 then (if j < 289 then (if j = 287 then 0x94c01e859338bd146101f90a665b9c47528 else 0) else (if j < 302 then (if j = 289 then 0xe70cf01e654c47e8d1eee54334148ffcee else 0) else (if j = 302 then 0x89801df9a3f14f6568c9c946bf2a1f50944 else 0))) else (if j < 336 then (if j = 333 then 0x76441d455a473e64ad27ffd0352b395a113 else 0) else (if j < 384 then (if j = 336 then 0x97001f759f2eba749cfce648c61bea43d5d else 0) else (if j = 384 then 0xaf82d3d16867b97253db58161267ff4e36f else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 371 then (if j < 251 then (if j < 229 then (if j < 84 then (if j = 16 then 0x800016e5fd8ca1e706396894f94a606dea6 else 0) else (if j = 84 then 0x800018a1fd72a6174dde6a16d7a64e88693 else 0)) else (if j < 231 then (if j = 229 then 0x800016c1e68925b8e1b26857e7066c8d67f else 0) else (if j = 231 then 0x800016d260ab153a75506e998a95e985a0b else 0))) else (if j < 299 then (if j < 287 then (if j = 251 then 0x80001775b8686a384a16631b772e688726f else 0) else (if j = 287 then 0x800017a5f06e579a0e726595383e0a94eab else 0)) else (if j < 325 then (if j = 299 then 0x80001819477f6c7919a86a5209228e6deaa else 0) else (if j = 325 then 0x80001549d19ee7774a196393c98286696ac else 0)))) else (if j < 394 then (if j < 376 then (if j < 375 then (if j = 371 then 0x8000160a789521e45e7d61e058d6356ae5f else 0) else (if j = 375 then 0x800019456d76ecf685f8865d992e0b79dd0 else 0)) else (if j < 393 then (if j = 376 then 0x803ff9cda77757cd79316528f632c15ce1d else 0) else (if j = 393 then 0x803ff9919d7cee54561197873afe5d4fed4 else 0))) else (if j < 402 then (if j < 397 then (if j = 394 then 0x803ff4e33db5904b50dc850bccc0f7c4df5 else 0) else (if j = 397 then 0x803de59e6974d55ffd095714657a1ceb238 else 0)) else (if j < 403 then (if j = 402 then 0x803ff48a2744edeb75e94f4dca1b7a38705 else 0) else (if j = 403 then 0x80001566d49663b4b6133757a8aad49c23c else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 395 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 395 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 395 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 395 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 395 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 395 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 395 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 395 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 395 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 395 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 395 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 395 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 395 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 395 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 395 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 395 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 395 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 395 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 395 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 395 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 395 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 395 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 395 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 395 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 395 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 395 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 395. -/
theorem checked : Rows 395 396 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row395

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
