import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row023
private def orth (j : Nat) : Nat := (if j < 232 then (if j < 106 then (if j < 73 then (if j < 48 then (if j < 37 then (if j = 34 then 0xf2343ebdca51119df4aeffcdc66cf0d1d52 else 0) else (if j = 37 then 0xf3b89ffd6b52d2ce508bf4ca15097cd9568 else 0)) else (if j < 50 then (if j = 48 then 0x84001e50fdfb5315e0d7da52ad56295b881 else 0) else (if j = 50 then 0x10b5c2a7ff417ab6311c653e8337b32a55b else 0))) else (if j < 89 then (if j < 87 then (if j = 73 then 0x96ee327f72e3a378d01573a23fbff1b199 else 0) else (if j = 87 then 0x7f001f410f4479848557e515a437d744d1b else 0)) else (if j < 98 then (if j = 89 then 0x84801501255937c443ab7bd982ff3049b63 else 0) else (if j = 98 then 0xb081de94bfebcc758dc3ffd27ec0fd4a105 else 0)))) else (if j < 153 then (if j < 129 then (if j < 121 then (if j = 106 then 0x8a0014e9133f77e51ff1955a92bf1431b79 else 0) else (if j = 121 then 0xee792ffd26558d4efcf2f58d83dda2f08f8 else 0)) else (if j < 138 then (if j = 129 then 0x85801ee0bee811066941e7568da5c5400ce else 0) else (if j = 138 then 0x7d801ee52e4038161d11db13e4d7d132985 else 0))) else (if j < 198 then (if j < 173 then (if j = 153 then 0x620012bd0d6ef8857fa3481485439e2b7fd else 0) else (if j = 173 then 0x89c13e20e64d3dc5b514ffd5a51b5237133 else 0)) else (if j < 216 then (if j = 198 then 0x6240143d0174f8c387b15b1ae2afc943b65 else 0) else (if j = 216 then 0x9d00aefce0fd0af5f542ffd01e3598450c7 else 0))))) else (if j < 317 then (if j < 262 then (if j < 252 then (if j < 244 then (if j = 232 then 0xaaef127fc487a47412647ffb2afff4412b else 0) else (if j = 244 then 0xeaf033b822eb8c815644af8548fff3b541 else 0)) else (if j < 257 then (if j = 252 then 0x2f35a29fccd40017da4571766e0582380f2 else 0) else (if j = 257 then 0x9f401ec0b5f9d134f963f4d35d998a64c74 else 0))) else (if j < 293 then (if j < 285 then (if j = 262 then 0x107583a3e12f7936714b6376444fff18d9b else 0) else (if j = 285 then 0xe8bfffa50f54508e9509e4ce644d9af1914 else 0)) else (if j < 300 then (if j = 293 then 0x4bb225bec327f05fd4760bff3c3ea2f0e8 else 0) else (if j = 300 then 0xf4f53f816d41caafb515ffcf05690dfa4c1 else 0)))) else (if j < 346 then (if j < 334 then (if j < 320 then (if j = 317 then 0x92401eb51ff10c262d24e4d01edda33cd1e else 0) else (if j = 320 then 0xd63ffeec9165114f2543e7ccd4aa2edb4d0 else 0)) else (if j < 343 then (if j = 334 then 0x918014c17d3636f563b4991533af213bb4f else 0) else (if j = 343 then 0x99401e653040bd15d0effa9125037537972 else 0))) else (if j < 360 then (if j < 347 then (if j = 346 then 0x9f408e4cf552fda4992dffd444075a4f126 else 0) else (if j = 347 then 0x818013c9615637f597706f51e51f4b3bfa5 else 0)) else (if j < 362 then (if j = 360 then 0x630012f0df643b04b7f75a975367d729fca else 0) else (if j = 362 then 0x75442f2d2e463645ad20cbd5744bff3cd75 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 372 then (if j < 327 then (if j < 317 then (if j = 87 then 0x800016ae1a8add972a6d7ca4b9658b6de29 else 0) else (if j = 317 then 0x800015f65f926059c16673e526f1fc7f22b else 0)) else (if j < 360 then (if j = 327 then 0x803ffbddf1b61ca341a69cd00b8e56262bc else 0) else (if j = 360 then 0x8000192d977263686a058ee388f59b7c9c2 else 0))) else (if j < 379 then (if j < 376 then (if j = 372 then 0x80001721e133ac087eab672407561e76658 else 0) else (if j = 376 then 0x8000162dd998e738cd946fa2d8f6285d63c else 0)) else (if j < 391 then (if j = 379 then 0x80063b465900670b5d8f895926064490244 else 0) else (if j < 403 then (if j = 391 then 0x80001ae2752cfc35011c94a5e8f2265ed74 else 0) else (if j = 403 then 0x803c4692ef88529183c48812d7290f76bff else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 23 orth unbiased (23 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 23 orth unbiased (23 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 23 orth unbiased (23 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 23 orth unbiased (23 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 23 orth unbiased (23 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 23 orth unbiased (23 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 23 orth unbiased (23 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 23 orth unbiased (23 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 23 orth unbiased (23 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 23 orth unbiased (23 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 23 orth unbiased (23 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 23 orth unbiased (23 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 23 orth unbiased (23 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 23 orth unbiased (23 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 23 orth unbiased (23 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 23 orth unbiased (23 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 23 orth unbiased (23 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 23 orth unbiased (23 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 23 orth unbiased (23 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 23 orth unbiased (23 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 23 orth unbiased (23 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 23 orth unbiased (23 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 23 orth unbiased (23 + (352 + d))) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 23 orth unbiased (23 + (368 + d))) = true :=
  by decide +kernel

private theorem window384 : allNat 1 (fun d => checkPair 23 orth unbiased (23 + (384 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 23 pass both released edge tests. -/
theorem checked : Rows 23 24 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 1)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact window272
  · exact window288
  · exact window304
  · exact window320
  · exact window336
  · exact window352
  · exact window368
  · exact window384
end Row023

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
