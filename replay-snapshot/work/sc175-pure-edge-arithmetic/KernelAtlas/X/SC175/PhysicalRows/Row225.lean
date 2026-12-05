import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row225

private def orth (j : Nat) : Nat := (if j < 210 then (if j < 109 then (if j < 43 then (if j < 16 then (if j < 2 then (if j = 0 then 0x7cfff251807376749f8f5795643b9e47385 else 0) else (if j = 2 then 0xe7ac5e154744924ffcfff0090669b4db0f6 else 0)) else (if j < 35 then (if j = 16 then 0x867ff3afb85633249dad79f6f3835248956 else 0) else (if j = 35 then 0xa3801eed19ee94739d44e0113e2dd76347d else 0))) else (if j < 77 then (if j < 67 then (if j = 43 then 0x833f5313ff4bb565257062f682d7d13cd94 else 0) else (if j = 67 then 0xf26f0ef5354f4e9ffce9e88d044d9ff6103 else 0)) else (if j < 97 then (if j = 77 then 0xe9b5af68bf637ab3894cffd5a3cb885fcae else 0) else (if j = 97 then 0xce76afd93357b2f4e112c793a4d3ff4b947 else 0)))) else (if j < 155 then (if j < 147 then (if j < 128 then (if j = 109 then 0x88bfd1ffff4c78a54176623c8307b64691f else 0) else (if j = 128 then 0x7b3ff1a5769ab464b34520d4462bea4ab9b else 0)) else (if j < 149 then (if j = 147 then 0x7a3ff30d9f6d747573455e12d56b3d5177f else 0) else (if j = 149 then 0x83005e552be44d83e5deffd00e34f9640eb else 0))) else (if j < 177 then (if j < 160 then (if j = 155 then 0xe1349ffd2655b4d3cd46dc1464d7f0528db else 0) else (if j = 160 then 0xedea7dd0c959531ffd2ee6ca15a61ad5ceb else 0)) else (if j < 190 then (if j = 177 then 0xe973cffcf05c7833055ce6919327f163d03 else 0) else (if j < 191 then (if j = 190 then 0x867ff357b53e35b609a160b5e42fc342d47 else 0) else (if j = 191 then 0xd6771f1d455279b454fbffd0759b66504ec else 0)))))) else (if j < 290 then (if j < 250 then (if j < 230 then (if j < 229 then (if j = 210 then 0x88801eb8add5d7a35dfedd1a6db12e6c09c else 0) else (if j = 229 then 0x8a7ff3a16581f5f33381565af2cfbb54b36 else 0)) else (if j < 237 then (if j = 230 then 0x68c01ee0e3d49103f207e7560f08e65490a else 0) else (if j = 237 then 0xe9f46e856c4f8f1fd0cfffcd75052ded507 else 0))) else (if j < 266 then (if j < 251 then (if j = 250 then 0xebeb7e45734d4bcffd0cfc4ed51d57e8ce2 else 0) else (if j = 251 then 0x833ce249539374544b783099b4b7ff48755 else 0)) else (if j < 279 then (if j = 266 then 0xea715e08f353d3dffd00dec885bdf7df918 else 0) else (if j = 279 then 0xe9f13ffced657352e991cf97f383f4678d2 else 0)))) else (if j < 358 then (if j < 325 then (if j < 302 then (if j = 290 then 0x82001eb931dad304b559d4141e7daa4fce8 else 0) else (if j = 302 then 0x8a3ff4299d6af593ef5b6e16c37f5b5bf34 else 0)) else (if j < 337 then (if j = 325 then 0x8effb33fff55756399a08975f28b7f3d566 else 0) else (if j = 337 then 0xd1b1df750a6530d4b54bb857e42fff55941 else 0))) else (if j < 388 then (if j < 371 then (if j = 358 then 0xd27a9ffd594b7564acf9e6d20643c33ecf6 else 0) else (if j = 371 then 0x93fff29bbc65361405a871faa2d37b56d05 else 0)) else (if j < 390 then (if j = 388 then 0xe1b45e2d5d4d12dffcb9f687265d98d6d2a else 0) else (if j < 394 then (if j = 390 then 0x6e001ec554e9cb2351cfe98e5ff4e956137 else 0) else (if j = 394 then 0xe2396ffd394e78a37529ea4d0497fb4ed2c else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 348 then (if j < 337 then (if j < 327 then (if j = 283 then 0x80001679ff8ca69a712b9b25c68983aed58 else 0) else (if j = 327 then 0x803ff931cd88e593ee709d1bebb1918054f else 0)) else (if j < 339 then (if j = 337 then 0x8000131a3882e8a8824c8862580d32a3df7 else 0) else (if j = 339 then 0x80001aca8e7c90774df4ac64e76d37a5958 else 0))) else (if j < 371 then (if j < 358 then (if j = 348 then 0x803f31fdcb61725b7a2da99e3ae001df940 else 0) else (if j = 358 then 0x800016328959197b66187465c6f97aabded else 0)) else (if j < 392 then (if j = 371 then 0x800018aa2f9558a55673889bd8c18996a0f else 0) else (if j = 392 then 0x803ff939997d8d4563f7aaefc39204bec77 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 225 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 225 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 225 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 225 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 225 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 225 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 225 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 225 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 225 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 225 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 225 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 225 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 225 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 225 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 225 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 225 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 225 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 225 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 225 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 225 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 225 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 225 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 225 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 225 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 225 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 225 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 225. -/
theorem checked : Rows 225 226 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row225

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
