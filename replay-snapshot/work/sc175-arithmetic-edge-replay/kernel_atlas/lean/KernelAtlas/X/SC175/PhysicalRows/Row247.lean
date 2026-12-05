import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row247

private def orth (j : Nat) : Nat := (if j < 178 then (if j < 71 then (if j < 46 then (if j < 26 then (if j < 7 then (if j = 4 then 0xef36bfa47effcd455970fd52ceb1a84b85d else 0) else (if j = 7 then 0xd1b46dd0fd493d359932ffd374fb374593f else 0)) else (if j < 45 then (if j = 26 then 0x9df9441781c10017629d7a72ade99c2fd17 else 0) else (if j = 45 then 0x86c01e2d9b5c50bd410ef1d2757d3fd4124 else 0))) else (if j < 62 then (if j < 57 then (if j = 46 then 0xc83ccee05d537fd4f563ffd5126ba752d25 else 0) else (if j = 57 then 0x78fff440ea5af90527c3731aa30f7a30f8a else 0)) else (if j < 70 then (if j = 62 then 0x7c7ff41d1a58f9a55f8a7154d42b2e3bfc7 else 0) else (if j = 70 then 0x9bc01e69434f8ffe7948e0105589a6e80d4 else 0)))) else (if j < 100 then (if j < 80 then (if j < 72 then (if j = 71 then 0x88c01e993961518d213dd41343ddd5e152a else 0) else (if j = 72 then 0x83bd42c3c93e76d729585837e3ebff30d66 else 0)) else (if j < 94 then (if j = 80 then 0xf4f11ec109fb48269d31ffce7e85ac3c0de else 0) else (if j = 94 then 0x80fff347ec407785816b727703c3df20d76 else 0))) else (if j < 111 then (if j < 104 then (if j = 100 then 0xd575dde4bbdb0c761e12ffd3fe24f94a118 else 0) else (if j = 104 then 0x757ff28fb542f916e95254fdd413a84550f else 0)) else (if j < 141 then (if j = 111 then 0xeaf52ea50eec04f609c8ffcf5ffcf12f95e else 0) else (if j < 151 then (if j = 141 then 0xc9798ef8e04477e57576d195830fff4e966 else 0) else (if j = 151 then 0x86fff36bb02db97715635fb924fbcd2b13a else 0)))))) else (if j < 271 then (if j < 261 then (if j < 203 then (if j < 193 then (if j = 178 then 0xdf3a5fc4c6393ec55d23f8951463ff2990f else 0) else (if j = 193 then 0x7c3ff4111d8077b44b514ad8a3f7c146b72 else 0)) else (if j < 236 then (if j = 203 then 0xe7fc1f849fe7cad61dadffd37f71302fd00 else 0) else (if j = 236 then 0xe3f65f852726bbd5a936e590845fff3896a else 0))) else (if j < 265 then (if j < 263 then (if j = 261 then 0x8a7ff415523838064bb78815e43f4729388 else 0) else (if j = 263 then 0x72fff4f9016778945b856ed97327404b379 else 0)) else (if j < 267 then (if j = 265 then 0xe1306e08eced0b2615a6ffd0ed7573534d6 else 0) else (if j < 268 then (if j = 267 then 0xcab9ddc4d44afe150d6cffd5a49b424d909 else 0) else (if j = 268 then 0x80fff31fc8457934f98a8138c45b962d510 else 0))))) else (if j < 312 then (if j < 291 then (if j < 288 then (if j = 271 then 0x77ffa103fb42faf7014947bfb36bff478f0 else 0) else (if j = 288 then 0x76c01e495f5ccc2d9974e956746142ed4e5 else 0)) else (if j < 297 then (if j = 291 then 0x80fff2d50567b8e617964b561507a42bbdf else 0) else (if j = 297 then 0x793f71bbff47fa46054f627b32f7fd38928 else 0))) else (if j < 353 then (if j < 321 then (if j = 312 then 0x85bff525763475d65b7e9654d46ae13e367 else 0) else (if j = 321 then 0xe5f9eefd1031ff55591fffd0d553a82f13c else 0)) else (if j < 354 then (if j = 353 then 0xdebadf3ce642ffe47126ffcf430bcc4c14f else 0) else (if j < 359 then (if j = 354 then 0xd47e9ff4a0413f142565f85622ffff4c4ce else 0) else (if j = 359 then 0x86be63abb73175b7c94d4c35c473ff2c9a7 else 0)))))))
private def unbiased (j : Nat) : Nat := (if j < 386 then (if j = 321 then 0x800017668f76d26a3e09712848e1c3781dd else 0) else (if j < 407 then (if j = 386 then 0x803ff700cebb967d15d88371b7068f4d155 else 0) else (if j = 407 then 0x803ce91ab2bdd1fbc001821985d6d15eaa0 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 247 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 247 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 247 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 247 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 247 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 247 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 247 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 247 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 247 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 247 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 247 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 247 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 247 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 247 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 247 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 247 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 247 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 247 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 247 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 247 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 247 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 247 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 247 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 247 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 247 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 247 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 247. -/
theorem checked : Rows 247 248 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row247

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
