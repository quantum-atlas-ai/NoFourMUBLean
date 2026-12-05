import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row247
private def orth (j : Nat) : Nat := (if j < 291 then (if j < 267 then (if j < 263 then (if j = 261 then 0x8a7ff415523838064bb78815e43f4729388 else 0) else (if j < 265 then (if j = 263 then 0x72fff4f9016778945b856ed97327404b379 else 0) else (if j = 265 then 0xe1306e08eced0b2615a6ffd0ed7573534d6 else 0))) else (if j < 271 then (if j < 268 then (if j = 267 then 0xcab9ddc4d44afe150d6cffd5a49b424d909 else 0) else (if j = 268 then 0x80fff31fc8457934f98a8138c45b962d510 else 0)) else (if j < 288 then (if j = 271 then 0x77ffa103fb42faf7014947bfb36bff478f0 else 0) else (if j = 288 then 0x76c01e495f5ccc2d9974e956746142ed4e5 else 0)))) else (if j < 321 then (if j < 297 then (if j = 291 then 0x80fff2d50567b8e617964b561507a42bbdf else 0) else (if j < 312 then (if j = 297 then 0x793f71bbff47fa46054f627b32f7fd38928 else 0) else (if j = 312 then 0x85bff525763475d65b7e9654d46ae13e367 else 0))) else (if j < 354 then (if j < 353 then (if j = 321 then 0xe5f9eefd1031ff55591fffd0d553a82f13c else 0) else (if j = 353 then 0xdebadf3ce642ffe47126ffcf430bcc4c14f else 0)) else (if j < 359 then (if j = 354 then 0xd47e9ff4a0413f142565f85622ffff4c4ce else 0) else (if j = 359 then 0x86be63abb73175b7c94d4c35c473ff2c9a7 else 0)))))
private def unbiased (j : Nat) : Nat := (if j < 386 then (if j = 321 then 0x800017668f76d26a3e09712848e1c3781dd else 0) else (if j < 407 then (if j = 386 then 0x803ff700cebb967d15d88371b7068f4d155 else 0) else (if j = 407 then 0x803ce91ab2bdd1fbc001821985d6d15eaa0 else 0)))

private theorem window0 : allNat 16 (fun d => checkPair 247 orth unbiased (247 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 247 orth unbiased (247 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 247 orth unbiased (247 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 247 orth unbiased (247 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 247 orth unbiased (247 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 247 orth unbiased (247 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 247 orth unbiased (247 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 247 orth unbiased (247 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 247 orth unbiased (247 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 247 orth unbiased (247 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 1 (fun d => checkPair 247 orth unbiased (247 + (160 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 247 pass both released edge tests. -/
theorem checked : Rows 247 248 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 1)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row247

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
