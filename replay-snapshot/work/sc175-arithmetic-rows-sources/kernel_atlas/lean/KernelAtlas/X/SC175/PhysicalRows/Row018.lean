import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row018

private def orth (j : Nat) : Nat := (if j < 173 then (if j < 73 then (if j < 48 then (if j < 15 then (if j < 3 then (if j = 1 then 0xaf40effc8ba3d8007f47e9a07378d447784 else 0) else (if j = 3 then 0xc3b23ccccf2143efd7757165ffcc9e48e5 else 0)) else (if j < 28 then (if j = 15 then 0x64c01f70de63581ddcc2e218d490d0f4127 else 0) else (if j = 28 then 0x213ff4050fdccbff85dc54d2fed949edcc8 else 0))) else (if j < 52 then (if j < 50 then (if j = 48 then 0x837e032b798b56427b8c517ff4115138f83 else 0) else (if j = 50 then 0x2b7e8293fa5c8ddfdd1c563ff2c126ff0d7 else 0)) else (if j < 61 then (if j = 52 then 0x8ba32c4d2ffcdafd9ae60d71f5cd4fc870 else 0) else (if j = 61 then 0x86fff4f79c4cbf233137407dd30ba25855e else 0)))) else (if j < 138 then (if j < 98 then (if j < 87 then (if j = 73 then 0x2077738bdc4f159eecf25179e4ace4ffd0f else 0) else (if j = 87 then 0x52439ffce95cd3ed1d21e09c9600bde50e4 else 0)) else (if j < 129 then (if j = 98 then 0x843ff37f8361585443845c7872cd526a75a else 0) else (if j = 129 then 0x8c3ff33f57935583a34e58fce485772d383 else 0))) else (if j < 146 then (if j < 143 then (if j = 138 then 0x57c3dfa0d96158ad24e7d55765dcc2ffcfd else 0) else (if j = 143 then 0x7d7ff55f8843b9a4356c4479246f786393c else 0)) else (if j < 167 then (if j = 146 then 0x8b3ff2eb8c5cbe43a17e45f7f2938c82132 else 0) else (if j = 167 then 0xbd0aae04016524d41798e39a63a10167f44 else 0))))) else (if j < 257 then (if j < 232 then (if j < 216 then (if j < 207 then (if j = 173 then 0x6843cffc745e183dd51dea18946d04f40e0 else 0) else (if j = 207 then 0x227c63cca7d6d30e5e455547dffd0af3d57 else 0)) else (if j < 226 then (if j = 216 then 0x86fff3b3796c554363be493e42899557b62 else 0) else (if j = 226 then 0xab43cc700176e954bf43e09e233526712e5 else 0))) else (if j < 244 then (if j < 241 then (if j = 232 then 0x307833af7f5893df4527543ff3f921d3d44 else 0) else (if j = 241 then 0x827ff4cb94427d44793f31f7a3bf657e571 else 0)) else (if j < 246 then (if j = 244 then 0x17fb331bb145176ffd0044fe55a105f54c5 else 0) else (if j = 246 then 0x90fff3835d66b9843585533263579e7a532 else 0)))) else (if j < 343 then (if j < 293 then (if j < 262 then (if j = 257 then 0x7cbff3aba472973243a64dbca40d0e4ffb0 else 0) else (if j = 262 then 0x31b8d3a7b85b555dad325cb2d52d36ffce0 else 0)) else (if j < 317 then (if j = 293 then 0x2aff5207cf58903ffd4c52bf642162f687d else 0) else (if j = 317 then 0x8bbf92837389d663d36b5a3ff2d59d4233e else 0))) else (if j < 356 then (if j < 346 then (if j = 343 then 0x76c0cfa4915d5afdb0f5ee92f45d16ffcec else 0) else (if j = 346 then 0x76401f789263d5bdd132ef5963bd2ceace7 else 0)) else (if j < 362 then (if j = 356 then 0x24b74478b4db540dc611638d3e10f7ffd24 else 0) else (if j = 362 then 0x47447ffd104f5a4d90acd81aa6cc6cecd25 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 372 then (if j < 346 then (if j < 327 then (if j = 50 then 0x8000182de28f1e37262ba65c16de1267640 else 0) else (if j = 327 then 0x80001bb24671e5b399c7962505a6546420c else 0)) else (if j < 365 then (if j = 346 then 0x800018521ca41905d63b82a0b7ae1d6963e else 0) else (if j = 365 then 0x800018fdf3272e95c2d892de360e2b6ce70 else 0))) else (if j < 385 then (if j < 379 then (if j = 372 then 0x80001925323eab99da5ba699168a5995584 else 0) else (if j = 379 then 0x8000186f430b608cf13176dec892357c1f0 else 0)) else (if j < 401 then (if j = 385 then 0x803723266781001e034bb557c4fa89b8507 else 0) else (if j = 401 then 0x803957cc01cfa3983e867f6845fd7e6c6d1 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 18 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 18 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 18 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 18 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 18 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 18 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 18 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 18 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 18 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 18 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 18 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 18 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 18 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 18 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 18 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 18 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 18 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 18 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 18 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 18 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 18 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 18 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 18 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 18 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 18 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 18 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 18. -/
theorem checked : Rows 18 19 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row018

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
