import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row018
private def orth (j : Nat) : Nat := (if j < 207 then (if j < 98 then (if j < 52 then (if j < 48 then (if j = 28 then 0x213ff4050fdccbff85dc54d2fed949edcc8 else 0) else (if j < 50 then (if j = 48 then 0x837e032b798b56427b8c517ff4115138f83 else 0) else (if j = 50 then 0x2b7e8293fa5c8ddfdd1c563ff2c126ff0d7 else 0))) else (if j < 73 then (if j < 61 then (if j = 52 then 0x8ba32c4d2ffcdafd9ae60d71f5cd4fc870 else 0) else (if j = 61 then 0x86fff4f79c4cbf233137407dd30ba25855e else 0)) else (if j < 87 then (if j = 73 then 0x2077738bdc4f159eecf25179e4ace4ffd0f else 0) else (if j = 87 then 0x52439ffce95cd3ed1d21e09c9600bde50e4 else 0)))) else (if j < 143 then (if j < 129 then (if j = 98 then 0x843ff37f8361585443845c7872cd526a75a else 0) else (if j < 138 then (if j = 129 then 0x8c3ff33f57935583a34e58fce485772d383 else 0) else (if j = 138 then 0x57c3dfa0d96158ad24e7d55765dcc2ffcfd else 0))) else (if j < 167 then (if j < 146 then (if j = 143 then 0x7d7ff55f8843b9a4356c4479246f786393c else 0) else (if j = 146 then 0x8b3ff2eb8c5cbe43a17e45f7f2938c82132 else 0)) else (if j < 173 then (if j = 167 then 0xbd0aae04016524d41798e39a63a10167f44 else 0) else (if j = 173 then 0x6843cffc745e183dd51dea18946d04f40e0 else 0))))) else (if j < 257 then (if j < 232 then (if j < 216 then (if j = 207 then 0x227c63cca7d6d30e5e455547dffd0af3d57 else 0) else (if j < 226 then (if j = 216 then 0x86fff3b3796c554363be493e42899557b62 else 0) else (if j = 226 then 0xab43cc700176e954bf43e09e233526712e5 else 0))) else (if j < 244 then (if j < 241 then (if j = 232 then 0x307833af7f5893df4527543ff3f921d3d44 else 0) else (if j = 241 then 0x827ff4cb94427d44793f31f7a3bf657e571 else 0)) else (if j < 246 then (if j = 244 then 0x17fb331bb145176ffd0044fe55a105f54c5 else 0) else (if j = 246 then 0x90fff3835d66b9843585533263579e7a532 else 0)))) else (if j < 343 then (if j < 293 then (if j < 262 then (if j = 257 then 0x7cbff3aba472973243a64dbca40d0e4ffb0 else 0) else (if j = 262 then 0x31b8d3a7b85b555dad325cb2d52d36ffce0 else 0)) else (if j < 317 then (if j = 293 then 0x2aff5207cf58903ffd4c52bf642162f687d else 0) else (if j = 317 then 0x8bbf92837389d663d36b5a3ff2d59d4233e else 0))) else (if j < 356 then (if j < 346 then (if j = 343 then 0x76c0cfa4915d5afdb0f5ee92f45d16ffcec else 0) else (if j = 346 then 0x76401f789263d5bdd132ef5963bd2ceace7 else 0)) else (if j < 362 then (if j = 356 then 0x24b74478b4db540dc611638d3e10f7ffd24 else 0) else (if j = 362 then 0x47447ffd104f5a4d90acd81aa6cc6cecd25 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 372 then (if j < 346 then (if j < 327 then (if j = 50 then 0x8000182de28f1e37262ba65c16de1267640 else 0) else (if j = 327 then 0x80001bb24671e5b399c7962505a6546420c else 0)) else (if j < 365 then (if j = 346 then 0x800018521ca41905d63b82a0b7ae1d6963e else 0) else (if j = 365 then 0x800018fdf3272e95c2d892de360e2b6ce70 else 0))) else (if j < 385 then (if j < 379 then (if j = 372 then 0x80001925323eab99da5ba699168a5995584 else 0) else (if j = 379 then 0x8000186f430b608cf13176dec892357c1f0 else 0)) else (if j < 401 then (if j = 385 then 0x803723266781001e034bb557c4fa89b8507 else 0) else (if j = 401 then 0x803957cc01cfa3983e867f6845fd7e6c6d1 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 18 orth unbiased (18 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 18 orth unbiased (18 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 18 orth unbiased (18 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 18 orth unbiased (18 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 18 orth unbiased (18 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 18 orth unbiased (18 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 18 orth unbiased (18 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 18 orth unbiased (18 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 18 orth unbiased (18 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 18 orth unbiased (18 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 18 orth unbiased (18 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 18 orth unbiased (18 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 18 orth unbiased (18 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 18 orth unbiased (18 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 18 orth unbiased (18 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 18 orth unbiased (18 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 18 orth unbiased (18 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 18 orth unbiased (18 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 18 orth unbiased (18 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 18 orth unbiased (18 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 18 orth unbiased (18 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 18 orth unbiased (18 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 18 orth unbiased (18 + (352 + d))) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 18 orth unbiased (18 + (368 + d))) = true :=
  by decide +kernel

private theorem window384 : allNat 6 (fun d => checkPair 18 orth unbiased (18 + (384 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 18 pass both released edge tests. -/
theorem checked : Rows 18 19 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 6)] (by decide +kernel)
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
end Row018

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
