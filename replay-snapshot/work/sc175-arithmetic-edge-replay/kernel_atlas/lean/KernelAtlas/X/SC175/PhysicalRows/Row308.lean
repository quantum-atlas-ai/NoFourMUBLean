import KernelAtlas.X.SC175.SparseEdgeChecks

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
open NoFourMUBs.KernelAtlas

namespace Row308

private def orth (j : Nat) : Nat := (if j < 173 then (if j < 61 then (if j < 28 then (if j < 15 then (if j = 3 then 0x12b293c534e94eeffd4950197f4122ec884 else 0) else (if j = 15 then 0x68801eb1454bd08fe4dfe81b8460b1ebd2e else 0)) else (if j < 50 then (if j = 28 then 0x26b6d43d49da4a6ffd9b4c964e7978efc96 else 0) else (if j < 52 then (if j = 50 then 0x36f6d4bf445ccd9ffd4255fde40558dd0ff else 0) else (if j = 52 then 0x13b1b33136f04b8ffd865859bed127fc039 else 0)))) else (if j < 87 then (if j < 73 then (if j = 61 then 0x83be56b35d4d3d41459e46bff31b925952a else 0) else (if j = 73 then 0x2273f4cb6a4e50fffd1d4cfd24d908ea913 else 0)) else (if j < 138 then (if j = 87 then 0x4fc01fe9503e4b1fe513f29f05786fed0c4 else 0) else (if j < 146 then (if j = 138 then 0x5700ff993244913f84e3e31a258085ffcee else 0) else (if j = 146 then 0x89bff4ff6c57fe3121cc47fd62a396744fc else 0))))) else (if j < 262 then (if j < 232 then (if j < 207 then (if j = 173 then 0x67002fa8f741915ffd05fbdaa438b5f98be else 0) else (if j = 207 then 0x1ab6a3bce5da4ddfd5f1478d3ffd30f80ff else 0)) else (if j < 241 then (if j = 232 then 0x3773652efc58110ffd4a543f24614ec4148 else 0) else (if j < 244 then (if j = 241 then 0x80bff62f673e7da241ab34fd836b736fd48 else 0) else (if j = 244 then 0x2c73e50b094d53fffd424b7c95c53cd3510 else 0)))) else (if j < 346 then (if j < 293 then (if j = 262 then 0x25b9b4479e4e4f0ffd294ffa44fd1dfe8c6 else 0) else (if j < 343 then (if j = 293 then 0x3a7774932157107ffd59553cc4e57ad7cce else 0) else (if j = 343 then 0x78c01ec50a4614bf8501f3963488e4f58f3 else 0))) else (if j < 356 then (if j = 346 then 0x79401e4d1a4ecf4f9141f39c83cd00e08f5 else 0) else (if j < 404 then (if j = 356 then 0x1e722458f5de4faeb9d45811ce5920ffcd0 else 0) else (if j = 404 then 0x6822a6d9d069801f82f47f5389fdddb918b else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 362 then (if j < 138 then (if j < 15 then (if j = 3 then 0x80001919ee72a6462a14981926e63e989b6 else 0) else (if j < 28 then (if j = 15 then 0x800015de1e95a6862e227a57c8f2889717c else 0) else (if j = 28 then 0x8000192e2d6421069a4298daa6ea3f939ab else 0))) else (if j < 317 then (if j < 146 then (if j = 138 then 0x800015663f7de497aa3d7f98588e8d9517a else 0) else (if j = 146 then 0x80001789d4931be8961b9613794dcfad998 else 0)) else (if j < 333 then (if j = 317 then 0x8000185db990a09a794796d338e229ad95b else 0) else (if j = 333 then 0x803ff9f29e71a364d5b5a8d6e6198ecc1aa else 0)))) else (if j < 385 then (if j < 372 then (if j < 366 then (if j = 362 then 0x8000154dfb7f2ca626627459887ac6839a4 else 0) else (if j = 366 then 0x803ff81976989c489a397b5f4635b79ce67 else 0)) else (if j < 379 then (if j = 372 then 0x800018894950e8aab61ba313d76a67b4d23 else 0) else (if j = 379 then 0x80001702c453a14b354d64a278ca418e19b else 0))) else (if j < 394 then (if j < 390 then (if j = 385 then 0x803ff3e9c77142efb75fbad04686a3df450 else 0) else (if j = 390 then 0x803ff7eeeaac9374960c7d51db41efce0f8 else 0)) else (if j < 405 then (if j = 394 then 0x803ffae20e7c174805d5669ef797099d514 else 0) else (if j = 405 then 0x80001741b09ad2264f60b1a3085db97d944 else 0)))))

private theorem window0 : allNat 16 (fun d => checkPair 308 orth unbiased (0 + d)) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 308 orth unbiased (16 + d)) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 308 orth unbiased (32 + d)) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 308 orth unbiased (48 + d)) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 308 orth unbiased (64 + d)) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 308 orth unbiased (80 + d)) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 308 orth unbiased (96 + d)) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 308 orth unbiased (112 + d)) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 308 orth unbiased (128 + d)) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 308 orth unbiased (144 + d)) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 308 orth unbiased (160 + d)) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 308 orth unbiased (176 + d)) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 308 orth unbiased (192 + d)) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 308 orth unbiased (208 + d)) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 308 orth unbiased (224 + d)) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 308 orth unbiased (240 + d)) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 308 orth unbiased (256 + d)) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 308 orth unbiased (272 + d)) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 308 orth unbiased (288 + d)) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 308 orth unbiased (304 + d)) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 308 orth unbiased (320 + d)) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 308 orth unbiased (336 + d)) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 308 orth unbiased (352 + d)) = true :=
  by decide +kernel

private theorem window368 : allNat 16 (fun d => checkPair 308 orth unbiased (368 + d)) = true :=
  by decide +kernel

private theorem window384 : allNat 16 (fun d => checkPair 308 orth unbiased (384 + d)) = true :=
  by decide +kernel

private theorem window400 : allNat 8 (fun d => checkPair 308 orth unbiased (400 + d)) = true :=
  by decide +kernel

/-- Both original physical edge tests succeed wherever required on label 308. -/
theorem checked : Rows 308 309 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 16), (384, 16), (400, 8)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [window0, window16, window32, window48, window64, window80, window96, window112, window128, window144, window160, window176, window192, window208, window224, window240, window256, window272, window288, window304, window320, window336, window352, window368, window384, window400]

end Row308

end NoFourMUBs.KernelAtlas.X.SC175.SparseEdges
