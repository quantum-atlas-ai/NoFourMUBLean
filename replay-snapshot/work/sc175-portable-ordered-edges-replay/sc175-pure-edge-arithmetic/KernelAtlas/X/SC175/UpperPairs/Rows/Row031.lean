import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row031
private def orth (j : Nat) : Nat := (if j < 178 then (if j < 104 then (if j < 83 then (if j < 72 then (if j = 46 then 0x7b7ffc110a595beea526dfd7449120d2182 else 0) else (if j < 80 then (if j = 72 then 0x377ff667e72295ff9cb02bff352472fc1b2 else 0) else (if j = 80 then 0x4d8584bb6b4496b3afff2abc535d757e74c else 0))) else (if j < 94 then (if j = 83 then 0x823d06bcf8ffd48db8a54fe44cf8cbe28eb else 0) else (if j < 100 then (if j = 94 then 0x31ba45d3d640140e20ee4076c508dfffd73 else 0) else (if j = 100 then 0x504265975a211af443ff2e32c3d132a3f68 else 0)))) else (if j < 151 then (if j < 111 then (if j = 104 then 0x2e38f5f7b03b12af2cf329bff4ed29e5162 else 0) else (if j < 122 then (if j = 111 then 0x45846403773b185467ff393752e15f94b3f else 0) else (if j = 122 then 0x21b668ef9d5836d0b52f603ba3d7ff2cd20 else 0))) else (if j < 158 then (if j < 157 then (if j = 151 then 0x35fb9557e02c167ecd002e7a85f4e8ffd3c else 0) else (if j = 157 then 0x837ff78520fb171d405144694d30eec90fd else 0)) else (if j < 168 then (if j = 158 then 0x2578d953ae3835825d2e413ff4b3ab35152 else 0) else (if j = 168 then 0x82bf466515ffd01e24ca4ba68d8905d1cbc else 0))))) else (if j < 265 then (if j < 203 then (if j < 180 then (if j = 178 then 0x833ffd70da4be03e4907d9928664d5f213c else 0) else (if j < 182 then (if j = 180 then 0x7cfce5e4bbffd12e1d334e1a4db0dbfc4eb else 0) else (if j = 182 then 0x7e3e85910affcdee212d5bdf5d4d02e84a6 else 0))) else (if j < 236 then (if j < 224 then (if j = 203 then 0x6b80147f755157f3abbf3939743d2170f91 else 0) else (if j = 224 then 0x7f3ff63cd3f88e4ec129375ceea10ee8cfd else 0)) else (if j < 259 then (if j = 236 then 0x8f3ffc55194c678d70cdca4a677105f2189 else 0) else (if j = 259 then 0x1eb9588bb6377a4324de20bff43b9d489b2 else 0)))) else (if j < 271 then (if j < 267 then (if j = 265 then 0x4ac675a35c2e1873ffff273663c56d9574b else 0) else (if j < 268 then (if j = 267 then 0x717ffcfc80599dde5968e7cf94d56bedd11 else 0) else (if j = 268 then 0x1efc33ffee38124ffd113bbfa44903fe909 else 0))) else (if j < 297 then (if j < 275 then (if j = 271 then 0x42377697553356cef51138fff52900c71b9 else 0) else (if j = 275 then 0x377ff9e3ae2af003e936437f75b36a29d7e else 0)) else (if j < 359 then (if j = 297 then 0x32ba659b913cd4df68ef45fff408d6df196 else 0) else (if j = 359 then 0x42bb668be43716fdb0c23034865cd1ffd92 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 373 then (if j < 353 then (if j = 231 then 0x80001446ef89910bb5dc3f1ffb713e862d2 else 0) else (if j = 353 then 0x800017d6aca3da1511eb4ce849c9b965e87 else 0)) else (if j < 374 then (if j = 373 then 0x8000174f095f9cb8a1b36ea2880a086667b else 0) else (if j < 397 then (if j = 374 then 0x80001ab1328dd7394e257b98f99d6996a5a else 0) else (if j = 397 then 0x803ff6924680a64b30e538606c7db094df6 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 31 orth unbiased (31 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 31 orth unbiased (31 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 31 orth unbiased (31 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 31 orth unbiased (31 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 31 orth unbiased (31 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 31 orth unbiased (31 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 31 orth unbiased (31 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 31 orth unbiased (31 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 31 orth unbiased (31 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 31 orth unbiased (31 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 31 orth unbiased (31 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 31 orth unbiased (31 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 31 orth unbiased (31 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 31 orth unbiased (31 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 31 orth unbiased (31 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 16 (fun d => checkPair 31 orth unbiased (31 + (240 + d))) = true :=
  by decide +kernel

private theorem window256 : allNat 16 (fun d => checkPair 31 orth unbiased (31 + (256 + d))) = true :=
  by decide +kernel

private theorem window272 : allNat 16 (fun d => checkPair 31 orth unbiased (31 + (272 + d))) = true :=
  by decide +kernel

private theorem window288 : allNat 16 (fun d => checkPair 31 orth unbiased (31 + (288 + d))) = true :=
  by decide +kernel

private theorem window304 : allNat 16 (fun d => checkPair 31 orth unbiased (31 + (304 + d))) = true :=
  by decide +kernel

private theorem window320 : allNat 16 (fun d => checkPair 31 orth unbiased (31 + (320 + d))) = true :=
  by decide +kernel

private theorem window336 : allNat 16 (fun d => checkPair 31 orth unbiased (31 + (336 + d))) = true :=
  by decide +kernel

private theorem window352 : allNat 16 (fun d => checkPair 31 orth unbiased (31 + (352 + d))) = true :=
  by decide +kernel

private theorem window368 : allNat 9 (fun d => checkPair 31 orth unbiased (31 + (368 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 31 pass both released edge tests. -/
theorem checked : Rows 31 32 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 16), (256, 16), (272, 16), (288, 16), (304, 16), (320, 16), (336, 16), (352, 16), (368, 9)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row031

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
