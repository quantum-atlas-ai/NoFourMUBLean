import KernelAtlas.X.SC175.UpperPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
open NoFourMUBs.KernelAtlas

namespace Row155
private def orth (j : Nat) : Nat := (if j < 224 then (if j < 184 then (if j < 172 then (if j < 168 then (if j = 157 then 0x7dbffe2913ebcb74e9c3ffcf0df91c604f6 else 0) else (if j = 168 then 0x85fffe64e4e80fe4d5b0e652add18a5f8c2 else 0)) else (if j < 180 then (if j = 172 then 0x948011d3ac5e3a16114546ff12a7d758912 else 0) else (if j < 182 then (if j = 180 then 0x727ffdf56ad50fd67d28cd929ddde140d46 else 0) else (if j = 182 then 0x83fffdcd1ae713b5b92ecbd37cfa17604c4 else 0)))) else (if j < 203 then (if j < 197 then (if j = 184 then 0x80fffd7d63634f6e7d1ce2ce55b9a9d8d15 else 0) else (if j = 197 then 0x787ffdc10c724f8de549d710b40216d4531 else 0)) else (if j < 211 then (if j = 203 then 0xa6ef32529527b743fff7496024fd232f9e else 0) else (if j < 222 then (if j = 211 then 0x737ffe09c95c8f1e7cb2f68c35dd54d753c else 0) else (if j = 222 then 0x877ffe9d526447cec948e313f3459af48f8 else 0))))) else (if j < 292 then (if j < 265 then (if j < 225 then (if j = 224 then 0x773ffec126f0cb856954e44eee99be4bcee else 0) else (if j = 225 then 0x1f349dc1464d7f0528dbffd2655b4d3cd46 else 0)) else (if j < 270 then (if j = 265 then 0x1efa830935827b434b7a39d24453ff443d2 else 0) else (if j < 288 then (if j = 270 then 0x267ccf88d759ff635515f2d6926fff4b504 else 0) else (if j = 288 then 0x5480146bc23d3a755135737593ebc22518a else 0)))) else (if j < 322 then (if j < 304 then (if j = 292 then 0x70c013a39b5af97469627ebb437f4c4311a else 0) else (if j = 304 then 0xfb83fcd532c3ff478ecf7cb64b3f838566 else 0)) else (if j < 330 then (if j = 322 then 0x698012dbcb4a3be589376ebb831fc136d2c else 0) else (if j < 364 then (if j = 330 then 0x7d3ffea5675fcacee50bed4d2479d8e3cf4 else 0) else (if j = 364 then 0x7d7ffe6dbc5bce2e18d2e3d0f47955ead44 else 0))))))
private def unbiased (j : Nat) : Nat := (if j < 373 then (if j < 364 then (if j = 322 then 0x800015e1c6995fa8a63a76dc9791e89523c else 0) else (if j = 364 then 0x800015b21594e80819a666e228024e69650 else 0)) else (if j < 385 then (if j = 373 then 0x800015dee25b1d49f5ea6da4a5f1f991a45 else 0) else (if j < 406 then (if j = 385 then 0x800015ae827b4f78cafd7cdbc5665497647 else 0) else (if j = 406 then 0x8000184dceaec9baae1d7a5a2871bf9ce27 else 0))))

private theorem window0 : allNat 16 (fun d => checkPair 155 orth unbiased (155 + (0 + d))) = true :=
  by decide +kernel

private theorem window16 : allNat 16 (fun d => checkPair 155 orth unbiased (155 + (16 + d))) = true :=
  by decide +kernel

private theorem window32 : allNat 16 (fun d => checkPair 155 orth unbiased (155 + (32 + d))) = true :=
  by decide +kernel

private theorem window48 : allNat 16 (fun d => checkPair 155 orth unbiased (155 + (48 + d))) = true :=
  by decide +kernel

private theorem window64 : allNat 16 (fun d => checkPair 155 orth unbiased (155 + (64 + d))) = true :=
  by decide +kernel

private theorem window80 : allNat 16 (fun d => checkPair 155 orth unbiased (155 + (80 + d))) = true :=
  by decide +kernel

private theorem window96 : allNat 16 (fun d => checkPair 155 orth unbiased (155 + (96 + d))) = true :=
  by decide +kernel

private theorem window112 : allNat 16 (fun d => checkPair 155 orth unbiased (155 + (112 + d))) = true :=
  by decide +kernel

private theorem window128 : allNat 16 (fun d => checkPair 155 orth unbiased (155 + (128 + d))) = true :=
  by decide +kernel

private theorem window144 : allNat 16 (fun d => checkPair 155 orth unbiased (155 + (144 + d))) = true :=
  by decide +kernel

private theorem window160 : allNat 16 (fun d => checkPair 155 orth unbiased (155 + (160 + d))) = true :=
  by decide +kernel

private theorem window176 : allNat 16 (fun d => checkPair 155 orth unbiased (155 + (176 + d))) = true :=
  by decide +kernel

private theorem window192 : allNat 16 (fun d => checkPair 155 orth unbiased (155 + (192 + d))) = true :=
  by decide +kernel

private theorem window208 : allNat 16 (fun d => checkPair 155 orth unbiased (155 + (208 + d))) = true :=
  by decide +kernel

private theorem window224 : allNat 16 (fun d => checkPair 155 orth unbiased (155 + (224 + d))) = true :=
  by decide +kernel

private theorem window240 : allNat 13 (fun d => checkPair 155 orth unbiased (155 + (240 + d))) = true :=
  by decide +kernel

/-- The ascending pairs beginning at label 155 pass both released edge tests. -/
theorem checked : Rows 155 156 := by
  apply one ⟨orth, unbiased, ?_⟩
  apply checked_ranges [(0, 16), (16, 16), (32, 16), (48, 16), (64, 16), (80, 16), (96, 16), (112, 16), (128, 16), (144, 16), (160, 16), (176, 16), (192, 16), (208, 16), (224, 16), (240, 13)] (by decide +kernel)
  intro p hp
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
end Row155

end NoFourMUBs.KernelAtlas.X.SC175.UpperPairs
