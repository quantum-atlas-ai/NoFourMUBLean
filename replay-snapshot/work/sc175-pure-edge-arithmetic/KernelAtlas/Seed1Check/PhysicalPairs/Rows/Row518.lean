import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row518

private def oHint (j : Nat) : Nat := (if j < 638 then (if j = 636 then 0x8771d3df4e48fff720ca503456337e36997 else 0) else (if j < 639 then (if j = 638 then 0x8771b3cf1a4b3ff718f85033d6633d34ddc else 0) else (if j = 639 then 0x85f2239f3a447ff748f453b3465355329cb else 0)))

private def uHint (j : Nat) : Nat := (if j < 691 then (if j < 688 then (if j < 635 then (if j = 633 then 0x800010dbcb769da9cdcb5f6848f72a4e960 else 0) else (if j = 635 then 0x80001213c261dff955d6636728c32050d6f else 0)) else (if j < 689 then (if j = 688 then 0x8000132b9b725f99218b602728c71a54973 else 0) else (if j < 690 then (if j = 689 then 0x80001263af7a9c39c5915d67c8ef1653574 else 0) else (if j = 690 then 0x800010cf71995cfa099e5c67791f235495e else 0)))) else (if j < 695 then (if j < 692 then (if j = 691 then 0x800010b3f970dbf9bddf5fa7a90f1f4c976 else 0) else (if j < 693 then (if j = 692 then 0x8000120f5e9718ea55995c669923005957c else 0) else (if j = 693 then 0x8000134f48815d99b993602678cf095a178 else 0))) else (if j < 696 then (if j = 695 then 0x8000134eb9b09d59b16e5d2628ef0e5d570 else 0) else (if j < 697 then (if j = 696 then 0x800011a774881e1981bc60a6b8fb1952576 else 0) else (if j = 697 then 0x800013437a691b59c9e3656578cae24f1c5 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 518 oHint uHint (518+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 518 oHint uHint (518+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 518 oHint uHint (518+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 518 oHint uHint (518+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 518 oHint uHint (518+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 518 oHint uHint (518+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 518 oHint uHint (518+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 518 oHint uHint (518+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 518 oHint uHint (518+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 518 oHint uHint (518+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 518 oHint uHint (518+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 518 oHint uHint (518+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 518 oHint uHint (518+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 518 oHint uHint (518+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 518 oHint uHint (518+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 518 oHint uHint (518+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 518 oHint uHint (518+k)) 256 9 := by
  decide +kernel


theorem checked : Rows 518 519 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256)))))

end Row518

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
