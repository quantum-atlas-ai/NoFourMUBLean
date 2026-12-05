import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row661

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 717 then (if j < 685 then (if j < 676 then (if j < 675 then (if j = 672 then 0x803dd25e9083569ffd566d5236813af4a7e else 0) else (if j = 675 then 0x803e722230a2185ffd2f7012465d29f6a83 else 0)) else (if j < 679 then (if j = 676 then 0x803fb2361fa4547ffd706ed2063d40f8675 else 0) else (if j < 682 then (if j = 679 then 0x803fe39db8a2d6efe9647151e64132ffe5b else 0) else (if j = 682 then 0x803ff28192c3171fb55a7212662932f7a77 else 0)))) else (if j < 687 then (if j < 686 then (if j = 685 then 0x803ff524e4c4d5cee9a574d2e62547fae43 else 0) else (if j = 686 then 0x803ff57464e3d7be6d947812e60536f6a5d else 0)) else (if j < 715 then (if j = 687 then 0x803ff41ce8d8568eb5957593560d45f2661 else 0) else (if j < 716 then (if j = 715 then 0x803e093801ce145cae0b7b94363566f0618 else 0) else (if j = 716 then 0x803fb8a801cb16ade5c77813961951fa625 else 0))))) else (if j < 754 then (if j < 737 then (if j < 718 then (if j = 717 then 0x80358a1801bddc4b29f77f1836ad80cfe16 else 0) else (if j = 718 then 0x80338c3001a0dbea4a2780d906e199ca1f4 else 0)) else (if j < 738 then (if j = 737 then 0x803b43766785126fcd917ed64645c1ffd4f else 0) else (if j < 752 then (if j = 738 then 0x803c2336c26194dfddab80559691a2ffd5e else 0) else (if j = 752 then 0x800014fa6761e5e9362b5ce774a68096613 else 0)))) else (if j < 759 then (if j < 756 then (if j = 754 then 0x800013e2a46264ca0e0f5a2864528499e11 else 0) else (if j < 757 then (if j = 756 then 0x8000142e9e5063ca2a5259a8d456819ce02 else 0) else (if j = 757 then 0x8000155e7c6d23b8e2085d6724de6f9461f else 0))) else (if j < 761 then (if j = 759 then 0x800015a2745e6288d6505ea7c4fe5f9820a else 0) else (if j < 762 then (if j = 761 then 0x800014faa567e599bdb958e824aa8794619 else 0) else (if j = 762 then 0x80001442ae57e2baa6125ae9048a749d5f7 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 661 oHint uHint (661+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 661 oHint uHint (661+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 661 oHint uHint (661+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 661 oHint uHint (661+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 661 oHint uHint (661+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 661 oHint uHint (661+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 661 oHint uHint (661+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 661 oHint uHint (661+k)) 112 10 := by
  decide +kernel


theorem checked : Rows 661 662 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112)))

end Row661

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
