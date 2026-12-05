import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row555

private def oHint (j : Nat) : Nat := (if j < 603 then (if j < 601 then (if j < 600 then (if j = 599 then 0x4514b029e7b0f995862f8fa8eafddf00697 else 0) else (if j = 600 then 0x4e5570060db0f605e23591281ac9dd1066c else 0)) else (if j < 602 then (if j = 601 then 0x4951d115a7b6f9d51a3086278b4e1c00682 else 0) else (if j = 602 then 0x4d908019ddbf7ab4da1a8ae3fbe61e0067f else 0))) else (if j < 605 then (if j < 604 then (if j = 603 then 0x544ed0a592c4bb152e157da3ec226200664 else 0) else (if j = 604 then 0x4c4f923181b7bb73f23c80e4ec0e1f00690 else 0)) else (if j < 606 then (if j = 605 then 0x4fcf2091a7c37a74a62f83e59be2430065f else 0) else (if j < 607 then (if j = 606 then 0x4e0fc1058abd7b547e4382671bfa200066c else 0) else (if j = 607 then 0x590b528d5bc53c23de1171e0bcda9600664 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 768 then (if j < 751 then (if j < 711 then (if j < 671 then (if j = 658 then 0x800016d59da2097cfa4c9c5b299d2f666ae else 0) else (if j = 671 then 0x803ff3725972f5685992d89fc848947ca0c else 0)) else (if j < 712 then (if j = 711 then 0x80001b4d678d28c6217666776819e47e50c else 0) else (if j = 712 then 0x800019895b9fe976ed6b64f5c801ed80d1d else 0))) else (if j < 764 then (if j < 763 then (if j = 751 then 0x8008dffccb5ae934fdf674b0084dd77456d else 0) else (if j = 763 then 0x80001c61ac70ea45f55061b89811e08010b else 0)) else (if j < 765 then (if j = 764 then 0x80001eb9bc4868d5299767b8d851c979d0e else 0) else (if j = 765 then 0x80001e52033aabc5616462f88839d87dd0f else 0)))) else (if j < 772 then (if j < 770 then (if j < 769 then (if j = 768 then 0x80001a119a8fa9c6fd425f3717e9ed8411a else 0) else (if j = 769 then 0x80001d2d7572a5c591b06a77a859d278d0f else 0)) else (if j < 771 then (if j = 770 then 0x80001b05778a6556a19c66f5f839dc7d125 else 0) else (if j = 771 then 0x800019559d93e856d97c62b5580df482120 else 0))) else (if j < 775 then (if j < 773 then (if j = 772 then 0x80001a51cc772856ed7e60f5c809f382920 else 0) else (if j = 773 then 0x80001969bc8aa6b7717360352801ed83931 else 0)) else (if j < 776 then (if j = 775 then 0x80001b31a9866905ad6f62f73829eb8010a else 0) else (if j < 777 then (if j = 776 then 0x80001b71aa7d2596459563f6483ddd7e525 else 0) else (if j = 777 then 0x80001ae5e77b68d6813f5c369811ee83128 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 555 oHint uHint (555+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 555 oHint uHint (555+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 555 oHint uHint (555+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 555 oHint uHint (555+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 555 oHint uHint (555+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 555 oHint uHint (555+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 555 oHint uHint (555+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 555 oHint uHint (555+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 555 oHint uHint (555+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 555 oHint uHint (555+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 555 oHint uHint (555+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 555 oHint uHint (555+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 555 oHint uHint (555+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 555 oHint uHint (555+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 555 oHint uHint (555+k)) 224 4 := by
  decide +kernel


theorem checked : Rows 555 556 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224))))

end Row555

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
