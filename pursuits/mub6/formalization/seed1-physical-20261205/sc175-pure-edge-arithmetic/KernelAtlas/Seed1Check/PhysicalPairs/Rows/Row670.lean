import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row670

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 711 then (if j < 700 then (if j < 697 then (if j < 691 then (if j = 688 then 0x80001c8a32365f163a579de6b6e5896ca29 else 0) else (if j < 693 then (if j = 691 then 0x80001b327f391b06b2759e2705fd9b72e33 else 0) else (if j = 693 then 0x80001c4a27305f36d6609c66f6f58e6de1d else 0))) else (if j < 698 then (if j = 697 then 0x80001bee5b2a9c27127b99e6e60d927b629 else 0) else (if j < 699 then (if j = 698 then 0x80001dd605209f168a749fe7e70d7a68a24 else 0) else (if j = 699 then 0x80001ca62b299eb7025d9b67c6f9946a61c else 0)))) else (if j < 706 then (if j < 701 then (if j = 700 then 0x80001d6a042361a672619d2817957764a1c else 0) else (if j < 705 then (if j = 701 then 0x80001ed5b72a21d61a4c9c6827d18461210 else 0) else (if j = 705 then 0x80001d8a091d9fd6ce729ca93755816261b else 0))) else (if j < 707 then (if j = 706 then 0x80037ffd6225e375926f9ee998717854604 else 0) else (if j < 708 then (if j = 707 then 0x80001a76c2615da645c2abea0835832b26f else 0) else (if j = 708 then 0x80001ac2a96c1846a9dda8a997f1943964a else 0))))) else (if j < 769 then (if j < 764 then (if j < 747 then (if j = 711 then 0x803b2d07970061550dd59b50ac956e28750 else 0) else (if j < 763 then (if j = 747 then 0x800a7ffd1333623632749ba97895a0529eb else 0) else (if j = 763 then 0x8033dd574a0063256dd59a945bfd6c38efe else 0))) else (if j < 765 then (if j = 764 then 0x80306c374600643655d79495eb8981482ca else 0) else (if j < 768 then (if j = 765 then 0x802ddd4f020064c5dde99817bb6570482b9 else 0) else (if j = 768 then 0x80396e174f006044f9eca291dc696e25b37 else 0)))) else (if j < 775 then (if j < 772 then (if j = 769 then 0x80386bb79600628621d19651ec3d8837f0e else 0) else (if j < 773 then (if j = 772 then 0x8033dd731b0060f5be0b9c547bcd753a2f4 else 0) else (if j = 773 then 0x803a1dcb39005e057e18a5518c35852831d else 0))) else (if j < 776 then (if j = 775 then 0x80390d8b7d00626491da9c112c59693073a else 0) else (if j < 777 then (if j = 776 then 0x80388cc365006135c1ea9bd1bc018d38b03 else 0) else (if j = 777 then 0x8036ddcb3200634515e29ed34bdd7a39af7 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 670 oHint uHint (670+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 670 oHint uHint (670+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 670 oHint uHint (670+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 670 oHint uHint (670+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 670 oHint uHint (670+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 670 oHint uHint (670+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 670 oHint uHint (670+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 670 oHint uHint (670+k)) 112 1 := by
  decide +kernel


theorem checked : Rows 670 671 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112)))

end Row670

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
