import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row582

private def oHint (j : Nat) : Nat := (if j = 634 then 0x84ef954135d9299789a082e60624606a3ff else 0)

private def uHint (j : Nat) : Nat := (if j < 683 then (if j < 663 then (if j < 606 then (if j < 603 then (if j = 601 then 0x80001862058edaa9b99784212980ebb55bb else 0) else (if j < 605 then (if j = 603 then 0x80001795fb8f99a9a1e67f61f97d08b41aa else 0) else (if j = 605 then 0x8000175a20975c28edb681a1f988f5b01c0 else 0))) else (if j < 659 then (if j < 631 then (if j = 606 then 0x80001836059e18c949a081e139c4e5b39bf else 0) else (if j = 631 then 0x8000184e1d449e4a364e64e2f6173681981 else 0)) else (if j < 662 then (if j = 659 then 0x800019115f8994185ee09e9528a503ace55 else 0) else (if j = 662 then 0x80001a055a978fb7e2d3a4d3a8e4eba866f else 0)))) else (if j < 669 then (if j < 665 then (if j < 664 then (if j = 663 then 0x80001931538fd037ef24a11388c0deb226e else 0) else (if j = 664 then 0x80001995688cd397f6c9a114f8bcfda9e5b else 0)) else (if j < 666 then (if j = 665 then 0x80001a0d8a96d2e80a67a21518f51e9ce59 else 0) else (if j = 666 then 0x800019d991944f0802b8a1d3d8e90ca5662 else 0))) else (if j < 675 then (if j < 672 then (if j = 669 then 0x8000190d4d9452c75b1e9f9458d8d6b0a70 else 0) else (if j = 672 then 0x800011ef9e6d9aca4ddf73e25832714c660 else 0)) else (if j < 682 then (if j = 675 then 0x800011ef2e921e09fda1722278269d4f230 else 0) else (if j = 682 then 0x800011b2c5afdd29e9b671e1c84e9350e37 else 0))))) else (if j < 754 then (if j < 743 then (if j < 741 then (if j < 687 then (if j = 683 then 0x80001252bfaf1ac975db72e13862774fe58 else 0) else (if j = 687 then 0x8000123a4ec61ce98dcf72a1186e8c5163e else 0)) else (if j < 742 then (if j = 741 then 0x800019e6269c26d43975a424f96d72695ab else 0) else (if j = 742 then 0x800019de1484650531c7a3e44935a0639b1 else 0))) else (if j < 752 then (if j < 744 then (if j = 743 then 0x80001a56489ca6046d35a925396178635a7 else 0) else (if j = 744 then 0x80001a922390a6036dbaa6a5493d9564599 else 0)) else (if j < 753 then (if j = 752 then 0x8000193a498ca575e966a224a95187661b9 else 0) else (if j = 753 then 0x8000194e6f96667624f6a4a4e9696a671be else 0)))) else (if j < 759 then (if j < 757 then (if j < 756 then (if j = 754 then 0x80001892848f6436ad2ea065495d79675bb else 0) else (if j = 756 then 0x800018fe797a6366a97fa1a53929ab5f5b5 else 0)) else (if j < 758 then (if j = 757 then 0x80001986759aa4355129a4a5a97172659ac else 0) else (if j = 758 then 0x800019ee2e902364b9b2a32519519164da8 else 0))) else (if j < 761 then (if j < 760 then (if j = 759 then 0x800019d66b87e305557ca2261945a76059c else 0) else (if j = 760 then 0x800018ea7f7c64c7792da264893994621c5 else 0)) else (if j < 777 then (if j = 761 then 0x80001952ad94a54674bfa5e5e95d6b639b7 else 0) else (if j = 777 then 0x800018526e802205b1faa01937332e2d640 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 582 oHint uHint (582+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 582 oHint uHint (582+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 582 oHint uHint (582+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 582 oHint uHint (582+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 582 oHint uHint (582+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 582 oHint uHint (582+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 582 oHint uHint (582+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 582 oHint uHint (582+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 582 oHint uHint (582+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 582 oHint uHint (582+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 582 oHint uHint (582+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 582 oHint uHint (582+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 582 oHint uHint (582+k)) 192 9 := by
  decide +kernel


theorem checked : Rows 582 583 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192))))

end Row582

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
