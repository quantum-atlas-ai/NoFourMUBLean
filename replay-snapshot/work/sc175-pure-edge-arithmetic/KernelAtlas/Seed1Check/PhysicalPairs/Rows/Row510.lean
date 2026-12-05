import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row510

private def oHint (j : Nat) : Nat := (if j < 624 then (if j < 621 then (if j < 620 then (if j = 619 then 0x8fb456e52fffdf189ce7ae0d699f1e74d29 else 0) else (if j = 620 then 0x86f666c501ffdcea34d4bc8b39eb0e7e8ed else 0)) else (if j < 622 then (if j = 621 then 0x91f4370d2bffe07890cead0d099f3272929 else 0) else (if j < 623 then (if j = 622 then 0x95f2f6952fffe15864e8a20ec9d7556ad27 else 0) else (if j = 623 then 0x9433c6dd32ffde6888f8a5cf89c3486a51e else 0)))) else (if j < 627 then (if j < 625 then (if j = 624 then 0x8a7406790fffdea90d0baa8d69d7277a90b else 0) else (if j < 626 then (if j = 625 then 0x8e34267d01ffdd899109a6cf8a13516d8f2 else 0) else (if j = 626 then 0x8bb536f4f8ffdd59d0e4b14d69eb3f73cef else 0))) else (if j < 628 then (if j = 627 then 0x8af3f6b4fdffdfe938eeab4d19cf3379109 else 0) else (if j < 629 then (if j = 628 then 0x9932570135ffe047990e975109af746452e else 0) else (if j = 629 then 0x8f72c6590bffdff8d9139fcf19f3517190d else 0)))))

private def uHint (j : Nat) : Nat := (if j < 667 then (if j < 608 then (if j < 561 then (if j < 532 then (if j < 518 then (if j = 512 then 0x802e6576178b1bbffca275cea86e46c19d7 else 0) else (if j = 518 then 0x803425e1e290a2effc327acc28d25bc999d else 0)) else (if j < 544 then (if j = 532 then 0x803cf7f95988275b3942775126854cffe2a else 0) else (if j < 556 then (if j = 544 then 0x803ff859328ea7cb8d1d77d4a62143f6238 else 0) else (if j = 556 then 0x80370551cd5861ee31d26d5326e1a2ffdb6 else 0)))) else (if j < 588 then (if j < 574 then (if j = 561 then 0x8037357de45e208de1c46b1336a1aeffdc3 else 0) else (if j < 587 then (if j = 574 then 0x80001c19b79956a5aa0b7889598ddbdaded else 0) else (if j = 587 then 0x8028059a0f97d0cffd1c6e12989dfcbf1fb else 0))) else (if j < 604 then (if j = 588 then 0x802c95522192571ffccd71cf587a30c35e7 else 0) else (if j < 606 then (if j = 604 then 0x8035dffd9b7a11d589fad4575869ea7e942 else 0) else (if j = 606 then 0x80367ffd877fd58515d6d8171881d280d42 else 0))))) else (if j < 660 then (if j < 616 then (if j < 609 then (if j = 608 then 0x803ffbf92a0f6da7ced6acd226ed12b1e8f else 0) else (if j < 611 then (if j = 609 then 0x803ffc55150fad7892a6aa9446e124a9a89 else 0) else (if j = 611 then 0x803ffc55550b6a784eb8b01226b136ab289 else 0))) else (if j < 617 then (if j = 616 then 0x803ffcd932132ba8468aae5216a525b068f else 0) else (if j < 659 then (if j = 617 then 0x803ffc492c182de74ebaa996a6752ca169a else 0) else (if j = 659 then 0x803ff7f6fb8b8ef7f5ea6ce5d5d2889699f else 0)))) else (if j < 664 then (if j < 662 then (if j = 660 then 0x803ff7df297bd597b1ab6b2916ca4196979 else 0) else (if j < 663 then (if j = 662 then 0x803ff8a2e8998bd7e9d067a41596ae9d5a2 else 0) else (if j = 663 then 0x803ff7b2e69a8b57fe0e6ce4255ab79b198 else 0))) else (if j < 665 then (if j = 664 then 0x803ff853078c5127bdb067e636427a9cd87 else 0) else (if j < 666 then (if j = 665 then 0x803ff8ff098f4ee7a1a167a645f2799a1a8 else 0) else (if j = 666 then 0x803ff8830093cc880dc46865b5ea929b991 else 0)))))) else (if j < 729 then (if j < 721 then (if j < 704 then (if j < 668 then (if j = 667 then 0x803ff8971f88d2879d88662946825e96d81 else 0) else (if j < 669 then (if j = 668 then 0x803ff8131a85d26779c46d69b60e579019a else 0) else (if j = 669 then 0x803ff796eb9a8f1736066f2555669c9d18c else 0))) else (if j < 714 then (if j = 704 then 0x80347ce801c759469a6f8557c6da2ea8df3 else 0) else (if j < 720 then (if j = 714 then 0x800b1ffd2c25e845de4c7dd4f781b1a7e81 else 0) else (if j = 720 then 0x803fffbaac0723874546345babbd76f593b else 0)))) else (if j < 726 then (if j < 722 then (if j = 721 then 0x803abfbab20066f6b1463c1bab8d64e796e else 0) else (if j < 725 then (if j = 722 then 0x80395f66900064f70d87415c5b6d7adcd6d else 0) else (if j = 725 then 0x803f3ffe8a1266c6692a389a5b9977f2552 else 0))) else (if j < 727 then (if j = 726 then 0x803fff66521664b7595d39da5b8987ef150 else 0) else (if j < 728 then (if j = 727 then 0x8038cffe780327c67965431a9b7568e117e else 0) else (if j = 728 then 0x803dbffe4f0fe7865d65371a7b698ee6978 else 0))))) else (if j < 735 then (if j < 732 then (if j < 730 then (if j = 729 then 0x803e2ffe2f08e686f58b399a1b9d8ae616f else 0) else (if j < 731 then (if j = 730 then 0x80342fe67f006935e97c48db4b2569d3da2 else 0) else (if j = 731 then 0x80323fa238006886a1b14e5a5af176cd5b5 else 0))) else (if j < 733 then (if j = 732 then 0x803fffaa6119a4c6616e399a8b79a1ea14a else 0) else (if j < 734 then (if j = 733 then 0x803b2ffe4c0766666d9b409a9b798ddd971 else 0) else (if j = 734 then 0x803f3ffe371667f639653d58aba18dead5e else 0)))) else (if j < 738 then (if j < 736 then (if j = 735 then 0x803ffff60d2268d575853857fb71b7e5574 else 0) else (if j < 737 then (if j = 736 then 0x80373ffe29102915ad9f47196b218fd5d9b else 0) else (if j = 737 then 0x803ffede0632a78661693b98cb29b9e3972 else 0))) else (if j < 739 then (if j = 738 then 0x803fff55eb1d68f6b5903ed78bb19fe456e else 0) else (if j < 740 then (if j = 739 then 0x803dcffe0a1baab60d5b3c57cb758de7586 else 0) else (if j = 740 then 0x803ebffdf41f2b55917a40d60bad9be6977 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 510 oHint uHint (510+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 510 oHint uHint (510+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 510 oHint uHint (510+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 510 oHint uHint (510+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 510 oHint uHint (510+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 510 oHint uHint (510+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 510 oHint uHint (510+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 510 oHint uHint (510+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 510 oHint uHint (510+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 510 oHint uHint (510+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 510 oHint uHint (510+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 510 oHint uHint (510+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 510 oHint uHint (510+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 510 oHint uHint (510+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 510 oHint uHint (510+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 510 oHint uHint (510+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 510 oHint uHint (510+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 510 oHint uHint (510+k)) 272 1 := by
  decide +kernel


theorem checked : Rows 510 511 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272)))))

end Row510

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
