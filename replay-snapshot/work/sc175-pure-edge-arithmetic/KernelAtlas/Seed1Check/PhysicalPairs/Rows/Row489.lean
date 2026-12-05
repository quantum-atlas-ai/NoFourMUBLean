import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row489

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 648 then (if j < 568 then (if j < 563 then (if j < 544 then (if j < 531 then (if j = 519 then 0x803ff6e201aa113ac5dcafd4b8930953d7c else 0) else (if j = 531 then 0x800017e2d796954ad0cf94271a70efa751c else 0)) else (if j < 551 then (if j = 544 then 0x80001872409799ca710f912699e506a5543 else 0) else (if j < 562 then (if j = 551 then 0x80001b02848d4dc9d5388c2919f4fca3d37 else 0) else (if j = 562 then 0x80001951aa5a218942319316d7460497616 else 0)))) else (if j < 565 then (if j < 564 then (if j = 563 then 0x800018716762e4a9d2349017b751f69a212 else 0) else (if j = 564 then 0x8000186db950a4e9ea229096873a1b98e09 else 0)) else (if j < 566 then (if j = 565 then 0x80001869d661251991d7921776ce2a98a00 else 0) else (if j < 567 then (if j = 566 then 0x80001775e45ca4fa51ea8e9746f6239c1ff else 0) else (if j = 567 then 0x8000193e0b5edfd955d894d6e6ce2499205 else 0))))) else (if j < 573 then (if j < 570 then (if j < 569 then (if j = 568 then 0x800017fa22662409a59e9197b67e3f9a1f9 else 0) else (if j = 569 then 0x80001885d2646169a9fd911786fe0d9ae0d else 0)) else (if j < 571 then (if j = 570 then 0x80001841846866a906218f18172e0f94e14 else 0) else (if j < 572 then (if j = 571 then 0x80001805a371e4e955f38f5896ee0c9860e else 0) else (if j = 572 then 0x800018bd7665e2d91a518ed7b771ed96626 else 0)))) else (if j < 630 then (if j < 581 then (if j = 573 then 0x800018ddbf6f2398adeb92d836da1595a0f else 0) else (if j < 583 then (if j = 581 then 0x8000180222870ded159a9324190524a0195 else 0) else (if j = 583 then 0x8000179a338c477df1bc922469012ea2186 else 0))) else (if j < 631 then (if j = 630 then 0x800016b270829306a70d746f08111c7763c else 0) else (if j < 632 then (if j = 631 then 0x8000185e6b6158586e647b2ed7cd297622d else 0) else (if j = 632 then 0x8000139e839cc72af2f572ef382cf380241 else 0)))))) else (if j < 666 then (if j < 655 then (if j < 650 then (if j < 649 then (if j = 648 then 0x8000170e2984cd3db1bd93e428cd30a1190 else 0) else (if j = 649 then 0x80001736218a865f25b39624c8c917a2195 else 0)) else (if j < 653 then (if j = 650 then 0x80001775fb8d4e5d85a5946358d92fa2993 else 0) else (if j < 654 then (if j = 653 then 0x800017362593c3cf0db594a3b8d131a6180 else 0) else (if j = 654 then 0x800017120e9707ae31c591e4691134a0184 else 0)))) else (if j < 662 then (if j < 656 then (if j = 655 then 0x800696fe2093c01faddd9263f88d4b9d19e else 0) else (if j < 657 then (if j = 656 then 0x8005e6561b9c401fb9e690e3d8a55f9d98c else 0) else (if j = 657 then 0x800a36f6029c801fb9d69162d871699a9a7 else 0))) else (if j < 663 then (if j = 662 then 0x80362781ade91195924d63e10ffd256f184 else 0) else (if j < 665 then (if j = 663 then 0x8036564db3e55145ca9b67608ffd386c576 else 0) else (if j = 665 then 0x803667c9c6e793d5adfd62e1cffd136e991 else 0))))) else (if j < 731 then (if j < 710 then (if j < 669 then (if j = 666 then 0x80361745dce6cf75de4567605ffd286e981 else 0) else (if j = 669 then 0x80369669a1e6d4d4fe9c63e14ffd326d578 else 0)) else (if j < 722 then (if j = 710 then 0x803ff22dd7a19ba613dcd2d9d9061796866 else 0) else (if j < 730 then (if j = 722 then 0x80001aea8a33e2c5666cbe1f04f62365627 else 0) else (if j = 730 then 0x8003ad53070066648e20c51e94ee2a65e0d else 0)))) else (if j < 741 then (if j < 733 then (if j = 731 then 0x80070ceadd0064c5d62cbadeb5962168209 else 0) else (if j < 736 then (if j = 733 then 0x80001ac6b32de2258a66bfdf650e1765220 else 0) else (if j = 736 then 0x80001d1b0102e4b4ae3ecbdf14da1a6320b else 0))) else (if j < 742 then (if j = 741 then 0x8035ce1d8e76d9945662ffdd56d1916dd31 else 0) else (if j < 743 then (if j = 742 then 0x80361e216465d994e2acffde26d5846e92d else 0) else (if j = 743 then 0x8036ae019d7e5884d62dffddc6ad976a93a else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 489 oHint uHint (489+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 489 oHint uHint (489+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 489 oHint uHint (489+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 489 oHint uHint (489+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 489 oHint uHint (489+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 489 oHint uHint (489+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 489 oHint uHint (489+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 489 oHint uHint (489+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 489 oHint uHint (489+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 489 oHint uHint (489+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 489 oHint uHint (489+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 489 oHint uHint (489+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 489 oHint uHint (489+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 489 oHint uHint (489+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 489 oHint uHint (489+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 489 oHint uHint (489+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 489 oHint uHint (489+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 489 oHint uHint (489+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 489 oHint uHint (489+k)) 288 6 := by
  decide +kernel


theorem checked : Rows 489 490 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288)))))

end Row489

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
