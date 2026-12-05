import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row492

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 722 then (if j < 649 then (if j < 551 then (if j < 531 then (if j < 519 then (if j = 510 then 0x800018a1615e1c8ae281afea6455b15926e else 0) else (if j = 519 then 0x803ff73dfaab914af9b7ac1a2693343c1e5 else 0)) else (if j < 544 then (if j = 531 then 0x8000183ebf91566a78ec8deb58ed2591d6e else 0) else (if j = 544 then 0x800018c232915a8a29288aa9f8c13394583 else 0))) else (if j < 631 then (if j < 630 then (if j = 551 then 0x80001b5679870e997d4f882dc865318d980 else 0) else (if j = 630 then 0x80001702737f52967b1679b0b7f5136ee3e else 0)) else (if j < 632 then (if j = 631 then 0x800018a6705e97984a6d7ff077c51b6ea2e else 0) else (if j = 632 then 0x800013ee8599c68ac70178f09808ef7823f else 0)))) else (if j < 669 then (if j < 656 then (if j < 655 then (if j = 649 then 0x80001716228a879ef9b290e6481537981c6 else 0) else (if j = 655 then 0x800566d62294001fddd88e65a7e95e955c8 else 0)) else (if j < 657 then (if j = 656 then 0x8004562e1e9cc01feddf8ca5a7f571959b9 else 0) else (if j = 657 then 0x800926da049d001fe1d18d6477d579939cf else 0))) else (if j < 720 then (if j < 710 then (if j = 669 then 0x8038160d93f09494f2a261e56ffd3353da0 else 0) else (if j = 710 then 0x803ff225b8ae58e643ebca57b9a1dea3c8a else 0)) else (if j < 721 then (if j = 720 then 0x80001992165ce3557e7fb160b4523c61e58 else 0) else (if j = 721 then 0x80001b4a7736e474ea5ebc1fa4224461648 else 0))))) else (if j < 733 then (if j < 729 then (if j < 727 then (if j < 725 then (if j = 722 then 0x80001b128331a325227cbcdfe426385f254 else 0) else (if j = 725 then 0x8000194e4858e4457a60b160a456406424c else 0)) else (if j < 728 then (if j = 727 then 0x80001b5aa72765151653bc1f84364461646 else 0) else (if j = 728 then 0x80001a52764522359e5ab960747e3061a42 else 0))) else (if j < 731 then (if j < 730 then (if j = 729 then 0x8000199a6947a1e63e69b4a094b22e60a4a else 0) else (if j = 730 then 0x8003fd5eff006684662dc11ef4623963a34 else 0)) else (if j < 732 then (if j = 731 then 0x80072ce2d80064f5ba36b79f051e2f6562d else 0) else (if j = 732 then 0x8000190e6158a1d5927ab36164662962254 else 0)))) else (if j < 739 then (if j < 735 then (if j < 734 then (if j = 733 then 0x80001acaab2de2755274bda0444e2a5fa4e else 0) else (if j = 734 then 0x8000192e814b2345da60b3e0d4823262a48 else 0)) else (if j < 736 then (if j = 735 then 0x80001a1ea941e0c5965abc6114961a61a3c else 0) else (if j = 736 then 0x80001d0efa03e4d4824cc7df943a295fa39 else 0))) else (if j < 741 then (if j < 740 then (if j = 739 then 0x80001a469a3c6365e637b86064ae3262a35 else 0) else (if j = 740 then 0x80001acec72b63758245bd6074a22561e34 else 0)) else (if j < 742 then (if j = 741 then 0x80371e85837859248248ffde16bd7769157 else 0) else (if j < 743 then (if j = 742 then 0x80376e85596699251a93ffdef6cd6869953 else 0) else (if j = 743 then 0x80380e69957f98150e0fffde969d7d6595f else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 492 oHint uHint (492+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 492 oHint uHint (492+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 492 oHint uHint (492+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 492 oHint uHint (492+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 492 oHint uHint (492+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 492 oHint uHint (492+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 492 oHint uHint (492+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 492 oHint uHint (492+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 492 oHint uHint (492+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 492 oHint uHint (492+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 492 oHint uHint (492+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 492 oHint uHint (492+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 492 oHint uHint (492+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 492 oHint uHint (492+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 492 oHint uHint (492+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 492 oHint uHint (492+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 492 oHint uHint (492+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 492 oHint uHint (492+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 492 oHint uHint (492+k)) 288 3 := by
  decide +kernel


theorem checked : Rows 492 493 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 (append_segment pass192 pass208))) (append_segment (append_segment pass224 pass240) (append_segment pass256 (append_segment pass272 pass288)))))

end Row492

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
