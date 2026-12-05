import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row464

private def oHint (j : Nat) : Nat := (if j < 626 then (if j < 622 then (if j < 620 then (if j = 619 then 0x8cf71710f8ffe0d960bfdf8956df897b4d1 else 0) else (if j < 621 then (if j = 620 then 0x8477a6d8d9ffdddac8bbe988c72363860a0 else 0) else (if j = 621 then 0x8df60764edffe239689adbc9c6ef8b7a0d8 else 0))) else (if j < 624 then (if j < 623 then (if j = 622 then 0x9474d68ceeffe3d934c6cbcb074bc071cd8 else 0) else (if j = 623 then 0x92b686d0ebffe1193ce1d38b3743b770cc4 else 0)) else (if j < 625 then (if j = 624 then 0x8975a66ce3ffdf99d8f2d409f7079e808c2 else 0) else (if j = 625 then 0x8d75e63cbbffdfca5501cf0bf793bc754a4 else 0)))) else (if j < 629 then (if j < 627 then (if j = 626 then 0x8976571cb3ffdefa8ccdda8ab74f917cca7 else 0) else (if j < 628 then (if j = 627 then 0x8934d6d8caffe0ba20cad24a970f957fcca else 0) else (if j = 628 then 0x97b4a71cdaffe3486cf5c04c974bea6b4db else 0))) else (if j < 631 then (if j < 630 then (if j = 629 then 0x8ef3f630d1ffe179b8ffc40be753c477ccc else 0) else (if j = 630 then 0x78fa6a48ebe7d5f8b539ffc936ff428446a else 0)) else (if j < 632 then (if j = 631 then 0x8b3dab9ce9f01e78405dfb83c63fff77477 else 0) else (if j = 632 then 0x757ae734b7ffd17bed3efec82743658b839 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 684 then (if j < 671 then (if j < 537 then (if j = 486 then 0x80001879b5c196b5266c811d94eedd526af else 0) else (if j < 670 then (if j = 537 then 0x803856b5de571a4eadca5196650211ffdfb else 0) else (if j = 670 then 0x803ff8bb01a88fa521e8696db46ad07a1b4 else 0))) else (if j < 678 then (if j = 671 then 0x803ff74723879c1599c56e6fd4e2a3725a5 else 0) else (if j < 680 then (if j = 678 then 0x80001f90be4369a5826a99d9158e677027a else 0) else (if j = 680 then 0x80006ffcc23f262586949919b53e6072684 else 0)))) else (if j < 716 then (if j < 713 then (if j = 684 then 0x800abffcb53f67b5f668909bb5fa4676262 else 0) else (if j < 715 then (if j = 713 then 0x80098ffce24726a50e66901bc5e64278264 else 0) else (if j = 715 then 0x80001f8cc14763b61e8e975ad4ea5c76283 else 0))) else (if j < 718 then (if j < 717 then (if j = 716 then 0x80013ffc8345e6a64e7e985ae50a5b75a79 else 0) else (if j = 717 then 0x80022ffca64ba7b5aa5a945b25365a76e75 else 0)) else (if j < 723 then (if j = 718 then 0x800b8ffcd63b6586326a8edcc5c23d79661 else 0) else (if j = 723 then 0x800c9ffcea3c270606438d1d45de357a658 else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 464 oHint uHint (464+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 464 oHint uHint (464+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 464 oHint uHint (464+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 464 oHint uHint (464+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 464 oHint uHint (464+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 464 oHint uHint (464+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 464 oHint uHint (464+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 464 oHint uHint (464+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 464 oHint uHint (464+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 464 oHint uHint (464+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 464 oHint uHint (464+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 464 oHint uHint (464+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 464 oHint uHint (464+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 464 oHint uHint (464+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 464 oHint uHint (464+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 464 oHint uHint (464+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 464 oHint uHint (464+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 464 oHint uHint (464+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 464 oHint uHint (464+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 464 oHint uHint (464+k)) 304 15 := by
  decide +kernel


theorem checked : Rows 464 465 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 pass256) (append_segment pass272 (append_segment pass288 pass304)))))

end Row464

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
