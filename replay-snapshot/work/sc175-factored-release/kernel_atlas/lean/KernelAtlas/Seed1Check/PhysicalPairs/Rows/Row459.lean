import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row459

private def oHint (j : Nat) : Nat := (if j < 625 then (if j < 622 then (if j < 620 then (if j = 619 then 0x9274d6c50bffe327f4f8d24db7bf70780af else 0) else (if j < 621 then (if j = 620 then 0x8af59674efffe07930fddccd580f498107d else 0) else (if j = 621 then 0x93747708feffe4980cd6d10d97d374770af else 0))) else (if j < 623 then (if j = 622 then 0x9933265506ffe577e8f9c20eb82ba86ecaf else 0) else (if j < 624 then (if j = 623 then 0x9634869cfcffe318050fc90f180b986f0a3 else 0) else (if j = 624 then 0x90f3661d09ffe178412cc64e7807867ac9e else 0)))) else (if j < 628 then (if j < 626 then (if j = 625 then 0x92740610dcffe198e92fc50fd86b9e72080 else 0) else (if j < 627 then (if j = 626 then 0x8e74e6c4caffe1692504d1ce8837767947d else 0) else (if j = 627 then 0x9133166cf4ffe2a87d0ac58e881b847a4a0 else 0))) else (if j < 630 then (if j < 629 then (if j = 628 then 0x9af346e4edffe5075d1bb8cfe81bcf69cb2 else 0) else (if j = 629 then 0x95b225f0fdffe2d83d31b90fc857ad72ca3 else 0)) else (if j < 632 then (if j = 630 then 0x81bc59b4c3fed9474d4effc977937f82010 else 0) else (if j = 632 then 0x80b836a4cfffd6c9fd77e9cc68236485c25 else 0)))))

private def uHint (j : Nat) : Nat := (if j < 561 then (if j < 556 then (if j < 554 then (if j = 541 then 0x80397525305fe32f0e12581a3611d2ffd9a else 0) else (if j = 554 then 0x803895ae0b4eddbf39a65cd8d601cbffdae else 0)) else (if j < 559 then (if j = 556 then 0x803934a99b4f246f75dc5c197645c2ffd97 else 0) else (if j < 560 then (if j = 559 then 0x803972cdd862634f6ddc5f994609d4ffd8a else 0) else (if j = 560 then 0x803924462a50e0bf8d925f98b615c7ffda0 else 0)))) else (if j < 714 then (if j < 595 then (if j = 561 then 0x80395515b95ba08f35be5a9995f5ccffda8 else 0) else (if j = 595 then 0x803dd745019be96ffc29a5591a7ebb9c810 else 0)) else (if j < 723 then (if j = 714 then 0x80108ffd1d2d68460a378d5f26d60579233 else 0) else (if j < 766 then (if j = 723 then 0x800b8ffd063826e62234901f263e0f79a42 else 0) else (if j = 766 then 0x800018edbd8a1768ee2f9963ea1d528e14e else 0)))))

private theorem pass000 :
    segment (fun k => checkPair 459 oHint uHint (459+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 459 oHint uHint (459+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 459 oHint uHint (459+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 459 oHint uHint (459+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 459 oHint uHint (459+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 459 oHint uHint (459+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 459 oHint uHint (459+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 459 oHint uHint (459+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 459 oHint uHint (459+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 459 oHint uHint (459+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 459 oHint uHint (459+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 459 oHint uHint (459+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 459 oHint uHint (459+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 459 oHint uHint (459+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 459 oHint uHint (459+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 459 oHint uHint (459+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 459 oHint uHint (459+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 459 oHint uHint (459+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 459 oHint uHint (459+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 459 oHint uHint (459+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 459 oHint uHint (459+k)) 320 4 := by
  decide +kernel


theorem checked : Rows 459 460 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320)))))

end Row459

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
