import KernelAtlas.Seed1Check.PhysicalPairs.ThresholdBridge

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row290

private def oHint (j : Nat) : Nat := (if j < 722 then (if j < 504 then (if j < 447 then (if j < 445 then (if j < 444 then (if j = 443 then 0x63d4da3a2c9c880ae1a2b822a0062593a7f else 0) else (if j = 444 then 0x6654bab630a1864ae187b8a250062496e76 else 0)) else (if j < 446 then (if j = 445 then 0x67d49ada2c9e84fab1aeb961d0062f96274 else 0) else (if j = 446 then 0x68d40b61f49b467b4595b82170061f9b678 else 0))) else (if j < 456 then (if j < 448 then (if j = 447 then 0x6993ead220a206eadd85b8a1b0062b9966f else 0) else (if j = 448 then 0x6c13ab7e0ca045eaf57eb7a15006249da70 else 0)) else (if j < 457 then (if j = 456 then 0x6ed37bbe0ca183bad993b8e0b006309e267 else 0) else (if j < 503 then (if j = 457 then 0x6cd3eb222c9fc58a819ab9e11006319a66c else 0) else (if j = 503 then 0x67d3cb19de94c89b85a8b8e12006209a27e else 0))))) else (if j < 662 then (if j < 506 then (if j < 505 then (if j = 504 then 0x6cd32b8de09a874b5593b8e09006259ee6f else 0) else (if j = 505 then 0x6bd37b39f999c84b1590b960d006249ce74 else 0)) else (if j < 507 then (if j = 506 then 0x6bd3cad61e9b879a9da6bb20d006339866f else 0) else (if j = 507 then 0x79519a62448c8a5a05d0bbddc00633a925a else 0))) else (if j < 669 then (if j < 663 then (if j = 662 then 0x4ccef8798eff41b253aeffd38226fb1a2df else 0) else (if j = 663 then 0x57ced7758cf002b2dbfffb91d2370b236d1 else 0)) else (if j < 720 then (if j = 669 then 0x54ce973d7cf64741c7fff7d2b28eef22ed9 else 0) else (if j < 721 then (if j = 720 then 0x87fa596a026d7ab5b4c3ffe726beb941029 else 0) else (if j = 721 then 0x87391a11cc787825ccc8ffe4462acd43c5b else 0)))))) else (if j < 732 then (if j < 727 then (if j < 725 then (if j < 724 then (if j = 722 then 0x88b779e9c470b875d4f1ffe4562ed445c4b else 0) else (if j = 724 then 0x823ca8fe4b5ffd85c498ffeb86d2a33c008 else 0)) else (if j < 726 then (if j = 725 then 0x807cb8a269653c56187effea6642d137c20 else 0) else (if j = 726 then 0x7c7ca8269559bc866885ffebf6cec32fc14 else 0))) else (if j < 729 then (if j < 728 then (if j = 727 then 0x817a8912516239f640a2ffe6e5f6f139445 else 0) else (if j = 728 then 0x7df8a9922369f886649fffe6c60ab93f064 else 0)) else (if j < 730 then (if j = 729 then 0x7cf8e8d6565eb946a8a9ffe80646ca3804d else 0) else (if j < 731 then (if j = 730 then 0x82f75af1ec6137e5d4d3ffe3655eee44878 else 0) else (if j = 731 then 0x7e36fa626343f7d6b0bdffe43572fe3ac7e else 0))))) else (if j < 736 then (if j < 734 then (if j < 733 then (if j = 732 then 0x807988d233613bb63cb6ffe99622c13f428 else 0) else (if j = 733 then 0x823779121762f93668d8ffe645d2df4144a else 0)) else (if j < 735 then (if j = 734 then 0x7afa880e9757bb96d087ffeab5c6e635032 else 0) else (if j = 735 then 0x78b758f6515fb936f093ffe8856ac43ec66 else 0))) else (if j < 738 then (if j < 737 then (if j = 736 then 0x7db6c9ae475578769cbaffe5752eef41072 else 0) else (if j = 737 then 0x72ba2892a3557b27105bffecb5eab132c48 else 0)) else (if j < 739 then (if j = 738 then 0x74f8c7e2c04d3a177083ffeaf5bee02f84d else 0) else (if j < 740 then (if j = 739 then 0x743a08dac553b9971847ffe9e586dd31068 else 0) else (if j = 740 then 0x7677d82eca4b79d77c71ffe924e2ff36067 else 0)))))))

private def uHint (j : Nat) : Nat := (if j < 417 then (if j < 323 then (if j < 320 then (if j < 316 then (if j = 311 then 0x803806021c93464ffdb8ba59670aa74fdd8 else 0) else (if j = 316 then 0x800017b67c7e5b5cb8bf94a3c869659b984 else 0)) else (if j < 321 then (if j = 320 then 0x800016d6947dd90c7d1791e45875799b96f else 0) else (if j < 322 then (if j = 321 then 0x800017d649829d1a295f8d2358d9779ad80 else 0) else (if j = 322 then 0x800016d24d8fdb2ad55c8ba358f98a9a16d else 0)))) else (if j < 327 then (if j < 325 then (if j = 323 then 0x800017c68286573cfcc790e3b8916a9ed79 else 0) else (if j < 326 then (if j = 325 then 0x800017729982144bf1498ca458b5739f96a else 0) else (if j = 326 then 0x800017ce478d5a2919ab85e3394d819c173 else 0))) else (if j < 331 then (if j = 327 then 0x8000168a3a99d86abd8b87e2f939979b961 else 0) else (if j < 416 then (if j = 331 then 0x80001806548dd61aa56d8763391d76a0973 else 0) else (if j = 416 then 0x800016da5a8e97c9d5c887236925939c961 else 0))))) else (if j < 713 then (if j < 419 then (if j < 418 then (if j = 417 then 0x8000164e8e94113bd98b88e428f5919e954 else 0) else (if j = 418 then 0x80001656ad8291bde5258b64c835909f16e else 0)) else (if j < 429 then (if j = 419 then 0x8000161e6097141cc5508b2338b99b9e55f else 0) else (if j < 536 then (if j = 429 then 0x8000147dd5822a99460f82133922757ea0f else 0) else (if j = 536 then 0x803ff5361998b0f65593699d875754659c1 else 0)))) else (if j < 719 then (if j < 715 then (if j = 713 then 0x80001ac494e817c3c2bd51a56cc8ea85231 else 0) else (if j < 718 then (if j = 715 then 0x80001a18b3e8d5748abb5124ecf4e684e36 else 0) else (if j = 718 then 0x80029d6401d19a541ac75be45c390783625 else 0))) else (if j < 766 then (if j = 719 then 0x80001b906cecd5838ad648661d88cf81e42 else 0) else (if j < 779 then (if j = 766 then 0x8036b501e55ce33ffd39635797fdafdf5d0 else 0) else (if j = 779 then 0x80365529e060e26ffd30679727c1b0df5d2 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 0 16 := by
  exact threshold_segment 290 oHint uHint 0 16 (by decide) (by decide) (by decide +kernel)


private theorem pass016 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 16 16 := by
  exact threshold_segment 290 oHint uHint 16 16 (by decide) (by decide) (by decide +kernel)


private theorem pass032 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 32 16 := by
  exact threshold_segment 290 oHint uHint 32 16 (by decide) (by decide) (by decide +kernel)


private theorem pass048 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 48 16 := by
  exact threshold_segment 290 oHint uHint 48 16 (by decide) (by decide) (by decide +kernel)


private theorem pass064 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 64 16 := by
  exact threshold_segment 290 oHint uHint 64 16 (by decide) (by decide) (by decide +kernel)


private theorem pass080 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 80 16 := by
  exact threshold_segment 290 oHint uHint 80 16 (by decide) (by decide) (by decide +kernel)


private theorem pass096 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 96 16 := by
  exact threshold_segment 290 oHint uHint 96 16 (by decide) (by decide) (by decide +kernel)


private theorem pass112 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 112 16 := by
  exact threshold_segment 290 oHint uHint 112 16 (by decide) (by decide) (by decide +kernel)


private theorem pass128 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 128 16 := by
  exact threshold_segment 290 oHint uHint 128 16 (by decide) (by decide) (by decide +kernel)


private theorem pass144 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 144 16 := by
  exact threshold_segment 290 oHint uHint 144 16 (by decide) (by decide) (by decide +kernel)


private theorem pass160 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 160 16 := by
  exact threshold_segment 290 oHint uHint 160 16 (by decide) (by decide) (by decide +kernel)


private theorem pass176 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 176 16 := by
  exact threshold_segment 290 oHint uHint 176 16 (by decide) (by decide) (by decide +kernel)


private theorem pass192 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 192 16 := by
  exact threshold_segment 290 oHint uHint 192 16 (by decide) (by decide) (by decide +kernel)


private theorem pass208 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 208 16 := by
  exact threshold_segment 290 oHint uHint 208 16 (by decide) (by decide) (by decide +kernel)


private theorem pass224 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 224 16 := by
  exact threshold_segment 290 oHint uHint 224 16 (by decide) (by decide) (by decide +kernel)


private theorem pass240 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 240 16 := by
  exact threshold_segment 290 oHint uHint 240 16 (by decide) (by decide) (by decide +kernel)


private theorem pass256 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 256 16 := by
  exact threshold_segment 290 oHint uHint 256 16 (by decide) (by decide) (by decide +kernel)


private theorem pass272 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 272 16 := by
  exact threshold_segment 290 oHint uHint 272 16 (by decide) (by decide) (by decide +kernel)


private theorem pass288 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 288 16 := by
  exact threshold_segment 290 oHint uHint 288 16 (by decide) (by decide) (by decide +kernel)


private theorem pass304 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 304 16 := by
  exact threshold_segment 290 oHint uHint 304 16 (by decide) (by decide) (by decide +kernel)


private theorem pass320 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 320 16 := by
  exact threshold_segment 290 oHint uHint 320 16 (by decide) (by decide) (by decide +kernel)


private theorem pass336 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 336 16 := by
  exact threshold_segment 290 oHint uHint 336 16 (by decide) (by decide) (by decide +kernel)


private theorem pass352 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 352 16 := by
  exact threshold_segment 290 oHint uHint 352 16 (by decide) (by decide) (by decide +kernel)


private theorem pass368 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 368 16 := by
  exact threshold_segment 290 oHint uHint 368 16 (by decide) (by decide) (by decide +kernel)


private theorem pass384 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 384 16 := by
  exact threshold_segment 290 oHint uHint 384 16 (by decide) (by decide) (by decide +kernel)


private theorem pass400 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 400 16 := by
  exact threshold_segment 290 oHint uHint 400 16 (by decide) (by decide) (by decide +kernel)


private theorem pass416 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 416 16 := by
  exact threshold_segment 290 oHint uHint 416 16 (by decide) (by decide) (by decide +kernel)


private theorem pass432 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 432 16 := by
  exact threshold_segment 290 oHint uHint 432 16 (by decide) (by decide) (by decide +kernel)


private theorem pass448 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 448 16 := by
  exact threshold_segment 290 oHint uHint 448 16 (by decide) (by decide) (by decide +kernel)


private theorem pass464 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 464 16 := by
  exact threshold_segment 290 oHint uHint 464 16 (by decide) (by decide) (by decide +kernel)


private theorem pass480 :
    segment (fun k => checkPair 290 oHint uHint (290+k)) 480 13 := by
  exact threshold_segment 290 oHint uHint 480 13 (by decide) (by decide) (by decide +kernel)


theorem checked : Rows 290 291 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment (append_segment pass048 pass064) (append_segment pass080 pass096))) (append_segment (append_segment (append_segment pass112 pass128) (append_segment pass144 pass160)) (append_segment (append_segment pass176 pass192) (append_segment pass208 pass224)))) (append_segment (append_segment (append_segment (append_segment pass240 pass256) (append_segment pass272 pass288)) (append_segment (append_segment pass304 pass320) (append_segment pass336 pass352))) (append_segment (append_segment (append_segment pass368 pass384) (append_segment pass400 pass416)) (append_segment (append_segment pass432 pass448) (append_segment pass464 pass480)))))

end Row290

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
