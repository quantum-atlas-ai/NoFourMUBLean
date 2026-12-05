import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row456

private def oHint (_ : Nat) : Nat := 0

private def uHint (j : Nat) : Nat := (if j < 561 then (if j < 529 then (if j < 524 then (if j < 522 then (if j < 521 then (if j = 520 then 0x800017c6fa8814daf4f17cecc980f49f17a else 0) else (if j = 521 then 0x800017daa98c57eac1067eab4974f5a2581 else 0)) else (if j < 523 then (if j = 522 then 0x80001916d18854da9cdb7d2d0940ee9f986 else 0) else (if j = 523 then 0x8000188ea97dd78a49387e6c59090d9b58c else 0))) else (if j < 526 then (if j < 525 then (if j = 524 then 0x80001862b390173a11017dec196cf69d18a else 0) else (if j = 525 then 0x8000193ebd84923a39377bacb9110b9d586 else 0)) else (if j < 527 then (if j = 526 then 0x800019eea28455599d1b7dad48e50299d96 else 0) else (if j < 528 then (if j = 527 then 0x800018ee6c8857ba4d2d7f2b191d02a098d else 0) else (if j = 528 then 0x800019967c789729d15b7eac58b11999997 else 0))))) else (if j < 542 then (if j < 538 then (if j < 530 then (if j = 529 then 0x800018ee71891a19c52180eb6911019b599 else 0) else (if j = 530 then 0x800018624d88da599d6e80aa090d1d9b597 else 0)) else (if j < 541 then (if j = 538 then 0x800018d9ba5a64093e178fd836f60599219 else 0) else (if j = 541 then 0x800018897762e5095e368d593711ec99625 else 0))) else (if j < 556 then (if j < 554 then (if j = 542 then 0x80001819d36966b8d9df9059269e1d9760e else 0) else (if j = 554 then 0x800018ae21576329b1b893979686299d200 else 0)) else (if j < 559 then (if j = 556 then 0x80001839d356e6c9c1e88f9866b21e9ae0a else 0) else (if j < 560 then (if j = 559 then 0x80001755ef63a5e995e98c9926b2199a611 else 0) else (if j = 560 then 0x800017f24156a54a05929118064a409ddf9 else 0)))))) else (if j < 602 then (if j < 592 then (if j < 585 then (if j < 575 then (if j = 561 then 0x80001865e25ee439b9d8909896a2129d20a else 0) else (if j = 575 then 0x803ff70d798f95ccadfdc757b83e2a4ddfc else 0)) else (if j < 589 then (if j = 585 then 0x800a653e7397d06ffcd57f2658fd4c9d9b4 else 0) else (if j = 589 then 0x800215aa74a28eaffcaa7927f98d24a7d90 else 0))) else (if j < 599 then (if j < 593 then (if j = 592 then 0x8003058a5ca10fdffcbc7927b94534a35a6 else 0) else (if j = 593 then 0x800be65e48974d0ffcee7fe628c149989d8 else 0)) else (if j < 600 then (if j = 599 then 0x80001a427d81d359f93e7d2c58c50b9e193 else 0) else (if j < 601 then (if j = 600 then 0x8000193e82911549b12f7d6b6941029dd8f else 0) else (if j = 601 then 0x800019ea4e7f58798d5580ab88a9149a5a1 else 0))))) else (if j < 658 then (if j < 604 then (if j < 603 then (if j = 602 then 0x80001a167a7f93a961767d2c38b12199996 else 0) else (if j = 603 then 0x800019762b7f18c96d97802a28a93099d9f else 0)) else (if j < 605 then (if j = 604 then 0x80001b26627fd24941677dec58751b9a5a0 else 0) else (if j < 606 then (if j = 605 then 0x8000193e41889a78ed6e81aa68e11d981a2 else 0) else (if j = 606 then 0x800019ce3c8f9789315280aa78fd0d9bd9d else 0)))) else (if j < 671 then (if j < 670 then (if j = 658 then 0x803d251948958b8ffe61af1937ee8e48a10 else 0) else (if j = 670 then 0x803ff4360fa6dd943f60c7da59a5e696c92 else 0)) else (if j < 766 then (if j = 671 then 0x803ff291e69ce465bb4ecb98f9e9be9fc92 else 0) else (if j < 778 then (if j = 766 then 0x80373e71ae6956662e20ffe047c52466d4d else 0) else (if j = 778 then 0x80376e859f69d884c260ffdf67ed206a949 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 456 oHint uHint (456+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 456 oHint uHint (456+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 456 oHint uHint (456+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 456 oHint uHint (456+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 456 oHint uHint (456+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 456 oHint uHint (456+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 456 oHint uHint (456+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 456 oHint uHint (456+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 456 oHint uHint (456+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 456 oHint uHint (456+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 456 oHint uHint (456+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 456 oHint uHint (456+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 456 oHint uHint (456+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 456 oHint uHint (456+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 456 oHint uHint (456+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 456 oHint uHint (456+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 456 oHint uHint (456+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 456 oHint uHint (456+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 456 oHint uHint (456+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 456 oHint uHint (456+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 456 oHint uHint (456+k)) 320 7 := by
  decide +kernel


theorem checked : Rows 456 457 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 (append_segment pass048 pass064))) (append_segment (append_segment pass080 pass096) (append_segment pass112 (append_segment pass128 pass144)))) (append_segment (append_segment (append_segment pass160 pass176) (append_segment pass192 (append_segment pass208 pass224))) (append_segment (append_segment pass240 (append_segment pass256 pass272)) (append_segment pass288 (append_segment pass304 pass320)))))

end Row456

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
