import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row286

private def oHint (j : Nat) : Nat := (if j < 725 then (if j < 457 then (if j < 447 then (if j < 445 then (if j = 444 then 0x6192db223fa4c22b6576a9231005f799ac8 else 0) else (if j < 446 then (if j = 445 then 0x6352bb4a3ba140ab2da6a922a0060398ec8 else 0) else (if j = 446 then 0x6451fbedf79d424be589a7622005f29f6cc else 0))) else (if j < 448 then (if j = 447 then 0x6491fb3230a4c2cb6578a8629005fd9c2c3 else 0) else (if j < 456 then (if j = 448 then 0x68919c1213a381cb7d6ba861d005f8a26bd else 0) else (if j = 456 then 0x6b521c1a19a3801b358fa761704a05a02b1 else 0)))) else (if j < 721 then (if j < 504 then (if j = 457 then 0x6a11dba635a3818af18aab217006079eeb7 else 0) else (if j < 720 then (if j = 504 then 0x6850fc11e39b831bfd8ba7216005f7a32c5 else 0) else (if j = 720 then 0x8ab818f9c3753b75f8e2ffe6b66ad23c83b else 0))) else (if j < 722 then (if j = 721 then 0x8a3739dd8c7d392604e6ffe415e2e43f06b else 0) else (if j < 724 then (if j = 722 then 0x8c75a98986787916150effe3f5e6ea4105e else 0) else (if j = 724 then 0x85ba285e0c6a7e760cb5ffea968ac33781a else 0))))) else (if j < 734 then (if j < 728 then (if j < 726 then (if j = 725 then 0x83fb17ee2d6ebdc66495ffe9f61aee3242a else 0) else (if j < 727 then (if j = 726 then 0x80fa676e5264fdc6c09fffeb268ae02bc23 else 0) else (if j = 727 then 0x85b918861469bb7694b8ffe6a5c70b3404f else 0))) else (if j < 729 then (if j = 728 then 0x82770909e6737976acb8ffe645d2d43a072 else 0) else (if j < 732 then (if j = 729 then 0x82372822176a3a4708c0ffe75606e43405c else 0) else (if j = 732 then 0x85b797f1f96fbc8688cfffe885f2de3a83a else 0)))) else (if j < 738 then (if j < 735 then (if j = 734 then 0x80f906ea62667ce74099ffe9b5a7043003f else 0) else (if j < 737 then (if j = 735 then 0x7f7627e6226fb9e754a2ffe7554ee439874 else 0) else (if j = 737 then 0x78f8678e6c647c47746cffeb55c2d12e457 else 0))) else (if j < 739 then (if j = 738 then 0x7c3746a28e5d3b27f892ffe9958efd2c05e else 0) else (if j < 740 then (if j = 739 then 0x7978e7ea945efb178852ffe9356afa2b871 else 0) else (if j = 740 then 0x7e36f6a6ac5afaf81c78ffe7b4c72031475 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 424 then (if j < 327 then (if j < 322 then (if j < 320 then (if j < 316 then (if j = 311 then 0x80374632078b85cffde6bed8f7127f4ae08 else 0) else (if j = 316 then 0x800017be81859bdbd0cd68a7baa5649c564 else 0)) else (if j < 321 then (if j = 320 then 0x800016d69b85989b993066684aa9779c950 else 0) else (if j = 321 then 0x800017da4e899d0951746766dac5799bd5f else 0))) else (if j < 325 then (if j < 323 then (if j = 322 then 0x800016c252979aba157264a71af58b9b14a else 0) else (if j = 323 then 0x800017ca878e16ac24e06367cae167a0557 else 0)) else (if j < 326 then (if j = 325 then 0x80001776a38a12bb256960686aed71a1948 else 0) else (if j = 326 then 0x800017c64f94d9585dc26166cb25839dd4f else 0)))) else (if j < 416 then (if j < 353 then (if j < 331 then (if j = 327 then 0x8000166a3ea2176a2da06166bb2d989c93c else 0) else (if j = 331 then 0x800018025c9554b9f9885ea70b2d75a294d else 0)) else (if j < 356 then (if j = 353 then 0x803fa55fff5af1e6bc686a7e454db35720b else 0) else (if j = 356 then 0x803ff747ab56ea73999755be35e1a95c632 else 0))) else (if j < 418 then (if j < 417 then (if j = 416 then 0x800016c6629656793de16226fb05949e13e else 0) else (if j = 417 then 0x80001632999c8f3b55a55e283b198fa0531 else 0)) else (if j < 419 then (if j = 418 then 0x80001642b78a504d613a6967e9f195a054b else 0) else (if j = 419 then 0x800015fa639f928c4d6963e6fab99c9f53b else 0))))) else (if j < 437 then (if j < 431 then (if j < 429 then (if j < 426 then (if j = 424 then 0x800014720b842b7881f66b158a16608220f else 0) else (if j = 426 then 0x8000151de68ce808a5f76a964a164f82615 else 0)) else (if j < 430 then (if j = 429 then 0x800014a9d283eaa93dff6b55da125a82210 else 0) else (if j = 430 then 0x80001555b38d2958be026a967a0e5f7e614 else 0))) else (if j < 433 then (if j < 432 then (if j = 431 then 0x80001489979a68c84a406e558a1e5c7b620 else 0) else (if j = 432 then 0x80001575a18fe74926086a96ba164d80618 else 0)) else (if j < 435 then (if j = 433 then 0x80001519968d6798c645709649ea4e7ba25 else 0) else (if j = 435 then 0x8000154d4494e7f91a516f567a025579224 else 0)))) else (if j < 673 then (if j < 439 then (if j < 438 then (if j = 437 then 0x800014f5969f25387a3d6e563a1e467d623 else 0) else (if j = 438 then 0x8000159948a8a457fe6771d709ea4a7662e else 0)) else (if j < 536 then (if j = 439 then 0x800014fd54a2e5b8267a73d639da4d75a35 else 0) else (if j = 536 then 0x803ff64e33916d362d955221087b206d9b2 else 0))) else (if j < 677 then (if j < 675 then (if j = 673 then 0x800014e644c697c6e63d28a87e28ec8aa37 else 0) else (if j = 675 then 0x800014aa15ce59175e292ca81e14ef8aa2f else 0)) else (if j < 679 then (if j = 677 then 0x8000158a0bdad3c6227021691ee0d28923c else 0) else (if j < 719 then (if j = 679 then 0x80001589d2d217d7164c2a67fe38eb8b234 else 0) else (if j = 719 then 0x80010c0c36ffd3d2e2ea28695faca983228 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 286 oHint uHint (286+k)) 496 1 := by
  decide +kernel


theorem checked : Rows 286 287 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240)))) (append_segment (append_segment (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304)) (append_segment (append_segment pass320 pass336) (append_segment pass352 pass368))) (append_segment (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)) (append_segment (append_segment pass448 pass464) (append_segment pass480 pass496)))))

end Row286

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
