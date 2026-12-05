import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row240

private def oHint (j : Nat) : Nat := (if j < 432 then (if j < 426 then (if j < 423 then (if j < 296 then (if j = 295 then 0x822f886de569bff55cf84a5a0636d7c3dba else 0) else (if j = 296 then 0x826fd7f9f874fff514e84e59c60ae8c25ad else 0)) else (if j < 424 then (if j = 423 then 0x65b44a38a95b6d7ec4ec7e991cc33584001 else 0) else (if j < 425 then (if j = 424 then 0x5ef2ba9cab5469eef1168a981bf71d8ec01 else 0) else (if j = 425 then 0x57b28b24a14faabf24fc92576bfaf992801 else 0)))) else (if j < 429 then (if j < 427 then (if j = 426 then 0x69341a08456d2cee5d37731b0d5f367d801 else 0) else (if j < 428 then (if j = 427 then 0x6a332a48017dec1e0549765d4d3f2277408 else 0) else (if j = 428 then 0x6ff3f9b8137e6bae11586f9d1d934273001 else 0))) else (if j < 430 then (if j = 429 then 0x5cf25adc6759ea4ec13d8598ec530e8ec01 else 0) else (if j < 431 then (if j = 430 then 0x5db1bb201b6aa9de9148885b3c4afd87801 else 0) else (if j = 431 then 0x6ab16a30018268ddb180791d9c9f127ac1f else 0))))) else (if j < 438 then (if j < 435 then (if j < 433 then (if j = 432 then 0x67f23a3801796c5da973715cdd5b077b824 else 0) else (if j < 434 then (if j = 433 then 0x6a722a100177eb1dbd8d71dced6b167881b else 0) else (if j = 434 then 0x6dafc9ec0185eaacb9a471deccfee673c5a else 0))) else (if j < 436 then (if j = 435 then 0x69ee6a3c0183a8fcadb6785e7c5ad07b068 else 0) else (if j < 437 then (if j = 436 then 0x75f099280199e8dc69b36bdfbd2b046c05a else 0) else (if j = 437 then 0x7571e8fc01946aeca1a8659efdb7116cc4c else 0)))) else (if j < 612 then (if j < 439 then (if j = 438 then 0x762e591001a068fb61dd6b60acded06bc95 else 0) else (if j < 440 then (if j = 439 then 0x73af293c0198683c15d16e5fece2e76e872 else 0) else (if j = 440 then 0x7df3167c01c6eb6a71fc59614edb175b050 else 0))) else (if j < 613 then (if j = 612 then 0x6a4ed72670e0401dd0bd696400eadded145 else 0) else (if j < 614 then (if j = 613 then 0x6b90c7869ed8001c64f46ca321eac5e0551 else 0) else (if j = 614 then 0x705187be9fcd401ba53f69a3224ebed8d6b else 0))))))

private def uHint (j : Nat) : Nat := (if j < 531 then (if j < 443 then (if j < 320 then (if j < 290 then (if j < 267 then (if j = 266 then 0x800019be7486e87449678fe597f2b36691d else 0) else (if j = 267 then 0x800019f24b88a8e3ed8b90e4d812ae6791d else 0)) else (if j < 300 then (if j = 290 then 0x8000196a239d2495a15c942467c69c69139 else 0) else (if j < 316 then (if j = 300 then 0x800576a2088f401c031b8e20c7bd927e249 else 0) else (if j = 316 then 0x80396e91975f9d936694ffd3a8416385d3a else 0)))) else (if j < 326 then (if j < 321 then (if j = 320 then 0x803a0e7db16255a2c71fffd2182d6c8d132 else 0) else (if j < 322 then (if j = 321 then 0x803acecd8e5b9b522314ffd2c891648792d else 0) else (if j = 322 then 0x803afe1d816d1332fb58ffd2a81d678dd30 else 0))) else (if j < 336 then (if j = 326 then 0x803cce85b0645211cf90ffd2185d718d121 else 0) else (if j < 378 then (if j = 336 then 0x800836aa0391c01be71a8a2087d1a67ca4a else 0) else (if j = 378 then 0x803ff4c5477ca09cd655446736f226c358b else 0))))) else (if j < 457 then (if j < 445 then (if j < 444 then (if j = 443 then 0x800019a12f8768267220584fa7b2c39ae86 else 0) else (if j = 444 then 0x800019c9389b6436cde8528fb806bb9c68b else 0)) else (if j < 446 then (if j = 445 then 0x80001a413f91e385de2b56ce97dab39b2a2 else 0) else (if j < 447 then (if j = 446 then 0x80001950f09266278a244fd0c7d6b99d28e else 0) else (if j = 447 then 0x800019456389a4c745fc57d0c7cab69ce76 else 0)))) else (if j < 505 then (if j < 503 then (if j = 457 then 0x800018ed589763264e3d564fa80eaf9a68d else 0) else (if j < 504 then (if j = 503 then 0x80001944e37a6ae746565610c782c19ba88 else 0) else (if j = 504 then 0x800018d5297ea6b7f2365551d79ab59de77 else 0))) else (if j < 506 then (if j = 505 then 0x800018151889e8277a50551177d6bb9aa77 else 0) else (if j < 507 then (if j = 506 then 0x800018d95582e785ea695ccfd7bab698287 else 0) else (if j = 507 then 0x80001849868e62074e346313981a8b8d672 else 0)))))) else (if j < 696 then (if j < 551 then (if j < 537 then (if j < 532 then (if j = 531 then 0x8000159e636423f90a294bdab7d61c9da9e else 0) else (if j = 532 then 0x80001636136865c87a4750db57e6149ae8f else 0)) else (if j < 541 then (if j = 537 then 0x800018fe0e575e579a8d4e9e55fe4a9f695 else 0) else (if j < 544 then (if j = 541 then 0x80001791b559e43832b350dd164e3b9ee9e else 0) else (if j = 544 then 0x80001675bf706708f63858db781e0799672 else 0)))) else (if j < 692 then (if j < 658 then (if j = 551 then 0x800017fa05689e887658535d0831fa97e7a else 0) else (if j < 690 then (if j = 658 then 0x8000159d6490a0ad15a0975f18fa8d7d8f5 else 0) else (if j = 690 then 0x800017698b9556ca1e4c80cfd8a9beab666 else 0))) else (if j < 693 then (if j = 692 then 0x80001941259f125a3258804cc959adaf270 else 0) else (if j < 695 then (if j = 693 then 0x80001a29019556e99e477f8ec951adaae67 else 0) else (if j = 695 then 0x80001b6c90a695493e547a8d49d9a5abe76 else 0))))) else (if j < 702 then (if j < 698 then (if j < 697 then (if j = 696 then 0x800018c15d9317295a5a7e0fc8d9c2a7e71 else 0) else (if j = 697 then 0x800019394b8b5579de66838f2901b0a866d else 0)) else (if j < 699 then (if j = 698 then 0x80001b48d08f97392a5e7e4ec971ada8a6e else 0) else (if j < 700 then (if j = 699 then 0x80001b6c7f9f56693a727a4dc96da9aba86 else 0) else (if j = 700 then 0x80019d8c01a796389a7379cd7a2d9ea9675 else 0)))) else (if j < 746 then (if j < 706 then (if j = 702 then 0x80001be881a713f8a67c784ce9b9aeaa689 else 0) else (if j < 742 then (if j = 706 then 0x800cfe7c019cda17367c76d3a9c1be99659 else 0) else (if j = 742 then 0x80001971224c65e5a38a8a69a60a7f75968 else 0))) else (if j < 747 then (if j = 746 then 0x800c2f54018b19a75e8a719289ddbf9d26a else 0) else (if j < 751 then (if j = 747 then 0x800f9f34018e9a87367f74148991c998a5b else 0) else (if j = 751 then 0x8010dffce24a5f16fe4671976991d493a42 else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 240 oHint uHint (240+k)) 528 15 := by
  decide +kernel


theorem checked : Rows 240 241 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256))))) (append_segment (append_segment (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 pass384))) (append_segment (append_segment (append_segment pass400 pass416) (append_segment pass432 pass448)) (append_segment (append_segment pass464 pass480) (append_segment pass496 (append_segment pass512 pass528))))))

end Row240

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
