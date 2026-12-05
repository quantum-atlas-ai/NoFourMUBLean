import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row234

private def oHint (j : Nat) : Nat := (if j < 433 then (if j < 427 then (if j < 425 then (if j < 424 then (if j = 423 then 0x5db2dadc9762e90ec4fc999d6b96f07bc01 else 0) else (if j = 424 then 0x57718b34935b666ef124a19c0b02dd87401 else 0)) else (if j < 426 then (if j = 425 then 0x50315bcc8557670f3105aadb4af2b68bc01 else 0) else (if j = 426 then 0x60f25aac3e72a82e59488e9f4c22f076c01 else 0))) else (if j < 430 then (if j < 429 then (if j = 427 then 0x61712ae40182a74df15d92e12bd6da71c0f else 0) else (if j = 429 then 0x55b0fb745560669ebd4a9cdccb5acc88001 else 0)) else (if j < 431 then (if j = 430 then 0x55303bc00870a5ee9556a21ecb26ba82401 else 0) else (if j < 432 then (if j = 431 then 0x62af9abc018664dd999291a10b72d376025 else 0) else (if j = 432 then 0x60305ad8017da7cdad818ba09c26c476423 else 0))))) else (if j < 438 then (if j < 435 then (if j < 434 then (if j = 433 then 0x62f04a98017be6fdbd9b8a208c4ed672c1b else 0) else (if j = 434 then 0x662e1a70018926bcc9af89e1cbe6ae6fc58 else 0)) else (if j < 436 then (if j = 435 then 0x636ccab40186a59cb1c18d213b629b77c67 else 0) else (if j < 437 then (if j = 436 then 0x6e6f09b4019c64ec75c08322ec0ed267854 else 0) else (if j = 437 then 0x6d3049a40196667cbdb67ea26c92db68042 else 0)))) else (if j < 440 then (if j < 439 then (if j = 438 then 0x6f2ce99801a1656b85e680a32bdea66908b else 0) else (if j = 439 then 0x6cada9bc019a24bc2ddb83629beab96b46b else 0)) else (if j < 613 then (if j = 440 then 0x747106f801c3274ae61273a38da2e75ac42 else 0) else (if j < 614 then (if j = 613 then 0x6810779297db801c60eb6fe521a2bdded47 else 0) else (if j = 614 then 0x6d9137ca9ccfc01ba1376ba4c20eb9d7965 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 506 then (if j < 443 then (if j < 305 then (if j < 290 then (if j < 267 then (if j = 266 then 0x800019fe7c8468a4355a952987ea9359121 else 0) else (if j = 267 then 0x80001a2a4f86e923d9819668c7fe8d5ad22 else 0)) else (if j < 299 then (if j = 290 then 0x800019b2269b64e5914d99a807aa7e5d93c else 0) else (if j = 299 then 0x800017764a7f833a6717986677c11f7425d else 0))) else (if j < 326 then (if j < 321 then (if j = 305 then 0x800016223081c3fadf5295e6f7891b7626a else 0) else (if j = 321 then 0x803aff09785b9c727af3ffd778092283158 else 0)) else (if j < 333 then (if j = 326 then 0x803cded195651341ff76ffd767d12b8754d else 0) else (if j < 378 then (if j = 333 then 0x800016f6038b44db130a9625d7c93d71a5c else 0) else (if j = 378 then 0x803ff5690b7de2bc5a60532d966e02b6d61 else 0))))) else (if j < 447 then (if j < 445 then (if j < 444 then (if j = 443 then 0x800019693785e7b6962e5997181a888aa6f else 0) else (if j = 444 then 0x800019893f9a23b6f5f75497286a7f8be72 else 0)) else (if j < 446 then (if j = 445 then 0x80001a054590a3260e385796384a788aa89 else 0) else (if j = 446 then 0x80001918f691a5a7ae3351d7f846808ce75 else 0))) else (if j < 503 then (if j < 457 then (if j = 447 then 0x800019116b88a447660a5997f82e7c8ce60 else 0) else (if j = 457 then 0x800018b15d9662c6824957571872758a676 else 0)) else (if j < 504 then (if j = 503 then 0x8000190ce979aa776a645757f7f2888b272 else 0) else (if j < 505 then (if j = 504 then 0x800018a52e7e26380e435718c8027d8de61 else 0) else (if j = 505 then 0x800017dd1d8967c79e5d56987836838b261 else 0)))))) else (if j < 700 then (if j < 541 then (if j < 532 then (if j < 531 then (if j = 506 then 0x8000189d5a81e73616755d17181e7e88a72 else 0) else (if j = 531 then 0x800015ea6060e308d24148e057f1f294a97 else 0)) else (if j < 537 then (if j = 532 then 0x800016960f6464d83a624de0f7f9e89228b else 0) else (if j = 537 then 0x800018a222571d77ca934ba2d6be0d95691 else 0))) else (if j < 551 then (if j < 544 then (if j = 541 then 0x80001719c759e39862bc4d21d719f99529a else 0) else (if j = 544 then 0x800016bdbc6ca628c651559fc819e994670 else 0)) else (if j < 658 then (if j = 551 then 0x80001869fb655d58327750a2484dce8fe78 else 0) else (if j < 692 then (if j = 658 then 0x80001605738c9e5cb5c49da1a85e6b73d23 else 0) else (if j = 692 then 0x80001911359b543a06517dd3596d87a2e65 else 0))))) else (if j < 743 then (if j < 741 then (if j < 706 then (if j = 700 then 0x8000cdac01a517886a6c78930a856c9e66a else 0) else (if j = 706 then 0x800c5ea0019adad7127876d72a119991e51 else 0)) else (if j < 742 then (if j = 741 then 0x8000191542686674eb3692ed75ba6266d75 else 0) else (if j = 742 then 0x800019910d4965e56bb294ae95b66366d5e else 0))) else (if j < 747 then (if j < 746 then (if j = 743 then 0x800019b177686305a6e3966cb5ce4b6c171 else 0) else (if j = 746 then 0x800b4f7c0188da57428671165a359695260 else 0)) else (if j < 751 then (if j = 747 then 0x800edf5c018bdb17227d73d7b9dda591e54 else 0) else (if j < 758 then (if j = 751 then 0x80104ffcf4465fa6ee3d725a69ddb48ca38 else 0) else (if j = 758 then 0x800019a1565c62b5275c932e459a586a56c else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 234 oHint uHint (234+k)) 544 5 := by
  decide +kernel


theorem checked : Rows 234 235 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 (append_segment pass240 pass256))))) (append_segment (append_segment (append_segment (append_segment pass272 pass288) (append_segment pass304 pass320)) (append_segment (append_segment pass336 pass352) (append_segment pass368 (append_segment pass384 pass400)))) (append_segment (append_segment (append_segment pass416 pass432) (append_segment pass448 pass464)) (append_segment (append_segment pass480 pass496) (append_segment pass512 (append_segment pass528 pass544))))))

end Row234

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
