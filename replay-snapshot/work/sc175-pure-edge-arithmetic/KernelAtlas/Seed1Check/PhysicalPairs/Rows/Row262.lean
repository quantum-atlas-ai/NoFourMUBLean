import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row262

private def oHint (j : Nat) : Nat := (if j < 606 then (if j < 603 then (if j < 601 then (if j = 599 then 0x53b24ffd489705146af098de36c5195e37d else 0) else (if j < 602 then (if j = 601 then 0x4ef02ffd20944ae40adf9a1ee694fe66373 else 0) else (if j = 602 then 0x4fb04ffd5c93c5e43ee9909e069d2266381 else 0))) else (if j < 604 then (if j = 603 then 0x4baefffd2b90093496de925ed6ad0265b8a else 0) else (if j < 605 then (if j = 604 then 0x4cf13ffd6b9884f42ada90de2711146736d else 0) else (if j = 605 then 0x4a6d2ffd16904e13c2d78f214631016f769 else 0)))) else (if j < 746 then (if j < 607 then (if j = 606 then 0x4aaddffd21950b2412d48a61f68d0e6d758 else 0) else (if j < 706 then (if j = 607 then 0x45ef3ffd44950a53decb8fde76f8ea6cf84 else 0) else (if j = 706 then 0x988ebffc73559eeb2d80ecd4c449faae937 else 0))) else (if j < 748 then (if j < 747 then (if j = 746 then 0x9d4d4f58fa3c5f4c0949ffd1c3a5e3b493e else 0) else (if j = 747 then 0x9f4f8ffce12fa0bb7d78f05354b1ffae91c else 0)) else (if j < 749 then (if j = 748 then 0x9fcecf61073720cbbd4bffd0d411f0ae53e else 0) else (if j = 749 then 0xa10fede57e2b608c3d46ffd07479e0a994c else 0)))))

private def uHint (j : Nat) : Nat := (if j < 389 then (if j < 283 then (if j < 271 then (if j < 268 then (if j < 267 then (if j = 266 then 0x80001e72244d1f4501dae2a5b2d9fd4225b else 0) else (if j = 267 then 0x80001e76044d6074bdf6e36512ba0442264 else 0)) else (if j < 269 then (if j = 268 then 0x80001eae1850206471dde665c26dfd42665 else 0) else (if j < 270 then (if j = 269 then 0x80001e8e194260752deae3a6129a013fe67 else 0) else (if j = 270 then 0x80001f9df54aa094c1c1f0dfd3c5cc42e74 else 0)))) else (if j < 278 then (if j < 274 then (if j = 271 then 0x80001d5df648a2955214d3e5d2f21846664 else 0) else (if j = 274 then 0x800019b5be6d6c5236cb5d32f5a68654a1f else 0)) else (if j < 279 then (if j = 278 then 0x800019c1ab6730a232b15b33959a9450a21 else 0) else (if j < 282 then (if j = 279 then 0x800019b5b575f4f1f23d547375ca9455a1e else 0) else (if j = 282 then 0x800019c9a86e72a172a655f3e58e9d5122a else 0))))) else (if j < 290 then (if j < 285 then (if j < 284 then (if j = 283 then 0x800019c1cd69f1424e745a74655e9854213 else 0) else (if j = 284 then 0x8000199da97bb97229e74db3b5eea355a1d else 0)) else (if j < 287 then (if j = 285 then 0x800019a1a07eb881be0d4cb325f2aa55622 else 0) else (if j < 289 then (if j = 287 then 0x80001daa064aa2251202da66529e0d45667 else 0) else (if j = 289 then 0x80001de6334ba0551ddbdee742720144260 else 0)))) else (if j < 310 then (if j < 291 then (if j = 290 then 0x80001f5a1045e1a4cdb7ee256245fb3de69 else 0) else (if j < 292 then (if j = 291 then 0x800019e19971f492aa3658f265da9a5361c else 0) else (if j = 292 then 0x80001b418d8ad7a8e5c65f23cb7db75ce3f else 0))) else (if j < 347 then (if j = 310 then 0x8000195de270b5e359d553b465ae9659607 else 0) else (if j < 373 then (if j = 347 then 0x80001839589521a951d3a4d583aa9583683 else 0) else (if j = 373 then 0x8000166a1c8fe0f546ad4277468603871c1 else 0)))))) else (if j < 636 then (if j < 453 then (if j < 442 then (if j < 397 then (if j = 389 then 0x803bf8fd3e5c97fffd996d3500f5fdcf57d else 0) else (if j = 397 then 0x803f58655e44629ffd566874e195c9d398b else 0)) else (if j < 449 then (if j = 442 then 0x800015da2899d32742fe41384655f08a9c2 else 0) else (if j < 451 then (if j = 449 then 0x800016be2a8c5b644b3042b7762605839df else 0) else (if j = 451 then 0x80001646129218654b3e43f72655f3869d7 else 0)))) else (if j < 613 then (if j < 454 then (if j = 453 then 0x800016622c8ca4a3f2c63eb776b60c855bf else 0) else (if j < 455 then (if j = 454 then 0x8000169e488ed7a4774142b8660e07851cd else 0) else (if j = 455 then 0x8000168e308dd0656b994577c5cdf2859ec else 0))) else (if j < 614 then (if j = 613 then 0x803ffc72857c16171943865648b60a90a08 else 0) else (if j < 617 then (if j = 614 then 0x803ffd26a6695686fd3e8116c936168e5f1 else 0) else (if j = 617 then 0x803ffcc9ec412bb6159f80124aadcaa01e5 else 0))))) else (if j < 641 then (if j < 638 then (if j < 637 then (if j = 636 then 0x803ff9f2c7333324e187d384acadd856608 else 0) else (if j = 637 then 0x803ffa96ac46ee151d6ed5c51c49e756e04 else 0)) else (if j < 639 then (if j = 638 then 0x803ffa26ee2635c59534cac22d55e657218 else 0) else (if j < 640 then (if j = 639 then 0x803ff976cd1c3845f564c9c47d59d65460f else 0) else (if j = 640 then 0x803ffacaa53130f66541ce447cfdf352602 else 0)))) else (if j < 645 then (if j < 642 then (if j = 641 then 0x803ff9be7e353315fd8dd347cc71dc501f9 else 0) else (if j < 644 then (if j = 642 then 0x803ffaae84346f050dced7c6ac71df539ea else 0) else (if j = 644 then 0x803ffb6e66462924d5e4db870c15ee54ddb else 0))) else (if j < 671 then (if j = 645 then 0x803ffadecd29b0a5098fd002ad4dda59204 else 0) else (if j < 707 then (if j = 671 then 0x800017adae8d2e18095299493ae6597be06 else 0) else (if j = 707 then 0x803ff9e2ad44f1b45597e1450bf9de531ff else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 262 oHint uHint (262+k)) 512 9 := by
  decide +kernel


theorem checked : Rows 262 263 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 pass112))) (append_segment (append_segment (append_segment pass128 pass144) (append_segment pass160 pass176)) (append_segment (append_segment pass192 pass208) (append_segment pass224 pass240)))) (append_segment (append_segment (append_segment (append_segment pass256 pass272) (append_segment pass288 pass304)) (append_segment (append_segment pass320 pass336) (append_segment pass352 pass368))) (append_segment (append_segment (append_segment pass384 pass400) (append_segment pass416 pass432)) (append_segment (append_segment pass448 pass464) (append_segment pass480 (append_segment pass496 pass512))))))

end Row262

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
