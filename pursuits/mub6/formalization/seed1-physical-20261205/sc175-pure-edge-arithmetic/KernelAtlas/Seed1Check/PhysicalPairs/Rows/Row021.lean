import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row021

private def oHint (j : Nat) : Nat := (if j < 425 then (if j < 237 then (if j < 233 then (if j < 231 then (if j < 230 then (if j = 229 then 0x22a1f326d27f3ff2ddb829a04e0db415bb4 else 0) else (if j = 230 then 0x1ee4c1f2e27f3f6361dc2de1ecd5a010bff else 0)) else (if j < 232 then (if j = 231 then 0x22e2c20ee883bff341bb2d226d3daa11fd1 else 0) else (if j = 232 then 0x2021b2470d82fff2d9a724dfbda5c816fd0 else 0))) else (if j < 235 then (if j < 234 then (if j = 233 then 0x1ca2e226c2827ff339e42e1e9db1a613fec else 0) else (if j = 234 then 0x2520c1ae9c8ffff389db36dfbde19e127b8 else 0)) else (if j < 236 then (if j = 235 then 0x1f215216d98bfff315b42a9c5e35c5187ca else 0) else (if j = 236 then 0x246040de80987ff3f9eb3cdcbe05a314bbc else 0)))) else (if j < 241 then (if j < 239 then (if j < 238 then (if j = 237 then 0x279ee236a695bff331ae32dc9eb9c019387 else 0) else (if j = 238 then 0xfdf41ee93853901fed420de2f09a60abff else 0)) else (if j < 240 then (if j = 239 then 0x2423f0e6ba85fda42a143c608c199217fff else 0) else (if j = 240 then 0x24e4a0cae7863d441df73861bbcd9e18bff else 0))) else (if j < 423 then (if j < 265 then (if j = 241 then 0x2623d136a5683574d6e238e1cb4190267ff else 0) else (if j = 265 then 0x2ba34006b98839651e493b604b99ab297ca else 0)) else (if j < 424 then (if j = 423 then 0x472238aec000610a76747f71e9bc5855ab6 else 0) else (if j = 424 then 0x4a61c8ceb400614aa667823009a0625aab2 else 0))))) else (if j < 433 then (if j < 429 then (if j < 427 then (if j < 426 then (if j = 425 then 0x496248aea400618a8e847eb279a065572a2 else 0) else (if j = 426 then 0x41e019327c005e8b628481f1b9b832586cb else 0)) else (if j < 428 then (if j = 427 then 0x3edfe94273005d9bb28583f299b81a556d8 else 0) else (if j = 428 then 0x431e89a680005d8b8a6689aec9bc285ced3 else 0))) else (if j < 431 then (if j < 430 then (if j = 429 then 0x4720c90e7a00601b268580b14998555a6b4 else 0) else (if j = 430 then 0x43e0693e6b005f2b7e82833219983658ec1 else 0)) else (if j < 432 then (if j = 431 then 0x3edde9d649009c9c566e8b6fd990015f2e3 else 0) else (if j = 432 then 0x3c9de9be28005c7c3aa384331994095aed4 else 0)))) else (if j < 437 then (if j < 435 then (if j < 434 then (if j = 433 then 0x465c2a4635005ccbfe798cade9742d662bd else 0) else (if j = 434 then 0x411bda4e18005b7c6a8f8db049740c60aca else 0)) else (if j < 436 then (if j = 435 then 0x405b4a81e6039b8cc6918df0593c0165acd else 0) else (if j = 436 then 0x3f9b4a3a1c0cd92ca672922d79780163ee4 else 0))) else (if j < 439 then (if j < 438 then (if j = 437 then 0x3d5b7a16051158acaa8a8caef9600164ae5 else 0) else (if j = 438 then 0x40d91a85ba1b971d1a8a94eda8f8016aedb else 0)) else (if j < 440 then (if j = 439 then 0x44d87ae5dd0fd8bcfe6b99ab69140170ecd else 0) else (if j = 440 then 0x4795b919fc3617abe67a9fe848940186ab4 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 363 then (if j < 137 then (if j < 133 then (if j < 116 then (if j = 30 then 0x8036b67165e8d51b114b9591effd465a5dc else 0) else (if j < 119 then (if j = 116 then 0x800019416c879398bebbc35a19fcec6f624 else 0) else (if j = 119 then 0x8000182d92839539aa94bf9959dcff7561d else 0))) else (if j < 134 then (if j = 133 then 0x800018b12f5e6765bb498cee88520d365d7 else 0) else (if j < 135 then (if j = 134 then 0x80001921726ce4c58ee28ead1842053e9d9 else 0) else (if j = 135 then 0x800018c97e68a3c606f18bad684206401d7 else 0)))) else (if j < 227 then (if j < 192 then (if j = 137 then 0x800017ed2175a8b626fb8a2d186219389e6 else 0) else (if j < 221 then (if j = 192 then 0x800018918f64e7058ae88ead483a083e5d4 else 0) else (if j = 221 then 0x803ff74698890ef4a74fa9213c08292c36c else 0))) else (if j < 313 then (if j = 227 then 0x803ffa12e0940434becda85f2b74663674e else 0) else (if j < 326 then (if j = 313 then 0x8000160aa18c8dbfe8d8a2dbfa70ff53eca else 0) else (if j = 326 then 0x800017ee4e7c50184eafa95f3a18d06368a else 0))))) else (if j < 522 then (if j < 418 then (if j < 366 then (if j = 363 then 0x80001729ff6ea408761974d9c9c99f80a81 else 0) else (if j < 378 then (if j = 366 then 0x800018f1ba6b1ff8c628789a8a018b8126c else 0) else (if j = 378 then 0x8000179dce67e4f81e53749b5909b684e74 else 0))) else (if j < 420 then (if j = 418 then 0x800146169979401d6ea1a71f7930d96a2a5 else 0) else (if j < 421 then (if j = 420 then 0x80001926088413f652caaa9fe924f171e5e else 0) else (if j = 421 then 0x800018a63f804468fb14ad1fe8e8d775271 else 0)))) else (if j < 600 then (if j < 525 then (if j = 522 then 0x80001862d78b13861226ad5cfaa8ef4e2a9 else 0) else (if j < 526 then (if j = 525 then 0x800018bada8ccfa58665aedc9ae8db492c2 else 0) else (if j = 526 then 0x800019a2ac8ed3146661b05d4b0cca49eb7 else 0))) else (if j < 719 then (if j < 714 then (if j = 600 then 0x8000196e7f9952347678abdd2b54c8476c4 else 0) else (if j = 714 then 0x80021ffc04a29c56c2108c8fed351683a54 else 0)) else (if j < 723 then (if j = 719 then 0x80001a68c5dd93d7a6108bd04d911f83e32 else 0) else (if j = 723 then 0x8001ad3001d01a8716158e507d591581e44 else 0))))))

private theorem pass000 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 576 16 := by
  decide +kernel


private theorem pass592 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 592 16 := by
  decide +kernel


private theorem pass608 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 608 16 := by
  decide +kernel


private theorem pass624 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 624 16 := by
  decide +kernel


private theorem pass640 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 640 16 := by
  decide +kernel


private theorem pass656 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 656 16 := by
  decide +kernel


private theorem pass672 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 672 16 := by
  decide +kernel


private theorem pass688 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 688 16 := by
  decide +kernel


private theorem pass704 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 704 16 := by
  decide +kernel


private theorem pass720 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 720 16 := by
  decide +kernel


private theorem pass736 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 736 16 := by
  decide +kernel


private theorem pass752 :
    segment (fun k => checkPair 21 oHint uHint (21+k)) 752 10 := by
  decide +kernel


theorem checked : Rows 21 22 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 (append_segment pass016 pass032)) (append_segment pass048 (append_segment pass064 pass080))) (append_segment (append_segment pass096 (append_segment pass112 pass128)) (append_segment pass144 (append_segment pass160 pass176)))) (append_segment (append_segment (append_segment pass192 (append_segment pass208 pass224)) (append_segment pass240 (append_segment pass256 pass272))) (append_segment (append_segment pass288 (append_segment pass304 pass320)) (append_segment pass336 (append_segment pass352 pass368))))) (append_segment (append_segment (append_segment (append_segment pass384 (append_segment pass400 pass416)) (append_segment pass432 (append_segment pass448 pass464))) (append_segment (append_segment pass480 (append_segment pass496 pass512)) (append_segment pass528 (append_segment pass544 pass560)))) (append_segment (append_segment (append_segment pass576 (append_segment pass592 pass608)) (append_segment pass624 (append_segment pass640 pass656))) (append_segment (append_segment pass672 (append_segment pass688 pass704)) (append_segment pass720 (append_segment pass736 pass752))))))

end Row021

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
