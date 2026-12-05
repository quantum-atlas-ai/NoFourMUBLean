import KernelAtlas.Seed1Check.PhysicalPairs.OrderedRows

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable section
namespace NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
open NoFourMUBs.KernelAtlas

namespace Row202

private def oHint (j : Nat) : Nat := (if j < 720 then (if j < 456 then (if j < 446 then (if j < 444 then (if j = 443 then 0x6252aaa62c9e051b519f9b64a005e99eede else 0) else (if j < 445 then (if j = 444 then 0x6492db2637a4c2eb31809d247005eca0ecf else 0) else (if j = 445 then 0x65d2db3a35a1416af9b29ca42005f79fad0 else 0))) else (if j < 447 then (if j = 446 then 0x6791fbf5ee9d032bb5919c236005e6a6ad2 else 0) else (if j < 448 then (if j = 447 then 0x6791fb3228a4c38b35839be40005f2a36cb else 0) else (if j = 448 then 0x6b51ac0e0da3428b4d759ce31005eea8ac4 else 0)))) else (if j < 504 then (if j < 457 then (if j = 456 then 0x6d11fc1e16a4401b15999c63001dfca6abd else 0) else (if j < 503 then (if j = 457 then 0x6c920b9a30a3424ac1969f22e005fca52bf else 0) else (if j = 503 then 0x67915bb1ca94c5dc19a59c22d005e3a76db else 0))) else (if j < 505 then (if j = 504 then 0x6b910c11d99b83ebd1949b62a005ebaa6cc else 0) else (if j < 506 then (if j = 505 then 0x6c912bd5eb9b858b91879de24005ebaa2c9 else 0) else (if j = 506 then 0x6c919b4e199d44cafda39fa26005fca4ec6 else 0))))) else (if j < 728 then (if j < 725 then (if j < 721 then (if j = 720 then 0x8776f945b97c7a1618cbffe6257ac53b494 else 0) else (if j < 724 then (if j = 721 then 0x87364a21818477f628cfffe3d4f6d73e0bb else 0) else (if j = 724 then 0x81f8c8b605727cd6249dffe9c59eb135c7b else 0))) else (if j < 726 then (if j = 725 then 0x8039984a1f77fc167c7dffe9451eda3188c else 0) else (if j < 727 then (if j = 726 then 0x7df8e7ca416e7c26dc88ffea4586ce2bc86 else 0) else (if j = 727 then 0x82b808d201733a26b0a0ffe644befa33caa else 0)))) else (if j < 734 then (if j < 729 then (if j = 728 then 0x7fb61949d87bb866c4a1ffe5e4e2c6398c3 else 0) else (if j < 732 then (if j = 729 then 0x7ff6286a0373792720aaffe6d502d6344b3 else 0) else (if j = 732 then 0x8336983deb787b369cb8ffe7e4eed139c96 else 0))) else (if j < 738 then (if j < 737 then (if j = 734 then 0x7e77e7324d713b975481ffe91492f33049e else 0) else (if j = 737 then 0x76b737da5b6e3b078056ffeaa4cac02e8b1 else 0)) else (if j < 739 then (if j = 738 then 0x7ab646de7568fa18087bffe90476ef2d4b6 else 0) else (if j = 739 then 0x76f7c82a7e69f9e79c3cffe8d46ee72c0c8 else 0))))))

private def uHint (j : Nat) : Nat := (if j < 322 then (if j < 250 then (if j < 220 then (if j < 211 then (if j < 207 then (if j = 206 then 0x80381dea1e879795a55bffdf9655b24f186 else 0) else (if j < 209 then (if j = 207 then 0x80001659b86bdadacab1679c481944aca9d else 0) else (if j = 209 then 0x80001649c37e173ada9568dc180d50ab298 else 0))) else (if j < 218 then (if j < 215 then (if j = 211 then 0x800017357972dbcabe90685c180d52ad68f else 0) else (if j = 215 then 0x800016722284a558c1ab6c9ca7f6188aa44 else 0)) else (if j < 219 then (if j = 218 then 0x8000162ddb80e6988e0965dbf84a198b653 else 0) else (if j = 219 then 0x800016622b8f2357cdd7731bf7de1d86e45 else 0)))) else (if j < 245 then (if j < 226 then (if j < 224 then (if j = 220 then 0x8000171a6280e567dd8571ddc7ba1c84a3f else 0) else (if j = 224 then 0x800016ba2377e2d8ede76bdd17e6038c652 else 0)) else (if j < 228 then (if j = 226 then 0x800016c6747465788192709e07ba0d88642 else 0) else (if j = 228 then 0x8000161e307528c80de5661cd8521388e50 else 0))) else (if j < 247 then (if j < 246 then (if j = 245 then 0x80001eb6701d1ba426a8dce384e5e948e0f else 0) else (if j = 246 then 0x80001d6e9a229ce48a8dd4e38539da4de17 else 0)) else (if j < 249 then (if j = 247 then 0x80001bea7c415fe49e5ec7632555ef54e1b else 0) else (if j = 249 then 0x80001c06ad3bdc24ee63cea3e555dd51e11 else 0))))) else (if j < 263 then (if j < 258 then (if j < 255 then (if j = 250 then 0x80001c7a852cdda59269cd635571e750a12 else 0) else (if j < 256 then (if j = 255 then 0x80001d96482a1f64fa73d062e539f64f610 else 0) else (if j = 256 then 0x80001f2222245c340ebad9e344e1f549a13 else 0))) else (if j < 261 then (if j < 259 then (if j = 258 then 0x80001f420f1b9ef46aa5d5a294fdfb4be17 else 0) else (if j = 259 then 0x80001e763f345ee32698dae29476114c60e else 0)) else (if j < 262 then (if j = 261 then 0x80001fee700c1d93a69ce3e374d1e646a06 else 0) else (if j = 262 then 0x80001d767629a0646e62d5a2b4ea024f608 else 0)))) else (if j < 311 then (if j < 281 then (if j < 264 then (if j = 263 then 0x80088ffe01175f64269cd1a2254604515fe else 0) else (if j = 264 then 0x80012ffe3821de0292baea22140e20469f8 else 0)) else (if j < 285 then (if j = 281 then 0x803ff53139a9d08ebe1ec418e76e953e1fb else 0) else (if j = 285 then 0x803ff6d161921d9af60fc219387e1043a2a else 0))) else (if j < 320 then (if j < 316 then (if j = 311 then 0x8037f62e0a8e06affdccb2d9d732854b21a else 0) else (if j = 316 then 0x800017e685809b3c7cb16d67a995299fdc3 else 0)) else (if j < 321 then (if j = 320 then 0x800017029e7f987c2d146a2829a13ca01b1 else 0) else (if j = 321 then 0x8000180e51841cd9dd596be6a9c9459e9b6 else 0)))))) else (if j < 430 then (if j < 353 then (if j < 326 then (if j < 323 then (if j = 322 then 0x8000170255921aaa955567e6f9f5549e9a8 else 0) else (if j < 325 then (if j = 323 then 0x800017fa8a8956acb4bf6827a9c92da39b7 else 0) else (if j = 325 then 0x800017a2a384933b994d64e829e138a45a9 else 0))) else (if j < 331 then (if j < 327 then (if j = 326 then 0x800018064f8f9988c9a965e68a29529fda7 else 0) else (if j = 327 then 0x800016b63f9cd79a898664668a29629fd9c else 0)) else (if j < 351 then (if j = 331 then 0x8000183e5b90953a5d6b63a6ca2541a4daa else 0) else (if j = 351 then 0x8039556bc560acba1c01733964edb15ea31 else 0)))) else (if j < 418 then (if j < 416 then (if j < 356 then (if j = 353 then 0x803ff587ec5ef256188266fef4518b5de59 else 0) else (if j = 356 then 0x803ff777905b69f2f9c4543e74c18163687 else 0)) else (if j < 417 then (if j = 416 then 0x8000170a629096d98dcb6566ca0d61a099b else 0) else (if j = 417 then 0x8000167699974fbb9d8f60e80a1555a3996 else 0))) else (if j < 424 then (if j < 419 then (if j = 418 then 0x8000167ab684d07da92c6be7a92961a3d9b else 0) else (if j = 419 then 0x80001642649a52ec9d506626c9c564a319b else 0)) else (if j < 429 then (if j = 424 then 0x8000148a0a836ab885fe6a96497e518123f else 0) else (if j = 429 then 0x800014c9d28329f942076a96997e4a81240 else 0))))) else (if j < 536 then (if j < 433 then (if j < 431 then (if j = 430 then 0x80001575b28c28a8be0b6a17497a4e7d642 else 0) else (if j < 432 then (if j = 431 then 0x800014ad969967f8464a6e56698a4a79e4d else 0) else (if j = 432 then 0x80001591a18ee6892a116a57798a3c7f644 else 0))) else (if j < 437 then (if j < 435 then (if j = 433 then 0x80001535948ce6d8c64f7057095a3e7a252 else 0) else (if j = 435 then 0x800015714493e7391a5b6f1759724377a51 else 0)) else (if j < 439 then (if j = 437 then 0x80001515969e64687a476e970996347c24e else 0) else (if j = 439 then 0x8000151d52a264f82286741729523c7425e else 0)))) else (if j < 679 then (if j < 675 then (if j < 673 then (if j = 536 then 0x803ff65238966cc6397f4ca177a71e6f9ef else 0) else (if j = 673 then 0x8000150249c01836f6403167bd88db8925f else 0)) else (if j < 677 then (if j = 675 then 0x800014ba1cc7d9776e2e35675d70de89657 else 0) else (if j = 677 then 0x8000159612d314563a742ae83e30bf87a69 else 0))) else (if j < 766 then (if j < 719 then (if j = 679 then 0x80001595dfca58372a5132a72d90d98a25f else 0) else (if j = 719 then 0x80001bd855f91422f2ea2ee86f608d81651 else 0)) else (if j < 779 then (if j = 766 then 0x8035955de35821dffd4d4859a8f19ce0de9 else 0) else (if j = 779 then 0x80355585df5d20fffd414d5938a99ce11ec else 0)))))))

private theorem pass000 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 0 16 := by
  decide +kernel


private theorem pass016 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 16 16 := by
  decide +kernel


private theorem pass032 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 32 16 := by
  decide +kernel


private theorem pass048 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 48 16 := by
  decide +kernel


private theorem pass064 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 64 16 := by
  decide +kernel


private theorem pass080 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 80 16 := by
  decide +kernel


private theorem pass096 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 96 16 := by
  decide +kernel


private theorem pass112 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 112 16 := by
  decide +kernel


private theorem pass128 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 128 16 := by
  decide +kernel


private theorem pass144 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 144 16 := by
  decide +kernel


private theorem pass160 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 160 16 := by
  decide +kernel


private theorem pass176 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 176 16 := by
  decide +kernel


private theorem pass192 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 192 16 := by
  decide +kernel


private theorem pass208 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 208 16 := by
  decide +kernel


private theorem pass224 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 224 16 := by
  decide +kernel


private theorem pass240 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 240 16 := by
  decide +kernel


private theorem pass256 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 256 16 := by
  decide +kernel


private theorem pass272 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 272 16 := by
  decide +kernel


private theorem pass288 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 288 16 := by
  decide +kernel


private theorem pass304 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 304 16 := by
  decide +kernel


private theorem pass320 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 320 16 := by
  decide +kernel


private theorem pass336 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 336 16 := by
  decide +kernel


private theorem pass352 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 352 16 := by
  decide +kernel


private theorem pass368 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 368 16 := by
  decide +kernel


private theorem pass384 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 384 16 := by
  decide +kernel


private theorem pass400 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 400 16 := by
  decide +kernel


private theorem pass416 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 416 16 := by
  decide +kernel


private theorem pass432 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 432 16 := by
  decide +kernel


private theorem pass448 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 448 16 := by
  decide +kernel


private theorem pass464 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 464 16 := by
  decide +kernel


private theorem pass480 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 480 16 := by
  decide +kernel


private theorem pass496 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 496 16 := by
  decide +kernel


private theorem pass512 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 512 16 := by
  decide +kernel


private theorem pass528 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 528 16 := by
  decide +kernel


private theorem pass544 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 544 16 := by
  decide +kernel


private theorem pass560 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 560 16 := by
  decide +kernel


private theorem pass576 :
    segment (fun k => checkPair 202 oHint uHint (202+k)) 576 5 := by
  decide +kernel


theorem checked : Rows 202 203 := by
  apply one ⟨oHint, uHint, ?_⟩
  simpa only [segment, Nat.zero_add] using (append_segment (append_segment (append_segment (append_segment (append_segment pass000 pass016) (append_segment pass032 pass048)) (append_segment (append_segment pass064 pass080) (append_segment pass096 (append_segment pass112 pass128)))) (append_segment (append_segment (append_segment pass144 pass160) (append_segment pass176 pass192)) (append_segment (append_segment pass208 pass224) (append_segment pass240 (append_segment pass256 pass272))))) (append_segment (append_segment (append_segment (append_segment pass288 pass304) (append_segment pass320 pass336)) (append_segment (append_segment pass352 pass368) (append_segment pass384 (append_segment pass400 pass416)))) (append_segment (append_segment (append_segment pass432 pass448) (append_segment pass464 (append_segment pass480 pass496))) (append_segment (append_segment pass512 pass528) (append_segment pass544 (append_segment pass560 pass576))))))

end Row202

end NoFourMUBs.KernelAtlas.Seed1Check.PhysicalPairs
