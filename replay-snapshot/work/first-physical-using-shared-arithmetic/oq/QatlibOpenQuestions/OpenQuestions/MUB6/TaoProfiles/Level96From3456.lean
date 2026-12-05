module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles96_3456_3840

def cell3456 : QuadraticCell :=
  ⟨96, ![3, 21, 30, 32, 53], ![21, 129, 183, 195, 321], 3272493/10^8, 263440625/10^8⟩
theorem cell3456_ok : cell3456.linearCheck = true ∨ cell3456.check = true :=
  Or.inl (by decide +kernel)

def cell3457 : QuadraticCell :=
  ⟨96, ![3, 21, 30, 33, 52], ![21, 129, 183, 201, 315], 3272493/10^8, 265357749/10^8⟩
theorem cell3457_ok : cell3457.linearCheck = true ∨ cell3457.check = true :=
  Or.inl (by decide +kernel)

def cell3458 : QuadraticCell :=
  ⟨96, ![3, 21, 30, 33, 53], ![21, 129, 183, 201, 321], 3272493/10^8, 259334935/10^8⟩
theorem cell3458_ok : cell3458.linearCheck = true ∨ cell3458.check = true :=
  Or.inr (by decide +kernel)

def cell3459 : QuadraticCell :=
  ⟨96, ![3, 21, 31, 32, 52], ![21, 129, 189, 195, 315], 3272493/10^8, 266067896/10^8⟩
theorem cell3459_ok : cell3459.linearCheck = true ∨ cell3459.check = true :=
  Or.inl (by decide +kernel)

def cell3460 : QuadraticCell :=
  ⟨96, ![3, 21, 31, 32, 53], ![21, 129, 189, 195, 321], 3272493/10^8, 260040403/10^8⟩
theorem cell3460_ok : cell3460.linearCheck = true ∨ cell3460.check = true :=
  Or.inr (by decide +kernel)

def cell3461 : QuadraticCell :=
  ⟨96, ![3, 21, 31, 33, 52], ![21, 129, 189, 201, 315], 3272493/10^8, 262123092/10^8⟩
theorem cell3461_ok : cell3461.linearCheck = true ∨ cell3461.check = true :=
  Or.inl (by decide +kernel)

def cell3462 : QuadraticCell :=
  ⟨96, ![3, 21, 32, 32, 52], ![21, 129, 195, 195, 315], 3272493/10^8, 262475560/10^8⟩
theorem cell3462_ok : cell3462.linearCheck = true ∨ cell3462.check = true :=
  Or.inl (by decide +kernel)

def cell3463 : QuadraticCell :=
  ⟨96, ![3, 21, 32, 32, 53], ![21, 129, 195, 195, 321], 3272493/10^8, 256396206/10^8⟩
theorem cell3463_ok : cell3463.linearCheck = true ∨ cell3463.check = true :=
  Or.inr (by decide +kernel)

def cell3464 : QuadraticCell :=
  ⟨96, ![3, 21, 32, 33, 52], ![21, 129, 195, 201, 315], 3272493/10^8, 258641199/10^8⟩
theorem cell3464_ok : cell3464.linearCheck = true ∨ cell3464.check = true :=
  Or.inr (by decide +kernel)

def cell3465 : QuadraticCell :=
  ⟨96, ![3, 21, 32, 34, 50], ![21, 129, 195, 207, 303], 3272493/10^8, 267306520/10^8⟩
theorem cell3465_ok : cell3465.linearCheck = true ∨ cell3465.check = true :=
  Or.inl (by decide +kernel)

def cell3466 : QuadraticCell :=
  ⟨96, ![3, 21, 32, 34, 51], ![21, 129, 195, 207, 309], 3272493/10^8, 260885600/10^8⟩
theorem cell3466_ok : cell3466.linearCheck = true ∨ cell3466.check = true :=
  Or.inr (by decide +kernel)

def cell3467 : QuadraticCell :=
  ⟨96, ![3, 21, 32, 35, 50], ![21, 129, 195, 213, 303], 3272493/10^8, 263061009/10^8⟩
theorem cell3467_ok : cell3467.linearCheck = true ∨ cell3467.check = true :=
  Or.inl (by decide +kernel)

def cell3468 : QuadraticCell :=
  ⟨96, ![3, 21, 32, 35, 55], ![21, 129, 195, 213, 333], 3272493/10^8, 232179087/10^8⟩
theorem cell3468_ok : cell3468.linearCheck = true ∨ cell3468.check = true :=
  Or.inr (by decide +kernel)

def cell3469 : QuadraticCell :=
  ⟨96, ![3, 21, 33, 34, 50], ![21, 129, 201, 207, 303], 3272493/10^8, 263752583/10^8⟩
theorem cell3469_ok : cell3469.linearCheck = true ∨ cell3469.check = true :=
  Or.inl (by decide +kernel)

def cell3470 : QuadraticCell :=
  ⟨96, ![3, 21, 33, 34, 51], ![21, 129, 201, 207, 309], 3272493/10^8, 257306665/10^8⟩
theorem cell3470_ok : cell3470.linearCheck = true ∨ cell3470.check = true :=
  Or.inr (by decide +kernel)

def cell3471 : QuadraticCell :=
  ⟨96, ![3, 21, 33, 34, 55], ![21, 129, 201, 207, 333], 3272493/10^8, 232848975/10^8⟩
theorem cell3471_ok : cell3471.linearCheck = true ∨ cell3471.check = true :=
  Or.inr (by decide +kernel)

def cell3472 : QuadraticCell :=
  ⟨96, ![3, 21, 33, 35, 50], ![21, 129, 201, 213, 303], 3272493/10^8, 259612508/10^8⟩
theorem cell3472_ok : cell3472.linearCheck = true ∨ cell3472.check = true :=
  Or.inr (by decide +kernel)

def cell3473 : QuadraticCell :=
  ⟨96, ![3, 21, 33, 35, 55], ![21, 129, 201, 213, 333], 3272493/10^8, 228506115/10^8⟩
theorem cell3473_ok : cell3473.linearCheck = true ∨ cell3473.check = true :=
  Or.inl (by decide +kernel)

def cell3474 : QuadraticCell :=
  ⟨96, ![3, 21, 34, 34, 55], ![21, 129, 207, 207, 333], 3272493/10^8, 228838619/10^8⟩
theorem cell3474_ok : cell3474.linearCheck = true ∨ cell3474.check = true :=
  Or.inr (by decide +kernel)

def cell3475 : QuadraticCell :=
  ⟨96, ![3, 21, 34, 35, 54], ![21, 129, 207, 213, 327], 3272493/10^8, 230572632/10^8⟩
theorem cell3475_ok : cell3475.linearCheck = true ∨ cell3475.check = true :=
  Or.inr (by decide +kernel)

def cell3476 : QuadraticCell :=
  ⟨96, ![3, 21, 34, 35, 55], ![21, 129, 207, 213, 333], 3272493/10^8, 224608486/10^8⟩
theorem cell3476_ok : cell3476.linearCheck = true ∨ cell3476.check = true :=
  Or.inl (by decide +kernel)

def cell3477 : QuadraticCell :=
  ⟨96, ![3, 21, 35, 35, 54], ![21, 129, 213, 213, 327], 3272493/10^8, 226515064/10^8⟩
theorem cell3477_ok : cell3477.linearCheck = true ∨ cell3477.check = true :=
  Or.inl (by decide +kernel)

def cell3478 : QuadraticCell :=
  ⟨96, ![3, 21, 35, 35, 55], ![21, 129, 213, 213, 333], 3272493/10^8, 220491437/10^8⟩
theorem cell3478_ok : cell3478.linearCheck = true ∨ cell3478.check = true :=
  Or.inl (by decide +kernel)

def cell3479 : QuadraticCell :=
  ⟨96, ![3, 21, 62, 64, 84], ![21, 129, 375, 387, 507], 3272493/10^8, 215464480/10^8⟩
theorem cell3479_ok : cell3479.linearCheck = true ∨ cell3479.check = true :=
  Or.inl (by decide +kernel)

def cell3480 : QuadraticCell :=
  ⟨96, ![3, 21, 62, 64, 85], ![21, 129, 375, 387, 513], 3272493/10^8, 216531897/10^8⟩
theorem cell3480_ok : cell3480.linearCheck = true ∨ cell3480.check = true :=
  Or.inl (by decide +kernel)

def cell3481 : QuadraticCell :=
  ⟨96, ![3, 21, 62, 65, 84], ![21, 129, 375, 393, 507], 3272493/10^8, 221967851/10^8⟩
theorem cell3481_ok : cell3481.linearCheck = true ∨ cell3481.check = true :=
  Or.inl (by decide +kernel)

def cell3482 : QuadraticCell :=
  ⟨96, ![3, 21, 62, 65, 85], ![21, 129, 375, 393, 513], 3272493/10^8, 223053835/10^8⟩
theorem cell3482_ok : cell3482.linearCheck = true ∨ cell3482.check = true :=
  Or.inl (by decide +kernel)

def cell3483 : QuadraticCell :=
  ⟨96, ![3, 21, 63, 64, 84], ![21, 129, 381, 387, 507], 3272493/10^8, 222007270/10^8⟩
theorem cell3483_ok : cell3483.linearCheck = true ∨ cell3483.check = true :=
  Or.inl (by decide +kernel)

def cell3484 : QuadraticCell :=
  ⟨96, ![3, 21, 63, 64, 85], ![21, 129, 381, 387, 513], 3272493/10^8, 223068436/10^8⟩
theorem cell3484_ok : cell3484.linearCheck = true ∨ cell3484.check = true :=
  Or.inl (by decide +kernel)

def cell3485 : QuadraticCell :=
  ⟨96, ![3, 21, 63, 65, 84], ![21, 129, 381, 393, 507], 3272493/10^8, 228510225/10^8⟩
theorem cell3485_ok : cell3485.linearCheck = true ∨ cell3485.check = true :=
  Or.inl (by decide +kernel)

def cell3486 : QuadraticCell :=
  ⟨96, ![3, 21, 63, 65, 85], ![21, 129, 381, 393, 513], 3272493/10^8, 229589608/10^8⟩
theorem cell3486_ok : cell3486.linearCheck = true ∨ cell3486.check = true :=
  Or.inr (by decide +kernel)

def cell3487 : QuadraticCell :=
  ⟨96, ![3, 21, 64, 64, 84], ![21, 129, 387, 387, 507], 3272493/10^8, 228543767/10^8⟩
theorem cell3487_ok : cell3487.linearCheck = true ∨ cell3487.check = true :=
  Or.inl (by decide +kernel)

def cell3488 : QuadraticCell :=
  ⟨96, ![3, 21, 64, 64, 85], ![21, 129, 387, 387, 513], 3272493/10^8, 229611107/10^8⟩
theorem cell3488_ok : cell3488.linearCheck = true ∨ cell3488.check = true :=
  Or.inr (by decide +kernel)

def cell3489 : QuadraticCell :=
  ⟨96, ![3, 21, 66, 67, 86], ![21, 129, 399, 405, 519], 3272493/10^8, 262950263/10^8⟩
theorem cell3489_ok : cell3489.linearCheck = true ∨ cell3489.check = true :=
  Or.inl (by decide +kernel)

def cell3490 : QuadraticCell :=
  ⟨96, ![3, 21, 66, 67, 87], ![21, 129, 399, 405, 525], 3272493/10^8, 263610114/10^8⟩
theorem cell3490_ok : cell3490.linearCheck = true ∨ cell3490.check = true :=
  Or.inl (by decide +kernel)

def cell3491 : QuadraticCell :=
  ⟨96, ![3, 21, 67, 67, 86], ![21, 129, 405, 405, 519], 3272493/10^8, 269398573/10^8⟩
theorem cell3491_ok : cell3491.linearCheck = true ∨ cell3491.check = true :=
  Or.inl (by decide +kernel)

def cell3492 : QuadraticCell :=
  ⟨96, ![3, 21, 67, 67, 87], ![21, 129, 405, 405, 525], 3272493/10^8, 270083707/10^8⟩
theorem cell3492_ok : cell3492.linearCheck = true ∨ cell3492.check = true :=
  Or.inl (by decide +kernel)

def cell3493 : QuadraticCell :=
  ⟨96, ![3, 22, 34, 34, 55], ![21, 135, 207, 207, 333], 3272493/10^8, 229823694/10^8⟩
theorem cell3493_ok : cell3493.linearCheck = true ∨ cell3493.check = true :=
  Or.inr (by decide +kernel)

def cell3494 : QuadraticCell :=
  ⟨96, ![3, 22, 34, 35, 54], ![21, 135, 207, 213, 327], 3272493/10^8, 231774901/10^8⟩
theorem cell3494_ok : cell3494.linearCheck = true ∨ cell3494.check = true :=
  Or.inr (by decide +kernel)

def cell3495 : QuadraticCell :=
  ⟨96, ![3, 22, 34, 35, 55], ![21, 135, 207, 213, 333], 3272493/10^8, 225737142/10^8⟩
theorem cell3495_ok : cell3495.linearCheck = true ∨ cell3495.check = true :=
  Or.inl (by decide +kernel)

def cell3496 : QuadraticCell :=
  ⟨96, ![3, 22, 35, 35, 54], ![21, 135, 213, 213, 327], 3272493/10^8, 227862697/10^8⟩
theorem cell3496_ok : cell3496.linearCheck = true ∨ cell3496.check = true :=
  Or.inl (by decide +kernel)

def cell3497 : QuadraticCell :=
  ⟨96, ![3, 22, 35, 35, 55], ![21, 135, 213, 213, 333], 3272493/10^8, 221768409/10^8⟩
theorem cell3497_ok : cell3497.linearCheck = true ∨ cell3497.check = true :=
  Or.inl (by decide +kernel)

def cell3498 : QuadraticCell :=
  ⟨96, ![3, 22, 64, 64, 84], ![21, 135, 387, 387, 507], 3272493/10^8, 222638737/10^8⟩
theorem cell3498_ok : cell3498.linearCheck = true ∨ cell3498.check = true :=
  Or.inl (by decide +kernel)

def cell3499 : QuadraticCell :=
  ⟨96, ![3, 22, 64, 64, 85], ![21, 135, 387, 387, 513], 3272493/10^8, 223627891/10^8⟩
theorem cell3499_ok : cell3499.linearCheck = true ∨ cell3499.check = true :=
  Or.inl (by decide +kernel)

def cell3500 : QuadraticCell :=
  ⟨96, ![3, 22, 64, 65, 84], ![21, 135, 387, 393, 507], 3272493/10^8, 229133289/10^8⟩
theorem cell3500_ok : cell3500.linearCheck = true ∨ cell3500.check = true :=
  Or.inr (by decide +kernel)

def cell3501 : QuadraticCell :=
  ⟨96, ![3, 22, 64, 65, 85], ![21, 135, 387, 393, 513], 3272493/10^8, 230142688/10^8⟩
theorem cell3501_ok : cell3501.linearCheck = true ∨ cell3501.check = true :=
  Or.inr (by decide +kernel)

def cell3502 : QuadraticCell :=
  ⟨96, ![3, 22, 67, 67, 84], ![21, 135, 405, 405, 507], 3272493/10^8, 261244863/10^8⟩
theorem cell3502_ok : cell3502.linearCheck = true ∨ cell3502.check = true :=
  Or.inr (by decide +kernel)

def cell3503 : QuadraticCell :=
  ⟨96, ![3, 22, 67, 67, 85], ![21, 135, 405, 405, 513], 3272493/10^8, 262402827/10^8⟩
theorem cell3503_ok : cell3503.linearCheck = true ∨ cell3503.check = true :=
  Or.inl (by decide +kernel)

def cell3504 : QuadraticCell :=
  ⟨96, ![3, 22, 67, 67, 86], ![21, 135, 405, 405, 519], 3272493/10^8, 263296985/10^8⟩
theorem cell3504_ok : cell3504.linearCheck = true ∨ cell3504.check = true :=
  Or.inl (by decide +kernel)

def cell3505 : QuadraticCell :=
  ⟨96, ![3, 22, 67, 67, 87], ![21, 135, 405, 405, 525], 3272493/10^8, 263926203/10^8⟩
theorem cell3505_ok : cell3505.linearCheck = true ∨ cell3505.check = true :=
  Or.inl (by decide +kernel)

def cell3506 : QuadraticCell :=
  ⟨96, ![3, 23, 34, 34, 55], ![21, 141, 207, 207, 333], 3272493/10^8, 230567314/10^8⟩
theorem cell3506_ok : cell3506.linearCheck = true ∨ cell3506.check = true :=
  Or.inr (by decide +kernel)

def cell3507 : QuadraticCell :=
  ⟨96, ![3, 23, 34, 35, 54], ![21, 141, 207, 213, 327], 3272493/10^8, 232734486/10^8⟩
theorem cell3507_ok : cell3507.linearCheck = true ∨ cell3507.check = true :=
  Or.inr (by decide +kernel)

def cell3508 : QuadraticCell :=
  ⟨96, ![3, 23, 34, 35, 55], ![21, 141, 207, 213, 333], 3272493/10^8, 226627827/10^8⟩
theorem cell3508_ok : cell3508.linearCheck = true ∨ cell3508.check = true :=
  Or.inl (by decide +kernel)

def cell3509 : QuadraticCell :=
  ⟨96, ![3, 23, 35, 35, 54], ![21, 141, 213, 213, 327], 3272493/10^8, 228970967/10^8⟩
theorem cell3509_ok : cell3509.linearCheck = true ∨ cell3509.check = true :=
  Or.inr (by decide +kernel)

def cell3510 : QuadraticCell :=
  ⟨96, ![3, 23, 35, 35, 55], ![21, 141, 213, 213, 333], 3272493/10^8, 222810909/10^8⟩
theorem cell3510_ok : cell3510.linearCheck = true ∨ cell3510.check = true :=
  Or.inl (by decide +kernel)

def cell3511 : QuadraticCell :=
  ⟨96, ![3, 23, 64, 64, 84], ![21, 141, 387, 387, 507], 3272493/10^8, 216975164/10^8⟩
theorem cell3511_ok : cell3511.linearCheck = true ∨ cell3511.check = true :=
  Or.inl (by decide +kernel)

def cell3512 : QuadraticCell :=
  ⟨96, ![3, 23, 64, 64, 85], ![21, 141, 387, 387, 513], 3272493/10^8, 217870401/10^8⟩
theorem cell3512_ok : cell3512.linearCheck = true ∨ cell3512.check = true :=
  Or.inl (by decide +kernel)

def cell3513 : QuadraticCell :=
  ⟨96, ![3, 23, 64, 65, 84], ![21, 141, 387, 393, 507], 3272493/10^8, 223457277/10^8⟩
theorem cell3513_ok : cell3513.linearCheck = true ∨ cell3513.check = true :=
  Or.inl (by decide +kernel)

def cell3514 : QuadraticCell :=
  ⟨96, ![3, 23, 64, 65, 85], ![21, 141, 387, 393, 513], 3272493/10^8, 224376048/10^8⟩
theorem cell3514_ok : cell3514.linearCheck = true ∨ cell3514.check = true :=
  Or.inl (by decide +kernel)

def cell3515 : QuadraticCell :=
  ⟨96, ![3, 23, 64, 66, 84], ![21, 141, 387, 399, 507], 3272493/10^8, 229873236/10^8⟩
theorem cell3515_ok : cell3515.linearCheck = true ∨ cell3515.check = true :=
  Or.inr (by decide +kernel)

def cell3516 : QuadraticCell :=
  ⟨96, ![3, 23, 64, 66, 85], ![21, 141, 387, 399, 513], 3272493/10^8, 230826103/10^8⟩
theorem cell3516_ok : cell3516.linearCheck = true ∨ cell3516.check = true :=
  Or.inr (by decide +kernel)

def cell3517 : QuadraticCell :=
  ⟨96, ![3, 23, 65, 65, 84], ![21, 141, 393, 393, 507], 3272493/10^8, 229942886/10^8⟩
theorem cell3517_ok : cell3517.linearCheck = true ∨ cell3517.check = true :=
  Or.inr (by decide +kernel)

def cell3518 : QuadraticCell :=
  ⟨96, ![3, 23, 65, 65, 85], ![21, 141, 393, 393, 513], 3272493/10^8, 230883852/10^8⟩
theorem cell3518_ok : cell3518.linearCheck = true ∨ cell3518.check = true :=
  Or.inr (by decide +kernel)

def cell3519 : QuadraticCell :=
  ⟨96, ![3, 23, 67, 67, 87], ![21, 141, 405, 405, 525], 3272493/10^8, 257951203/10^8⟩
theorem cell3519_ok : cell3519.linearCheck = true ∨ cell3519.check = true :=
  Or.inr (by decide +kernel)

def cell3520 : QuadraticCell :=
  ⟨96, ![3, 30, 30, 42, 44], ![21, 183, 183, 255, 267], 3272493/10^8, 273617919/10^8⟩
theorem cell3520_ok : cell3520.linearCheck = true ∨ cell3520.check = true :=
  Or.inl (by decide +kernel)

def cell3521 : QuadraticCell :=
  ⟨96, ![3, 30, 30, 42, 45], ![21, 183, 183, 255, 273], 3272493/10^8, 267825434/10^8⟩
theorem cell3521_ok : cell3521.linearCheck = true ∨ cell3521.check = true :=
  Or.inl (by decide +kernel)

def cell3522 : QuadraticCell :=
  ⟨96, ![3, 30, 30, 43, 44], ![21, 183, 183, 261, 267], 3272493/10^8, 268277476/10^8⟩
theorem cell3522_ok : cell3522.linearCheck = true ∨ cell3522.check = true :=
  Or.inl (by decide +kernel)

def cell3523 : QuadraticCell :=
  ⟨96, ![3, 30, 30, 43, 45], ![21, 183, 183, 261, 273], 3272493/10^8, 262528879/10^8⟩
theorem cell3523_ok : cell3523.linearCheck = true ∨ cell3523.check = true :=
  Or.inl (by decide +kernel)

def cell3524 : QuadraticCell :=
  ⟨96, ![3, 30, 30, 84, 84], ![21, 183, 183, 507, 507], 3272493/10^8, 269578662/10^8⟩
theorem cell3524_ok : cell3524.linearCheck = true ∨ cell3524.check = true :=
  Or.inl (by decide +kernel)

def cell3525 : QuadraticCell :=
  ⟨96, ![3, 30, 30, 84, 85], ![21, 183, 183, 507, 513], 3272493/10^8, 275021557/10^8⟩
theorem cell3525_ok : cell3525.linearCheck = true ∨ cell3525.check = true :=
  Or.inl (by decide +kernel)

def cell3526 : QuadraticCell :=
  ⟨96, ![3, 30, 30, 85, 85], ![21, 183, 183, 513, 513], 3272493/10^8, 280511499/10^8⟩
theorem cell3526_ok : cell3526.linearCheck = true ∨ cell3526.check = true :=
  Or.inl (by decide +kernel)

def cell3527 : QuadraticCell :=
  ⟨96, ![3, 30, 31, 42, 44], ![21, 183, 189, 255, 267], 3272493/10^8, 272547104/10^8⟩
theorem cell3527_ok : cell3527.linearCheck = true ∨ cell3527.check = true :=
  Or.inl (by decide +kernel)

def cell3528 : QuadraticCell :=
  ⟨96, ![3, 30, 31, 42, 45], ![21, 183, 189, 255, 273], 3272493/10^8, 266829079/10^8⟩
theorem cell3528_ok : cell3528.linearCheck = true ∨ cell3528.check = true :=
  Or.inl (by decide +kernel)

def cell3529 : QuadraticCell :=
  ⟨96, ![3, 30, 31, 43, 44], ![21, 183, 189, 261, 267], 3272493/10^8, 267298562/10^8⟩
theorem cell3529_ok : cell3529.linearCheck = true ∨ cell3529.check = true :=
  Or.inl (by decide +kernel)

def cell3530 : QuadraticCell :=
  ⟨96, ![3, 30, 31, 43, 45], ![21, 183, 189, 261, 273], 3272493/10^8, 261628105/10^8⟩
theorem cell3530_ok : cell3530.linearCheck = true ∨ cell3530.check = true :=
  Or.inl (by decide +kernel)

def cell3531 : QuadraticCell :=
  ⟨96, ![3, 30, 31, 84, 84], ![21, 183, 189, 507, 507], 3272493/10^8, 263171885/10^8⟩
theorem cell3531_ok : cell3531.linearCheck = true ∨ cell3531.check = true :=
  Or.inl (by decide +kernel)

def cell3532 : QuadraticCell :=
  ⟨96, ![3, 30, 31, 84, 85], ![21, 183, 189, 507, 513], 3272493/10^8, 268597317/10^8⟩
theorem cell3532_ok : cell3532.linearCheck = true ∨ cell3532.check = true :=
  Or.inl (by decide +kernel)

def cell3533 : QuadraticCell :=
  ⟨96, ![3, 30, 31, 85, 85], ![21, 183, 189, 513, 513], 3272493/10^8, 274071595/10^8⟩
theorem cell3533_ok : cell3533.linearCheck = true ∨ cell3533.check = true :=
  Or.inl (by decide +kernel)

def cell3534 : QuadraticCell :=
  ⟨96, ![3, 31, 31, 42, 44], ![21, 189, 189, 255, 267], 3272493/10^8, 271629757/10^8⟩
theorem cell3534_ok : cell3534.linearCheck = true ∨ cell3534.check = true :=
  Or.inl (by decide +kernel)

def cell3535 : QuadraticCell :=
  ⟨96, ![3, 31, 31, 42, 45], ![21, 189, 189, 255, 273], 3272493/10^8, 265990028/10^8⟩
theorem cell3535_ok : cell3535.linearCheck = true ∨ cell3535.check = true :=
  Or.inl (by decide +kernel)

def cell3536 : QuadraticCell :=
  ⟨96, ![3, 31, 31, 43, 44], ![21, 189, 189, 261, 267], 3272493/10^8, 266476793/10^8⟩
theorem cell3536_ok : cell3536.linearCheck = true ∨ cell3536.check = true :=
  Or.inl (by decide +kernel)

def cell3537 : QuadraticCell :=
  ⟨96, ![3, 31, 31, 43, 45], ![21, 189, 189, 261, 273], 3272493/10^8, 260888408/10^8⟩
theorem cell3537_ok : cell3537.linearCheck = true ∨ cell3537.check = true :=
  Or.inr (by decide +kernel)

def cell3538 : QuadraticCell :=
  ⟨96, ![3, 31, 31, 84, 85], ![21, 189, 189, 507, 513], 3272493/10^8, 262178992/10^8⟩
theorem cell3538_ok : cell3538.linearCheck = true ∨ cell3538.check = true :=
  Or.inl (by decide +kernel)

def cell3539 : QuadraticCell :=
  ⟨96, ![3, 31, 31, 85, 85], ![21, 189, 189, 513, 513], 3272493/10^8, 267636733/10^8⟩
theorem cell3539_ok : cell3539.linearCheck = true ∨ cell3539.check = true :=
  Or.inl (by decide +kernel)

def cell3540 : QuadraticCell :=
  ⟨96, ![3, 32, 32, 44, 44], ![21, 195, 195, 267, 267], 3272493/10^8, 259298670/10^8⟩
theorem cell3540_ok : cell3540.linearCheck = true ∨ cell3540.check = true :=
  Or.inr (by decide +kernel)

def cell3541 : QuadraticCell :=
  ⟨96, ![3, 32, 32, 46, 47], ![21, 195, 195, 279, 285], 3272493/10^8, 232115459/10^8⟩
theorem cell3541_ok : cell3541.linearCheck = true ∨ cell3541.check = true :=
  Or.inr (by decide +kernel)

def cell3542 : QuadraticCell :=
  ⟨96, ![3, 32, 32, 47, 47], ![21, 195, 195, 285, 285], 3272493/10^8, 226555178/10^8⟩
theorem cell3542_ok : cell3542.linearCheck = true ∨ cell3542.check = true :=
  Or.inl (by decide +kernel)

def cell3543 : QuadraticCell :=
  ⟨96, ![3, 32, 33, 44, 44], ![21, 195, 201, 267, 267], 3272493/10^8, 258203841/10^8⟩
theorem cell3543_ok : cell3543.linearCheck = true ∨ cell3543.check = true :=
  Or.inr (by decide +kernel)

def cell3544 : QuadraticCell :=
  ⟨96, ![3, 32, 33, 46, 47], ![21, 195, 201, 279, 285], 3272493/10^8, 231510691/10^8⟩
theorem cell3544_ok : cell3544.linearCheck = true ∨ cell3544.check = true :=
  Or.inr (by decide +kernel)

def cell3545 : QuadraticCell :=
  ⟨96, ![3, 32, 33, 47, 47], ![21, 195, 201, 285, 285], 3272493/10^8, 226050877/10^8⟩
theorem cell3545_ok : cell3545.linearCheck = true ∨ cell3545.check = true :=
  Or.inl (by decide +kernel)

def cell3546 : QuadraticCell :=
  ⟨96, ![3, 32, 34, 82, 84], ![21, 195, 207, 495, 507], 3272493/10^8, 221082706/10^8⟩
theorem cell3546_ok : cell3546.linearCheck = true ∨ cell3546.check = true :=
  Or.inl (by decide +kernel)

def cell3547 : QuadraticCell :=
  ⟨96, ![3, 32, 34, 82, 85], ![21, 195, 207, 495, 513], 3272493/10^8, 226239317/10^8⟩
theorem cell3547_ok : cell3547.linearCheck = true ∨ cell3547.check = true :=
  Or.inl (by decide +kernel)

def cell3548 : QuadraticCell :=
  ⟨96, ![3, 32, 34, 83, 84], ![21, 195, 207, 501, 507], 3272493/10^8, 226715822/10^8⟩
theorem cell3548_ok : cell3548.linearCheck = true ∨ cell3548.check = true :=
  Or.inl (by decide +kernel)

def cell3549 : QuadraticCell :=
  ⟨96, ![3, 32, 34, 83, 85], ![21, 195, 207, 501, 513], 3272493/10^8, 231930248/10^8⟩
theorem cell3549_ok : cell3549.linearCheck = true ∨ cell3549.check = true :=
  Or.inr (by decide +kernel)

def cell3550 : QuadraticCell :=
  ⟨96, ![3, 32, 35, 82, 84], ![21, 195, 213, 495, 507], 3272493/10^8, 215501056/10^8⟩
theorem cell3550_ok : cell3550.linearCheck = true ∨ cell3550.check = true :=
  Or.inl (by decide +kernel)

def cell3551 : QuadraticCell :=
  ⟨96, ![3, 32, 35, 82, 85], ![21, 195, 213, 495, 513], 3272493/10^8, 220595694/10^8⟩
theorem cell3551_ok : cell3551.linearCheck = true ∨ cell3551.check = true :=
  Or.inl (by decide +kernel)

def cell3552 : QuadraticCell :=
  ⟨96, ![3, 32, 35, 83, 84], ![21, 195, 213, 501, 507], 3272493/10^8, 221082706/10^8⟩
theorem cell3552_ok : cell3552.linearCheck = true ∨ cell3552.check = true :=
  Or.inl (by decide +kernel)

def cell3553 : QuadraticCell :=
  ⟨96, ![3, 32, 35, 83, 85], ![21, 195, 213, 501, 513], 3272493/10^8, 226239317/10^8⟩
theorem cell3553_ok : cell3553.linearCheck = true ∨ cell3553.check = true :=
  Or.inl (by decide +kernel)

def cell3554 : QuadraticCell :=
  ⟨96, ![3, 33, 33, 44, 44], ![21, 201, 201, 267, 267], 3272493/10^8, 257270849/10^8⟩
theorem cell3554_ok : cell3554.linearCheck = true ∨ cell3554.check = true :=
  Or.inr (by decide +kernel)

def cell3555 : QuadraticCell :=
  ⟨96, ![3, 33, 33, 46, 47], ![21, 201, 201, 279, 285], 3272493/10^8, 231089717/10^8⟩
theorem cell3555_ok : cell3555.linearCheck = true ∨ cell3555.check = true :=
  Or.inr (by decide +kernel)

def cell3556 : QuadraticCell :=
  ⟨96, ![3, 33, 33, 47, 47], ![21, 201, 201, 285, 285], 3272493/10^8, 225735225/10^8⟩
theorem cell3556_ok : cell3556.linearCheck = true ∨ cell3556.check = true :=
  Or.inl (by decide +kernel)

def cell3557 : QuadraticCell :=
  ⟨96, ![3, 33, 33, 84, 84], ![21, 201, 201, 507, 507], 3272493/10^8, 232003543/10^8⟩
theorem cell3557_ok : cell3557.linearCheck = true ∨ cell3557.check = true :=
  Or.inr (by decide +kernel)

def cell3558 : QuadraticCell :=
  ⟨96, ![3, 33, 34, 82, 84], ![21, 201, 207, 495, 507], 3272493/10^8, 215098344/10^8⟩
theorem cell3558_ok : cell3558.linearCheck = true ∨ cell3558.check = true :=
  Or.inl (by decide +kernel)

def cell3559 : QuadraticCell :=
  ⟨96, ![3, 33, 34, 82, 85], ![21, 201, 207, 495, 513], 3272493/10^8, 220207262/10^8⟩
theorem cell3559_ok : cell3559.linearCheck = true ∨ cell3559.check = true :=
  Or.inl (by decide +kernel)

def cell3560 : QuadraticCell :=
  ⟨96, ![3, 33, 34, 83, 84], ![21, 201, 207, 501, 507], 3272493/10^8, 220691840/10^8⟩
theorem cell3560_ok : cell3560.linearCheck = true ∨ cell3560.check = true :=
  Or.inl (by decide +kernel)

def cell3561 : QuadraticCell :=
  ⟨96, ![3, 33, 34, 83, 85], ![21, 201, 207, 501, 513], 3272493/10^8, 225862213/10^8⟩
theorem cell3561_ok : cell3561.linearCheck = true ∨ cell3561.check = true :=
  Or.inl (by decide +kernel)

def cell3562 : QuadraticCell :=
  ⟨96, ![3, 33, 35, 82, 84], ![21, 201, 213, 495, 507], 3272493/10^8, 209559896/10^8⟩
theorem cell3562_ok : cell3562.linearCheck = true ∨ cell3562.check = true :=
  Or.inl (by decide +kernel)

def cell3563 : QuadraticCell :=
  ⟨96, ![3, 33, 35, 82, 85], ![21, 201, 213, 495, 513], 3272493/10^8, 214602843/10^8⟩
theorem cell3563_ok : cell3563.linearCheck = true ∨ cell3563.check = true :=
  Or.inl (by decide +kernel)

def cell3564 : QuadraticCell :=
  ⟨96, ![3, 33, 35, 83, 84], ![21, 201, 213, 501, 507], 3272493/10^8, 215098344/10^8⟩
theorem cell3564_ok : cell3564.linearCheck = true ∨ cell3564.check = true :=
  Or.inl (by decide +kernel)

def cell3565 : QuadraticCell :=
  ⟨96, ![3, 33, 35, 83, 85], ![21, 201, 213, 501, 513], 3272493/10^8, 220207262/10^8⟩
theorem cell3565_ok : cell3565.linearCheck = true ∨ cell3565.check = true :=
  Or.inl (by decide +kernel)

def cell3566 : QuadraticCell :=
  ⟨96, ![3, 34, 34, 45, 47], ![21, 207, 207, 273, 285], 3272493/10^8, 234879366/10^8⟩
theorem cell3566_ok : cell3566.linearCheck = true ∨ cell3566.check = true :=
  Or.inr (by decide +kernel)

def cell3567 : QuadraticCell :=
  ⟨96, ![3, 34, 34, 46, 46], ![21, 207, 207, 279, 279], 3272493/10^8, 235147206/10^8⟩
theorem cell3567_ok : cell3567.linearCheck = true ∨ cell3567.check = true :=
  Or.inr (by decide +kernel)

def cell3568 : QuadraticCell :=
  ⟨96, ![3, 34, 34, 46, 47], ![21, 207, 207, 279, 285], 3272493/10^8, 229946596/10^8⟩
theorem cell3568_ok : cell3568.linearCheck = true ∨ cell3568.check = true :=
  Or.inr (by decide +kernel)

def cell3569 : QuadraticCell :=
  ⟨96, ![3, 34, 34, 47, 47], ![21, 207, 207, 285, 285], 3272493/10^8, 224816167/10^8⟩
theorem cell3569_ok : cell3569.linearCheck = true ∨ cell3569.check = true :=
  Or.inl (by decide +kernel)

def cell3570 : QuadraticCell :=
  ⟨96, ![3, 34, 34, 84, 86], ![21, 207, 207, 507, 519], 3272493/10^8, 230427574/10^8⟩
theorem cell3570_ok : cell3570.linearCheck = true ∨ cell3570.check = true :=
  Or.inr (by decide +kernel)

def cell3571 : QuadraticCell :=
  ⟨96, ![3, 34, 35, 45, 47], ![21, 207, 213, 273, 285], 3272493/10^8, 234035849/10^8⟩
theorem cell3571_ok : cell3571.linearCheck = true ∨ cell3571.check = true :=
  Or.inr (by decide +kernel)

def cell3572 : QuadraticCell :=
  ⟨96, ![3, 34, 35, 46, 46], ![21, 207, 213, 279, 279], 3272493/10^8, 234312829/10^8⟩
theorem cell3572_ok : cell3572.linearCheck = true ∨ cell3572.check = true :=
  Or.inr (by decide +kernel)

def cell3573 : QuadraticCell :=
  ⟨96, ![3, 34, 35, 46, 47], ![21, 207, 213, 279, 285], 3272493/10^8, 229225411/10^8⟩
theorem cell3573_ok : cell3573.linearCheck = true ∨ cell3573.check = true :=
  Or.inr (by decide +kernel)

def cell3574 : QuadraticCell :=
  ⟨96, ![3, 34, 35, 47, 47], ![21, 207, 213, 285, 285], 3272493/10^8, 224213558/10^8⟩
theorem cell3574_ok : cell3574.linearCheck = true ∨ cell3574.check = true :=
  Or.inl (by decide +kernel)

def cell3575 : QuadraticCell :=
  ⟨96, ![3, 34, 35, 84, 86], ![21, 207, 213, 507, 519], 3272493/10^8, 224700619/10^8⟩
theorem cell3575_ok : cell3575.linearCheck = true ∨ cell3575.check = true :=
  Or.inl (by decide +kernel)

def cell3576 : QuadraticCell :=
  ⟨96, ![3, 34, 35, 84, 87], ![21, 207, 213, 507, 525], 3272493/10^8, 229426696/10^8⟩
theorem cell3576_ok : cell3576.linearCheck = true ∨ cell3576.check = true :=
  Or.inr (by decide +kernel)

def cell3577 : QuadraticCell :=
  ⟨96, ![3, 34, 35, 85, 86], ![21, 207, 213, 513, 519], 3272493/10^8, 229971463/10^8⟩
theorem cell3577_ok : cell3577.linearCheck = true ∨ cell3577.check = true :=
  Or.inr (by decide +kernel)

def cell3578 : QuadraticCell :=
  ⟨96, ![3, 35, 35, 45, 47], ![21, 213, 213, 273, 285], 3272493/10^8, 233372842/10^8⟩
theorem cell3578_ok : cell3578.linearCheck = true ∨ cell3578.check = true :=
  Or.inr (by decide +kernel)

def cell3579 : QuadraticCell :=
  ⟨96, ![3, 35, 35, 46, 46], ![21, 213, 213, 279, 279], 3272493/10^8, 233658806/10^8⟩
theorem cell3579_ok : cell3579.linearCheck = true ∨ cell3579.check = true :=
  Or.inr (by decide +kernel)

def cell3580 : QuadraticCell :=
  ⟨96, ![3, 35, 35, 46, 47], ![21, 213, 213, 279, 285], 3272493/10^8, 228689274/10^8⟩
theorem cell3580_ok : cell3580.linearCheck = true ∨ cell3580.check = true :=
  Or.inr (by decide +kernel)

def cell3581 : QuadraticCell :=
  ⟨96, ![3, 35, 35, 47, 47], ![21, 213, 213, 285, 285], 3272493/10^8, 223800744/10^8⟩
theorem cell3581_ok : cell3581.linearCheck = true ∨ cell3581.check = true :=
  Or.inl (by decide +kernel)

def cell3582 : QuadraticCell :=
  ⟨96, ![3, 35, 35, 84, 86], ![21, 213, 213, 507, 519], 3272493/10^8, 219019435/10^8⟩
theorem cell3582_ok : cell3582.linearCheck = true ∨ cell3582.check = true :=
  Or.inl (by decide +kernel)

def cell3583 : QuadraticCell :=
  ⟨96, ![3, 35, 35, 84, 87], ![21, 213, 213, 507, 525], 3272493/10^8, 223680640/10^8⟩
theorem cell3583_ok : cell3583.linearCheck = true ∨ cell3583.check = true :=
  Or.inl (by decide +kernel)

def cell3584 : QuadraticCell :=
  ⟨96, ![3, 35, 35, 85, 86], ![21, 213, 213, 513, 519], 3272493/10^8, 224234493/10^8⟩
theorem cell3584_ok : cell3584.linearCheck = true ∨ cell3584.check = true :=
  Or.inl (by decide +kernel)

def cell3585 : QuadraticCell :=
  ⟨96, ![3, 35, 35, 85, 87], ![21, 213, 213, 513, 525], 3272493/10^8, 228974964/10^8⟩
theorem cell3585_ok : cell3585.linearCheck = true ∨ cell3585.check = true :=
  Or.inr (by decide +kernel)

def cell3586 : QuadraticCell :=
  ⟨96, ![3, 35, 35, 86, 86], ![21, 213, 213, 519, 519], 3272493/10^8, 229256897/10^8⟩
theorem cell3586_ok : cell3586.linearCheck = true ∨ cell3586.check = true :=
  Or.inr (by decide +kernel)

def cell3587 : QuadraticCell :=
  ⟨96, ![3, 42, 64, 64, 76], ![21, 255, 387, 387, 459], 3272493/10^8, 217587162/10^8⟩
theorem cell3587_ok : cell3587.linearCheck = true ∨ cell3587.check = true :=
  Or.inl (by decide +kernel)

def cell3588 : QuadraticCell :=
  ⟨96, ![3, 42, 64, 64, 77], ![21, 255, 387, 387, 465], 3272493/10^8, 216711364/10^8⟩
theorem cell3588_ok : cell3588.linearCheck = true ∨ cell3588.check = true :=
  Or.inl (by decide +kernel)

def cell3589 : QuadraticCell :=
  ⟨96, ![3, 42, 64, 65, 76], ![21, 255, 387, 393, 459], 3272493/10^8, 221537881/10^8⟩
theorem cell3589_ok : cell3589.linearCheck = true ∨ cell3589.check = true :=
  Or.inl (by decide +kernel)

def cell3590 : QuadraticCell :=
  ⟨96, ![3, 42, 64, 65, 77], ![21, 255, 387, 393, 465], 3272493/10^8, 220814931/10^8⟩
theorem cell3590_ok : cell3590.linearCheck = true ∨ cell3590.check = true :=
  Or.inl (by decide +kernel)

def cell3591 : QuadraticCell :=
  ⟨96, ![3, 42, 64, 66, 78], ![21, 255, 387, 399, 471], 3272493/10^8, 223895888/10^8⟩
theorem cell3591_ok : cell3591.linearCheck = true ∨ cell3591.check = true :=
  Or.inl (by decide +kernel)

def cell3592 : QuadraticCell :=
  ⟨96, ![3, 42, 64, 66, 79], ![21, 255, 387, 399, 477], 3272493/10^8, 222854288/10^8⟩
theorem cell3592_ok : cell3592.linearCheck = true ∨ cell3592.check = true :=
  Or.inl (by decide +kernel)

def cell3593 : QuadraticCell :=
  ⟨96, ![3, 42, 64, 67, 78], ![21, 255, 387, 405, 471], 3272493/10^8, 227713608/10^8⟩
theorem cell3593_ok : cell3593.linearCheck = true ∨ cell3593.check = true :=
  Or.inl (by decide +kernel)

def cell3594 : QuadraticCell :=
  ⟨96, ![3, 42, 64, 67, 79], ![21, 255, 387, 405, 477], 3272493/10^8, 226823083/10^8⟩
theorem cell3594_ok : cell3594.linearCheck = true ∨ cell3594.check = true :=
  Or.inl (by decide +kernel)

def cell3595 : QuadraticCell :=
  ⟨96, ![3, 42, 65, 65, 76], ![21, 255, 393, 393, 459], 3272493/10^8, 225609254/10^8⟩
theorem cell3595_ok : cell3595.linearCheck = true ∨ cell3595.check = true :=
  Or.inl (by decide +kernel)

def cell3596 : QuadraticCell :=
  ⟨96, ![3, 42, 65, 65, 77], ![21, 255, 393, 393, 465], 3272493/10^8, 225033987/10^8⟩
theorem cell3596_ok : cell3596.linearCheck = true ∨ cell3596.check = true :=
  Or.inl (by decide +kernel)

def cell3597 : QuadraticCell :=
  ⟨96, ![3, 42, 65, 66, 78], ![21, 255, 393, 399, 471], 3272493/10^8, 228368908/10^8⟩
theorem cell3597_ok : cell3597.linearCheck = true ∨ cell3597.check = true :=
  Or.inl (by decide +kernel)

def cell3598 : QuadraticCell :=
  ⟨96, ![3, 42, 65, 66, 79], ![21, 255, 393, 399, 477], 3272493/10^8, 227462435/10^8⟩
theorem cell3598_ok : cell3598.linearCheck = true ∨ cell3598.check = true :=
  Or.inl (by decide +kernel)

def cell3599 : QuadraticCell :=
  ⟨96, ![3, 42, 65, 67, 78], ![21, 255, 393, 405, 471], 3272493/10^8, 232295904/10^8⟩
theorem cell3599_ok : cell3599.linearCheck = true ∨ cell3599.check = true :=
  Or.inr (by decide +kernel)

def cell3600 : QuadraticCell :=
  ⟨96, ![3, 42, 65, 67, 79], ![21, 255, 393, 405, 477], 3272493/10^8, 231535628/10^8⟩
theorem cell3600_ok : cell3600.linearCheck = true ∨ cell3600.check = true :=
  Or.inr (by decide +kernel)

def cell3601 : QuadraticCell :=
  ⟨96, ![3, 43, 64, 64, 76], ![21, 261, 387, 387, 459], 3272493/10^8, 223335529/10^8⟩
theorem cell3601_ok : cell3601.linearCheck = true ∨ cell3601.check = true :=
  Or.inl (by decide +kernel)

def cell3602 : QuadraticCell :=
  ⟨96, ![3, 43, 64, 64, 77], ![21, 261, 387, 387, 465], 3272493/10^8, 222365160/10^8⟩
theorem cell3602_ok : cell3602.linearCheck = true ∨ cell3602.check = true :=
  Or.inl (by decide +kernel)

def cell3603 : QuadraticCell :=
  ⟨96, ![3, 43, 64, 65, 76], ![21, 261, 387, 393, 459], 3272493/10^8, 227210908/10^8⟩
theorem cell3603_ok : cell3603.linearCheck = true ∨ cell3603.check = true :=
  Or.inl (by decide +kernel)

def cell3604 : QuadraticCell :=
  ⟨96, ![3, 43, 64, 65, 77], ![21, 261, 387, 393, 465], 3272493/10^8, 226390948/10^8⟩
theorem cell3604_ok : cell3604.linearCheck = true ∨ cell3604.check = true :=
  Or.inl (by decide +kernel)

def cell3605 : QuadraticCell :=
  ⟨96, ![3, 43, 64, 66, 78], ![21, 261, 387, 399, 471], 3272493/10^8, 229286130/10^8⟩
theorem cell3605_ok : cell3605.linearCheck = true ∨ cell3605.check = true :=
  Or.inr (by decide +kernel)

def cell3606 : QuadraticCell :=
  ⟨96, ![3, 43, 64, 66, 79], ![21, 261, 387, 399, 477], 3272493/10^8, 228136440/10^8⟩
theorem cell3606_ok : cell3606.linearCheck = true ∨ cell3606.check = true :=
  Or.inl (by decide +kernel)

def cell3607 : QuadraticCell :=
  ⟨96, ![3, 43, 64, 67, 78], ![21, 261, 387, 405, 471], 3272493/10^8, 233015552/10^8⟩
theorem cell3607_ok : cell3607.linearCheck = true ∨ cell3607.check = true :=
  Or.inr (by decide +kernel)

def cell3608 : QuadraticCell :=
  ⟨96, ![3, 43, 64, 67, 79], ![21, 261, 387, 405, 477], 3272493/10^8, 232014897/10^8⟩
theorem cell3608_ok : cell3608.linearCheck = true ∨ cell3608.check = true :=
  Or.inr (by decide +kernel)

def cell3609 : QuadraticCell :=
  ⟨96, ![3, 43, 65, 65, 76], ![21, 261, 393, 393, 459], 3272493/10^8, 231206570/10^8⟩
theorem cell3609_ok : cell3609.linearCheck = true ∨ cell3609.check = true :=
  Or.inr (by decide +kernel)

def cell3610 : QuadraticCell :=
  ⟨96, ![3, 43, 65, 65, 77], ![21, 261, 393, 393, 465], 3272493/10^8, 230532214/10^8⟩
theorem cell3610_ok : cell3610.linearCheck = true ∨ cell3610.check = true :=
  Or.inr (by decide +kernel)

def cell3611 : QuadraticCell :=
  ⟨96, ![3, 43, 65, 66, 78], ![21, 261, 393, 399, 471], 3272493/10^8, 233679904/10^8⟩
theorem cell3611_ok : cell3611.linearCheck = true ∨ cell3611.check = true :=
  Or.inr (by decide +kernel)

def cell3612 : QuadraticCell :=
  ⟨96, ![3, 43, 65, 66, 79], ![21, 261, 393, 399, 477], 3272493/10^8, 232664006/10^8⟩
theorem cell3612_ok : cell3612.linearCheck = true ∨ cell3612.check = true :=
  Or.inr (by decide +kernel)

def cell3613 : QuadraticCell :=
  ⟨96, ![3, 44, 62, 64, 74], ![21, 267, 375, 387, 447], 3272493/10^8, 222992537/10^8⟩
theorem cell3613_ok : cell3613.linearCheck = true ∨ cell3613.check = true :=
  Or.inl (by decide +kernel)

def cell3614 : QuadraticCell :=
  ⟨96, ![3, 44, 62, 64, 75], ![21, 267, 375, 387, 453], 3272493/10^8, 222125538/10^8⟩
theorem cell3614_ok : cell3614.linearCheck = true ∨ cell3614.check = true :=
  Or.inl (by decide +kernel)

def cell3615 : QuadraticCell :=
  ⟨96, ![3, 44, 62, 65, 74], ![21, 267, 375, 393, 447], 3272493/10^8, 226242597/10^8⟩
theorem cell3615_ok : cell3615.linearCheck = true ∨ cell3615.check = true :=
  Or.inl (by decide +kernel)

def cell3616 : QuadraticCell :=
  ⟨96, ![3, 44, 62, 65, 75], ![21, 267, 375, 393, 453], 3272493/10^8, 225538780/10^8⟩
theorem cell3616_ok : cell3616.linearCheck = true ∨ cell3616.check = true :=
  Or.inl (by decide +kernel)

def cell3617 : QuadraticCell :=
  ⟨96, ![3, 44, 63, 64, 74], ![21, 267, 381, 387, 447], 3272493/10^8, 226950637/10^8⟩
theorem cell3617_ok : cell3617.linearCheck = true ∨ cell3617.check = true :=
  Or.inl (by decide +kernel)

def cell3618 : QuadraticCell :=
  ⟨96, ![3, 44, 63, 64, 75], ![21, 267, 381, 387, 453], 3272493/10^8, 226232698/10^8⟩
theorem cell3618_ok : cell3618.linearCheck = true ∨ cell3618.check = true :=
  Or.inl (by decide +kernel)

def cell3619 : QuadraticCell :=
  ⟨96, ![3, 44, 63, 65, 74], ![21, 267, 381, 393, 447], 3272493/10^8, 230329206/10^8⟩
theorem cell3619_ok : cell3619.linearCheck = true ∨ cell3619.check = true :=
  Or.inr (by decide +kernel)

def cell3620 : QuadraticCell :=
  ⟨96, ![3, 44, 63, 65, 75], ![21, 267, 381, 393, 453], 3272493/10^8, 229769734/10^8⟩
theorem cell3620_ok : cell3620.linearCheck = true ∨ cell3620.check = true :=
  Or.inr (by decide +kernel)

def cell3621 : QuadraticCell :=
  ⟨96, ![3, 44, 64, 64, 76], ![21, 267, 387, 387, 459], 3272493/10^8, 229311213/10^8⟩
theorem cell3621_ok : cell3621.linearCheck = true ∨ cell3621.check = true :=
  Or.inr (by decide +kernel)

def cell3622 : QuadraticCell :=
  ⟨96, ![3, 44, 64, 64, 77], ![21, 267, 387, 387, 465], 3272493/10^8, 228262038/10^8⟩
theorem cell3622_ok : cell3622.linearCheck = true ∨ cell3622.check = true :=
  Or.inl (by decide +kernel)

def cell3623 : QuadraticCell :=
  ⟨96, ![3, 44, 64, 65, 76], ![21, 267, 387, 393, 459], 3272493/10^8, 233123098/10^8⟩
theorem cell3623_ok : cell3623.linearCheck = true ∨ cell3623.check = true :=
  Or.inr (by decide +kernel)

def cell3624 : QuadraticCell :=
  ⟨96, ![3, 44, 64, 65, 77], ![21, 267, 387, 393, 465], 3272493/10^8, 232221582/10^8⟩
theorem cell3624_ok : cell3624.linearCheck = true ∨ cell3624.check = true :=
  Or.inr (by decide +kernel)

def cell3625 : QuadraticCell :=
  ⟨96, ![3, 45, 62, 64, 74], ![21, 273, 375, 387, 447], 3272493/10^8, 229346030/10^8⟩
theorem cell3625_ok : cell3625.linearCheck = true ∨ cell3625.check = true :=
  Or.inr (by decide +kernel)

def cell3626 : QuadraticCell :=
  ⟨96, ![3, 45, 62, 64, 75], ![21, 273, 375, 387, 453], 3272493/10^8, 228431414/10^8⟩
theorem cell3626_ok : cell3626.linearCheck = true ∨ cell3626.check = true :=
  Or.inl (by decide +kernel)

def cell3627 : QuadraticCell :=
  ⟨96, ![3, 45, 62, 65, 74], ![21, 273, 375, 393, 447], 3272493/10^8, 232554959/10^8⟩
theorem cell3627_ok : cell3627.linearCheck = true ∨ cell3627.check = true :=
  Or.inr (by decide +kernel)

def cell3628 : QuadraticCell :=
  ⟨96, ![3, 45, 62, 65, 75], ![21, 273, 375, 393, 453], 3272493/10^8, 231799619/10^8⟩
theorem cell3628_ok : cell3628.linearCheck = true ∨ cell3628.check = true :=
  Or.inr (by decide +kernel)

def cell3629 : QuadraticCell :=
  ⟨96, ![3, 45, 63, 64, 74], ![21, 273, 381, 387, 447], 3272493/10^8, 233266577/10^8⟩
theorem cell3629_ok : cell3629.linearCheck = true ∨ cell3629.check = true :=
  Or.inr (by decide +kernel)

def cell3630 : QuadraticCell :=
  ⟨96, ![3, 45, 63, 64, 75], ![21, 273, 381, 387, 453], 3272493/10^8, 232497664/10^8⟩
theorem cell3630_ok : cell3630.linearCheck = true ∨ cell3630.check = true :=
  Or.inr (by decide +kernel)

def cell3631 : QuadraticCell :=
  ⟨96, ![3, 45, 67, 67, 76], ![21, 273, 405, 405, 459], 3272493/10^8, 257688787/10^8⟩
theorem cell3631_ok : cell3631.linearCheck = true ∨ cell3631.check = true :=
  Or.inr (by decide +kernel)

def cell3632 : QuadraticCell :=
  ⟨96, ![3, 45, 67, 67, 77], ![21, 273, 405, 405, 465], 3272493/10^8, 257422614/10^8⟩
theorem cell3632_ok : cell3632.linearCheck = true ∨ cell3632.check = true :=
  Or.inr (by decide +kernel)

def cell3633 : QuadraticCell :=
  ⟨96, ![3, 45, 67, 67, 78], ![21, 273, 405, 405, 471], 3272493/10^8, 256894683/10^8⟩
theorem cell3633_ok : cell3633.linearCheck = true ∨ cell3633.check = true :=
  Or.inr (by decide +kernel)

def cell3634 : QuadraticCell :=
  ⟨96, ![3, 46, 65, 67, 74], ![21, 279, 393, 405, 447], 3272493/10^8, 256709926/10^8⟩
theorem cell3634_ok : cell3634.linearCheck = true ∨ cell3634.check = true :=
  Or.inr (by decide +kernel)

def cell3635 : QuadraticCell :=
  ⟨96, ![3, 46, 65, 67, 75], ![21, 279, 393, 405, 453], 3272493/10^8, 256632001/10^8⟩
theorem cell3635_ok : cell3635.linearCheck = true ∨ cell3635.check = true :=
  Or.inr (by decide +kernel)

def cell3636 : QuadraticCell :=
  ⟨96, ![3, 46, 66, 66, 76], ![21, 279, 399, 399, 459], 3272493/10^8, 256650375/10^8⟩
theorem cell3636_ok : cell3636.linearCheck = true ∨ cell3636.check = true :=
  Or.inr (by decide +kernel)

def cell3637 : QuadraticCell :=
  ⟨96, ![3, 46, 66, 67, 76], ![21, 279, 399, 405, 459], 3272493/10^8, 260125079/10^8⟩
theorem cell3637_ok : cell3637.linearCheck = true ∨ cell3637.check = true :=
  Or.inr (by decide +kernel)

def cell3638 : QuadraticCell :=
  ⟨96, ![3, 46, 66, 67, 77], ![21, 279, 399, 405, 465], 3272493/10^8, 259657705/10^8⟩
theorem cell3638_ok : cell3638.linearCheck = true ∨ cell3638.check = true :=
  Or.inr (by decide +kernel)

def cell3639 : QuadraticCell :=
  ⟨96, ![3, 46, 66, 67, 78], ![21, 279, 399, 405, 471], 3272493/10^8, 258927380/10^8⟩
theorem cell3639_ok : cell3639.linearCheck = true ∨ cell3639.check = true :=
  Or.inr (by decide +kernel)

def cell3640 : QuadraticCell :=
  ⟨96, ![3, 46, 66, 67, 79], ![21, 279, 399, 405, 477], 3272493/10^8, 257935016/10^8⟩
theorem cell3640_ok : cell3640.linearCheck = true ∨ cell3640.check = true :=
  Or.inr (by decide +kernel)

def cell3641 : QuadraticCell :=
  ⟨96, ![3, 46, 67, 67, 76], ![21, 279, 405, 405, 459], 3272493/10^8, 263716403/10^8⟩
theorem cell3641_ok : cell3641.linearCheck = true ∨ cell3641.check = true :=
  Or.inl (by decide +kernel)

def cell3642 : QuadraticCell :=
  ⟨96, ![3, 46, 67, 67, 77], ![21, 279, 405, 405, 465], 3272493/10^8, 263384422/10^8⟩
theorem cell3642_ok : cell3642.linearCheck = true ∨ cell3642.check = true :=
  Or.inl (by decide +kernel)

def cell3643 : QuadraticCell :=
  ⟨96, ![3, 46, 67, 67, 78], ![21, 279, 405, 405, 471], 3272493/10^8, 262787001/10^8⟩
theorem cell3643_ok : cell3643.linearCheck = true ∨ cell3643.check = true :=
  Or.inl (by decide +kernel)

def cell3644 : QuadraticCell :=
  ⟨96, ![3, 46, 67, 67, 79], ![21, 279, 405, 405, 477], 3272493/10^8, 261924896/10^8⟩
theorem cell3644_ok : cell3644.linearCheck = true ∨ cell3644.check = true :=
  Or.inl (by decide +kernel)

def cell3645 : QuadraticCell :=
  ⟨96, ![3, 47, 64, 66, 74], ![21, 285, 387, 399, 447], 3272493/10^8, 256393351/10^8⟩
theorem cell3645_ok : cell3645.linearCheck = true ∨ cell3645.check = true :=
  Or.inr (by decide +kernel)

def cell3646 : QuadraticCell :=
  ⟨96, ![3, 47, 64, 67, 74], ![21, 285, 387, 405, 447], 3272493/10^8, 259306015/10^8⟩
theorem cell3646_ok : cell3646.linearCheck = true ∨ cell3646.check = true :=
  Or.inr (by decide +kernel)

def cell3647 : QuadraticCell :=
  ⟨96, ![3, 47, 64, 67, 75], ![21, 285, 387, 405, 453], 3272493/10^8, 259055006/10^8⟩
theorem cell3647_ok : cell3647.linearCheck = true ∨ cell3647.check = true :=
  Or.inr (by decide +kernel)

def cell3648 : QuadraticCell :=
  ⟨96, ![3, 47, 65, 66, 74], ![21, 285, 393, 399, 447], 3272493/10^8, 260041408/10^8⟩
theorem cell3648_ok : cell3648.linearCheck = true ∨ cell3648.check = true :=
  Or.inr (by decide +kernel)

def cell3649 : QuadraticCell :=
  ⟨96, ![3, 47, 65, 66, 75], ![21, 285, 393, 399, 453], 3272493/10^8, 259779131/10^8⟩
theorem cell3649_ok : cell3649.linearCheck = true ∨ cell3649.check = true :=
  Or.inr (by decide +kernel)

def cell3650 : QuadraticCell :=
  ⟨96, ![3, 47, 65, 67, 74], ![21, 285, 393, 405, 447], 3272493/10^8, 263075090/10^8⟩
theorem cell3650_ok : cell3650.linearCheck = true ∨ cell3650.check = true :=
  Or.inl (by decide +kernel)

def cell3651 : QuadraticCell :=
  ⟨96, ![3, 47, 65, 67, 75], ![21, 285, 393, 405, 453], 3272493/10^8, 262956907/10^8⟩
theorem cell3651_ok : cell3651.linearCheck = true ∨ cell3651.check = true :=
  Or.inl (by decide +kernel)

def cell3652 : QuadraticCell :=
  ⟨96, ![3, 47, 66, 66, 76], ![21, 285, 399, 399, 459], 3272493/10^8, 262932691/10^8⟩
theorem cell3652_ok : cell3652.linearCheck = true ∨ cell3652.check = true :=
  Or.inl (by decide +kernel)

def cell3653 : QuadraticCell :=
  ⟨96, ![3, 47, 66, 66, 77], ![21, 285, 399, 399, 465], 3272493/10^8, 262278379/10^8⟩
theorem cell3653_ok : cell3653.linearCheck = true ∨ cell3653.check = true :=
  Or.inl (by decide +kernel)

def cell3654 : QuadraticCell :=
  ⟨96, ![3, 47, 66, 66, 78], ![21, 285, 399, 399, 471], 3272493/10^8, 261359797/10^8⟩
theorem cell3654_ok : cell3654.linearCheck = true ∨ cell3654.check = true :=
  Or.inl (by decide +kernel)

def cell3655 : QuadraticCell :=
  ⟨96, ![3, 47, 66, 66, 79], ![21, 285, 399, 399, 477], 3272493/10^8, 260178107/10^8⟩
theorem cell3655_ok : cell3655.linearCheck = true ∨ cell3655.check = true :=
  Or.inr (by decide +kernel)

def cell3656 : QuadraticCell :=
  ⟨96, ![3, 47, 66, 67, 76], ![21, 285, 399, 405, 459], 3272493/10^8, 266367055/10^8⟩
theorem cell3656_ok : cell3656.linearCheck = true ∨ cell3656.check = true :=
  Or.inl (by decide +kernel)

def cell3657 : QuadraticCell :=
  ⟨96, ![3, 47, 66, 67, 77], ![21, 285, 399, 405, 465], 3272493/10^8, 265849019/10^8⟩
theorem cell3657_ok : cell3657.linearCheck = true ∨ cell3657.check = true :=
  Or.inl (by decide +kernel)

def cell3658 : QuadraticCell :=
  ⟨96, ![3, 47, 66, 67, 78], ![21, 285, 399, 405, 471], 3272493/10^8, 265064306/10^8⟩
theorem cell3658_ok : cell3658.linearCheck = true ∨ cell3658.check = true :=
  Or.inl (by decide +kernel)

def cell3659 : QuadraticCell :=
  ⟨96, ![3, 47, 66, 67, 79], ![21, 285, 399, 405, 477], 3272493/10^8, 264013918/10^8⟩
theorem cell3659_ok : cell3659.linearCheck = true ∨ cell3659.check = true :=
  Or.inl (by decide +kernel)

def cell3660 : QuadraticCell :=
  ⟨96, ![3, 47, 67, 67, 76], ![21, 285, 405, 405, 459], 3272493/10^8, 269916392/10^8⟩
theorem cell3660_ok : cell3660.linearCheck = true ∨ cell3660.check = true :=
  Or.inl (by decide +kernel)

def cell3661 : QuadraticCell :=
  ⟨96, ![3, 47, 67, 67, 77], ![21, 285, 405, 405, 465], 3272493/10^8, 269531254/10^8⟩
theorem cell3661_ok : cell3661.linearCheck = true ∨ cell3661.check = true :=
  Or.inl (by decide +kernel)

def cell3662 : QuadraticCell :=
  ⟨96, ![3, 47, 67, 67, 78], ![21, 285, 405, 405, 471], 3272493/10^8, 268877058/10^8⟩
theorem cell3662_ok : cell3662.linearCheck = true ∨ cell3662.check = true :=
  Or.inl (by decide +kernel)

def cell3663 : QuadraticCell :=
  ⟨96, ![3, 47, 67, 67, 79], ![21, 285, 405, 405, 477], 3272493/10^8, 267954648/10^8⟩
theorem cell3663_ok : cell3663.linearCheck = true ∨ cell3663.check = true :=
  Or.inl (by decide +kernel)

def cell3664 : QuadraticCell :=
  ⟨96, ![3, 50, 52, 64, 66], ![21, 303, 315, 387, 399], 3272493/10^8, 219250177/10^8⟩
theorem cell3664_ok : cell3664.linearCheck = true ∨ cell3664.check = true :=
  Or.inl (by decide +kernel)

def cell3665 : QuadraticCell :=
  ⟨96, ![3, 50, 52, 64, 67], ![21, 303, 315, 387, 405], 3272493/10^8, 219066453/10^8⟩
theorem cell3665_ok : cell3665.linearCheck = true ∨ cell3665.check = true :=
  Or.inl (by decide +kernel)

def cell3666 : QuadraticCell :=
  ⟨96, ![3, 50, 52, 65, 66], ![21, 303, 315, 393, 399], 3272493/10^8, 219921259/10^8⟩
theorem cell3666_ok : cell3666.linearCheck = true ∨ cell3666.check = true :=
  Or.inl (by decide +kernel)

def cell3667 : QuadraticCell :=
  ⟨96, ![3, 50, 52, 65, 67], ![21, 303, 315, 393, 405], 3272493/10^8, 219931218/10^8⟩
theorem cell3667_ok : cell3667.linearCheck = true ∨ cell3667.check = true :=
  Or.inl (by decide +kernel)

def cell3668 : QuadraticCell :=
  ⟨96, ![3, 50, 52, 82, 84], ![21, 303, 315, 495, 507], 3272493/10^8, 218546865/10^8⟩
theorem cell3668_ok : cell3668.linearCheck = true ∨ cell3668.check = true :=
  Or.inl (by decide +kernel)

def cell3669 : QuadraticCell :=
  ⟨96, ![3, 50, 52, 82, 85], ![21, 303, 315, 495, 513], 3272493/10^8, 217607903/10^8⟩
theorem cell3669_ok : cell3669.linearCheck = true ∨ cell3669.check = true :=
  Or.inl (by decide +kernel)

def cell3670 : QuadraticCell :=
  ⟨96, ![3, 50, 52, 83, 84], ![21, 303, 315, 501, 507], 3272493/10^8, 218462148/10^8⟩
theorem cell3670_ok : cell3670.linearCheck = true ∨ cell3670.check = true :=
  Or.inl (by decide +kernel)

def cell3671 : QuadraticCell :=
  ⟨96, ![3, 50, 52, 83, 85], ![21, 303, 315, 501, 513], 3272493/10^8, 217717909/10^8⟩
theorem cell3671_ok : cell3671.linearCheck = true ∨ cell3671.check = true :=
  Or.inl (by decide +kernel)

def cell3672 : QuadraticCell :=
  ⟨96, ![3, 50, 52, 84, 84], ![21, 303, 315, 507, 507], 3272493/10^8, 218145185/10^8⟩
theorem cell3672_ok : cell3672.linearCheck = true ∨ cell3672.check = true :=
  Or.inl (by decide +kernel)

def cell3673 : QuadraticCell :=
  ⟨96, ![3, 50, 52, 84, 85], ![21, 303, 315, 507, 513], 3272493/10^8, 217596321/10^8⟩
theorem cell3673_ok : cell3673.linearCheck = true ∨ cell3673.check = true :=
  Or.inl (by decide +kernel)

def cell3674 : QuadraticCell :=
  ⟨96, ![3, 50, 52, 85, 85], ![21, 303, 315, 513, 513], 3272493/10^8, 217243273/10^8⟩
theorem cell3674_ok : cell3674.linearCheck = true ∨ cell3674.check = true :=
  Or.inl (by decide +kernel)

def cell3675 : QuadraticCell :=
  ⟨96, ![3, 50, 53, 64, 66], ![21, 303, 321, 387, 399], 3272493/10^8, 224305074/10^8⟩
theorem cell3675_ok : cell3675.linearCheck = true ∨ cell3675.check = true :=
  Or.inl (by decide +kernel)

def cell3676 : QuadraticCell :=
  ⟨96, ![3, 50, 53, 64, 67], ![21, 303, 321, 387, 405], 3272493/10^8, 224241773/10^8⟩
theorem cell3676_ok : cell3676.linearCheck = true ∨ cell3676.check = true :=
  Or.inl (by decide +kernel)

def cell3677 : QuadraticCell :=
  ⟨96, ![3, 50, 53, 65, 66], ![21, 303, 321, 393, 399], 3272493/10^8, 225095635/10^8⟩
theorem cell3677_ok : cell3677.linearCheck = true ∨ cell3677.check = true :=
  Or.inl (by decide +kernel)

def cell3678 : QuadraticCell :=
  ⟨96, ![3, 50, 53, 65, 67], ![21, 303, 321, 393, 405], 3272493/10^8, 225221140/10^8⟩
theorem cell3678_ok : cell3678.linearCheck = true ∨ cell3678.check = true :=
  Or.inl (by decide +kernel)

def cell3679 : QuadraticCell :=
  ⟨96, ![3, 50, 53, 82, 84], ![21, 303, 321, 495, 507], 3272493/10^8, 224672240/10^8⟩
theorem cell3679_ok : cell3679.linearCheck = true ∨ cell3679.check = true :=
  Or.inl (by decide +kernel)

def cell3680 : QuadraticCell :=
  ⟨96, ![3, 50, 53, 82, 85], ![21, 303, 321, 495, 513], 3272493/10^8, 223663276/10^8⟩
theorem cell3680_ok : cell3680.linearCheck = true ∨ cell3680.check = true :=
  Or.inl (by decide +kernel)

def cell3681 : QuadraticCell :=
  ⟨96, ![3, 50, 53, 83, 84], ![21, 303, 321, 501, 507], 3272493/10^8, 224516857/10^8⟩
theorem cell3681_ok : cell3681.linearCheck = true ∨ cell3681.check = true :=
  Or.inl (by decide +kernel)

def cell3682 : QuadraticCell :=
  ⟨96, ![3, 50, 53, 83, 85], ![21, 303, 321, 501, 513], 3272493/10^8, 223697062/10^8⟩
theorem cell3682_ok : cell3682.linearCheck = true ∨ cell3682.check = true :=
  Or.inl (by decide +kernel)

def cell3683 : QuadraticCell :=
  ⟨96, ![3, 50, 53, 84, 84], ![21, 303, 321, 507, 507], 3272493/10^8, 224123965/10^8⟩
theorem cell3683_ok : cell3683.linearCheck = true ∨ cell3683.check = true :=
  Or.inl (by decide +kernel)

def cell3684 : QuadraticCell :=
  ⟨96, ![3, 50, 53, 84, 85], ![21, 303, 321, 507, 513], 3272493/10^8, 223493999/10^8⟩
theorem cell3684_ok : cell3684.linearCheck = true ∨ cell3684.check = true :=
  Or.inl (by decide +kernel)

def cell3685 : QuadraticCell :=
  ⟨96, ![3, 50, 53, 85, 85], ![21, 303, 321, 513, 513], 3272493/10^8, 223054314/10^8⟩
theorem cell3685_ok : cell3685.linearCheck = true ∨ cell3685.check = true :=
  Or.inl (by decide +kernel)

def cell3686 : QuadraticCell :=
  ⟨96, ![3, 51, 52, 64, 66], ![21, 309, 315, 387, 399], 3272493/10^8, 224798842/10^8⟩
theorem cell3686_ok : cell3686.linearCheck = true ∨ cell3686.check = true :=
  Or.inl (by decide +kernel)

def cell3687 : QuadraticCell :=
  ⟨96, ![3, 51, 52, 64, 67], ![21, 309, 315, 387, 405], 3272493/10^8, 224714956/10^8⟩
theorem cell3687_ok : cell3687.linearCheck = true ∨ cell3687.check = true :=
  Or.inl (by decide +kernel)

def cell3688 : QuadraticCell :=
  ⟨96, ![3, 51, 52, 65, 66], ![21, 309, 315, 393, 399], 3272493/10^8, 225569004/10^8⟩
theorem cell3688_ok : cell3688.linearCheck = true ∨ cell3688.check = true :=
  Or.inl (by decide +kernel)

def cell3689 : QuadraticCell :=
  ⟨96, ![3, 51, 52, 65, 67], ![21, 309, 315, 393, 405], 3272493/10^8, 225673609/10^8⟩
theorem cell3689_ok : cell3689.linearCheck = true ∨ cell3689.check = true :=
  Or.inl (by decide +kernel)

def cell3690 : QuadraticCell :=
  ⟨96, ![3, 51, 52, 82, 84], ![21, 309, 315, 495, 507], 3272493/10^8, 224324695/10^8⟩
theorem cell3690_ok : cell3690.linearCheck = true ∨ cell3690.check = true :=
  Or.inl (by decide +kernel)

def cell3691 : QuadraticCell :=
  ⟨96, ![3, 51, 52, 82, 85], ![21, 309, 315, 495, 513], 3272493/10^8, 223293305/10^8⟩
theorem cell3691_ok : cell3691.linearCheck = true ∨ cell3691.check = true :=
  Or.inl (by decide +kernel)

def cell3692 : QuadraticCell :=
  ⟨96, ![3, 51, 52, 83, 84], ![21, 309, 315, 501, 507], 3272493/10^8, 224146660/10^8⟩
theorem cell3692_ok : cell3692.linearCheck = true ∨ cell3692.check = true :=
  Or.inl (by decide +kernel)

def cell3693 : QuadraticCell :=
  ⟨96, ![3, 51, 52, 83, 85], ![21, 309, 315, 501, 513], 3272493/10^8, 223304651/10^8⟩
theorem cell3693_ok : cell3693.linearCheck = true ∨ cell3693.check = true :=
  Or.inl (by decide +kernel)

def cell3694 : QuadraticCell :=
  ⟨96, ![3, 51, 52, 84, 84], ![21, 309, 315, 507, 507], 3272493/10^8, 223731437/10^8⟩
theorem cell3694_ok : cell3694.linearCheck = true ∨ cell3694.check = true :=
  Or.inl (by decide +kernel)

def cell3695 : QuadraticCell :=
  ⟨96, ![3, 51, 52, 84, 85], ![21, 309, 315, 507, 513], 3272493/10^8, 223079487/10^8⟩
theorem cell3695_ok : cell3695.linearCheck = true ∨ cell3695.check = true :=
  Or.inl (by decide +kernel)

def cell3696 : QuadraticCell :=
  ⟨96, ![3, 51, 52, 85, 85], ![21, 309, 315, 513, 513], 3272493/10^8, 222618063/10^8⟩
theorem cell3696_ok : cell3696.linearCheck = true ∨ cell3696.check = true :=
  Or.inl (by decide +kernel)

def cell3697 : QuadraticCell :=
  ⟨96, ![3, 51, 53, 64, 66], ![21, 309, 321, 387, 399], 3272493/10^8, 229916411/10^8⟩
theorem cell3697_ok : cell3697.linearCheck = true ∨ cell3697.check = true :=
  Or.inr (by decide +kernel)

def cell3698 : QuadraticCell :=
  ⟨96, ![3, 51, 53, 64, 67], ![21, 309, 321, 387, 405], 3272493/10^8, 229947785/10^8⟩
theorem cell3698_ok : cell3698.linearCheck = true ∨ cell3698.check = true :=
  Or.inr (by decide +kernel)

def cell3699 : QuadraticCell :=
  ⟨96, ![3, 51, 53, 65, 66], ![21, 309, 321, 393, 399], 3272493/10^8, 230800716/10^8⟩
theorem cell3699_ok : cell3699.linearCheck = true ∨ cell3699.check = true :=
  Or.inr (by decide +kernel)

def cell3700 : QuadraticCell :=
  ⟨96, ![3, 51, 53, 65, 67], ![21, 309, 321, 393, 405], 3272493/10^8, 231015820/10^8⟩
theorem cell3700_ok : cell3700.linearCheck = true ∨ cell3700.check = true :=
  Or.inr (by decide +kernel)

def cell3701 : QuadraticCell :=
  ⟨96, ![3, 51, 53, 82, 84], ![21, 309, 321, 495, 507], 3272493/10^8, 230480721/10^8⟩
theorem cell3701_ok : cell3701.linearCheck = true ∨ cell3701.check = true :=
  Or.inr (by decide +kernel)

def cell3702 : QuadraticCell :=
  ⟨96, ![3, 51, 53, 82, 85], ![21, 309, 321, 495, 513], 3272493/10^8, 229383679/10^8⟩
theorem cell3702_ok : cell3702.linearCheck = true ∨ cell3702.check = true :=
  Or.inr (by decide +kernel)

def cell3703 : QuadraticCell :=
  ⟨96, ![3, 51, 53, 83, 84], ![21, 309, 321, 501, 507], 3272493/10^8, 230236281/10^8⟩
theorem cell3703_ok : cell3703.linearCheck = true ∨ cell3703.check = true :=
  Or.inr (by decide +kernel)

def cell3704 : QuadraticCell :=
  ⟨96, ![3, 51, 53, 83, 85], ![21, 309, 321, 501, 513], 3272493/10^8, 229323276/10^8⟩
theorem cell3704_ok : cell3704.linearCheck = true ∨ cell3704.check = true :=
  Or.inr (by decide +kernel)

def cell3705 : QuadraticCell :=
  ⟨96, ![3, 51, 53, 84, 84], ![21, 309, 321, 507, 507], 3272493/10^8, 229749639/10^8⟩
theorem cell3705_ok : cell3705.linearCheck = true ∨ cell3705.check = true :=
  Or.inr (by decide +kernel)

def cell3706 : QuadraticCell :=
  ⟨96, ![3, 51, 53, 84, 85], ![21, 309, 321, 507, 513], 3272493/10^8, 229021345/10^8⟩
theorem cell3706_ok : cell3706.linearCheck = true ∨ cell3706.check = true :=
  Or.inr (by decide +kernel)

def cell3707 : QuadraticCell :=
  ⟨96, ![3, 51, 53, 85, 85], ![21, 309, 321, 513, 513], 3272493/10^8, 228478225/10^8⟩
theorem cell3707_ok : cell3707.linearCheck = true ∨ cell3707.check = true :=
  Or.inl (by decide +kernel)

def cell3708 : QuadraticCell :=
  ⟨96, ![3, 52, 52, 62, 62], ![21, 315, 315, 375, 375], 3272493/10^8, 226674076/10^8⟩
theorem cell3708_ok : cell3708.linearCheck = true ∨ cell3708.check = true :=
  Or.inl (by decide +kernel)

def cell3709 : QuadraticCell :=
  ⟨96, ![3, 52, 52, 62, 63], ![21, 315, 315, 375, 381], 3272493/10^8, 227289752/10^8⟩
theorem cell3709_ok : cell3709.linearCheck = true ∨ cell3709.check = true :=
  Or.inl (by decide +kernel)

def cell3710 : QuadraticCell :=
  ⟨96, ![3, 52, 52, 63, 63], ![21, 315, 315, 381, 381], 3272493/10^8, 228091581/10^8⟩
theorem cell3710_ok : cell3710.linearCheck = true ∨ cell3710.check = true :=
  Or.inl (by decide +kernel)

def cell3711 : QuadraticCell :=
  ⟨96, ![3, 52, 52, 64, 64], ![21, 315, 315, 387, 387], 3272493/10^8, 229400109/10^8⟩
theorem cell3711_ok : cell3711.linearCheck = true ∨ cell3711.check = true :=
  Or.inr (by decide +kernel)

def cell3712 : QuadraticCell :=
  ⟨96, ![3, 52, 52, 64, 65], ![21, 315, 315, 387, 393], 3272493/10^8, 229905702/10^8⟩
theorem cell3712_ok : cell3712.linearCheck = true ∨ cell3712.check = true :=
  Or.inr (by decide +kernel)

def cell3713 : QuadraticCell :=
  ⟨96, ![3, 52, 52, 65, 65], ![21, 315, 315, 393, 393], 3272493/10^8, 230595959/10^8⟩
theorem cell3713_ok : cell3713.linearCheck = true ∨ cell3713.check = true :=
  Or.inr (by decide +kernel)

def cell3714 : QuadraticCell :=
  ⟨96, ![3, 52, 52, 82, 84], ![21, 315, 315, 495, 507], 3272493/10^8, 230324672/10^8⟩
theorem cell3714_ok : cell3714.linearCheck = true ∨ cell3714.check = true :=
  Or.inr (by decide +kernel)

def cell3715 : QuadraticCell :=
  ⟨96, ![3, 52, 52, 82, 85], ![21, 315, 315, 495, 513], 3272493/10^8, 229216503/10^8⟩
theorem cell3715_ok : cell3715.linearCheck = true ∨ cell3715.check = true :=
  Or.inr (by decide +kernel)

def cell3716 : QuadraticCell :=
  ⟨96, ![3, 52, 52, 83, 84], ![21, 315, 315, 501, 507], 3272493/10^8, 230068973/10^8⟩
theorem cell3716_ok : cell3716.linearCheck = true ∨ cell3716.check = true :=
  Or.inr (by decide +kernel)

def cell3717 : QuadraticCell :=
  ⟨96, ![3, 52, 52, 83, 85], ![21, 315, 315, 501, 513], 3272493/10^8, 229144917/10^8⟩
theorem cell3717_ok : cell3717.linearCheck = true ∨ cell3717.check = true :=
  Or.inr (by decide +kernel)

def cell3718 : QuadraticCell :=
  ⟨96, ![3, 52, 52, 84, 84], ![21, 315, 315, 507, 507], 3272493/10^8, 229571212/10^8⟩
theorem cell3718_ok : cell3718.linearCheck = true ∨ cell3718.check = true :=
  Or.inr (by decide +kernel)

def cell3719 : QuadraticCell :=
  ⟨96, ![3, 52, 52, 84, 85], ![21, 315, 315, 507, 513], 3272493/10^8, 228831951/10^8⟩
theorem cell3719_ok : cell3719.linearCheck = true ∨ cell3719.check = true :=
  Or.inr (by decide +kernel)

def cell3720 : QuadraticCell :=
  ⟨96, ![3, 52, 52, 84, 86], ![21, 315, 315, 507, 519], 3272493/10^8, 227852025/10^8⟩
theorem cell3720_ok : cell3720.linearCheck = true ∨ cell3720.check = true :=
  Or.inl (by decide +kernel)

def cell3721 : QuadraticCell :=
  ⟨96, ![3, 52, 52, 84, 87], ![21, 315, 315, 507, 525], 3272493/10^8, 226632539/10^8⟩
theorem cell3721_ok : cell3721.linearCheck = true ∨ cell3721.check = true :=
  Or.inl (by decide +kernel)

def cell3722 : QuadraticCell :=
  ⟨96, ![3, 52, 52, 85, 85], ![21, 315, 315, 513, 513], 3272493/10^8, 228277957/10^8⟩
theorem cell3722_ok : cell3722.linearCheck = true ∨ cell3722.check = true :=
  Or.inl (by decide +kernel)

def cell3723 : QuadraticCell :=
  ⟨96, ![3, 52, 52, 85, 86], ![21, 315, 315, 513, 519], 3272493/10^8, 227483557/10^8⟩
theorem cell3723_ok : cell3723.linearCheck = true ∨ cell3723.check = true :=
  Or.inl (by decide +kernel)

def cell3724 : QuadraticCell :=
  ⟨96, ![3, 52, 52, 85, 87], ![21, 315, 315, 513, 525], 3272493/10^8, 226449644/10^8⟩
theorem cell3724_ok : cell3724.linearCheck = true ∨ cell3724.check = true :=
  Or.inl (by decide +kernel)

def cell3725 : QuadraticCell :=
  ⟨96, ![3, 52, 52, 86, 86], ![21, 315, 315, 519, 519], 3272493/10^8, 226875197/10^8⟩
theorem cell3725_ok : cell3725.linearCheck = true ∨ cell3725.check = true :=
  Or.inl (by decide +kernel)

def cell3726 : QuadraticCell :=
  ⟨96, ![3, 52, 52, 86, 87], ![21, 315, 315, 519, 525], 3272493/10^8, 226027625/10^8⟩
theorem cell3726_ok : cell3726.linearCheck = true ∨ cell3726.check = true :=
  Or.inl (by decide +kernel)

def cell3727 : QuadraticCell :=
  ⟨96, ![3, 52, 52, 87, 87], ![21, 315, 315, 525, 525], 3272493/10^8, 225366951/10^8⟩
theorem cell3727_ok : cell3727.linearCheck = true ∨ cell3727.check = true :=
  Or.inl (by decide +kernel)

def cell3728 : QuadraticCell :=
  ⟨96, ![3, 52, 53, 62, 62], ![21, 315, 321, 375, 375], 3272493/10^8, 231110224/10^8⟩
theorem cell3728_ok : cell3728.linearCheck = true ∨ cell3728.check = true :=
  Or.inr (by decide +kernel)

def cell3729 : QuadraticCell :=
  ⟨96, ![3, 52, 53, 62, 63], ![21, 315, 321, 375, 381], 3272493/10^8, 231860681/10^8⟩
theorem cell3729_ok : cell3729.linearCheck = true ∨ cell3729.check = true :=
  Or.inr (by decide +kernel)

def cell3730 : QuadraticCell :=
  ⟨96, ![3, 52, 53, 63, 63], ![21, 315, 321, 381, 381], 3272493/10^8, 232792737/10^8⟩
theorem cell3730_ok : cell3730.linearCheck = true ∨ cell3730.check = true :=
  Or.inr (by decide +kernel)

def cell3731 : QuadraticCell :=
  ⟨96, ![3, 52, 53, 64, 64], ![21, 315, 321, 387, 387], 3272493/10^8, 234349907/10^8⟩
theorem cell3731_ok : cell3731.linearCheck = true ∨ cell3731.check = true :=
  Or.inr (by decide +kernel)

def cell3732 : QuadraticCell :=
  ⟨96, ![3, 52, 53, 64, 65], ![21, 315, 321, 387, 393], 3272493/10^8, 234973742/10^8⟩
theorem cell3732_ok : cell3732.linearCheck = true ∨ cell3732.check = true :=
  Or.inr (by decide +kernel)

def cell3733 : QuadraticCell :=
  ⟨96, ![3, 52, 53, 84, 86], ![21, 315, 321, 507, 519], 3272493/10^8, 233753596/10^8⟩
theorem cell3733_ok : cell3733.linearCheck = true ∨ cell3733.check = true :=
  Or.inr (by decide +kernel)

def cell3734 : QuadraticCell :=
  ⟨96, ![3, 52, 53, 84, 87], ![21, 315, 321, 507, 525], 3272493/10^8, 232452940/10^8⟩
theorem cell3734_ok : cell3734.linearCheck = true ∨ cell3734.check = true :=
  Or.inr (by decide +kernel)

def cell3735 : QuadraticCell :=
  ⟨96, ![3, 52, 53, 85, 85], ![21, 315, 321, 513, 513], 3272493/10^8, 234178955/10^8⟩
theorem cell3735_ok : cell3735.linearCheck = true ∨ cell3735.check = true :=
  Or.inr (by decide +kernel)

def cell3736 : QuadraticCell :=
  ⟨96, ![3, 52, 53, 85, 86], ![21, 315, 321, 513, 519], 3272493/10^8, 233302690/10^8⟩
theorem cell3736_ok : cell3736.linearCheck = true ∨ cell3736.check = true :=
  Or.inr (by decide +kernel)

def cell3737 : QuadraticCell :=
  ⟨96, ![3, 52, 53, 85, 87], ![21, 315, 321, 513, 525], 3272493/10^8, 232182432/10^8⟩
theorem cell3737_ok : cell3737.linearCheck = true ∨ cell3737.check = true :=
  Or.inr (by decide +kernel)

def cell3738 : QuadraticCell :=
  ⟨96, ![3, 52, 53, 86, 86], ![21, 315, 321, 519, 519], 3272493/10^8, 232607289/10^8⟩
theorem cell3738_ok : cell3738.linearCheck = true ∨ cell3738.check = true :=
  Or.inr (by decide +kernel)

def cell3739 : QuadraticCell :=
  ⟨96, ![3, 52, 53, 86, 87], ![21, 315, 321, 519, 525], 3272493/10^8, 231668183/10^8⟩
theorem cell3739_ok : cell3739.linearCheck = true ∨ cell3739.check = true :=
  Or.inr (by decide +kernel)

def cell3740 : QuadraticCell :=
  ⟨96, ![3, 52, 53, 87, 87], ![21, 315, 321, 525, 525], 3272493/10^8, 230910775/10^8⟩
theorem cell3740_ok : cell3740.linearCheck = true ∨ cell3740.check = true :=
  Or.inr (by decide +kernel)

def cell3741 : QuadraticCell :=
  ⟨96, ![3, 53, 53, 62, 62], ![21, 321, 321, 375, 375], 3272493/10^8, 235644600/10^8⟩
theorem cell3741_ok : cell3741.linearCheck = true ∨ cell3741.check = true :=
  Or.inr (by decide +kernel)

def cell3742 : QuadraticCell :=
  ⟨96, ![3, 54, 55, 66, 66], ![21, 327, 333, 399, 399], 3272493/10^8, 258243775/10^8⟩
theorem cell3742_ok : cell3742.linearCheck = true ∨ cell3742.check = true :=
  Or.inr (by decide +kernel)

def cell3743 : QuadraticCell :=
  ⟨96, ![3, 54, 55, 66, 67], ![21, 327, 333, 399, 405], 3272493/10^8, 259129037/10^8⟩
theorem cell3743_ok : cell3743.linearCheck = true ∨ cell3743.check = true :=
  Or.inr (by decide +kernel)

def cell3744 : QuadraticCell :=
  ⟨96, ![3, 54, 55, 67, 67], ![21, 327, 333, 405, 405], 3272493/10^8, 260175925/10^8⟩
theorem cell3744_ok : cell3744.linearCheck = true ∨ cell3744.check = true :=
  Or.inr (by decide +kernel)

def cell3745 : QuadraticCell :=
  ⟨96, ![3, 54, 55, 84, 84], ![21, 327, 333, 507, 507], 3272493/10^8, 260571009/10^8⟩
theorem cell3745_ok : cell3745.linearCheck = true ∨ cell3745.check = true :=
  Or.inr (by decide +kernel)

def cell3746 : QuadraticCell :=
  ⟨96, ![3, 54, 55, 84, 85], ![21, 327, 333, 507, 513], 3272493/10^8, 259546135/10^8⟩
theorem cell3746_ok : cell3746.linearCheck = true ∨ cell3746.check = true :=
  Or.inr (by decide +kernel)

def cell3747 : QuadraticCell :=
  ⟨96, ![3, 54, 55, 85, 85], ![21, 327, 333, 513, 513], 3272493/10^8, 258682788/10^8⟩
theorem cell3747_ok : cell3747.linearCheck = true ∨ cell3747.check = true :=
  Or.inr (by decide +kernel)

def cell3748 : QuadraticCell :=
  ⟨96, ![3, 54, 55, 86, 86], ![21, 327, 333, 519, 519], 3272493/10^8, 256594909/10^8⟩
theorem cell3748_ok : cell3748.linearCheck = true ∨ cell3748.check = true :=
  Or.inr (by decide +kernel)

def cell3749 : QuadraticCell :=
  ⟨96, ![3, 54, 56, 86, 88], ![21, 327, 339, 519, 531], 3272493/10^8, 260134351/10^8⟩
theorem cell3749_ok : cell3749.linearCheck = true ∨ cell3749.check = true :=
  Or.inr (by decide +kernel)

def cell3750 : QuadraticCell :=
  ⟨96, ![3, 54, 56, 86, 89], ![21, 327, 339, 519, 537], 3272493/10^8, 258346121/10^8⟩
theorem cell3750_ok : cell3750.linearCheck = true ∨ cell3750.check = true :=
  Or.inr (by decide +kernel)

def cell3751 : QuadraticCell :=
  ⟨96, ![3, 54, 56, 87, 88], ![21, 327, 339, 525, 531], 3272493/10^8, 259185225/10^8⟩
theorem cell3751_ok : cell3751.linearCheck = true ∨ cell3751.check = true :=
  Or.inr (by decide +kernel)

def cell3752 : QuadraticCell :=
  ⟨96, ![3, 54, 56, 87, 89], ![21, 327, 339, 525, 537], 3272493/10^8, 257555293/10^8⟩
theorem cell3752_ok : cell3752.linearCheck = true ∨ cell3752.check = true :=
  Or.inr (by decide +kernel)

def cell3753 : QuadraticCell :=
  ⟨96, ![3, 54, 57, 86, 88], ![21, 327, 345, 519, 531], 3272493/10^8, 266503127/10^8⟩
theorem cell3753_ok : cell3753.linearCheck = true ∨ cell3753.check = true :=
  Or.inl (by decide +kernel)

def cell3754 : QuadraticCell :=
  ⟨96, ![3, 54, 57, 86, 89], ![21, 327, 345, 519, 537], 3272493/10^8, 264677035/10^8⟩
theorem cell3754_ok : cell3754.linearCheck = true ∨ cell3754.check = true :=
  Or.inl (by decide +kernel)

def cell3755 : QuadraticCell :=
  ⟨96, ![3, 54, 57, 87, 88], ![21, 327, 345, 525, 531], 3272493/10^8, 265515052/10^8⟩
theorem cell3755_ok : cell3755.linearCheck = true ∨ cell3755.check = true :=
  Or.inl (by decide +kernel)

def cell3756 : QuadraticCell :=
  ⟨96, ![3, 54, 57, 87, 89], ![21, 327, 345, 525, 537], 3272493/10^8, 263843077/10^8⟩
theorem cell3756_ok : cell3756.linearCheck = true ∨ cell3756.check = true :=
  Or.inl (by decide +kernel)

def cell3757 : QuadraticCell :=
  ⟨96, ![3, 55, 55, 66, 66], ![21, 333, 333, 399, 399], 3272493/10^8, 263435059/10^8⟩
theorem cell3757_ok : cell3757.linearCheck = true ∨ cell3757.check = true :=
  Or.inl (by decide +kernel)

def cell3758 : QuadraticCell :=
  ⟨96, ![3, 55, 55, 66, 67], ![21, 333, 333, 399, 405], 3272493/10^8, 264417473/10^8⟩
theorem cell3758_ok : cell3758.linearCheck = true ∨ cell3758.check = true :=
  Or.inl (by decide +kernel)

def cell3759 : QuadraticCell :=
  ⟨96, ![3, 55, 55, 67, 67], ![21, 333, 333, 405, 405], 3272493/10^8, 265557550/10^8⟩
theorem cell3759_ok : cell3759.linearCheck = true ∨ cell3759.check = true :=
  Or.inl (by decide +kernel)

def cell3760 : QuadraticCell :=
  ⟨96, ![3, 55, 55, 84, 84], ![21, 333, 333, 507, 507], 3272493/10^8, 266956685/10^8⟩
theorem cell3760_ok : cell3760.linearCheck = true ∨ cell3760.check = true :=
  Or.inl (by decide +kernel)

def cell3761 : QuadraticCell :=
  ⟨96, ![3, 55, 55, 84, 85], ![21, 333, 333, 507, 513], 3272493/10^8, 265894796/10^8⟩
theorem cell3761_ok : cell3761.linearCheck = true ∨ cell3761.check = true :=
  Or.inl (by decide +kernel)

def cell3762 : QuadraticCell :=
  ⟨96, ![3, 55, 55, 85, 85], ![21, 333, 333, 513, 513], 3272493/10^8, 264990296/10^8⟩
theorem cell3762_ok : cell3762.linearCheck = true ∨ cell3762.check = true :=
  Or.inl (by decide +kernel)

def cell3763 : QuadraticCell :=
  ⟨96, ![3, 55, 55, 86, 86], ![21, 333, 333, 519, 519], 3272493/10^8, 262808412/10^8⟩
theorem cell3763_ok : cell3763.linearCheck = true ∨ cell3763.check = true :=
  Or.inl (by decide +kernel)

def cell3764 : QuadraticCell :=
  ⟨96, ![3, 55, 55, 86, 87], ![21, 333, 333, 519, 525], 3272493/10^8, 261532631/10^8⟩
theorem cell3764_ok : cell3764.linearCheck = true ∨ cell3764.check = true :=
  Or.inl (by decide +kernel)

def cell3765 : QuadraticCell :=
  ⟨96, ![3, 55, 55, 87, 87], ![21, 333, 333, 525, 525], 3272493/10^8, 260415083/10^8⟩
theorem cell3765_ok : cell3765.linearCheck = true ∨ cell3765.check = true :=
  Or.inr (by decide +kernel)

def cell3766 : QuadraticCell :=
  ⟨96, ![3, 55, 56, 86, 88], ![21, 333, 339, 519, 531], 3272493/10^8, 266255990/10^8⟩
theorem cell3766_ok : cell3766.linearCheck = true ∨ cell3766.check = true :=
  Or.inl (by decide +kernel)

def cell3767 : QuadraticCell :=
  ⟨96, ![3, 55, 56, 86, 89], ![21, 333, 339, 519, 537], 3272493/10^8, 264410578/10^8⟩
theorem cell3767_ok : cell3767.linearCheck = true ∨ cell3767.check = true :=
  Or.inl (by decide +kernel)

def cell3768 : QuadraticCell :=
  ⟨96, ![3, 55, 56, 87, 88], ![21, 333, 339, 525, 531], 3272493/10^8, 265248056/10^8⟩
theorem cell3768_ok : cell3768.linearCheck = true ∨ cell3768.check = true :=
  Or.inl (by decide +kernel)

def cell3769 : QuadraticCell :=
  ⟨96, ![3, 55, 56, 87, 89], ![21, 333, 339, 525, 537], 3272493/10^8, 263556717/10^8⟩
theorem cell3769_ok : cell3769.linearCheck = true ∨ cell3769.check = true :=
  Or.inl (by decide +kernel)

def cell3770 : QuadraticCell :=
  ⟨96, ![3, 55, 57, 86, 88], ![21, 333, 345, 519, 531], 3272493/10^8, 272637486/10^8⟩
theorem cell3770_ok : cell3770.linearCheck = true ∨ cell3770.check = true :=
  Or.inl (by decide +kernel)

def cell3771 : QuadraticCell :=
  ⟨96, ![3, 55, 57, 86, 89], ![21, 333, 345, 519, 537], 3272493/10^8, 270756493/10^8⟩
theorem cell3771_ok : cell3771.linearCheck = true ∨ cell3771.check = true :=
  Or.inl (by decide +kernel)

def cell3772 : QuadraticCell :=
  ⟨96, ![3, 55, 57, 87, 88], ![21, 333, 345, 525, 531], 3272493/10^8, 271592900/10^8⟩
theorem cell3772_ok : cell3772.linearCheck = true ∨ cell3772.check = true :=
  Or.inl (by decide +kernel)

def cell3773 : QuadraticCell :=
  ⟨96, ![3, 55, 57, 87, 89], ![21, 333, 345, 525, 537], 3272493/10^8, 269861991/10^8⟩
theorem cell3773_ok : cell3773.linearCheck = true ∨ cell3773.check = true :=
  Or.inl (by decide +kernel)

def cell3774 : QuadraticCell :=
  ⟨96, ![4, 10, 12, 42, 44], ![27, 63, 75, 255, 267], 3272493/10^8, 269285396/10^8⟩
theorem cell3774_ok : cell3774.linearCheck = true ∨ cell3774.check = true :=
  Or.inl (by decide +kernel)

def cell3775 : QuadraticCell :=
  ⟨96, ![4, 10, 12, 42, 45], ![27, 63, 75, 255, 273], 3272493/10^8, 263260455/10^8⟩
theorem cell3775_ok : cell3775.linearCheck = true ∨ cell3775.check = true :=
  Or.inl (by decide +kernel)

def cell3776 : QuadraticCell :=
  ⟨96, ![4, 10, 12, 43, 44], ![27, 63, 75, 261, 267], 3272493/10^8, 262976011/10^8⟩
theorem cell3776_ok : cell3776.linearCheck = true ∨ cell3776.check = true :=
  Or.inl (by decide +kernel)

def cell3777 : QuadraticCell :=
  ⟨96, ![4, 10, 12, 43, 45], ![27, 63, 75, 261, 273], 3272493/10^8, 256968354/10^8⟩
theorem cell3777_ok : cell3777.linearCheck = true ∨ cell3777.check = true :=
  Or.inr (by decide +kernel)

def cell3778 : QuadraticCell :=
  ⟨96, ![4, 10, 13, 42, 44], ![27, 63, 81, 255, 267], 3272493/10^8, 270195193/10^8⟩
theorem cell3778_ok : cell3778.linearCheck = true ∨ cell3778.check = true :=
  Or.inl (by decide +kernel)

def cell3779 : QuadraticCell :=
  ⟨96, ![4, 10, 13, 42, 45], ![27, 63, 81, 255, 273], 3272493/10^8, 264109945/10^8⟩
theorem cell3779_ok : cell3779.linearCheck = true ∨ cell3779.check = true :=
  Or.inl (by decide +kernel)

def cell3780 : QuadraticCell :=
  ⟨96, ![4, 10, 13, 43, 44], ![27, 63, 81, 261, 267], 3272493/10^8, 263845458/10^8⟩
theorem cell3780_ok : cell3780.linearCheck = true ∨ cell3780.check = true :=
  Or.inl (by decide +kernel)

def cell3781 : QuadraticCell :=
  ⟨96, ![4, 10, 13, 43, 45], ![27, 63, 81, 261, 273], 3272493/10^8, 257775012/10^8⟩
theorem cell3781_ok : cell3781.linearCheck = true ∨ cell3781.check = true :=
  Or.inr (by decide +kernel)

def cell3782 : QuadraticCell :=
  ⟨96, ![4, 11, 12, 42, 44], ![27, 69, 75, 255, 267], 3272493/10^8, 271031166/10^8⟩
theorem cell3782_ok : cell3782.linearCheck = true ∨ cell3782.check = true :=
  Or.inl (by decide +kernel)

def cell3783 : QuadraticCell :=
  ⟨96, ![4, 11, 12, 42, 45], ![27, 69, 75, 255, 273], 3272493/10^8, 264947540/10^8⟩
theorem cell3783_ok : cell3783.linearCheck = true ∨ cell3783.check = true :=
  Or.inl (by decide +kernel)

def cell3784 : QuadraticCell :=
  ⟨96, ![4, 11, 12, 43, 44], ![27, 69, 75, 261, 267], 3272493/10^8, 264682506/10^8⟩
theorem cell3784_ok : cell3784.linearCheck = true ∨ cell3784.check = true :=
  Or.inl (by decide +kernel)

def cell3785 : QuadraticCell :=
  ⟨96, ![4, 11, 12, 43, 45], ![27, 69, 75, 261, 273], 3272493/10^8, 258613699/10^8⟩
theorem cell3785_ok : cell3785.linearCheck = true ∨ cell3785.check = true :=
  Or.inr (by decide +kernel)

def cell3786 : QuadraticCell :=
  ⟨96, ![4, 11, 13, 42, 44], ![27, 69, 81, 255, 267], 3272493/10^8, 272091199/10^8⟩
theorem cell3786_ok : cell3786.linearCheck = true ∨ cell3786.check = true :=
  Or.inl (by decide +kernel)

def cell3787 : QuadraticCell :=
  ⟨96, ![4, 11, 13, 42, 45], ![27, 69, 81, 255, 273], 3272493/10^8, 265951321/10^8⟩
theorem cell3787_ok : cell3787.linearCheck = true ∨ cell3787.check = true :=
  Or.inl (by decide +kernel)

def cell3788 : QuadraticCell :=
  ⟨96, ![4, 11, 13, 43, 44], ![27, 69, 81, 261, 267], 3272493/10^8, 265706196/10^8⟩
theorem cell3788_ok : cell3788.linearCheck = true ∨ cell3788.check = true :=
  Or.inl (by decide +kernel)

def cell3789 : QuadraticCell :=
  ⟨96, ![4, 11, 13, 43, 45], ![27, 69, 81, 261, 273], 3272493/10^8, 259578847/10^8⟩
theorem cell3789_ok : cell3789.linearCheck = true ∨ cell3789.check = true :=
  Or.inr (by decide +kernel)

def cell3790 : QuadraticCell :=
  ⟨96, ![4, 12, 12, 44, 44], ![27, 75, 75, 267, 267], 3272493/10^8, 259860385/10^8⟩
theorem cell3790_ok : cell3790.linearCheck = true ∨ cell3790.check = true :=
  Or.inr (by decide +kernel)

def cell3791 : QuadraticCell :=
  ⟨96, ![4, 12, 12, 46, 47], ![27, 75, 75, 279, 285], 3272493/10^8, 230319830/10^8⟩
theorem cell3791_ok : cell3791.linearCheck = true ∨ cell3791.check = true :=
  Or.inr (by decide +kernel)

def cell3792 : QuadraticCell :=
  ⟨96, ![4, 12, 12, 47, 47], ![27, 75, 75, 285, 285], 3272493/10^8, 224766681/10^8⟩
theorem cell3792_ok : cell3792.linearCheck = true ∨ cell3792.check = true :=
  Or.inl (by decide +kernel)

def cell3793 : QuadraticCell :=
  ⟨96, ![4, 12, 13, 44, 44], ![27, 75, 81, 267, 267], 3272493/10^8, 260994165/10^8⟩
theorem cell3793_ok : cell3793.linearCheck = true ∨ cell3793.check = true :=
  Or.inr (by decide +kernel)

def cell3794 : QuadraticCell :=
  ⟨96, ![4, 12, 13, 46, 47], ![27, 75, 81, 279, 285], 3272493/10^8, 231094824/10^8⟩
theorem cell3794_ok : cell3794.linearCheck = true ∨ cell3794.check = true :=
  Or.inr (by decide +kernel)

def cell3795 : QuadraticCell :=
  ⟨96, ![4, 12, 13, 47, 47], ![27, 75, 81, 285, 285], 3272493/10^8, 225445156/10^8⟩
theorem cell3795_ok : cell3795.linearCheck = true ∨ cell3795.check = true :=
  Or.inl (by decide +kernel)

def cell3796 : QuadraticCell :=
  ⟨96, ![4, 13, 13, 44, 44], ![27, 81, 81, 267, 267], 3272493/10^8, 262286354/10^8⟩
theorem cell3796_ok : cell3796.linearCheck = true ∨ cell3796.check = true :=
  Or.inl (by decide +kernel)

def cell3797 : QuadraticCell :=
  ⟨96, ![4, 13, 13, 44, 45], ![27, 81, 81, 267, 273], 3272493/10^8, 256067538/10^8⟩
theorem cell3797_ok : cell3797.linearCheck = true ∨ cell3797.check = true :=
  Or.inr (by decide +kernel)

def cell3798 : QuadraticCell :=
  ⟨96, ![4, 13, 13, 46, 47], ![27, 81, 81, 279, 285], 3272493/10^8, 232051836/10^8⟩
theorem cell3798_ok : cell3798.linearCheck = true ∨ cell3798.check = true :=
  Or.inr (by decide +kernel)

def cell3799 : QuadraticCell :=
  ⟨96, ![4, 13, 13, 47, 47], ![27, 81, 81, 285, 285], 3272493/10^8, 226310891/10^8⟩
theorem cell3799_ok : cell3799.linearCheck = true ∨ cell3799.check = true :=
  Or.inl (by decide +kernel)

def cell3800 : QuadraticCell :=
  ⟨96, ![4, 14, 14, 44, 44], ![27, 87, 87, 267, 267], 3272493/10^8, 264501944/10^8⟩
theorem cell3800_ok : cell3800.linearCheck = true ∨ cell3800.check = true :=
  Or.inl (by decide +kernel)

def cell3801 : QuadraticCell :=
  ⟨96, ![4, 14, 14, 44, 45], ![27, 87, 87, 267, 273], 3272493/10^8, 258189800/10^8⟩
theorem cell3801_ok : cell3801.linearCheck = true ∨ cell3801.check = true :=
  Or.inr (by decide +kernel)

def cell3802 : QuadraticCell :=
  ⟨96, ![4, 14, 14, 46, 47], ![27, 87, 87, 279, 285], 3272493/10^8, 233660518/10^8⟩
theorem cell3802_ok : cell3802.linearCheck = true ∨ cell3802.check = true :=
  Or.inr (by decide +kernel)

def cell3803 : QuadraticCell :=
  ⟨96, ![4, 14, 14, 47, 47], ![27, 87, 87, 285, 285], 3272493/10^8, 227751269/10^8⟩
theorem cell3803_ok : cell3803.linearCheck = true ∨ cell3803.check = true :=
  Or.inl (by decide +kernel)

def cell3804 : QuadraticCell :=
  ⟨96, ![4, 14, 15, 44, 44], ![27, 87, 93, 267, 267], 3272493/10^8, 265423714/10^8⟩
theorem cell3804_ok : cell3804.linearCheck = true ∨ cell3804.check = true :=
  Or.inl (by decide +kernel)

def cell3805 : QuadraticCell :=
  ⟨96, ![4, 14, 15, 44, 45], ![27, 87, 93, 267, 273], 3272493/10^8, 259070778/10^8⟩
theorem cell3805_ok : cell3805.linearCheck = true ∨ cell3805.check = true :=
  Or.inr (by decide +kernel)

def cell3806 : QuadraticCell :=
  ⟨96, ![4, 14, 15, 46, 47], ![27, 87, 93, 279, 285], 3272493/10^8, 234310861/10^8⟩
theorem cell3806_ok : cell3806.linearCheck = true ∨ cell3806.check = true :=
  Or.inr (by decide +kernel)

def cell3807 : QuadraticCell :=
  ⟨96, ![4, 14, 15, 47, 47], ![27, 87, 93, 285, 285], 3272493/10^8, 228324683/10^8⟩
theorem cell3807_ok : cell3807.linearCheck = true ∨ cell3807.check = true :=
  Or.inl (by decide +kernel)

def cell3808 : QuadraticCell :=
  ⟨96, ![4, 15, 15, 44, 44], ![27, 93, 93, 267, 267], 3272493/10^8, 266503022/10^8⟩
theorem cell3808_ok : cell3808.linearCheck = true ∨ cell3808.check = true :=
  Or.inl (by decide +kernel)

def cell3809 : QuadraticCell :=
  ⟨96, ![4, 15, 15, 44, 45], ![27, 93, 93, 267, 273], 3272493/10^8, 260113449/10^8⟩
theorem cell3809_ok : cell3809.linearCheck = true ∨ cell3809.check = true :=
  Or.inr (by decide +kernel)

def cell3810 : QuadraticCell :=
  ⟨96, ![4, 15, 15, 47, 47], ![27, 93, 93, 285, 285], 3272493/10^8, 229083662/10^8⟩
theorem cell3810_ok : cell3810.linearCheck = true ∨ cell3810.check = true :=
  Or.inr (by decide +kernel)

def cell3811 : QuadraticCell :=
  ⟨96, ![4, 52, 52, 84, 84], ![27, 315, 315, 507, 507], 3272493/10^8, 223731437/10^8⟩
theorem cell3811_ok : cell3811.linearCheck = true ∨ cell3811.check = true :=
  Or.inl (by decide +kernel)

def cell3812 : QuadraticCell :=
  ⟨96, ![4, 52, 52, 84, 85], ![27, 315, 315, 507, 513], 3272493/10^8, 223079487/10^8⟩
theorem cell3812_ok : cell3812.linearCheck = true ∨ cell3812.check = true :=
  Or.inl (by decide +kernel)

def cell3813 : QuadraticCell :=
  ⟨96, ![4, 52, 52, 85, 85], ![27, 315, 315, 513, 513], 3272493/10^8, 222618063/10^8⟩
theorem cell3813_ok : cell3813.linearCheck = true ∨ cell3813.check = true :=
  Or.inl (by decide +kernel)

def cell3814 : QuadraticCell :=
  ⟨96, ![4, 52, 53, 84, 84], ![27, 315, 321, 507, 507], 3272493/10^8, 229749639/10^8⟩
theorem cell3814_ok : cell3814.linearCheck = true ∨ cell3814.check = true :=
  Or.inr (by decide +kernel)

def cell3815 : QuadraticCell :=
  ⟨96, ![4, 52, 53, 84, 85], ![27, 315, 321, 507, 513], 3272493/10^8, 229021345/10^8⟩
theorem cell3815_ok : cell3815.linearCheck = true ∨ cell3815.check = true :=
  Or.inr (by decide +kernel)

def cell3816 : QuadraticCell :=
  ⟨96, ![4, 52, 53, 85, 85], ![27, 315, 321, 513, 513], 3272493/10^8, 228478225/10^8⟩
theorem cell3816_ok : cell3816.linearCheck = true ∨ cell3816.check = true :=
  Or.inl (by decide +kernel)

def cell3817 : QuadraticCell :=
  ⟨96, ![4, 53, 53, 85, 85], ![27, 321, 321, 513, 513], 3272493/10^8, 234374572/10^8⟩
theorem cell3817_ok : cell3817.linearCheck = true ∨ cell3817.check = true :=
  Or.inr (by decide +kernel)

def cell3818 : QuadraticCell :=
  ⟨96, ![4, 54, 57, 86, 88], ![27, 327, 345, 519, 531], 3272493/10^8, 260968641/10^8⟩
theorem cell3818_ok : cell3818.linearCheck = true ∨ cell3818.check = true :=
  Or.inr (by decide +kernel)

def cell3819 : QuadraticCell :=
  ⟨96, ![4, 54, 57, 86, 89], ![27, 327, 345, 519, 537], 3272493/10^8, 259227772/10^8⟩
theorem cell3819_ok : cell3819.linearCheck = true ∨ cell3819.check = true :=
  Or.inr (by decide +kernel)

def cell3820 : QuadraticCell :=
  ⟨96, ![4, 54, 57, 87, 88], ![27, 327, 345, 525, 531], 3272493/10^8, 260068119/10^8⟩
theorem cell3820_ok : cell3820.linearCheck = true ∨ cell3820.check = true :=
  Or.inr (by decide +kernel)

def cell3821 : QuadraticCell :=
  ⟨96, ![4, 54, 57, 87, 89], ![27, 327, 345, 525, 537], 3272493/10^8, 258485479/10^8⟩
theorem cell3821_ok : cell3821.linearCheck = true ∨ cell3821.check = true :=
  Or.inr (by decide +kernel)

def cell3822 : QuadraticCell :=
  ⟨96, ![4, 55, 55, 86, 86], ![27, 333, 333, 519, 519], 3272493/10^8, 257122101/10^8⟩
theorem cell3822_ok : cell3822.linearCheck = true ∨ cell3822.check = true :=
  Or.inr (by decide +kernel)

def cell3823 : QuadraticCell :=
  ⟨96, ![4, 55, 56, 86, 88], ![27, 333, 339, 519, 531], 3272493/10^8, 260710698/10^8⟩
theorem cell3823_ok : cell3823.linearCheck = true ∨ cell3823.check = true :=
  Or.inr (by decide +kernel)

def cell3824 : QuadraticCell :=
  ⟨96, ![4, 55, 56, 86, 89], ![27, 333, 339, 519, 537], 3272493/10^8, 258950110/10^8⟩
theorem cell3824_ok : cell3824.linearCheck = true ∨ cell3824.check = true :=
  Or.inr (by decide +kernel)

def cell3825 : QuadraticCell :=
  ⟨96, ![4, 55, 56, 87, 88], ![27, 333, 339, 525, 531], 3272493/10^8, 259789945/10^8⟩
theorem cell3825_ok : cell3825.linearCheck = true ∨ cell3825.check = true :=
  Or.inr (by decide +kernel)

def cell3826 : QuadraticCell :=
  ⟨96, ![4, 55, 56, 87, 89], ![27, 333, 339, 525, 537], 3272493/10^8, 258187562/10^8⟩
theorem cell3826_ok : cell3826.linearCheck = true ∨ cell3826.check = true :=
  Or.inr (by decide +kernel)

def cell3827 : QuadraticCell :=
  ⟨96, ![4, 55, 57, 86, 88], ![27, 333, 345, 519, 531], 3272493/10^8, 267072867/10^8⟩
theorem cell3827_ok : cell3827.linearCheck = true ∨ cell3827.check = true :=
  Or.inl (by decide +kernel)

def cell3828 : QuadraticCell :=
  ⟨96, ![4, 55, 57, 86, 89], ![27, 333, 345, 519, 537], 3272493/10^8, 265273795/10^8⟩
theorem cell3828_ok : cell3828.linearCheck = true ∨ cell3828.check = true :=
  Or.inl (by decide +kernel)

def cell3829 : QuadraticCell :=
  ⟨96, ![4, 55, 57, 87, 88], ![27, 333, 345, 525, 531], 3272493/10^8, 266112551/10^8⟩
theorem cell3829_ok : cell3829.linearCheck = true ∨ cell3829.check = true :=
  Or.inl (by decide +kernel)

def cell3830 : QuadraticCell :=
  ⟨96, ![4, 55, 57, 87, 89], ![27, 333, 345, 525, 537], 3272493/10^8, 264467522/10^8⟩
theorem cell3830_ok : cell3830.linearCheck = true ∨ cell3830.check = true :=
  Or.inl (by decide +kernel)

def cell3831 : QuadraticCell :=
  ⟨96, ![5, 10, 12, 42, 44], ![33, 63, 75, 255, 267], 3272493/10^8, 273300716/10^8⟩
theorem cell3831_ok : cell3831.linearCheck = true ∨ cell3831.check = true :=
  Or.inl (by decide +kernel)

def cell3832 : QuadraticCell :=
  ⟨96, ![5, 10, 12, 42, 45], ![33, 63, 75, 255, 273], 3272493/10^8, 267227534/10^8⟩
theorem cell3832_ok : cell3832.linearCheck = true ∨ cell3832.check = true :=
  Or.inl (by decide +kernel)

def cell3833 : QuadraticCell :=
  ⟨96, ![5, 10, 12, 43, 44], ![33, 63, 75, 261, 267], 3272493/10^8, 266958975/10^8⟩
theorem cell3833_ok : cell3833.linearCheck = true ∨ cell3833.check = true :=
  Or.inl (by decide +kernel)

def cell3834 : QuadraticCell :=
  ⟨96, ![5, 10, 12, 43, 45], ![33, 63, 75, 261, 273], 3272493/10^8, 260900896/10^8⟩
theorem cell3834_ok : cell3834.linearCheck = true ∨ cell3834.check = true :=
  Or.inr (by decide +kernel)

def cell3835 : QuadraticCell :=
  ⟨96, ![5, 10, 13, 42, 44], ![33, 63, 81, 255, 267], 3272493/10^8, 274332405/10^8⟩
theorem cell3835_ok : cell3835.linearCheck = true ∨ cell3835.check = true :=
  Or.inl (by decide +kernel)

def cell3836 : QuadraticCell :=
  ⟨96, ![5, 10, 13, 42, 45], ![33, 63, 81, 255, 273], 3272493/10^8, 268202759/10^8⟩
theorem cell3836_ok : cell3836.linearCheck = true ∨ cell3836.check = true :=
  Or.inl (by decide +kernel)

def cell3837 : QuadraticCell :=
  ⟨96, ![5, 10, 13, 43, 44], ![33, 63, 81, 261, 267], 3272493/10^8, 267953926/10^8⟩
theorem cell3837_ok : cell3837.linearCheck = true ∨ cell3837.check = true :=
  Or.inl (by decide +kernel)

def cell3838 : QuadraticCell :=
  ⟨96, ![5, 10, 13, 43, 45], ![33, 63, 81, 261, 273], 3272493/10^8, 261837103/10^8⟩
theorem cell3838_ok : cell3838.linearCheck = true ∨ cell3838.check = true :=
  Or.inl (by decide +kernel)

def cell3839 : QuadraticCell :=
  ⟨96, ![5, 11, 12, 42, 44], ![33, 69, 75, 255, 267], 3272493/10^8, 275164812/10^8⟩
theorem cell3839_ok : cell3839.linearCheck = true ∨ cell3839.check = true :=
  Or.inl (by decide +kernel)

def part0 : List QuadraticCell := [cell3456, cell3457, cell3458, cell3459, cell3460, cell3461, cell3462, cell3463, cell3464, cell3465, cell3466, cell3467]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3456_ok
  · exact cell3457_ok
  · exact cell3458_ok
  · exact cell3459_ok
  · exact cell3460_ok
  · exact cell3461_ok
  · exact cell3462_ok
  · exact cell3463_ok
  · exact cell3464_ok
  · exact cell3465_ok
  · exact cell3466_ok
  · exact cell3467_ok

def part1 : List QuadraticCell := [cell3468, cell3469, cell3470, cell3471, cell3472, cell3473, cell3474, cell3475, cell3476, cell3477, cell3478, cell3479]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3468_ok
  · exact cell3469_ok
  · exact cell3470_ok
  · exact cell3471_ok
  · exact cell3472_ok
  · exact cell3473_ok
  · exact cell3474_ok
  · exact cell3475_ok
  · exact cell3476_ok
  · exact cell3477_ok
  · exact cell3478_ok
  · exact cell3479_ok

def part2 : List QuadraticCell := [cell3480, cell3481, cell3482, cell3483, cell3484, cell3485, cell3486, cell3487, cell3488, cell3489, cell3490, cell3491]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3480_ok
  · exact cell3481_ok
  · exact cell3482_ok
  · exact cell3483_ok
  · exact cell3484_ok
  · exact cell3485_ok
  · exact cell3486_ok
  · exact cell3487_ok
  · exact cell3488_ok
  · exact cell3489_ok
  · exact cell3490_ok
  · exact cell3491_ok

def part3 : List QuadraticCell := [cell3492, cell3493, cell3494, cell3495, cell3496, cell3497, cell3498, cell3499, cell3500, cell3501, cell3502, cell3503]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3492_ok
  · exact cell3493_ok
  · exact cell3494_ok
  · exact cell3495_ok
  · exact cell3496_ok
  · exact cell3497_ok
  · exact cell3498_ok
  · exact cell3499_ok
  · exact cell3500_ok
  · exact cell3501_ok
  · exact cell3502_ok
  · exact cell3503_ok

def part4 : List QuadraticCell := [cell3504, cell3505, cell3506, cell3507, cell3508, cell3509, cell3510, cell3511, cell3512, cell3513, cell3514, cell3515]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3504_ok
  · exact cell3505_ok
  · exact cell3506_ok
  · exact cell3507_ok
  · exact cell3508_ok
  · exact cell3509_ok
  · exact cell3510_ok
  · exact cell3511_ok
  · exact cell3512_ok
  · exact cell3513_ok
  · exact cell3514_ok
  · exact cell3515_ok

def part5 : List QuadraticCell := [cell3516, cell3517, cell3518, cell3519, cell3520, cell3521, cell3522, cell3523, cell3524, cell3525, cell3526, cell3527]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3516_ok
  · exact cell3517_ok
  · exact cell3518_ok
  · exact cell3519_ok
  · exact cell3520_ok
  · exact cell3521_ok
  · exact cell3522_ok
  · exact cell3523_ok
  · exact cell3524_ok
  · exact cell3525_ok
  · exact cell3526_ok
  · exact cell3527_ok

def part6 : List QuadraticCell := [cell3528, cell3529, cell3530, cell3531, cell3532, cell3533, cell3534, cell3535, cell3536, cell3537, cell3538, cell3539]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3528_ok
  · exact cell3529_ok
  · exact cell3530_ok
  · exact cell3531_ok
  · exact cell3532_ok
  · exact cell3533_ok
  · exact cell3534_ok
  · exact cell3535_ok
  · exact cell3536_ok
  · exact cell3537_ok
  · exact cell3538_ok
  · exact cell3539_ok

def part7 : List QuadraticCell := [cell3540, cell3541, cell3542, cell3543, cell3544, cell3545, cell3546, cell3547, cell3548, cell3549, cell3550, cell3551]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3540_ok
  · exact cell3541_ok
  · exact cell3542_ok
  · exact cell3543_ok
  · exact cell3544_ok
  · exact cell3545_ok
  · exact cell3546_ok
  · exact cell3547_ok
  · exact cell3548_ok
  · exact cell3549_ok
  · exact cell3550_ok
  · exact cell3551_ok

def part8 : List QuadraticCell := [cell3552, cell3553, cell3554, cell3555, cell3556, cell3557, cell3558, cell3559, cell3560, cell3561, cell3562, cell3563]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3552_ok
  · exact cell3553_ok
  · exact cell3554_ok
  · exact cell3555_ok
  · exact cell3556_ok
  · exact cell3557_ok
  · exact cell3558_ok
  · exact cell3559_ok
  · exact cell3560_ok
  · exact cell3561_ok
  · exact cell3562_ok
  · exact cell3563_ok

def part9 : List QuadraticCell := [cell3564, cell3565, cell3566, cell3567, cell3568, cell3569, cell3570, cell3571, cell3572, cell3573, cell3574, cell3575]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3564_ok
  · exact cell3565_ok
  · exact cell3566_ok
  · exact cell3567_ok
  · exact cell3568_ok
  · exact cell3569_ok
  · exact cell3570_ok
  · exact cell3571_ok
  · exact cell3572_ok
  · exact cell3573_ok
  · exact cell3574_ok
  · exact cell3575_ok

def part10 : List QuadraticCell := [cell3576, cell3577, cell3578, cell3579, cell3580, cell3581, cell3582, cell3583, cell3584, cell3585, cell3586, cell3587]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3576_ok
  · exact cell3577_ok
  · exact cell3578_ok
  · exact cell3579_ok
  · exact cell3580_ok
  · exact cell3581_ok
  · exact cell3582_ok
  · exact cell3583_ok
  · exact cell3584_ok
  · exact cell3585_ok
  · exact cell3586_ok
  · exact cell3587_ok

def part11 : List QuadraticCell := [cell3588, cell3589, cell3590, cell3591, cell3592, cell3593, cell3594, cell3595, cell3596, cell3597, cell3598, cell3599]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3588_ok
  · exact cell3589_ok
  · exact cell3590_ok
  · exact cell3591_ok
  · exact cell3592_ok
  · exact cell3593_ok
  · exact cell3594_ok
  · exact cell3595_ok
  · exact cell3596_ok
  · exact cell3597_ok
  · exact cell3598_ok
  · exact cell3599_ok

def part12 : List QuadraticCell := [cell3600, cell3601, cell3602, cell3603, cell3604, cell3605, cell3606, cell3607, cell3608, cell3609, cell3610, cell3611]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3600_ok
  · exact cell3601_ok
  · exact cell3602_ok
  · exact cell3603_ok
  · exact cell3604_ok
  · exact cell3605_ok
  · exact cell3606_ok
  · exact cell3607_ok
  · exact cell3608_ok
  · exact cell3609_ok
  · exact cell3610_ok
  · exact cell3611_ok

def part13 : List QuadraticCell := [cell3612, cell3613, cell3614, cell3615, cell3616, cell3617, cell3618, cell3619, cell3620, cell3621, cell3622, cell3623]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3612_ok
  · exact cell3613_ok
  · exact cell3614_ok
  · exact cell3615_ok
  · exact cell3616_ok
  · exact cell3617_ok
  · exact cell3618_ok
  · exact cell3619_ok
  · exact cell3620_ok
  · exact cell3621_ok
  · exact cell3622_ok
  · exact cell3623_ok

def part14 : List QuadraticCell := [cell3624, cell3625, cell3626, cell3627, cell3628, cell3629, cell3630, cell3631, cell3632, cell3633, cell3634, cell3635]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3624_ok
  · exact cell3625_ok
  · exact cell3626_ok
  · exact cell3627_ok
  · exact cell3628_ok
  · exact cell3629_ok
  · exact cell3630_ok
  · exact cell3631_ok
  · exact cell3632_ok
  · exact cell3633_ok
  · exact cell3634_ok
  · exact cell3635_ok

def part15 : List QuadraticCell := [cell3636, cell3637, cell3638, cell3639, cell3640, cell3641, cell3642, cell3643, cell3644, cell3645, cell3646, cell3647]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3636_ok
  · exact cell3637_ok
  · exact cell3638_ok
  · exact cell3639_ok
  · exact cell3640_ok
  · exact cell3641_ok
  · exact cell3642_ok
  · exact cell3643_ok
  · exact cell3644_ok
  · exact cell3645_ok
  · exact cell3646_ok
  · exact cell3647_ok

def part16 : List QuadraticCell := [cell3648, cell3649, cell3650, cell3651, cell3652, cell3653, cell3654, cell3655, cell3656, cell3657, cell3658, cell3659]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3648_ok
  · exact cell3649_ok
  · exact cell3650_ok
  · exact cell3651_ok
  · exact cell3652_ok
  · exact cell3653_ok
  · exact cell3654_ok
  · exact cell3655_ok
  · exact cell3656_ok
  · exact cell3657_ok
  · exact cell3658_ok
  · exact cell3659_ok

def part17 : List QuadraticCell := [cell3660, cell3661, cell3662, cell3663, cell3664, cell3665, cell3666, cell3667, cell3668, cell3669, cell3670, cell3671]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3660_ok
  · exact cell3661_ok
  · exact cell3662_ok
  · exact cell3663_ok
  · exact cell3664_ok
  · exact cell3665_ok
  · exact cell3666_ok
  · exact cell3667_ok
  · exact cell3668_ok
  · exact cell3669_ok
  · exact cell3670_ok
  · exact cell3671_ok

def part18 : List QuadraticCell := [cell3672, cell3673, cell3674, cell3675, cell3676, cell3677, cell3678, cell3679, cell3680, cell3681, cell3682, cell3683]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3672_ok
  · exact cell3673_ok
  · exact cell3674_ok
  · exact cell3675_ok
  · exact cell3676_ok
  · exact cell3677_ok
  · exact cell3678_ok
  · exact cell3679_ok
  · exact cell3680_ok
  · exact cell3681_ok
  · exact cell3682_ok
  · exact cell3683_ok

def part19 : List QuadraticCell := [cell3684, cell3685, cell3686, cell3687, cell3688, cell3689, cell3690, cell3691, cell3692, cell3693, cell3694, cell3695]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3684_ok
  · exact cell3685_ok
  · exact cell3686_ok
  · exact cell3687_ok
  · exact cell3688_ok
  · exact cell3689_ok
  · exact cell3690_ok
  · exact cell3691_ok
  · exact cell3692_ok
  · exact cell3693_ok
  · exact cell3694_ok
  · exact cell3695_ok

def part20 : List QuadraticCell := [cell3696, cell3697, cell3698, cell3699, cell3700, cell3701, cell3702, cell3703, cell3704, cell3705, cell3706, cell3707]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3696_ok
  · exact cell3697_ok
  · exact cell3698_ok
  · exact cell3699_ok
  · exact cell3700_ok
  · exact cell3701_ok
  · exact cell3702_ok
  · exact cell3703_ok
  · exact cell3704_ok
  · exact cell3705_ok
  · exact cell3706_ok
  · exact cell3707_ok

def part21 : List QuadraticCell := [cell3708, cell3709, cell3710, cell3711, cell3712, cell3713, cell3714, cell3715, cell3716, cell3717, cell3718, cell3719]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3708_ok
  · exact cell3709_ok
  · exact cell3710_ok
  · exact cell3711_ok
  · exact cell3712_ok
  · exact cell3713_ok
  · exact cell3714_ok
  · exact cell3715_ok
  · exact cell3716_ok
  · exact cell3717_ok
  · exact cell3718_ok
  · exact cell3719_ok

def part22 : List QuadraticCell := [cell3720, cell3721, cell3722, cell3723, cell3724, cell3725, cell3726, cell3727, cell3728, cell3729, cell3730, cell3731]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3720_ok
  · exact cell3721_ok
  · exact cell3722_ok
  · exact cell3723_ok
  · exact cell3724_ok
  · exact cell3725_ok
  · exact cell3726_ok
  · exact cell3727_ok
  · exact cell3728_ok
  · exact cell3729_ok
  · exact cell3730_ok
  · exact cell3731_ok

def part23 : List QuadraticCell := [cell3732, cell3733, cell3734, cell3735, cell3736, cell3737, cell3738, cell3739, cell3740, cell3741, cell3742, cell3743]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3732_ok
  · exact cell3733_ok
  · exact cell3734_ok
  · exact cell3735_ok
  · exact cell3736_ok
  · exact cell3737_ok
  · exact cell3738_ok
  · exact cell3739_ok
  · exact cell3740_ok
  · exact cell3741_ok
  · exact cell3742_ok
  · exact cell3743_ok

def part24 : List QuadraticCell := [cell3744, cell3745, cell3746, cell3747, cell3748, cell3749, cell3750, cell3751, cell3752, cell3753, cell3754, cell3755]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3744_ok
  · exact cell3745_ok
  · exact cell3746_ok
  · exact cell3747_ok
  · exact cell3748_ok
  · exact cell3749_ok
  · exact cell3750_ok
  · exact cell3751_ok
  · exact cell3752_ok
  · exact cell3753_ok
  · exact cell3754_ok
  · exact cell3755_ok

def part25 : List QuadraticCell := [cell3756, cell3757, cell3758, cell3759, cell3760, cell3761, cell3762, cell3763, cell3764, cell3765, cell3766, cell3767]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3756_ok
  · exact cell3757_ok
  · exact cell3758_ok
  · exact cell3759_ok
  · exact cell3760_ok
  · exact cell3761_ok
  · exact cell3762_ok
  · exact cell3763_ok
  · exact cell3764_ok
  · exact cell3765_ok
  · exact cell3766_ok
  · exact cell3767_ok

def part26 : List QuadraticCell := [cell3768, cell3769, cell3770, cell3771, cell3772, cell3773, cell3774, cell3775, cell3776, cell3777, cell3778, cell3779]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3768_ok
  · exact cell3769_ok
  · exact cell3770_ok
  · exact cell3771_ok
  · exact cell3772_ok
  · exact cell3773_ok
  · exact cell3774_ok
  · exact cell3775_ok
  · exact cell3776_ok
  · exact cell3777_ok
  · exact cell3778_ok
  · exact cell3779_ok

def part27 : List QuadraticCell := [cell3780, cell3781, cell3782, cell3783, cell3784, cell3785, cell3786, cell3787, cell3788, cell3789, cell3790, cell3791]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3780_ok
  · exact cell3781_ok
  · exact cell3782_ok
  · exact cell3783_ok
  · exact cell3784_ok
  · exact cell3785_ok
  · exact cell3786_ok
  · exact cell3787_ok
  · exact cell3788_ok
  · exact cell3789_ok
  · exact cell3790_ok
  · exact cell3791_ok

def part28 : List QuadraticCell := [cell3792, cell3793, cell3794, cell3795, cell3796, cell3797, cell3798, cell3799, cell3800, cell3801, cell3802, cell3803]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3792_ok
  · exact cell3793_ok
  · exact cell3794_ok
  · exact cell3795_ok
  · exact cell3796_ok
  · exact cell3797_ok
  · exact cell3798_ok
  · exact cell3799_ok
  · exact cell3800_ok
  · exact cell3801_ok
  · exact cell3802_ok
  · exact cell3803_ok

def part29 : List QuadraticCell := [cell3804, cell3805, cell3806, cell3807, cell3808, cell3809, cell3810, cell3811, cell3812, cell3813, cell3814, cell3815]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3804_ok
  · exact cell3805_ok
  · exact cell3806_ok
  · exact cell3807_ok
  · exact cell3808_ok
  · exact cell3809_ok
  · exact cell3810_ok
  · exact cell3811_ok
  · exact cell3812_ok
  · exact cell3813_ok
  · exact cell3814_ok
  · exact cell3815_ok

def part30 : List QuadraticCell := [cell3816, cell3817, cell3818, cell3819, cell3820, cell3821, cell3822, cell3823, cell3824, cell3825, cell3826, cell3827]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3816_ok
  · exact cell3817_ok
  · exact cell3818_ok
  · exact cell3819_ok
  · exact cell3820_ok
  · exact cell3821_ok
  · exact cell3822_ok
  · exact cell3823_ok
  · exact cell3824_ok
  · exact cell3825_ok
  · exact cell3826_ok
  · exact cell3827_ok

def part31 : List QuadraticCell := [cell3828, cell3829, cell3830, cell3831, cell3832, cell3833, cell3834, cell3835, cell3836, cell3837, cell3838, cell3839]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell3828_ok
  · exact cell3829_ok
  · exact cell3830_ok
  · exact cell3831_ok
  · exact cell3832_ok
  · exact cell3833_ok
  · exact cell3834_ok
  · exact cell3835_ok
  · exact cell3836_ok
  · exact cell3837_ok
  · exact cell3838_ok
  · exact cell3839_ok

def groups : List (List QuadraticCell) := [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27, part28, part29, part30, part31]
theorem all_physical (c : QuadraticCell) (h : c ∈ groups.flatten) (θ : Fin 5 → ℝ)
    (hθ : ∀ i, |θ i - (2*(c.digits i : ℝ)+1)*Real.pi/c.level| ≤ Real.pi/c.level) :
    Complex.normSq (1 + ∑ i, TaoQuadratic.rot (θ i)) ≠ 6 := by
  apply c.physical_either _ θ hθ
  obtain ⟨g, hg, hc⟩ := List.mem_flatten.mp h
  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact part0_ok c hc
  · exact part1_ok c hc
  · exact part2_ok c hc
  · exact part3_ok c hc
  · exact part4_ok c hc
  · exact part5_ok c hc
  · exact part6_ok c hc
  · exact part7_ok c hc
  · exact part8_ok c hc
  · exact part9_ok c hc
  · exact part10_ok c hc
  · exact part11_ok c hc
  · exact part12_ok c hc
  · exact part13_ok c hc
  · exact part14_ok c hc
  · exact part15_ok c hc
  · exact part16_ok c hc
  · exact part17_ok c hc
  · exact part18_ok c hc
  · exact part19_ok c hc
  · exact part20_ok c hc
  · exact part21_ok c hc
  · exact part22_ok c hc
  · exact part23_ok c hc
  · exact part24_ok c hc
  · exact part25_ok c hc
  · exact part26_ok c hc
  · exact part27_ok c hc
  · exact part28_ok c hc
  · exact part29_ok c hc
  · exact part30_ok c hc
  · exact part31_ok c hc
run_cmd
  for ax in (← Lean.collectAxioms ``all_physical) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in the physical profile batch: {ax}"
end Profiles96_3456_3840
end QatlibOpenQuestions.MUB6.TaoPhaseGrid

#print axioms QatlibOpenQuestions.MUB6.TaoPhaseGrid.Profiles96_3456_3840.all_physical
