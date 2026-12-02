module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoLinearCells
import Lean.Util.CollectAxioms

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
namespace QatlibOpenQuestions.MUB6.TaoPhaseGrid
namespace Profiles12_0_747

def cell0 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 0, 4], ![24, 24, 24, 24, 216], 26179939/10^8, 450701601/10^8⟩
theorem cell0_ok : cell0.linearCheck = true ∨ cell0.check = true :=
  Or.inl (by decide +kernel)

def cell1 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 0, 5], ![24, 24, 24, 24, 264], 26179939/10^8, 410698818/10^8⟩
theorem cell1_ok : cell1.linearCheck = true ∨ cell1.check = true :=
  Or.inl (by decide +kernel)

def cell2 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 0, 6], ![24, 24, 24, 24, 312], 26179939/10^8, 397436223/10^8⟩
theorem cell2_ok : cell2.linearCheck = true ∨ cell2.check = true :=
  Or.inl (by decide +kernel)

def cell3 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 0, 7], ![24, 24, 24, 24, 360], 26179939/10^8, 416953115/10^8⟩
theorem cell3_ok : cell3.linearCheck = true ∨ cell3.check = true :=
  Or.inl (by decide +kernel)

def cell4 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 0, 8], ![24, 24, 24, 24, 408], 26179939/10^8, 460540646/10^8⟩
theorem cell4_ok : cell4.linearCheck = true ∨ cell4.check = true :=
  Or.inl (by decide +kernel)

def cell5 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 0, 9], ![24, 24, 24, 24, 456], 26179939/10^8, 512299180/10^8⟩
theorem cell5_ok : cell5.linearCheck = true ∨ cell5.check = true :=
  Or.inl (by decide +kernel)

def cell6 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 1, 4], ![24, 24, 24, 72, 216], 26179939/10^8, 447120874/10^8⟩
theorem cell6_ok : cell6.linearCheck = true ∨ cell6.check = true :=
  Or.inl (by decide +kernel)

def cell7 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 1, 5], ![24, 24, 24, 72, 264], 26179939/10^8, 403459007/10^8⟩
theorem cell7_ok : cell7.linearCheck = true ∨ cell7.check = true :=
  Or.inl (by decide +kernel)

def cell8 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 1, 6], ![24, 24, 24, 72, 312], 26179939/10^8, 383953364/10^8⟩
theorem cell8_ok : cell8.linearCheck = true ∨ cell8.check = true :=
  Or.inl (by decide +kernel)

def cell9 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 1, 7], ![24, 24, 24, 72, 360], 26179939/10^8, 397436223/10^8⟩
theorem cell9_ok : cell9.linearCheck = true ∨ cell9.check = true :=
  Or.inl (by decide +kernel)

def cell10 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 1, 8], ![24, 24, 24, 72, 408], 26179939/10^8, 437678331/10^8⟩
theorem cell10_ok : cell10.linearCheck = true ∨ cell10.check = true :=
  Or.inl (by decide +kernel)

def cell11 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 1, 9], ![24, 24, 24, 72, 456], 26179939/10^8, 489117156/10^8⟩
theorem cell11_ok : cell11.linearCheck = true ∨ cell11.check = true :=
  Or.inl (by decide +kernel)

def cell12 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 2, 2], ![24, 24, 24, 120, 120], 26179939/10^8, 517984860/10^8⟩
theorem cell12_ok : cell12.linearCheck = true ∨ cell12.check = true :=
  Or.inl (by decide +kernel)

def cell13 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 2, 3], ![24, 24, 24, 120, 168], 26179939/10^8, 474632553/10^8⟩
theorem cell13_ok : cell13.linearCheck = true ∨ cell13.check = true :=
  Or.inl (by decide +kernel)

def cell14 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 2, 4], ![24, 24, 24, 120, 216], 26179939/10^8, 423071858/10^8⟩
theorem cell14_ok : cell14.linearCheck = true ∨ cell14.check = true :=
  Or.inl (by decide +kernel)

def cell15 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 2, 5], ![24, 24, 24, 120, 264], 26179939/10^8, 376632303/10^8⟩
theorem cell15_ok : cell15.linearCheck = true ∨ cell15.check = true :=
  Or.inl (by decide +kernel)

def cell16 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 2, 6], ![24, 24, 24, 120, 312], 26179939/10^8, 351871305/10^8⟩
theorem cell16_ok : cell16.linearCheck = true ∨ cell16.check = true :=
  Or.inr (by decide +kernel)

def cell17 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 2, 7], ![24, 24, 24, 120, 360], 26179939/10^8, 360149642/10^8⟩
theorem cell17_ok : cell17.linearCheck = true ∨ cell17.check = true :=
  Or.inr (by decide +kernel)

def cell18 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 2, 8], ![24, 24, 24, 120, 408], 26179939/10^8, 397436223/10^8⟩
theorem cell18_ok : cell18.linearCheck = true ∨ cell18.check = true :=
  Or.inl (by decide +kernel)

def cell19 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 2, 9], ![24, 24, 24, 120, 456], 26179939/10^8, 448316636/10^8⟩
theorem cell19_ok : cell19.linearCheck = true ∨ cell19.check = true :=
  Or.inl (by decide +kernel)

def cell20 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 2, 10], ![24, 24, 24, 120, 504], 26179939/10^8, 497266597/10^8⟩
theorem cell20_ok : cell20.linearCheck = true ∨ cell20.check = true :=
  Or.inl (by decide +kernel)

def cell21 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 2, 11], ![24, 24, 24, 120, 552], 26179939/10^8, 533302892/10^8⟩
theorem cell21_ok : cell21.linearCheck = true ∨ cell21.check = true :=
  Or.inl (by decide +kernel)

def cell22 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 3, 3], ![24, 24, 24, 168, 168], 26179939/10^8, 433131377/10^8⟩
theorem cell22_ok : cell22.linearCheck = true ∨ cell22.check = true :=
  Or.inl (by decide +kernel)

def cell23 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 3, 4], ![24, 24, 24, 168, 216], 26179939/10^8, 382043902/10^8⟩
theorem cell23_ok : cell23.linearCheck = true ∨ cell23.check = true :=
  Or.inl (by decide +kernel)

def cell24 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 3, 9], ![24, 24, 24, 168, 456], 26179939/10^8, 397436223/10^8⟩
theorem cell24_ok : cell24.linearCheck = true ∨ cell24.check = true :=
  Or.inl (by decide +kernel)

def cell25 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 3, 10], ![24, 24, 24, 168, 504], 26179939/10^8, 446767051/10^8⟩
theorem cell25_ok : cell25.linearCheck = true ∨ cell25.check = true :=
  Or.inl (by decide +kernel)

def cell26 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 3, 11], ![24, 24, 24, 168, 552], 26179939/10^8, 483796663/10^8⟩
theorem cell26_ok : cell26.linearCheck = true ∨ cell26.check = true :=
  Or.inl (by decide +kernel)

def cell27 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 4, 10], ![24, 24, 24, 216, 504], 26179939/10^8, 397436223/10^8⟩
theorem cell27_ok : cell27.linearCheck = true ∨ cell27.check = true :=
  Or.inl (by decide +kernel)

def cell28 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 4, 11], ![24, 24, 24, 216, 552], 26179939/10^8, 433327761/10^8⟩
theorem cell28_ok : cell28.linearCheck = true ∨ cell28.check = true :=
  Or.inl (by decide +kernel)

def cell29 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 5, 10], ![24, 24, 24, 264, 504], 26179939/10^8, 365372601/10^8⟩
theorem cell29_ok : cell29.linearCheck = true ∨ cell29.check = true :=
  Or.inr (by decide +kernel)

def cell30 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 5, 11], ![24, 24, 24, 264, 552], 26179939/10^8, 397436223/10^8⟩
theorem cell30_ok : cell30.linearCheck = true ∨ cell30.check = true :=
  Or.inl (by decide +kernel)

def cell31 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 6, 10], ![24, 24, 24, 312, 504], 26179939/10^8, 364388761/10^8⟩
theorem cell31_ok : cell31.linearCheck = true ∨ cell31.check = true :=
  Or.inr (by decide +kernel)

def cell32 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 6, 11], ![24, 24, 24, 312, 552], 26179939/10^8, 390636106/10^8⟩
theorem cell32_ok : cell32.linearCheck = true ∨ cell32.check = true :=
  Or.inl (by decide +kernel)

def cell33 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 7, 10], ![24, 24, 24, 360, 504], 26179939/10^8, 394960791/10^8⟩
theorem cell33_ok : cell33.linearCheck = true ∨ cell33.check = true :=
  Or.inl (by decide +kernel)

def cell34 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 7, 11], ![24, 24, 24, 360, 552], 26179939/10^8, 416091255/10^8⟩
theorem cell34_ok : cell34.linearCheck = true ∨ cell34.check = true :=
  Or.inl (by decide +kernel)

def cell35 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 8, 9], ![24, 24, 24, 408, 456], 26179939/10^8, 406541583/10^8⟩
theorem cell35_ok : cell35.linearCheck = true ∨ cell35.check = true :=
  Or.inl (by decide +kernel)

def cell36 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 8, 10], ![24, 24, 24, 408, 504], 26179939/10^8, 443758160/10^8⟩
theorem cell36_ok : cell36.linearCheck = true ∨ cell36.check = true :=
  Or.inl (by decide +kernel)

def cell37 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 8, 11], ![24, 24, 24, 408, 552], 26179939/10^8, 462665333/10^8⟩
theorem cell37_ok : cell37.linearCheck = true ∨ cell37.check = true :=
  Or.inl (by decide +kernel)

def cell38 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 9, 9], ![24, 24, 24, 456, 456], 26179939/10^8, 456408056/10^8⟩
theorem cell38_ok : cell38.linearCheck = true ∨ cell38.check = true :=
  Or.inl (by decide +kernel)

def cell39 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 9, 10], ![24, 24, 24, 456, 504], 26179939/10^8, 494565037/10^8⟩
theorem cell39_ok : cell39.linearCheck = true ∨ cell39.check = true :=
  Or.inl (by decide +kernel)

def cell40 : QuadraticCell :=
  ⟨12, ![0, 0, 0, 9, 11], ![24, 24, 24, 456, 552], 26179939/10^8, 514210048/10^8⟩
theorem cell40_ok : cell40.linearCheck = true ∨ cell40.check = true :=
  Or.inl (by decide +kernel)

def cell41 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 1, 4], ![24, 24, 72, 72, 216], 26179939/10^8, 449512182/10^8⟩
theorem cell41_ok : cell41.linearCheck = true ∨ cell41.check = true :=
  Or.inl (by decide +kernel)

def cell42 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 1, 5], ![24, 24, 72, 72, 264], 26179939/10^8, 402794991/10^8⟩
theorem cell42_ok : cell42.linearCheck = true ∨ cell42.check = true :=
  Or.inl (by decide +kernel)

def cell43 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 1, 6], ![24, 24, 72, 72, 312], 26179939/10^8, 377152230/10^8⟩
theorem cell43_ok : cell43.linearCheck = true ∨ cell43.check = true :=
  Or.inl (by decide +kernel)

def cell44 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 1, 7], ![24, 24, 72, 72, 360], 26179939/10^8, 383953364/10^8⟩
theorem cell44_ok : cell44.linearCheck = true ∨ cell44.check = true :=
  Or.inl (by decide +kernel)

def cell45 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 1, 8], ![24, 24, 72, 72, 408], 26179939/10^8, 419983262/10^8⟩
theorem cell45_ok : cell45.linearCheck = true ∨ cell45.check = true :=
  Or.inl (by decide +kernel)

def cell46 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 1, 9], ![24, 24, 72, 72, 456], 26179939/10^8, 470510063/10^8⟩
theorem cell46_ok : cell46.linearCheck = true ∨ cell46.check = true :=
  Or.inl (by decide +kernel)

def cell47 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 2, 2], ![24, 24, 72, 120, 120], 26179939/10^8, 521932913/10^8⟩
theorem cell47_ok : cell47.linearCheck = true ∨ cell47.check = true :=
  Or.inl (by decide +kernel)

def cell48 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 2, 3], ![24, 24, 72, 120, 168], 26179939/10^8, 481727312/10^8⟩
theorem cell48_ok : cell48.linearCheck = true ∨ cell48.check = true :=
  Or.inl (by decide +kernel)

def cell49 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 2, 4], ![24, 24, 72, 120, 216], 26179939/10^8, 431016171/10^8⟩
theorem cell49_ok : cell49.linearCheck = true ∨ cell49.check = true :=
  Or.inl (by decide +kernel)

def cell50 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 2, 5], ![24, 24, 72, 120, 264], 26179939/10^8, 382043902/10^8⟩
theorem cell50_ok : cell50.linearCheck = true ∨ cell50.check = true :=
  Or.inl (by decide +kernel)

def cell51 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 2, 6], ![24, 24, 72, 120, 312], 26179939/10^8, 351109741/10^8⟩
theorem cell51_ok : cell51.linearCheck = true ∨ cell51.check = true :=
  Or.inr (by decide +kernel)

def cell52 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 2, 7], ![24, 24, 72, 120, 360], 26179939/10^8, 351871305/10^8⟩
theorem cell52_ok : cell52.linearCheck = true ∨ cell52.check = true :=
  Or.inr (by decide +kernel)

def cell53 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 2, 8], ![24, 24, 72, 120, 408], 26179939/10^8, 383953364/10^8⟩
theorem cell53_ok : cell53.linearCheck = true ∨ cell53.check = true :=
  Or.inl (by decide +kernel)

def cell54 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 2, 9], ![24, 24, 72, 120, 456], 26179939/10^8, 433327761/10^8⟩
theorem cell54_ok : cell54.linearCheck = true ∨ cell54.check = true :=
  Or.inl (by decide +kernel)

def cell55 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 2, 10], ![24, 24, 72, 120, 504], 26179939/10^8, 483796663/10^8⟩
theorem cell55_ok : cell55.linearCheck = true ∨ cell55.check = true :=
  Or.inl (by decide +kernel)

def cell56 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 2, 11], ![24, 24, 72, 120, 552], 26179939/10^8, 523332216/10^8⟩
theorem cell56_ok : cell56.linearCheck = true ∨ cell56.check = true :=
  Or.inl (by decide +kernel)

def cell57 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 3, 3], ![24, 24, 72, 168, 168], 26179939/10^8, 443922768/10^8⟩
theorem cell57_ok : cell57.linearCheck = true ∨ cell57.check = true :=
  Or.inl (by decide +kernel)

def cell58 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 3, 4], ![24, 24, 72, 168, 216], 26179939/10^8, 394236195/10^8⟩
theorem cell58_ok : cell58.linearCheck = true ∨ cell58.check = true :=
  Or.inl (by decide +kernel)

def cell59 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 3, 9], ![24, 24, 72, 168, 456], 26179939/10^8, 383953364/10^8⟩
theorem cell59_ok : cell59.linearCheck = true ∨ cell59.check = true :=
  Or.inl (by decide +kernel)

def cell60 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 3, 10], ![24, 24, 72, 168, 504], 26179939/10^8, 434816550/10^8⟩
theorem cell60_ok : cell60.linearCheck = true ∨ cell60.check = true :=
  Or.inl (by decide +kernel)

def cell61 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 3, 11], ![24, 24, 72, 168, 552], 26179939/10^8, 475608387/10^8⟩
theorem cell61_ok : cell61.linearCheck = true ∨ cell61.check = true :=
  Or.inl (by decide +kernel)

def cell62 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 4, 10], ![24, 24, 72, 216, 504], 26179939/10^8, 383953364/10^8⟩
theorem cell62_ok : cell62.linearCheck = true ∨ cell62.check = true :=
  Or.inl (by decide +kernel)

def cell63 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 4, 11], ![24, 24, 72, 216, 552], 26179939/10^8, 424166330/10^8⟩
theorem cell63_ok : cell63.linearCheck = true ∨ cell63.check = true :=
  Or.inl (by decide +kernel)

def cell64 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 5, 11], ![24, 24, 72, 264, 552], 26179939/10^8, 383953364/10^8⟩
theorem cell64_ok : cell64.linearCheck = true ∨ cell64.check = true :=
  Or.inl (by decide +kernel)

def cell65 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 6, 11], ![24, 24, 72, 312, 552], 26179939/10^8, 370702287/10^8⟩
theorem cell65_ok : cell65.linearCheck = true ∨ cell65.check = true :=
  Or.inr (by decide +kernel)

def cell66 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 7, 11], ![24, 24, 72, 360, 552], 26179939/10^8, 390636106/10^8⟩
theorem cell66_ok : cell66.linearCheck = true ∨ cell66.check = true :=
  Or.inl (by decide +kernel)

def cell67 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 8, 10], ![24, 24, 72, 408, 504], 26179939/10^8, 411175670/10^8⟩
theorem cell67_ok : cell67.linearCheck = true ∨ cell67.check = true :=
  Or.inl (by decide +kernel)

def cell68 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 8, 11], ![24, 24, 72, 408, 552], 26179939/10^8, 434606523/10^8⟩
theorem cell68_ok : cell68.linearCheck = true ∨ cell68.check = true :=
  Or.inl (by decide +kernel)

def cell69 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 9, 9], ![24, 24, 72, 456, 456], 26179939/10^8, 421631294/10^8⟩
theorem cell69_ok : cell69.linearCheck = true ∨ cell69.check = true :=
  Or.inl (by decide +kernel)

def cell70 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 9, 10], ![24, 24, 72, 456, 504], 26179939/10^8, 462665333/10^8⟩
theorem cell70_ok : cell70.linearCheck = true ∨ cell70.check = true :=
  Or.inl (by decide +kernel)

def cell71 : QuadraticCell :=
  ⟨12, ![0, 0, 1, 9, 11], ![24, 24, 72, 456, 552], 26179939/10^8, 486370333/10^8⟩
theorem cell71_ok : cell71.linearCheck = true ∨ cell71.check = true :=
  Or.inl (by decide +kernel)

def cell72 : QuadraticCell :=
  ⟨12, ![0, 0, 2, 2, 2], ![24, 24, 120, 120, 120], 26179939/10^8, 504148965/10^8⟩
theorem cell72_ok : cell72.linearCheck = true ∨ cell72.check = true :=
  Or.inl (by decide +kernel)

def cell73 : QuadraticCell :=
  ⟨12, ![0, 0, 2, 2, 3], ![24, 24, 120, 120, 168], 26179939/10^8, 467391092/10^8⟩
theorem cell73_ok : cell73.linearCheck = true ∨ cell73.check = true :=
  Or.inl (by decide +kernel)

def cell74 : QuadraticCell :=
  ⟨12, ![0, 0, 2, 2, 4], ![24, 24, 120, 120, 216], 26179939/10^8, 418147894/10^8⟩
theorem cell74_ok : cell74.linearCheck = true ∨ cell74.check = true :=
  Or.inl (by decide +kernel)

def cell75 : QuadraticCell :=
  ⟨12, ![0, 0, 2, 2, 9], ![24, 24, 120, 120, 456], 26179939/10^8, 399406012/10^8⟩
theorem cell75_ok : cell75.linearCheck = true ∨ cell75.check = true :=
  Or.inl (by decide +kernel)

def cell76 : QuadraticCell :=
  ⟨12, ![0, 0, 2, 2, 10], ![24, 24, 120, 120, 504], 26179939/10^8, 450701601/10^8⟩
theorem cell76_ok : cell76.linearCheck = true ∨ cell76.check = true :=
  Or.inl (by decide +kernel)

def cell77 : QuadraticCell :=
  ⟨12, ![0, 0, 2, 2, 11], ![24, 24, 120, 120, 552], 26179939/10^8, 492898905/10^8⟩
theorem cell77_ok : cell77.linearCheck = true ∨ cell77.check = true :=
  Or.inl (by decide +kernel)

def cell78 : QuadraticCell :=
  ⟨12, ![0, 0, 2, 3, 3], ![24, 24, 120, 168, 168], 26179939/10^8, 433706894/10^8⟩
theorem cell78_ok : cell78.linearCheck = true ∨ cell78.check = true :=
  Or.inl (by decide +kernel)

def cell79 : QuadraticCell :=
  ⟨12, ![0, 0, 2, 3, 4], ![24, 24, 120, 168, 216], 26179939/10^8, 386181195/10^8⟩
theorem cell79_ok : cell79.linearCheck = true ∨ cell79.check = true :=
  Or.inl (by decide +kernel)

def cell80 : QuadraticCell :=
  ⟨12, ![0, 0, 2, 3, 10], ![24, 24, 120, 168, 504], 26179939/10^8, 403459007/10^8⟩
theorem cell80_ok : cell80.linearCheck = true ∨ cell80.check = true :=
  Or.inl (by decide +kernel)

def cell81 : QuadraticCell :=
  ⟨12, ![0, 0, 2, 3, 11], ![24, 24, 120, 168, 552], 26179939/10^8, 447120874/10^8⟩
theorem cell81_ok : cell81.linearCheck = true ∨ cell81.check = true :=
  Or.inl (by decide +kernel)

def cell82 : QuadraticCell :=
  ⟨12, ![0, 0, 2, 4, 11], ![24, 24, 120, 216, 552], 26179939/10^8, 395360980/10^8⟩
theorem cell82_ok : cell82.linearCheck = true ∨ cell82.check = true :=
  Or.inl (by decide +kernel)

def cell83 : QuadraticCell :=
  ⟨12, ![0, 0, 2, 8, 11], ![24, 24, 120, 408, 552], 26179939/10^8, 390636106/10^8⟩
theorem cell83_ok : cell83.linearCheck = true ∨ cell83.check = true :=
  Or.inl (by decide +kernel)

def cell84 : QuadraticCell :=
  ⟨12, ![0, 0, 2, 9, 10], ![24, 24, 120, 456, 504], 26179939/10^8, 416091255/10^8⟩
theorem cell84_ok : cell84.linearCheck = true ∨ cell84.check = true :=
  Or.inl (by decide +kernel)

def cell85 : QuadraticCell :=
  ⟨12, ![0, 0, 2, 9, 11], ![24, 24, 120, 456, 552], 26179939/10^8, 442299471/10^8⟩
theorem cell85_ok : cell85.linearCheck = true ∨ cell85.check = true :=
  Or.inl (by decide +kernel)

def cell86 : QuadraticCell :=
  ⟨12, ![0, 0, 2, 10, 10], ![24, 24, 120, 504, 504], 26179939/10^8, 460540646/10^8⟩
theorem cell86_ok : cell86.linearCheck = true ∨ cell86.check = true :=
  Or.inl (by decide +kernel)

def cell87 : QuadraticCell :=
  ⟨12, ![0, 0, 2, 10, 11], ![24, 24, 120, 504, 552], 26179939/10^8, 489117156/10^8⟩
theorem cell87_ok : cell87.linearCheck = true ∨ cell87.check = true :=
  Or.inl (by decide +kernel)

def cell88 : QuadraticCell :=
  ⟨12, ![0, 0, 2, 11, 11], ![24, 24, 120, 552, 552], 26179939/10^8, 521279658/10^8⟩
theorem cell88_ok : cell88.linearCheck = true ∨ cell88.check = true :=
  Or.inl (by decide +kernel)

def cell89 : QuadraticCell :=
  ⟨12, ![0, 0, 3, 3, 3], ![24, 24, 168, 168, 168], 26179939/10^8, 403866181/10^8⟩
theorem cell89_ok : cell89.linearCheck = true ∨ cell89.check = true :=
  Or.inl (by decide +kernel)

def cell90 : QuadraticCell :=
  ⟨12, ![0, 0, 3, 3, 11], ![24, 24, 168, 168, 552], 26179939/10^8, 402794991/10^8⟩
theorem cell90_ok : cell90.linearCheck = true ∨ cell90.check = true :=
  Or.inl (by decide +kernel)

def cell91 : QuadraticCell :=
  ⟨12, ![0, 0, 3, 6, 6], ![24, 24, 168, 312, 312], 26179939/10^8, 121752286/10^8⟩
theorem cell91_ok : cell91.linearCheck = true ∨ cell91.check = true :=
  Or.inr (by decide +kernel)

def cell92 : QuadraticCell :=
  ⟨12, ![0, 0, 3, 6, 7], ![24, 24, 168, 312, 360], 26179939/10^8, 112603251/10^8⟩
theorem cell92_ok : cell92.linearCheck = true ∨ cell92.check = true :=
  Or.inl (by decide +kernel)

def cell93 : QuadraticCell :=
  ⟨12, ![0, 0, 3, 7, 7], ![24, 24, 168, 360, 360], 26179939/10^8, 126072792/10^8⟩
theorem cell93_ok : cell93.linearCheck = true ∨ cell93.check = true :=
  Or.inr (by decide +kernel)

def cell94 : QuadraticCell :=
  ⟨12, ![0, 0, 3, 9, 11], ![24, 24, 168, 456, 552], 26179939/10^8, 390636106/10^8⟩
theorem cell94_ok : cell94.linearCheck = true ∨ cell94.check = true :=
  Or.inl (by decide +kernel)

def cell95 : QuadraticCell :=
  ⟨12, ![0, 0, 3, 10, 10], ![24, 24, 168, 504, 504], 26179939/10^8, 408783448/10^8⟩
theorem cell95_ok : cell95.linearCheck = true ∨ cell95.check = true :=
  Or.inl (by decide +kernel)

def cell96 : QuadraticCell :=
  ⟨12, ![0, 0, 3, 10, 11], ![24, 24, 168, 504, 552], 26179939/10^8, 437678331/10^8⟩
theorem cell96_ok : cell96.linearCheck = true ∨ cell96.check = true :=
  Or.inl (by decide +kernel)

def cell97 : QuadraticCell :=
  ⟨12, ![0, 0, 3, 11, 11], ![24, 24, 168, 552, 552], 26179939/10^8, 470510063/10^8⟩
theorem cell97_ok : cell97.linearCheck = true ∨ cell97.check = true :=
  Or.inl (by decide +kernel)

def cell98 : QuadraticCell :=
  ⟨12, ![0, 0, 4, 5, 7], ![24, 24, 216, 264, 360], 26179939/10^8, 95250834/10^8⟩
theorem cell98_ok : cell98.linearCheck = true ∨ cell98.check = true :=
  Or.inl (by decide +kernel)

def cell99 : QuadraticCell :=
  ⟨12, ![0, 0, 4, 5, 8], ![24, 24, 216, 264, 408], 26179939/10^8, 112603251/10^8⟩
theorem cell99_ok : cell99.linearCheck = true ∨ cell99.check = true :=
  Or.inl (by decide +kernel)

def cell100 : QuadraticCell :=
  ⟨12, ![0, 0, 4, 6, 6], ![24, 24, 216, 312, 312], 26179939/10^8, 76536687/10^8⟩
theorem cell100_ok : cell100.linearCheck = true ∨ cell100.check = true :=
  Or.inl (by decide +kernel)

def cell101 : QuadraticCell :=
  ⟨12, ![0, 0, 4, 6, 7], ![24, 24, 216, 312, 360], 26179939/10^8, 60940441/10^8⟩
theorem cell101_ok : cell101.linearCheck = true ∨ cell101.check = true :=
  Or.inl (by decide +kernel)

def cell102 : QuadraticCell :=
  ⟨12, ![0, 0, 4, 6, 8], ![24, 24, 216, 312, 408], 26179939/10^8, 100000001/10^8⟩
theorem cell102_ok : cell102.linearCheck = true ∨ cell102.check = true :=
  Or.inl (by decide +kernel)

def cell103 : QuadraticCell :=
  ⟨12, ![0, 0, 4, 7, 7], ![24, 24, 216, 360, 360], 26179939/10^8, 83238177/10^8⟩
theorem cell103_ok : cell103.linearCheck = true ∨ cell103.check = true :=
  Or.inl (by decide +kernel)

def cell104 : QuadraticCell :=
  ⟨12, ![0, 0, 4, 10, 11], ![24, 24, 216, 504, 552], 26179939/10^8, 390636106/10^8⟩
theorem cell104_ok : cell104.linearCheck = true ∨ cell104.check = true :=
  Or.inl (by decide +kernel)

def cell105 : QuadraticCell :=
  ⟨12, ![0, 0, 4, 11, 11], ![24, 24, 216, 552, 552], 26179939/10^8, 421631294/10^8⟩
theorem cell105_ok : cell105.linearCheck = true ∨ cell105.check = true :=
  Or.inl (by decide +kernel)

def cell106 : QuadraticCell :=
  ⟨12, ![0, 0, 5, 5, 6], ![24, 24, 264, 264, 312], 26179939/10^8, 77720445/10^8⟩
theorem cell106_ok : cell106.linearCheck = true ∨ cell106.check = true :=
  Or.inl (by decide +kernel)

def cell107 : QuadraticCell :=
  ⟨12, ![0, 0, 5, 5, 7], ![24, 24, 264, 264, 360], 26179939/10^8, 43986545/10^8⟩
theorem cell107_ok : cell107.linearCheck = true ∨ cell107.check = true :=
  Or.inl (by decide +kernel)

def cell108 : QuadraticCell :=
  ⟨12, ![0, 0, 5, 5, 8], ![24, 24, 264, 264, 408], 26179939/10^8, 74441835/10^8⟩
theorem cell108_ok : cell108.linearCheck = true ∨ cell108.check = true :=
  Or.inl (by decide +kernel)

def cell109 : QuadraticCell :=
  ⟨12, ![0, 0, 5, 5, 9], ![24, 24, 264, 264, 456], 26179939/10^8, 126072792/10^8⟩
theorem cell109_ok : cell109.linearCheck = true ∨ cell109.check = true :=
  Or.inr (by decide +kernel)

def cell110 : QuadraticCell :=
  ⟨12, ![0, 0, 5, 6, 6], ![24, 24, 264, 312, 312], 26179939/10^8, 26105239/10^8⟩
theorem cell110_ok : cell110.linearCheck = true ∨ cell110.check = true :=
  Or.inl (by decide +kernel)

def cell111 : QuadraticCell :=
  ⟨12, ![0, 0, 5, 6, 7], ![24, 24, 264, 312, 360], 26179939/10^8, 34883352/10^8⟩
theorem cell111_ok : cell111.linearCheck = true ∨ cell111.check = true :=
  Or.inl (by decide +kernel)

def cell112 : QuadraticCell :=
  ⟨12, ![0, 0, 5, 6, 8], ![24, 24, 264, 312, 408], 26179939/10^8, 86620500/10^8⟩
theorem cell112_ok : cell112.linearCheck = true ∨ cell112.check = true :=
  Or.inl (by decide +kernel)

def cell113 : QuadraticCell :=
  ⟨12, ![0, 0, 5, 6, 9], ![24, 24, 264, 312, 456], 26179939/10^8, 133625870/10^8⟩
theorem cell113_ok : cell113.linearCheck = true ∨ cell113.check = true :=
  Or.inr (by decide +kernel)

def cell114 : QuadraticCell :=
  ⟨12, ![0, 0, 5, 7, 7], ![24, 24, 264, 360, 360], 26179939/10^8, 84327912/10^8⟩
theorem cell114_ok : cell114.linearCheck = true ∨ cell114.check = true :=
  Or.inl (by decide +kernel)

def cell115 : QuadraticCell :=
  ⟨12, ![0, 0, 5, 10, 11], ![24, 24, 264, 504, 552], 26179939/10^8, 364388761/10^8⟩
theorem cell115_ok : cell115.linearCheck = true ∨ cell115.check = true :=
  Or.inr (by decide +kernel)

def cell116 : QuadraticCell :=
  ⟨12, ![0, 0, 5, 11, 11], ![24, 24, 264, 552, 552], 26179939/10^8, 390636106/10^8⟩
theorem cell116_ok : cell116.linearCheck = true ∨ cell116.check = true :=
  Or.inl (by decide +kernel)

def cell117 : QuadraticCell :=
  ⟨12, ![0, 0, 6, 6, 6], ![24, 24, 312, 312, 312], 26179939/10^8, 26105239/10^8⟩
theorem cell117_ok : cell117.linearCheck = true ∨ cell117.check = true :=
  Or.inl (by decide +kernel)

def cell118 : QuadraticCell :=
  ⟨12, ![0, 0, 6, 6, 7], ![24, 24, 312, 312, 360], 26179939/10^8, 76536687/10^8⟩
theorem cell118_ok : cell118.linearCheck = true ∨ cell118.check = true :=
  Or.inl (by decide +kernel)

def cell119 : QuadraticCell :=
  ⟨12, ![0, 0, 6, 10, 11], ![24, 24, 312, 504, 552], 26179939/10^8, 370702287/10^8⟩
theorem cell119_ok : cell119.linearCheck = true ∨ cell119.check = true :=
  Or.inr (by decide +kernel)

def cell120 : QuadraticCell :=
  ⟨12, ![0, 0, 7, 10, 10], ![24, 24, 360, 504, 504], 26179939/10^8, 397665881/10^8⟩
theorem cell120_ok : cell120.linearCheck = true ∨ cell120.check = true :=
  Or.inl (by decide +kernel)

def cell121 : QuadraticCell :=
  ⟨12, ![0, 0, 7, 10, 11], ![24, 24, 360, 504, 552], 26179939/10^8, 406541583/10^8⟩
theorem cell121_ok : cell121.linearCheck = true ∨ cell121.check = true :=
  Or.inl (by decide +kernel)

def cell122 : QuadraticCell :=
  ⟨12, ![0, 0, 8, 8, 10], ![24, 24, 408, 408, 504], 26179939/10^8, 377394233/10^8⟩
theorem cell122_ok : cell122.linearCheck = true ∨ cell122.check = true :=
  Or.inl (by decide +kernel)

def cell123 : QuadraticCell :=
  ⟨12, ![0, 0, 8, 8, 11], ![24, 24, 408, 408, 552], 26179939/10^8, 377152230/10^8⟩
theorem cell123_ok : cell123.linearCheck = true ∨ cell123.check = true :=
  Or.inl (by decide +kernel)

def cell124 : QuadraticCell :=
  ⟨12, ![0, 0, 8, 9, 9], ![24, 24, 408, 456, 456], 26179939/10^8, 398063351/10^8⟩
theorem cell124_ok : cell124.linearCheck = true ∨ cell124.check = true :=
  Or.inl (by decide +kernel)

def cell125 : QuadraticCell :=
  ⟨12, ![0, 0, 8, 9, 10], ![24, 24, 408, 456, 504], 26179939/10^8, 421212756/10^8⟩
theorem cell125_ok : cell125.linearCheck = true ∨ cell125.check = true :=
  Or.inl (by decide +kernel)

def cell126 : QuadraticCell :=
  ⟨12, ![0, 0, 8, 9, 11], ![24, 24, 408, 456, 552], 26179939/10^8, 424166330/10^8⟩
theorem cell126_ok : cell126.linearCheck = true ∨ cell126.check = true :=
  Or.inl (by decide +kernel)

def cell127 : QuadraticCell :=
  ⟨12, ![0, 0, 8, 10, 10], ![24, 24, 408, 504, 504], 26179939/10^8, 449160243/10^8⟩
theorem cell127_ok : cell127.linearCheck = true ∨ cell127.check = true :=
  Or.inl (by decide +kernel)

def cell128 : QuadraticCell :=
  ⟨12, ![0, 0, 8, 10, 11], ![24, 24, 408, 504, 552], 26179939/10^8, 457037011/10^8⟩
theorem cell128_ok : cell128.linearCheck = true ∨ cell128.check = true :=
  Or.inl (by decide +kernel)

def cell129 : QuadraticCell :=
  ⟨12, ![0, 0, 9, 9, 9], ![24, 24, 456, 456, 456], 26179939/10^8, 440642914/10^8⟩
theorem cell129_ok : cell129.linearCheck = true ∨ cell129.check = true :=
  Or.inl (by decide +kernel)

def cell130 : QuadraticCell :=
  ⟨12, ![0, 0, 9, 9, 10], ![24, 24, 456, 456, 504], 26179939/10^8, 466661492/10^8⟩
theorem cell130_ok : cell130.linearCheck = true ∨ cell130.check = true :=
  Or.inl (by decide +kernel)

def cell131 : QuadraticCell :=
  ⟨12, ![0, 0, 9, 9, 11], ![24, 24, 456, 456, 552], 26179939/10^8, 472175105/10^8⟩
theorem cell131_ok : cell131.linearCheck = true ∨ cell131.check = true :=
  Or.inl (by decide +kernel)

def cell132 : QuadraticCell :=
  ⟨12, ![0, 0, 9, 10, 10], ![24, 24, 456, 504, 504], 26179939/10^8, 496727996/10^8⟩
theorem cell132_ok : cell132.linearCheck = true ∨ cell132.check = true :=
  Or.inl (by decide +kernel)

def cell133 : QuadraticCell :=
  ⟨12, ![0, 0, 9, 10, 11], ![24, 24, 456, 504, 552], 26179939/10^8, 506513672/10^8⟩
theorem cell133_ok : cell133.linearCheck = true ∨ cell133.check = true :=
  Or.inl (by decide +kernel)

def cell134 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 1, 4], ![24, 72, 72, 72, 216], 26179939/10^8, 457781949/10^8⟩
theorem cell134_ok : cell134.linearCheck = true ∨ cell134.check = true :=
  Or.inl (by decide +kernel)

def cell135 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 1, 5], ![24, 72, 72, 72, 264], 26179939/10^8, 408738821/10^8⟩
theorem cell135_ok : cell135.linearCheck = true ∨ cell135.check = true :=
  Or.inl (by decide +kernel)

def cell136 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 1, 6], ![24, 72, 72, 72, 312], 26179939/10^8, 377394233/10^8⟩
theorem cell136_ok : cell136.linearCheck = true ∨ cell136.check = true :=
  Or.inl (by decide +kernel)

def cell137 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 1, 7], ![24, 72, 72, 72, 360], 26179939/10^8, 377152230/10^8⟩
theorem cell137_ok : cell137.linearCheck = true ∨ cell137.check = true :=
  Or.inl (by decide +kernel)

def cell138 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 1, 8], ![24, 72, 72, 72, 408], 26179939/10^8, 408128096/10^8⟩
theorem cell138_ok : cell138.linearCheck = true ∨ cell138.check = true :=
  Or.inl (by decide +kernel)

def cell139 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 1, 9], ![24, 72, 72, 72, 456], 26179939/10^8, 457037011/10^8⟩
theorem cell139_ok : cell139.linearCheck = true ∨ cell139.check = true :=
  Or.inl (by decide +kernel)

def cell140 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 2, 2], ![24, 72, 72, 120, 120], 26179939/10^8, 530922405/10^8⟩
theorem cell140_ok : cell140.linearCheck = true ∨ cell140.check = true :=
  Or.inl (by decide +kernel)

def cell141 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 2, 3], ![24, 72, 72, 120, 168], 26179939/10^8, 494171356/10^8⟩
theorem cell141_ok : cell141.linearCheck = true ∨ cell141.check = true :=
  Or.inl (by decide +kernel)

def cell142 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 2, 4], ![24, 72, 72, 120, 216], 26179939/10^8, 444880958/10^8⟩
theorem cell142_ok : cell142.linearCheck = true ∨ cell142.check = true :=
  Or.inl (by decide +kernel)

def cell143 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 2, 5], ![24, 72, 72, 120, 264], 26179939/10^8, 394236195/10^8⟩
theorem cell143_ok : cell143.linearCheck = true ∨ cell143.check = true :=
  Or.inl (by decide +kernel)

def cell144 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 2, 6], ![24, 72, 72, 120, 312], 26179939/10^8, 357912935/10^8⟩
theorem cell144_ok : cell144.linearCheck = true ∨ cell144.check = true :=
  Or.inr (by decide +kernel)

def cell145 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 2, 7], ![24, 72, 72, 120, 360], 26179939/10^8, 351109741/10^8⟩
theorem cell145_ok : cell145.linearCheck = true ∨ cell145.check = true :=
  Or.inr (by decide +kernel)

def cell146 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 2, 8], ![24, 72, 72, 120, 408], 26179939/10^8, 377152230/10^8⟩
theorem cell146_ok : cell146.linearCheck = true ∨ cell146.check = true :=
  Or.inl (by decide +kernel)

def cell147 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 2, 9], ![24, 72, 72, 120, 456], 26179939/10^8, 424166330/10^8⟩
theorem cell147_ok : cell147.linearCheck = true ∨ cell147.check = true :=
  Or.inl (by decide +kernel)

def cell148 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 2, 10], ![24, 72, 72, 120, 504], 26179939/10^8, 475608387/10^8⟩
theorem cell148_ok : cell148.linearCheck = true ∨ cell148.check = true :=
  Or.inl (by decide +kernel)

def cell149 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 2, 11], ![24, 72, 72, 120, 552], 26179939/10^8, 518363026/10^8⟩
theorem cell149_ok : cell149.linearCheck = true ∨ cell149.check = true :=
  Or.inl (by decide +kernel)

def cell150 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 3, 3], ![24, 72, 72, 168, 168], 26179939/10^8, 460316242/10^8⟩
theorem cell150_ok : cell150.linearCheck = true ∨ cell150.check = true :=
  Or.inl (by decide +kernel)

def cell151 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 3, 4], ![24, 72, 72, 168, 216], 26179939/10^8, 412608526/10^8⟩
theorem cell151_ok : cell151.linearCheck = true ∨ cell151.check = true :=
  Or.inl (by decide +kernel)

def cell152 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 3, 9], ![24, 72, 72, 168, 456], 26179939/10^8, 377152230/10^8⟩
theorem cell152_ok : cell152.linearCheck = true ∨ cell152.check = true :=
  Or.inl (by decide +kernel)

def cell153 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 3, 10], ![24, 72, 72, 168, 504], 26179939/10^8, 428822867/10^8⟩
theorem cell153_ok : cell153.linearCheck = true ∨ cell153.check = true :=
  Or.inl (by decide +kernel)

def cell154 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 3, 11], ![24, 72, 72, 168, 552], 26179939/10^8, 472976160/10^8⟩
theorem cell154_ok : cell154.linearCheck = true ∨ cell154.check = true :=
  Or.inl (by decide +kernel)

def cell155 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 4, 10], ![24, 72, 72, 216, 504], 26179939/10^8, 377152230/10^8⟩
theorem cell155_ok : cell155.linearCheck = true ∨ cell155.check = true :=
  Or.inl (by decide +kernel)

def cell156 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 4, 11], ![24, 72, 72, 216, 552], 26179939/10^8, 421212756/10^8⟩
theorem cell156_ok : cell156.linearCheck = true ∨ cell156.check = true :=
  Or.inl (by decide +kernel)

def cell157 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 5, 11], ![24, 72, 72, 264, 552], 26179939/10^8, 377152230/10^8⟩
theorem cell157_ok : cell157.linearCheck = true ∨ cell157.check = true :=
  Or.inl (by decide +kernel)

def cell158 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 6, 11], ![24, 72, 72, 312, 552], 26179939/10^8, 357215324/10^8⟩
theorem cell158_ok : cell158.linearCheck = true ∨ cell158.check = true :=
  Or.inr (by decide +kernel)

def cell159 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 7, 11], ![24, 72, 72, 360, 552], 26179939/10^8, 370702287/10^8⟩
theorem cell159_ok : cell159.linearCheck = true ∨ cell159.check = true :=
  Or.inr (by decide +kernel)

def cell160 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 8, 10], ![24, 72, 72, 408, 504], 26179939/10^8, 382842713/10^8⟩
theorem cell160_ok : cell160.linearCheck = true ∨ cell160.check = true :=
  Or.inl (by decide +kernel)

def cell161 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 8, 11], ![24, 72, 72, 408, 552], 26179939/10^8, 411175670/10^8⟩
theorem cell161_ok : cell161.linearCheck = true ∨ cell161.check = true :=
  Or.inl (by decide +kernel)

def cell162 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 9, 9], ![24, 72, 72, 456, 456], 26179939/10^8, 390636106/10^8⟩
theorem cell162_ok : cell162.linearCheck = true ∨ cell162.check = true :=
  Or.inl (by decide +kernel)

def cell163 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 9, 10], ![24, 72, 72, 456, 504], 26179939/10^8, 434606523/10^8⟩
theorem cell163_ok : cell163.linearCheck = true ∨ cell163.check = true :=
  Or.inl (by decide +kernel)

def cell164 : QuadraticCell :=
  ⟨12, ![0, 1, 1, 9, 11], ![24, 72, 72, 456, 552], 26179939/10^8, 462665333/10^8⟩
theorem cell164_ok : cell164.linearCheck = true ∨ cell164.check = true :=
  Or.inl (by decide +kernel)

def cell165 : QuadraticCell :=
  ⟨12, ![0, 1, 2, 2, 2], ![24, 72, 120, 120, 120], 26179939/10^8, 517949640/10^8⟩
theorem cell165_ok : cell165.linearCheck = true ∨ cell165.check = true :=
  Or.inl (by decide +kernel)

def cell166 : QuadraticCell :=
  ⟨12, ![0, 1, 2, 2, 3], ![24, 72, 120, 120, 168], 26179939/10^8, 485015026/10^8⟩
theorem cell166_ok : cell166.linearCheck = true ∨ cell166.check = true :=
  Or.inl (by decide +kernel)

def cell167 : QuadraticCell :=
  ⟨12, ![0, 1, 2, 2, 4], ![24, 72, 120, 120, 216], 26179939/10^8, 437758843/10^8⟩
theorem cell167_ok : cell167.linearCheck = true ∨ cell167.check = true :=
  Or.inl (by decide +kernel)

def cell168 : QuadraticCell :=
  ⟨12, ![0, 1, 2, 2, 5], ![24, 72, 120, 120, 264], 26179939/10^8, 386181195/10^8⟩
theorem cell168_ok : cell168.linearCheck = true ∨ cell168.check = true :=
  Or.inl (by decide +kernel)

def cell169 : QuadraticCell :=
  ⟨12, ![0, 1, 2, 2, 9], ![24, 72, 120, 120, 456], 26179939/10^8, 395360980/10^8⟩
theorem cell169_ok : cell169.linearCheck = true ∨ cell169.check = true :=
  Or.inl (by decide +kernel)

def cell170 : QuadraticCell :=
  ⟨12, ![0, 1, 2, 2, 10], ![24, 72, 120, 120, 504], 26179939/10^8, 447120874/10^8⟩
theorem cell170_ok : cell170.linearCheck = true ∨ cell170.check = true :=
  Or.inl (by decide +kernel)

def cell171 : QuadraticCell :=
  ⟨12, ![0, 1, 2, 2, 11], ![24, 72, 120, 120, 552], 26179939/10^8, 492355527/10^8⟩
theorem cell171_ok : cell171.linearCheck = true ∨ cell171.check = true :=
  Or.inl (by decide +kernel)

def cell172 : QuadraticCell :=
  ⟨12, ![0, 1, 2, 3, 3], ![24, 72, 120, 168, 168], 26179939/10^8, 455594452/10^8⟩
theorem cell172_ok : cell172.linearCheck = true ∨ cell172.check = true :=
  Or.inl (by decide +kernel)

def cell173 : QuadraticCell :=
  ⟨12, ![0, 1, 2, 3, 4], ![24, 72, 120, 168, 216], 26179939/10^8, 410609973/10^8⟩
theorem cell173_ok : cell173.linearCheck = true ∨ cell173.check = true :=
  Or.inl (by decide +kernel)

def cell174 : QuadraticCell :=
  ⟨12, ![0, 1, 2, 3, 10], ![24, 72, 120, 168, 504], 26179939/10^8, 402794991/10^8⟩
theorem cell174_ok : cell174.linearCheck = true ∨ cell174.check = true :=
  Or.inl (by decide +kernel)

def cell175 : QuadraticCell :=
  ⟨12, ![0, 1, 2, 3, 11], ![24, 72, 120, 168, 552], 26179939/10^8, 449512182/10^8⟩
theorem cell175_ok : cell175.linearCheck = true ∨ cell175.check = true :=
  Or.inl (by decide +kernel)

def cell176 : QuadraticCell :=
  ⟨12, ![0, 1, 2, 4, 11], ![24, 72, 120, 216, 552], 26179939/10^8, 398063351/10^8⟩
theorem cell176_ok : cell176.linearCheck = true ∨ cell176.check = true :=
  Or.inl (by decide +kernel)

def cell177 : QuadraticCell :=
  ⟨12, ![0, 1, 2, 9, 10], ![24, 72, 120, 456, 504], 26179939/10^8, 390636106/10^8⟩
theorem cell177_ok : cell177.linearCheck = true ∨ cell177.check = true :=
  Or.inl (by decide +kernel)

def cell178 : QuadraticCell :=
  ⟨12, ![0, 1, 2, 9, 11], ![24, 72, 120, 456, 552], 26179939/10^8, 421631294/10^8⟩
theorem cell178_ok : cell178.linearCheck = true ∨ cell178.check = true :=
  Or.inl (by decide +kernel)

def cell179 : QuadraticCell :=
  ⟨12, ![0, 1, 2, 10, 10], ![24, 72, 120, 504, 504], 26179939/10^8, 437678331/10^8⟩
theorem cell179_ok : cell179.linearCheck = true ∨ cell179.check = true :=
  Or.inl (by decide +kernel)

def cell180 : QuadraticCell :=
  ⟨12, ![0, 1, 2, 10, 11], ![24, 72, 120, 504, 552], 26179939/10^8, 470510063/10^8⟩
theorem cell180_ok : cell180.linearCheck = true ∨ cell180.check = true :=
  Or.inl (by decide +kernel)

def cell181 : QuadraticCell :=
  ⟨12, ![0, 1, 3, 3, 3], ![24, 72, 168, 168, 168], 26179939/10^8, 430409129/10^8⟩
theorem cell181_ok : cell181.linearCheck = true ∨ cell181.check = true :=
  Or.inl (by decide +kernel)

def cell182 : QuadraticCell :=
  ⟨12, ![0, 1, 3, 3, 4], ![24, 72, 168, 168, 216], 26179939/10^8, 388493603/10^8⟩
theorem cell182_ok : cell182.linearCheck = true ∨ cell182.check = true :=
  Or.inl (by decide +kernel)

def cell183 : QuadraticCell :=
  ⟨12, ![0, 1, 3, 3, 11], ![24, 72, 168, 168, 552], 26179939/10^8, 408738821/10^8⟩
theorem cell183_ok : cell183.linearCheck = true ∨ cell183.check = true :=
  Or.inl (by decide +kernel)

def cell184 : QuadraticCell :=
  ⟨12, ![0, 1, 3, 6, 7], ![24, 72, 168, 312, 360], 26179939/10^8, 121752286/10^8⟩
theorem cell184_ok : cell184.linearCheck = true ∨ cell184.check = true :=
  Or.inr (by decide +kernel)

def cell185 : QuadraticCell :=
  ⟨12, ![0, 1, 3, 6, 8], ![24, 72, 168, 312, 408], 26179939/10^8, 138377590/10^8⟩
theorem cell185_ok : cell185.linearCheck = true ∨ cell185.check = true :=
  Or.inr (by decide +kernel)

def cell186 : QuadraticCell :=
  ⟨12, ![0, 1, 3, 7, 7], ![24, 72, 168, 360, 360], 26179939/10^8, 112603251/10^8⟩
theorem cell186_ok : cell186.linearCheck = true ∨ cell186.check = true :=
  Or.inl (by decide +kernel)

def cell187 : QuadraticCell :=
  ⟨12, ![0, 1, 3, 10, 10], ![24, 72, 168, 504, 504], 26179939/10^8, 386326332/10^8⟩
theorem cell187_ok : cell187.linearCheck = true ∨ cell187.check = true :=
  Or.inl (by decide +kernel)

def cell188 : QuadraticCell :=
  ⟨12, ![0, 1, 3, 10, 11], ![24, 72, 168, 504, 552], 26179939/10^8, 419983262/10^8⟩
theorem cell188_ok : cell188.linearCheck = true ∨ cell188.check = true :=
  Or.inl (by decide +kernel)

def cell189 : QuadraticCell :=
  ⟨12, ![0, 1, 4, 5, 8], ![24, 72, 216, 264, 408], 26179939/10^8, 121752286/10^8⟩
theorem cell189_ok : cell189.linearCheck = true ∨ cell189.check = true :=
  Or.inr (by decide +kernel)

def cell190 : QuadraticCell :=
  ⟨12, ![0, 1, 4, 6, 7], ![24, 72, 216, 312, 360], 26179939/10^8, 76536687/10^8⟩
theorem cell190_ok : cell190.linearCheck = true ∨ cell190.check = true :=
  Or.inl (by decide +kernel)

def cell191 : QuadraticCell :=
  ⟨12, ![0, 1, 4, 6, 8], ![24, 72, 216, 312, 408], 26179939/10^8, 86620500/10^8⟩
theorem cell191_ok : cell191.linearCheck = true ∨ cell191.check = true :=
  Or.inl (by decide +kernel)

def cell192 : QuadraticCell :=
  ⟨12, ![0, 1, 4, 6, 9], ![24, 72, 216, 312, 456], 26179939/10^8, 133625870/10^8⟩
theorem cell192_ok : cell192.linearCheck = true ∨ cell192.check = true :=
  Or.inr (by decide +kernel)

def cell193 : QuadraticCell :=
  ⟨12, ![0, 1, 4, 7, 7], ![24, 72, 216, 360, 360], 26179939/10^8, 60940441/10^8⟩
theorem cell193_ok : cell193.linearCheck = true ∨ cell193.check = true :=
  Or.inl (by decide +kernel)

def cell194 : QuadraticCell :=
  ⟨12, ![0, 1, 4, 7, 8], ![24, 72, 216, 360, 408], 26179939/10^8, 100000001/10^8⟩
theorem cell194_ok : cell194.linearCheck = true ∨ cell194.check = true :=
  Or.inl (by decide +kernel)

def cell195 : QuadraticCell :=
  ⟨12, ![0, 1, 5, 5, 7], ![24, 72, 264, 264, 360], 26179939/10^8, 77720445/10^8⟩
theorem cell195_ok : cell195.linearCheck = true ∨ cell195.check = true :=
  Or.inl (by decide +kernel)

def cell196 : QuadraticCell :=
  ⟨12, ![0, 1, 5, 5, 8], ![24, 72, 264, 264, 408], 26179939/10^8, 70754661/10^8⟩
theorem cell196_ok : cell196.linearCheck = true ∨ cell196.check = true :=
  Or.inl (by decide +kernel)

def cell197 : QuadraticCell :=
  ⟨12, ![0, 1, 5, 5, 9], ![24, 72, 264, 264, 456], 26179939/10^8, 112603251/10^8⟩
theorem cell197_ok : cell197.linearCheck = true ∨ cell197.check = true :=
  Or.inl (by decide +kernel)

def cell198 : QuadraticCell :=
  ⟨12, ![0, 1, 5, 6, 6], ![24, 72, 264, 312, 312], 26179939/10^8, 74196379/10^8⟩
theorem cell198_ok : cell198.linearCheck = true ∨ cell198.check = true :=
  Or.inl (by decide +kernel)

def cell199 : QuadraticCell :=
  ⟨12, ![0, 1, 5, 6, 7], ![24, 72, 264, 312, 360], 26179939/10^8, 26105239/10^8⟩
theorem cell199_ok : cell199.linearCheck = true ∨ cell199.check = true :=
  Or.inl (by decide +kernel)

def cell200 : QuadraticCell :=
  ⟨12, ![0, 1, 5, 6, 8], ![24, 72, 264, 312, 408], 26179939/10^8, 48236191/10^8⟩
theorem cell200_ok : cell200.linearCheck = true ∨ cell200.check = true :=
  Or.inl (by decide +kernel)

def cell201 : QuadraticCell :=
  ⟨12, ![0, 1, 5, 6, 9], ![24, 72, 264, 312, 456], 26179939/10^8, 100000001/10^8⟩
theorem cell201_ok : cell201.linearCheck = true ∨ cell201.check = true :=
  Or.inl (by decide +kernel)

def cell202 : QuadraticCell :=
  ⟨12, ![0, 1, 5, 6, 10], ![24, 72, 264, 312, 504], 26179939/10^8, 147123236/10^8⟩
theorem cell202_ok : cell202.linearCheck = true ∨ cell202.check = true :=
  Or.inr (by decide +kernel)

def cell203 : QuadraticCell :=
  ⟨12, ![0, 1, 5, 7, 7], ![24, 72, 264, 360, 360], 26179939/10^8, 34883352/10^8⟩
theorem cell203_ok : cell203.linearCheck = true ∨ cell203.check = true :=
  Or.inl (by decide +kernel)

def cell204 : QuadraticCell :=
  ⟨12, ![0, 1, 5, 7, 8], ![24, 72, 264, 360, 408], 26179939/10^8, 86620500/10^8⟩
theorem cell204_ok : cell204.linearCheck = true ∨ cell204.check = true :=
  Or.inl (by decide +kernel)

def cell205 : QuadraticCell :=
  ⟨12, ![0, 1, 6, 6, 6], ![24, 72, 312, 312, 312], 26179939/10^8, 29395347/10^8⟩
theorem cell205_ok : cell205.linearCheck = true ∨ cell205.check = true :=
  Or.inl (by decide +kernel)

def cell206 : QuadraticCell :=
  ⟨12, ![0, 1, 6, 6, 7], ![24, 72, 312, 312, 360], 26179939/10^8, 26105239/10^8⟩
theorem cell206_ok : cell206.linearCheck = true ∨ cell206.check = true :=
  Or.inl (by decide +kernel)

def cell207 : QuadraticCell :=
  ⟨12, ![0, 1, 6, 6, 8], ![24, 72, 312, 312, 408], 26179939/10^8, 70754661/10^8⟩
theorem cell207_ok : cell207.linearCheck = true ∨ cell207.check = true :=
  Or.inl (by decide +kernel)

def cell208 : QuadraticCell :=
  ⟨12, ![0, 1, 6, 6, 9], ![24, 72, 312, 312, 456], 26179939/10^8, 112603251/10^8⟩
theorem cell208_ok : cell208.linearCheck = true ∨ cell208.check = true :=
  Or.inl (by decide +kernel)

def cell209 : QuadraticCell :=
  ⟨12, ![0, 1, 6, 7, 7], ![24, 72, 312, 360, 360], 26179939/10^8, 76536687/10^8⟩
theorem cell209_ok : cell209.linearCheck = true ∨ cell209.check = true :=
  Or.inl (by decide +kernel)

def cell210 : QuadraticCell :=
  ⟨12, ![0, 1, 8, 9, 10], ![24, 72, 408, 456, 504], 26179939/10^8, 377152230/10^8⟩
theorem cell210_ok : cell210.linearCheck = true ∨ cell210.check = true :=
  Or.inl (by decide +kernel)

def cell211 : QuadraticCell :=
  ⟨12, ![0, 1, 8, 9, 11], ![24, 72, 408, 456, 552], 26179939/10^8, 383953364/10^8⟩
theorem cell211_ok : cell211.linearCheck = true ∨ cell211.check = true :=
  Or.inl (by decide +kernel)

def cell212 : QuadraticCell :=
  ⟨12, ![0, 1, 8, 10, 10], ![24, 72, 408, 504, 504], 26179939/10^8, 408128096/10^8⟩
theorem cell212_ok : cell212.linearCheck = true ∨ cell212.check = true :=
  Or.inl (by decide +kernel)

def cell213 : QuadraticCell :=
  ⟨12, ![0, 1, 9, 9, 9], ![24, 72, 456, 456, 456], 26179939/10^8, 395360980/10^8⟩
theorem cell213_ok : cell213.linearCheck = true ∨ cell213.check = true :=
  Or.inl (by decide +kernel)

def cell214 : QuadraticCell :=
  ⟨12, ![0, 1, 9, 9, 10], ![24, 72, 456, 456, 504], 26179939/10^8, 424166330/10^8⟩
theorem cell214_ok : cell214.linearCheck = true ∨ cell214.check = true :=
  Or.inl (by decide +kernel)

def cell215 : QuadraticCell :=
  ⟨12, ![0, 1, 9, 9, 11], ![24, 72, 456, 456, 552], 26179939/10^8, 433327761/10^8⟩
theorem cell215_ok : cell215.linearCheck = true ∨ cell215.check = true :=
  Or.inl (by decide +kernel)

def cell216 : QuadraticCell :=
  ⟨12, ![0, 1, 9, 10, 10], ![24, 72, 456, 504, 504], 26179939/10^8, 457037011/10^8⟩
theorem cell216_ok : cell216.linearCheck = true ∨ cell216.check = true :=
  Or.inl (by decide +kernel)

def cell217 : QuadraticCell :=
  ⟨12, ![0, 2, 2, 2, 2], ![24, 120, 120, 120, 120], 26179939/10^8, 509925528/10^8⟩
theorem cell217_ok : cell217.linearCheck = true ∨ cell217.check = true :=
  Or.inl (by decide +kernel)

def cell218 : QuadraticCell :=
  ⟨12, ![0, 2, 2, 2, 3], ![24, 120, 120, 120, 168], 26179939/10^8, 481282459/10^8⟩
theorem cell218_ok : cell218.linearCheck = true ∨ cell218.check = true :=
  Or.inl (by decide +kernel)

def cell219 : QuadraticCell :=
  ⟨12, ![0, 2, 2, 2, 4], ![24, 120, 120, 120, 216], 26179939/10^8, 436698438/10^8⟩
theorem cell219_ok : cell219.linearCheck = true ∨ cell219.check = true :=
  Or.inl (by decide +kernel)

def cell220 : QuadraticCell :=
  ⟨12, ![0, 2, 2, 2, 5], ![24, 120, 120, 120, 264], 26179939/10^8, 384978749/10^8⟩
theorem cell220_ok : cell220.linearCheck = true ∨ cell220.check = true :=
  Or.inl (by decide +kernel)

def cell221 : QuadraticCell :=
  ⟨12, ![0, 2, 2, 2, 10], ![24, 120, 120, 120, 504], 26179939/10^8, 423071858/10^8⟩
theorem cell221_ok : cell221.linearCheck = true ∨ cell221.check = true :=
  Or.inl (by decide +kernel)

def cell222 : QuadraticCell :=
  ⟨12, ![0, 2, 2, 2, 11], ![24, 120, 120, 120, 552], 26179939/10^8, 470623721/10^8⟩
theorem cell222_ok : cell222.linearCheck = true ∨ cell222.check = true :=
  Or.inl (by decide +kernel)

def cell223 : QuadraticCell :=
  ⟨12, ![0, 2, 2, 3, 3], ![24, 120, 120, 168, 168], 26179939/10^8, 456728093/10^8⟩
theorem cell223_ok : cell223.linearCheck = true ∨ cell223.check = true :=
  Or.inl (by decide +kernel)

def cell224 : QuadraticCell :=
  ⟨12, ![0, 2, 2, 3, 4], ![24, 120, 120, 168, 216], 26179939/10^8, 415107562/10^8⟩
theorem cell224_ok : cell224.linearCheck = true ∨ cell224.check = true :=
  Or.inl (by decide +kernel)

def cell225 : QuadraticCell :=
  ⟨12, ![0, 2, 2, 3, 10], ![24, 120, 120, 168, 504], 26179939/10^8, 382043902/10^8⟩
theorem cell225_ok : cell225.linearCheck = true ∨ cell225.check = true :=
  Or.inl (by decide +kernel)

def cell226 : QuadraticCell :=
  ⟨12, ![0, 2, 2, 3, 11], ![24, 120, 120, 168, 552], 26179939/10^8, 431016171/10^8⟩
theorem cell226_ok : cell226.linearCheck = true ∨ cell226.check = true :=
  Or.inl (by decide +kernel)

def cell227 : QuadraticCell :=
  ⟨12, ![0, 2, 2, 4, 4], ![24, 120, 120, 216, 216], 26179939/10^8, 376014639/10^8⟩
theorem cell227_ok : cell227.linearCheck = true ∨ cell227.check = true :=
  Or.inl (by decide +kernel)

def cell228 : QuadraticCell :=
  ⟨12, ![0, 2, 2, 4, 11], ![24, 120, 120, 216, 552], 26179939/10^8, 380588572/10^8⟩
theorem cell228_ok : cell228.linearCheck = true ∨ cell228.check = true :=
  Or.inl (by decide +kernel)

def cell229 : QuadraticCell :=
  ⟨12, ![0, 2, 2, 7, 7], ![24, 120, 120, 360, 360], 26179939/10^8, 132151274/10^8⟩
theorem cell229_ok : cell229.linearCheck = true ∨ cell229.check = true :=
  Or.inr (by decide +kernel)

def cell230 : QuadraticCell :=
  ⟨12, ![0, 2, 2, 9, 11], ![24, 120, 120, 456, 552], 26179939/10^8, 383204475/10^8⟩
theorem cell230_ok : cell230.linearCheck = true ∨ cell230.check = true :=
  Or.inl (by decide +kernel)

def cell231 : QuadraticCell :=
  ⟨12, ![0, 2, 2, 10, 10], ![24, 120, 120, 504, 504], 26179939/10^8, 397436223/10^8⟩
theorem cell231_ok : cell231.linearCheck = true ∨ cell231.check = true :=
  Or.inl (by decide +kernel)

def cell232 : QuadraticCell :=
  ⟨12, ![0, 2, 3, 3, 3], ![24, 120, 168, 168, 168], 26179939/10^8, 436952264/10^8⟩
theorem cell232_ok : cell232.linearCheck = true ∨ cell232.check = true :=
  Or.inl (by decide +kernel)

def cell233 : QuadraticCell :=
  ⟨12, ![0, 2, 3, 3, 4], ![24, 120, 168, 168, 216], 26179939/10^8, 399101533/10^8⟩
theorem cell233_ok : cell233.linearCheck = true ∨ cell233.check = true :=
  Or.inl (by decide +kernel)

def cell234 : QuadraticCell :=
  ⟨12, ![0, 2, 3, 3, 11], ![24, 120, 168, 168, 552], 26179939/10^8, 394236195/10^8⟩
theorem cell234_ok : cell234.linearCheck = true ∨ cell234.check = true :=
  Or.inl (by decide +kernel)

def cell235 : QuadraticCell :=
  ⟨12, ![0, 2, 3, 6, 7], ![24, 120, 168, 312, 360], 26179939/10^8, 125928014/10^8⟩
theorem cell235_ok : cell235.linearCheck = true ∨ cell235.check = true :=
  Or.inr (by decide +kernel)

def cell236 : QuadraticCell :=
  ⟨12, ![0, 2, 3, 6, 8], ![24, 120, 168, 312, 408], 26179939/10^8, 121752286/10^8⟩
theorem cell236_ok : cell236.linearCheck = true ∨ cell236.check = true :=
  Or.inr (by decide +kernel)

def cell237 : QuadraticCell :=
  ⟨12, ![0, 2, 3, 7, 7], ![24, 120, 168, 360, 360], 26179939/10^8, 95250834/10^8⟩
theorem cell237_ok : cell237.linearCheck = true ∨ cell237.check = true :=
  Or.inl (by decide +kernel)

def cell238 : QuadraticCell :=
  ⟨12, ![0, 2, 3, 7, 8], ![24, 120, 168, 360, 408], 26179939/10^8, 112603251/10^8⟩
theorem cell238_ok : cell238.linearCheck = true ∨ cell238.check = true :=
  Or.inl (by decide +kernel)

def cell239 : QuadraticCell :=
  ⟨12, ![0, 2, 4, 5, 8], ![24, 120, 216, 264, 408], 26179939/10^8, 125928014/10^8⟩
theorem cell239_ok : cell239.linearCheck = true ∨ cell239.check = true :=
  Or.inr (by decide +kernel)

def cell240 : QuadraticCell :=
  ⟨12, ![0, 2, 4, 6, 7], ![24, 120, 216, 312, 360], 26179939/10^8, 97834563/10^8⟩
theorem cell240_ok : cell240.linearCheck = true ∨ cell240.check = true :=
  Or.inl (by decide +kernel)

def cell241 : QuadraticCell :=
  ⟨12, ![0, 2, 4, 6, 8], ![24, 120, 216, 312, 408], 26179939/10^8, 76536687/10^8⟩
theorem cell241_ok : cell241.linearCheck = true ∨ cell241.check = true :=
  Or.inl (by decide +kernel)

def cell242 : QuadraticCell :=
  ⟨12, ![0, 2, 4, 6, 9], ![24, 120, 216, 312, 456], 26179939/10^8, 107562123/10^8⟩
theorem cell242_ok : cell242.linearCheck = true ∨ cell242.check = true :=
  Or.inl (by decide +kernel)

def cell243 : QuadraticCell :=
  ⟨12, ![0, 2, 4, 7, 7], ![24, 120, 216, 360, 360], 26179939/10^8, 52786915/10^8⟩
theorem cell243_ok : cell243.linearCheck = true ∨ cell243.check = true :=
  Or.inl (by decide +kernel)

def cell244 : QuadraticCell :=
  ⟨12, ![0, 2, 4, 7, 8], ![24, 120, 216, 360, 408], 26179939/10^8, 60940441/10^8⟩
theorem cell244_ok : cell244.linearCheck = true ∨ cell244.check = true :=
  Or.inl (by decide +kernel)

def cell245 : QuadraticCell :=
  ⟨12, ![0, 2, 4, 7, 9], ![24, 120, 216, 360, 456], 26179939/10^8, 110022612/10^8⟩
theorem cell245_ok : cell245.linearCheck = true ∨ cell245.check = true :=
  Or.inl (by decide +kernel)

def cell246 : QuadraticCell :=
  ⟨12, ![0, 2, 4, 8, 8], ![24, 120, 216, 408, 408], 26179939/10^8, 100000001/10^8⟩
theorem cell246_ok : cell246.linearCheck = true ∨ cell246.check = true :=
  Or.inl (by decide +kernel)

def cell247 : QuadraticCell :=
  ⟨12, ![0, 2, 5, 5, 7], ![24, 120, 264, 264, 360], 26179939/10^8, 111506488/10^8⟩
theorem cell247_ok : cell247.linearCheck = true ∨ cell247.check = true :=
  Or.inl (by decide +kernel)

def cell248 : QuadraticCell :=
  ⟨12, ![0, 2, 5, 5, 8], ![24, 120, 264, 264, 408], 26179939/10^8, 77720445/10^8⟩
theorem cell248_ok : cell248.linearCheck = true ∨ cell248.check = true :=
  Or.inl (by decide +kernel)

def cell249 : QuadraticCell :=
  ⟨12, ![0, 2, 5, 5, 9], ![24, 120, 264, 264, 456], 26179939/10^8, 95250834/10^8⟩
theorem cell249_ok : cell249.linearCheck = true ∨ cell249.check = true :=
  Or.inl (by decide +kernel)

def cell250 : QuadraticCell :=
  ⟨12, ![0, 2, 5, 6, 7], ![24, 120, 264, 312, 360], 26179939/10^8, 66296462/10^8⟩
theorem cell250_ok : cell250.linearCheck = true ∨ cell250.check = true :=
  Or.inl (by decide +kernel)

def cell251 : QuadraticCell :=
  ⟨12, ![0, 2, 5, 6, 8], ![24, 120, 264, 312, 408], 26179939/10^8, 26105239/10^8⟩
theorem cell251_ok : cell251.linearCheck = true ∨ cell251.check = true :=
  Or.inl (by decide +kernel)

def cell252 : QuadraticCell :=
  ⟨12, ![0, 2, 5, 6, 9], ![24, 120, 264, 312, 456], 26179939/10^8, 60940441/10^8⟩
theorem cell252_ok : cell252.linearCheck = true ∨ cell252.check = true :=
  Or.inl (by decide +kernel)

def cell253 : QuadraticCell :=
  ⟨12, ![0, 2, 5, 6, 10], ![24, 120, 264, 312, 504], 26179939/10^8, 112603251/10^8⟩
theorem cell253_ok : cell253.linearCheck = true ∨ cell253.check = true :=
  Or.inl (by decide +kernel)

def cell254 : QuadraticCell :=
  ⟨12, ![0, 2, 5, 7, 7], ![24, 120, 264, 360, 360], 26179939/10^8, 17016736/10^8⟩
theorem cell254_ok : cell254.linearCheck = true ∨ cell254.check = true :=
  Or.inl (by decide +kernel)

def cell255 : QuadraticCell :=
  ⟨12, ![0, 2, 5, 7, 8], ![24, 120, 264, 360, 408], 26179939/10^8, 34883352/10^8⟩
theorem cell255_ok : cell255.linearCheck = true ∨ cell255.check = true :=
  Or.inl (by decide +kernel)

def cell256 : QuadraticCell :=
  ⟨12, ![0, 2, 5, 7, 9], ![24, 120, 264, 360, 456], 26179939/10^8, 83238177/10^8⟩
theorem cell256_ok : cell256.linearCheck = true ∨ cell256.check = true :=
  Or.inl (by decide +kernel)

def cell257 : QuadraticCell :=
  ⟨12, ![0, 2, 5, 7, 10], ![24, 120, 264, 360, 504], 26179939/10^8, 126072792/10^8⟩
theorem cell257_ok : cell257.linearCheck = true ∨ cell257.check = true :=
  Or.inr (by decide +kernel)

def cell258 : QuadraticCell :=
  ⟨12, ![0, 2, 5, 8, 8], ![24, 120, 264, 408, 408], 26179939/10^8, 86620500/10^8⟩
theorem cell258_ok : cell258.linearCheck = true ∨ cell258.check = true :=
  Or.inl (by decide +kernel)

def cell259 : QuadraticCell :=
  ⟨12, ![0, 2, 6, 6, 6], ![24, 120, 312, 312, 312], 26179939/10^8, 80866235/10^8⟩
theorem cell259_ok : cell259.linearCheck = true ∨ cell259.check = true :=
  Or.inl (by decide +kernel)

def cell260 : QuadraticCell :=
  ⟨12, ![0, 2, 6, 6, 7], ![24, 120, 312, 312, 360], 26179939/10^8, 41421357/10^8⟩
theorem cell260_ok : cell260.linearCheck = true ∨ cell260.check = true :=
  Or.inl (by decide +kernel)

def cell261 : QuadraticCell :=
  ⟨12, ![0, 2, 6, 6, 8], ![24, 120, 312, 312, 408], 26179939/10^8, 26105239/10^8⟩
theorem cell261_ok : cell261.linearCheck = true ∨ cell261.check = true :=
  Or.inl (by decide +kernel)

def cell262 : QuadraticCell :=
  ⟨12, ![0, 2, 6, 6, 9], ![24, 120, 312, 312, 456], 26179939/10^8, 60940441/10^8⟩
theorem cell262_ok : cell262.linearCheck = true ∨ cell262.check = true :=
  Or.inl (by decide +kernel)

def cell263 : QuadraticCell :=
  ⟨12, ![0, 2, 6, 6, 10], ![24, 120, 312, 312, 504], 26179939/10^8, 100000001/10^8⟩
theorem cell263_ok : cell263.linearCheck = true ∨ cell263.check = true :=
  Or.inl (by decide +kernel)

def cell264 : QuadraticCell :=
  ⟨12, ![0, 2, 6, 6, 11], ![24, 120, 312, 312, 552], 26179939/10^8, 133625870/10^8⟩
theorem cell264_ok : cell264.linearCheck = true ∨ cell264.check = true :=
  Or.inr (by decide +kernel)

def cell265 : QuadraticCell :=
  ⟨12, ![0, 2, 6, 7, 7], ![24, 120, 312, 360, 360], 26179939/10^8, 47445690/10^8⟩
theorem cell265_ok : cell265.linearCheck = true ∨ cell265.check = true :=
  Or.inl (by decide +kernel)

def cell266 : QuadraticCell :=
  ⟨12, ![0, 2, 6, 7, 8], ![24, 120, 312, 360, 408], 26179939/10^8, 76536687/10^8⟩
theorem cell266_ok : cell266.linearCheck = true ∨ cell266.check = true :=
  Or.inl (by decide +kernel)

def cell267 : QuadraticCell :=
  ⟨12, ![0, 2, 6, 7, 9], ![24, 120, 312, 360, 456], 26179939/10^8, 107562123/10^8⟩
theorem cell267_ok : cell267.linearCheck = true ∨ cell267.check = true :=
  Or.inl (by decide +kernel)

def cell268 : QuadraticCell :=
  ⟨12, ![0, 2, 7, 7, 7], ![24, 120, 360, 360, 360], 26179939/10^8, 90252102/10^8⟩
theorem cell268_ok : cell268.linearCheck = true ∨ cell268.check = true :=
  Or.inl (by decide +kernel)

def cell269 : QuadraticCell :=
  ⟨12, ![0, 2, 9, 10, 10], ![24, 120, 456, 504, 504], 26179939/10^8, 406541583/10^8⟩
theorem cell269_ok : cell269.linearCheck = true ∨ cell269.check = true :=
  Or.inl (by decide +kernel)

def cell270 : QuadraticCell :=
  ⟨12, ![0, 2, 10, 10, 10], ![24, 120, 504, 504, 504], 26179939/10^8, 443758160/10^8⟩
theorem cell270_ok : cell270.linearCheck = true ∨ cell270.check = true :=
  Or.inl (by decide +kernel)

def cell271 : QuadraticCell :=
  ⟨12, ![0, 3, 3, 3, 3], ![24, 168, 168, 168, 168], 26179939/10^8, 422626306/10^8⟩
theorem cell271_ok : cell271.linearCheck = true ∨ cell271.check = true :=
  Or.inl (by decide +kernel)

def cell272 : QuadraticCell :=
  ⟨12, ![0, 3, 3, 3, 4], ![24, 168, 168, 168, 216], 26179939/10^8, 389369701/10^8⟩
theorem cell272_ok : cell272.linearCheck = true ∨ cell272.check = true :=
  Or.inl (by decide +kernel)

def cell273 : QuadraticCell :=
  ⟨12, ![0, 3, 3, 6, 7], ![24, 168, 168, 312, 360], 26179939/10^8, 124519488/10^8⟩
theorem cell273_ok : cell273.linearCheck = true ∨ cell273.check = true :=
  Or.inr (by decide +kernel)

def cell274 : QuadraticCell :=
  ⟨12, ![0, 3, 3, 6, 8], ![24, 168, 168, 312, 408], 26179939/10^8, 99145556/10^8⟩
theorem cell274_ok : cell274.linearCheck = true ∨ cell274.check = true :=
  Or.inl (by decide +kernel)

def cell275 : QuadraticCell :=
  ⟨12, ![0, 3, 3, 6, 9], ![24, 168, 168, 312, 456], 26179939/10^8, 121752286/10^8⟩
theorem cell275_ok : cell275.linearCheck = true ∨ cell275.check = true :=
  Or.inr (by decide +kernel)

def cell276 : QuadraticCell :=
  ⟨12, ![0, 3, 3, 7, 7], ![24, 168, 168, 360, 360], 26179939/10^8, 77720445/10^8⟩
theorem cell276_ok : cell276.linearCheck = true ∨ cell276.check = true :=
  Or.inl (by decide +kernel)

def cell277 : QuadraticCell :=
  ⟨12, ![0, 3, 3, 7, 8], ![24, 168, 168, 360, 408], 26179939/10^8, 70754661/10^8⟩
theorem cell277_ok : cell277.linearCheck = true ∨ cell277.check = true :=
  Or.inl (by decide +kernel)

def cell278 : QuadraticCell :=
  ⟨12, ![0, 3, 3, 7, 9], ![24, 168, 168, 360, 456], 26179939/10^8, 112603251/10^8⟩
theorem cell278_ok : cell278.linearCheck = true ∨ cell278.check = true :=
  Or.inl (by decide +kernel)

def cell279 : QuadraticCell :=
  ⟨12, ![0, 3, 3, 8, 8], ![24, 168, 168, 408, 408], 26179939/10^8, 96596897/10^8⟩
theorem cell279_ok : cell279.linearCheck = true ∨ cell279.check = true :=
  Or.inl (by decide +kernel)

def cell280 : QuadraticCell :=
  ⟨12, ![0, 3, 4, 5, 8], ![24, 168, 216, 264, 408], 26179939/10^8, 124519488/10^8⟩
theorem cell280_ok : cell280.linearCheck = true ∨ cell280.check = true :=
  Or.inr (by decide +kernel)

def cell281 : QuadraticCell :=
  ⟨12, ![0, 3, 4, 6, 7], ![24, 168, 216, 312, 360], 26179939/10^8, 117727890/10^8⟩
theorem cell281_ok : cell281.linearCheck = true ∨ cell281.check = true :=
  Or.inr (by decide +kernel)

def cell282 : QuadraticCell :=
  ⟨12, ![0, 3, 4, 6, 8], ![24, 168, 216, 312, 408], 26179939/10^8, 74196379/10^8⟩
theorem cell282_ok : cell282.linearCheck = true ∨ cell282.check = true :=
  Or.inl (by decide +kernel)

def cell283 : QuadraticCell :=
  ⟨12, ![0, 3, 4, 6, 9], ![24, 168, 216, 312, 456], 26179939/10^8, 76536687/10^8⟩
theorem cell283_ok : cell283.linearCheck = true ∨ cell283.check = true :=
  Or.inl (by decide +kernel)

def cell284 : QuadraticCell :=
  ⟨12, ![0, 3, 4, 7, 7], ![24, 168, 216, 360, 360], 26179939/10^8, 66296462/10^8⟩
theorem cell284_ok : cell284.linearCheck = true ∨ cell284.check = true :=
  Or.inl (by decide +kernel)

def cell285 : QuadraticCell :=
  ⟨12, ![0, 3, 4, 7, 8], ![24, 168, 216, 360, 408], 26179939/10^8, 26105239/10^8⟩
theorem cell285_ok : cell285.linearCheck = true ∨ cell285.check = true :=
  Or.inl (by decide +kernel)

def cell286 : QuadraticCell :=
  ⟨12, ![0, 3, 4, 7, 9], ![24, 168, 216, 360, 456], 26179939/10^8, 60940441/10^8⟩
theorem cell286_ok : cell286.linearCheck = true ∨ cell286.check = true :=
  Or.inl (by decide +kernel)

def cell287 : QuadraticCell :=
  ⟨12, ![0, 3, 4, 7, 10], ![24, 168, 216, 360, 504], 26179939/10^8, 112603251/10^8⟩
theorem cell287_ok : cell287.linearCheck = true ∨ cell287.check = true :=
  Or.inl (by decide +kernel)

def cell288 : QuadraticCell :=
  ⟨12, ![0, 3, 4, 8, 8], ![24, 168, 216, 408, 408], 26179939/10^8, 48236191/10^8⟩
theorem cell288_ok : cell288.linearCheck = true ∨ cell288.check = true :=
  Or.inl (by decide +kernel)

def cell289 : QuadraticCell :=
  ⟨12, ![0, 3, 4, 8, 9], ![24, 168, 216, 408, 456], 26179939/10^8, 100000001/10^8⟩
theorem cell289_ok : cell289.linearCheck = true ∨ cell289.check = true :=
  Or.inl (by decide +kernel)

def cell290 : QuadraticCell :=
  ⟨12, ![0, 3, 5, 5, 8], ![24, 168, 264, 264, 408], 26179939/10^8, 91472389/10^8⟩
theorem cell290_ok : cell290.linearCheck = true ∨ cell290.check = true :=
  Or.inl (by decide +kernel)

def cell291 : QuadraticCell :=
  ⟨12, ![0, 3, 5, 5, 9], ![24, 168, 264, 264, 456], 26179939/10^8, 77720445/10^8⟩
theorem cell291_ok : cell291.linearCheck = true ∨ cell291.check = true :=
  Or.inl (by decide +kernel)

def cell292 : QuadraticCell :=
  ⟨12, ![0, 3, 5, 5, 10], ![24, 168, 264, 264, 504], 26179939/10^8, 114213389/10^8⟩
theorem cell292_ok : cell292.linearCheck = true ∨ cell292.check = true :=
  Or.inr (by decide +kernel)

def cell293 : QuadraticCell :=
  ⟨12, ![0, 3, 5, 6, 7], ![24, 168, 264, 312, 360], 26179939/10^8, 106597220/10^8⟩
theorem cell293_ok : cell293.linearCheck = true ∨ cell293.check = true :=
  Or.inl (by decide +kernel)

def cell294 : QuadraticCell :=
  ⟨12, ![0, 3, 5, 6, 8], ![24, 168, 264, 312, 408], 26179939/10^8, 54847186/10^8⟩
theorem cell294_ok : cell294.linearCheck = true ∨ cell294.check = true :=
  Or.inl (by decide +kernel)

def cell295 : QuadraticCell :=
  ⟨12, ![0, 3, 5, 6, 9], ![24, 168, 264, 312, 456], 26179939/10^8, 26105239/10^8⟩
theorem cell295_ok : cell295.linearCheck = true ∨ cell295.check = true :=
  Or.inl (by decide +kernel)

def cell296 : QuadraticCell :=
  ⟨12, ![0, 3, 5, 6, 10], ![24, 168, 264, 312, 504], 26179939/10^8, 70754661/10^8⟩
theorem cell296_ok : cell296.linearCheck = true ∨ cell296.check = true :=
  Or.inl (by decide +kernel)

def cell297 : QuadraticCell :=
  ⟨12, ![0, 3, 5, 7, 7], ![24, 168, 264, 360, 360], 26179939/10^8, 67659617/10^8⟩
theorem cell297_ok : cell297.linearCheck = true ∨ cell297.check = true :=
  Or.inl (by decide +kernel)

def cell298 : QuadraticCell :=
  ⟨12, ![0, 3, 5, 7, 8], ![24, 168, 264, 360, 408], 26179939/10^8, 29395347/10^8⟩
theorem cell298_ok : cell298.linearCheck = true ∨ cell298.check = true :=
  Or.inl (by decide +kernel)

def cell299 : QuadraticCell :=
  ⟨12, ![0, 3, 5, 7, 9], ![24, 168, 264, 360, 456], 26179939/10^8, 34883352/10^8⟩
theorem cell299_ok : cell299.linearCheck = true ∨ cell299.check = true :=
  Or.inl (by decide +kernel)

def cell300 : QuadraticCell :=
  ⟨12, ![0, 3, 5, 7, 10], ![24, 168, 264, 360, 504], 26179939/10^8, 74441835/10^8⟩
theorem cell300_ok : cell300.linearCheck = true ∨ cell300.check = true :=
  Or.inl (by decide +kernel)

def cell301 : QuadraticCell :=
  ⟨12, ![0, 3, 5, 7, 11], ![24, 168, 264, 360, 552], 26179939/10^8, 112603251/10^8⟩
theorem cell301_ok : cell301.linearCheck = true ∨ cell301.check = true :=
  Or.inl (by decide +kernel)

def cell302 : QuadraticCell :=
  ⟨12, ![0, 3, 5, 8, 8], ![24, 168, 264, 408, 408], 26179939/10^8, 50093243/10^8⟩
theorem cell302_ok : cell302.linearCheck = true ∨ cell302.check = true :=
  Or.inl (by decide +kernel)

def cell303 : QuadraticCell :=
  ⟨12, ![0, 3, 5, 8, 9], ![24, 168, 264, 408, 456], 26179939/10^8, 86620500/10^8⟩
theorem cell303_ok : cell303.linearCheck = true ∨ cell303.check = true :=
  Or.inl (by decide +kernel)

def cell304 : QuadraticCell :=
  ⟨12, ![0, 3, 5, 8, 10], ![24, 168, 264, 408, 504], 26179939/10^8, 120446425/10^8⟩
theorem cell304_ok : cell304.linearCheck = true ∨ cell304.check = true :=
  Or.inr (by decide +kernel)

def cell305 : QuadraticCell :=
  ⟨12, ![0, 3, 6, 6, 6], ![24, 168, 312, 312, 312], 26179939/10^8, 127226516/10^8⟩
theorem cell305_ok : cell305.linearCheck = true ∨ cell305.check = true :=
  Or.inr (by decide +kernel)

def cell306 : QuadraticCell :=
  ⟨12, ![0, 3, 6, 6, 7], ![24, 168, 312, 312, 360], 26179939/10^8, 93185167/10^8⟩
theorem cell306_ok : cell306.linearCheck = true ∨ cell306.check = true :=
  Or.inl (by decide +kernel)

def cell307 : QuadraticCell :=
  ⟨12, ![0, 3, 6, 6, 8], ![24, 168, 312, 312, 408], 26179939/10^8, 54847186/10^8⟩
theorem cell307_ok : cell307.linearCheck = true ∨ cell307.check = true :=
  Or.inl (by decide +kernel)

def cell308 : QuadraticCell :=
  ⟨12, ![0, 3, 6, 6, 9], ![24, 168, 312, 312, 456], 26179939/10^8, 26105239/10^8⟩
theorem cell308_ok : cell308.linearCheck = true ∨ cell308.check = true :=
  Or.inl (by decide +kernel)

def cell309 : QuadraticCell :=
  ⟨12, ![0, 3, 6, 6, 10], ![24, 168, 312, 312, 504], 26179939/10^8, 48236191/10^8⟩
theorem cell309_ok : cell309.linearCheck = true ∨ cell309.check = true :=
  Or.inl (by decide +kernel)

def cell310 : QuadraticCell :=
  ⟨12, ![0, 3, 6, 6, 11], ![24, 168, 312, 312, 552], 26179939/10^8, 86620500/10^8⟩
theorem cell310_ok : cell310.linearCheck = true ∨ cell310.check = true :=
  Or.inl (by decide +kernel)

def cell311 : QuadraticCell :=
  ⟨12, ![0, 3, 6, 7, 7], ![24, 168, 312, 360, 360], 26179939/10^8, 80866235/10^8⟩
theorem cell311_ok : cell311.linearCheck = true ∨ cell311.check = true :=
  Or.inl (by decide +kernel)

def cell312 : QuadraticCell :=
  ⟨12, ![0, 3, 6, 7, 8], ![24, 168, 312, 360, 408], 26179939/10^8, 74196379/10^8⟩
theorem cell312_ok : cell312.linearCheck = true ∨ cell312.check = true :=
  Or.inl (by decide +kernel)

def cell313 : QuadraticCell :=
  ⟨12, ![0, 3, 6, 7, 9], ![24, 168, 312, 360, 456], 26179939/10^8, 76536687/10^8⟩
theorem cell313_ok : cell313.linearCheck = true ∨ cell313.check = true :=
  Or.inl (by decide +kernel)

def cell314 : QuadraticCell :=
  ⟨12, ![0, 3, 6, 7, 10], ![24, 168, 312, 360, 504], 26179939/10^8, 86620500/10^8⟩
theorem cell314_ok : cell314.linearCheck = true ∨ cell314.check = true :=
  Or.inl (by decide +kernel)

def cell315 : QuadraticCell :=
  ⟨12, ![0, 3, 6, 7, 11], ![24, 168, 312, 360, 552], 26179939/10^8, 100000001/10^8⟩
theorem cell315_ok : cell315.linearCheck = true ∨ cell315.check = true :=
  Or.inl (by decide +kernel)

def cell316 : QuadraticCell :=
  ⟨12, ![0, 3, 6, 8, 8], ![24, 168, 312, 408, 408], 26179939/10^8, 99145556/10^8⟩
theorem cell316_ok : cell316.linearCheck = true ∨ cell316.check = true :=
  Or.inl (by decide +kernel)

def cell317 : QuadraticCell :=
  ⟨12, ![0, 3, 6, 8, 9], ![24, 168, 312, 408, 456], 26179939/10^8, 121752286/10^8⟩
theorem cell317_ok : cell317.linearCheck = true ∨ cell317.check = true :=
  Or.inr (by decide +kernel)

def cell318 : QuadraticCell :=
  ⟨12, ![0, 3, 7, 7, 7], ![24, 168, 360, 360, 360], 26179939/10^8, 98763376/10^8⟩
theorem cell318_ok : cell318.linearCheck = true ∨ cell318.check = true :=
  Or.inl (by decide +kernel)

def cell319 : QuadraticCell :=
  ⟨12, ![0, 3, 7, 7, 8], ![24, 168, 360, 360, 408], 26179939/10^8, 115589685/10^8⟩
theorem cell319_ok : cell319.linearCheck = true ∨ cell319.check = true :=
  Or.inr (by decide +kernel)

def cell320 : QuadraticCell :=
  ⟨12, ![0, 3, 7, 7, 9], ![24, 168, 360, 360, 456], 26179939/10^8, 128036046/10^8⟩
theorem cell320_ok : cell320.linearCheck = true ∨ cell320.check = true :=
  Or.inr (by decide +kernel)

def cell321 : QuadraticCell :=
  ⟨12, ![0, 3, 10, 10, 10], ![24, 168, 504, 504, 504], 26179939/10^8, 393200989/10^8⟩
theorem cell321_ok : cell321.linearCheck = true ∨ cell321.check = true :=
  Or.inl (by decide +kernel)

def cell322 : QuadraticCell :=
  ⟨12, ![0, 4, 4, 5, 8], ![24, 216, 216, 264, 408], 26179939/10^8, 117727890/10^8⟩
theorem cell322_ok : cell322.linearCheck = true ∨ cell322.check = true :=
  Or.inr (by decide +kernel)

def cell323 : QuadraticCell :=
  ⟨12, ![0, 4, 4, 5, 9], ![24, 216, 216, 264, 456], 26179939/10^8, 97834563/10^8⟩
theorem cell323_ok : cell323.linearCheck = true ∨ cell323.check = true :=
  Or.inl (by decide +kernel)

def cell324 : QuadraticCell :=
  ⟨12, ![0, 4, 4, 6, 7], ![24, 216, 216, 312, 360], 26179939/10^8, 132565430/10^8⟩
theorem cell324_ok : cell324.linearCheck = true ∨ cell324.check = true :=
  Or.inr (by decide +kernel)

def cell325 : QuadraticCell :=
  ⟨12, ![0, 4, 4, 6, 8], ![24, 216, 216, 312, 408], 26179939/10^8, 80866235/10^8⟩
theorem cell325_ok : cell325.linearCheck = true ∨ cell325.check = true :=
  Or.inl (by decide +kernel)

def cell326 : QuadraticCell :=
  ⟨12, ![0, 4, 4, 6, 9], ![24, 216, 216, 312, 456], 26179939/10^8, 47445690/10^8⟩
theorem cell326_ok : cell326.linearCheck = true ∨ cell326.check = true :=
  Or.inl (by decide +kernel)

def cell327 : QuadraticCell :=
  ⟨12, ![0, 4, 4, 6, 10], ![24, 216, 216, 312, 504], 26179939/10^8, 76536687/10^8⟩
theorem cell327_ok : cell327.linearCheck = true ∨ cell327.check = true :=
  Or.inl (by decide +kernel)

def cell328 : QuadraticCell :=
  ⟨12, ![0, 4, 4, 7, 7], ![24, 216, 216, 360, 360], 26179939/10^8, 90049752/10^8⟩
theorem cell328_ok : cell328.linearCheck = true ∨ cell328.check = true :=
  Or.inl (by decide +kernel)

def cell329 : QuadraticCell :=
  ⟨12, ![0, 4, 4, 7, 8], ![24, 216, 216, 360, 408], 26179939/10^8, 41421357/10^8⟩
theorem cell329_ok : cell329.linearCheck = true ∨ cell329.check = true :=
  Or.inl (by decide +kernel)

def cell330 : QuadraticCell :=
  ⟨12, ![0, 4, 4, 7, 9], ![24, 216, 216, 360, 456], 26179939/10^8, 10342455/10^8⟩
theorem cell330_ok : cell330.linearCheck = true ∨ cell330.check = true :=
  Or.inl (by decide +kernel)

def cell331 : QuadraticCell :=
  ⟨12, ![0, 4, 4, 7, 10], ![24, 216, 216, 360, 504], 26179939/10^8, 60940441/10^8⟩
theorem cell331_ok : cell331.linearCheck = true ∨ cell331.check = true :=
  Or.inl (by decide +kernel)

def cell332 : QuadraticCell :=
  ⟨12, ![0, 4, 4, 7, 11], ![24, 216, 216, 360, 552], 26179939/10^8, 107562123/10^8⟩
theorem cell332_ok : cell332.linearCheck = true ∨ cell332.check = true :=
  Or.inl (by decide +kernel)

def cell333 : QuadraticCell :=
  ⟨12, ![0, 4, 4, 8, 8], ![24, 216, 216, 408, 408], 26179939/10^8, 26105239/10^8⟩
theorem cell333_ok : cell333.linearCheck = true ∨ cell333.check = true :=
  Or.inl (by decide +kernel)

def cell334 : QuadraticCell :=
  ⟨12, ![0, 4, 4, 8, 9], ![24, 216, 216, 408, 456], 26179939/10^8, 60940441/10^8⟩
theorem cell334_ok : cell334.linearCheck = true ∨ cell334.check = true :=
  Or.inl (by decide +kernel)

def cell335 : QuadraticCell :=
  ⟨12, ![0, 4, 4, 8, 10], ![24, 216, 216, 408, 504], 26179939/10^8, 100000001/10^8⟩
theorem cell335_ok : cell335.linearCheck = true ∨ cell335.check = true :=
  Or.inl (by decide +kernel)

def cell336 : QuadraticCell :=
  ⟨12, ![0, 4, 4, 9, 9], ![24, 216, 216, 456, 456], 26179939/10^8, 110022612/10^8⟩
theorem cell336_ok : cell336.linearCheck = true ∨ cell336.check = true :=
  Or.inl (by decide +kernel)

def cell337 : QuadraticCell :=
  ⟨12, ![0, 4, 5, 5, 8], ![24, 216, 264, 264, 408], 26179939/10^8, 106597220/10^8⟩
theorem cell337_ok : cell337.linearCheck = true ∨ cell337.check = true :=
  Or.inl (by decide +kernel)

def cell338 : QuadraticCell :=
  ⟨12, ![0, 4, 5, 5, 9], ![24, 216, 264, 264, 456], 26179939/10^8, 66296462/10^8⟩
theorem cell338_ok : cell338.linearCheck = true ∨ cell338.check = true :=
  Or.inl (by decide +kernel)

def cell339 : QuadraticCell :=
  ⟨12, ![0, 4, 5, 5, 10], ![24, 216, 264, 264, 504], 26179939/10^8, 77720445/10^8⟩
theorem cell339_ok : cell339.linearCheck = true ∨ cell339.check = true :=
  Or.inl (by decide +kernel)

def cell340 : QuadraticCell :=
  ⟨12, ![0, 4, 5, 6, 7], ![24, 216, 264, 312, 360], 26179939/10^8, 140419801/10^8⟩
theorem cell340_ok : cell340.linearCheck = true ∨ cell340.check = true :=
  Or.inr (by decide +kernel)

def cell341 : QuadraticCell :=
  ⟨12, ![0, 4, 5, 6, 8], ![24, 216, 264, 312, 408], 26179939/10^8, 93185167/10^8⟩
theorem cell341_ok : cell341.linearCheck = true ∨ cell341.check = true :=
  Or.inl (by decide +kernel)

def cell342 : QuadraticCell :=
  ⟨12, ![0, 4, 5, 6, 9], ![24, 216, 264, 312, 456], 26179939/10^8, 41421357/10^8⟩
theorem cell342_ok : cell342.linearCheck = true ∨ cell342.check = true :=
  Or.inl (by decide +kernel)

def cell343 : QuadraticCell :=
  ⟨12, ![0, 4, 5, 6, 10], ![24, 216, 264, 312, 504], 26179939/10^8, 26105239/10^8⟩
theorem cell343_ok : cell343.linearCheck = true ∨ cell343.check = true :=
  Or.inl (by decide +kernel)

def cell344 : QuadraticCell :=
  ⟨12, ![0, 4, 5, 6, 11], ![24, 216, 264, 312, 552], 26179939/10^8, 76536687/10^8⟩
theorem cell344_ok : cell344.linearCheck = true ∨ cell344.check = true :=
  Or.inl (by decide +kernel)

def cell345 : QuadraticCell :=
  ⟨12, ![0, 4, 5, 7, 7], ![24, 216, 264, 360, 360], 26179939/10^8, 113721489/10^8⟩
theorem cell345_ok : cell345.linearCheck = true ∨ cell345.check = true :=
  Or.inl (by decide +kernel)

def cell346 : QuadraticCell :=
  ⟨12, ![0, 4, 5, 7, 8], ![24, 216, 264, 360, 408], 26179939/10^8, 80866235/10^8⟩
theorem cell346_ok : cell346.linearCheck = true ∨ cell346.check = true :=
  Or.inl (by decide +kernel)

def cell347 : QuadraticCell :=
  ⟨12, ![0, 4, 5, 7, 9], ![24, 216, 264, 360, 456], 26179939/10^8, 47445690/10^8⟩
theorem cell347_ok : cell347.linearCheck = true ∨ cell347.check = true :=
  Or.inl (by decide +kernel)

def cell348 : QuadraticCell :=
  ⟨12, ![0, 4, 5, 7, 10], ![24, 216, 264, 360, 504], 26179939/10^8, 34883352/10^8⟩
theorem cell348_ok : cell348.linearCheck = true ∨ cell348.check = true :=
  Or.inl (by decide +kernel)

def cell349 : QuadraticCell :=
  ⟨12, ![0, 4, 5, 7, 11], ![24, 216, 264, 360, 552], 26179939/10^8, 60940441/10^8⟩
theorem cell349_ok : cell349.linearCheck = true ∨ cell349.check = true :=
  Or.inl (by decide +kernel)

def cell350 : QuadraticCell :=
  ⟨12, ![0, 4, 5, 8, 8], ![24, 216, 264, 408, 408], 26179939/10^8, 74196379/10^8⟩
theorem cell350_ok : cell350.linearCheck = true ∨ cell350.check = true :=
  Or.inl (by decide +kernel)

def cell351 : QuadraticCell :=
  ⟨12, ![0, 4, 5, 8, 9], ![24, 216, 264, 408, 456], 26179939/10^8, 76536687/10^8⟩
theorem cell351_ok : cell351.linearCheck = true ∨ cell351.check = true :=
  Or.inl (by decide +kernel)

def cell352 : QuadraticCell :=
  ⟨12, ![0, 4, 5, 8, 10], ![24, 216, 264, 408, 504], 26179939/10^8, 86620500/10^8⟩
theorem cell352_ok : cell352.linearCheck = true ∨ cell352.check = true :=
  Or.inl (by decide +kernel)

def cell353 : QuadraticCell :=
  ⟨12, ![0, 4, 5, 9, 9], ![24, 216, 264, 456, 456], 26179939/10^8, 107562123/10^8⟩
theorem cell353_ok : cell353.linearCheck = true ∨ cell353.check = true :=
  Or.inl (by decide +kernel)

def cell354 : QuadraticCell :=
  ⟨12, ![0, 4, 5, 9, 10], ![24, 216, 264, 456, 504], 26179939/10^8, 133625870/10^8⟩
theorem cell354_ok : cell354.linearCheck = true ∨ cell354.check = true :=
  Or.inr (by decide +kernel)

def cell355 : QuadraticCell :=
  ⟨12, ![0, 4, 6, 6, 7], ![24, 216, 312, 312, 360], 26179939/10^8, 140419801/10^8⟩
theorem cell355_ok : cell355.linearCheck = true ∨ cell355.check = true :=
  Or.inr (by decide +kernel)

def cell356 : QuadraticCell :=
  ⟨12, ![0, 4, 6, 6, 8], ![24, 216, 312, 312, 408], 26179939/10^8, 106597220/10^8⟩
theorem cell356_ok : cell356.linearCheck = true ∨ cell356.check = true :=
  Or.inl (by decide +kernel)

def cell357 : QuadraticCell :=
  ⟨12, ![0, 4, 6, 6, 9], ![24, 216, 312, 312, 456], 26179939/10^8, 66296462/10^8⟩
theorem cell357_ok : cell357.linearCheck = true ∨ cell357.check = true :=
  Or.inl (by decide +kernel)

def cell358 : QuadraticCell :=
  ⟨12, ![0, 4, 6, 6, 10], ![24, 216, 312, 312, 504], 26179939/10^8, 26105239/10^8⟩
theorem cell358_ok : cell358.linearCheck = true ∨ cell358.check = true :=
  Or.inl (by decide +kernel)

def cell359 : QuadraticCell :=
  ⟨12, ![0, 4, 6, 6, 11], ![24, 216, 312, 312, 552], 26179939/10^8, 34883352/10^8⟩
theorem cell359_ok : cell359.linearCheck = true ∨ cell359.check = true :=
  Or.inl (by decide +kernel)

def cell360 : QuadraticCell :=
  ⟨12, ![0, 4, 6, 7, 7], ![24, 216, 312, 360, 360], 26179939/10^8, 132565430/10^8⟩
theorem cell360_ok : cell360.linearCheck = true ∨ cell360.check = true :=
  Or.inr (by decide +kernel)

def cell361 : QuadraticCell :=
  ⟨12, ![0, 4, 6, 7, 8], ![24, 216, 312, 360, 408], 26179939/10^8, 117727890/10^8⟩
theorem cell361_ok : cell361.linearCheck = true ∨ cell361.check = true :=
  Or.inr (by decide +kernel)

def cell362 : QuadraticCell :=
  ⟨12, ![0, 4, 6, 7, 9], ![24, 216, 312, 360, 456], 26179939/10^8, 97834563/10^8⟩
theorem cell362_ok : cell362.linearCheck = true ∨ cell362.check = true :=
  Or.inl (by decide +kernel)

def cell363 : QuadraticCell :=
  ⟨12, ![0, 4, 6, 7, 10], ![24, 216, 312, 360, 504], 26179939/10^8, 76536687/10^8⟩
theorem cell363_ok : cell363.linearCheck = true ∨ cell363.check = true :=
  Or.inl (by decide +kernel)

def cell364 : QuadraticCell :=
  ⟨12, ![0, 4, 6, 8, 8], ![24, 216, 312, 408, 408], 26179939/10^8, 124519488/10^8⟩
theorem cell364_ok : cell364.linearCheck = true ∨ cell364.check = true :=
  Or.inr (by decide +kernel)

def cell365 : QuadraticCell :=
  ⟨12, ![0, 4, 6, 8, 9], ![24, 216, 312, 408, 456], 26179939/10^8, 125928014/10^8⟩
theorem cell365_ok : cell365.linearCheck = true ∨ cell365.check = true :=
  Or.inr (by decide +kernel)

def cell366 : QuadraticCell :=
  ⟨12, ![0, 4, 6, 8, 10], ![24, 216, 312, 408, 504], 26179939/10^8, 121752286/10^8⟩
theorem cell366_ok : cell366.linearCheck = true ∨ cell366.check = true :=
  Or.inr (by decide +kernel)

def cell367 : QuadraticCell :=
  ⟨12, ![0, 4, 7, 7, 7], ![24, 216, 360, 360, 360], 26179939/10^8, 144182002/10^8⟩
theorem cell367_ok : cell367.linearCheck = true ∨ cell367.check = true :=
  Or.inr (by decide +kernel)

def cell368 : QuadraticCell :=
  ⟨12, ![0, 5, 5, 5, 8], ![24, 264, 264, 264, 408], 26179939/10^8, 119268865/10^8⟩
theorem cell368_ok : cell368.linearCheck = true ∨ cell368.check = true :=
  Or.inr (by decide +kernel)

def cell369 : QuadraticCell :=
  ⟨12, ![0, 5, 5, 5, 9], ![24, 264, 264, 264, 456], 26179939/10^8, 67659617/10^8⟩
theorem cell369_ok : cell369.linearCheck = true ∨ cell369.check = true :=
  Or.inl (by decide +kernel)

def cell370 : QuadraticCell :=
  ⟨12, ![0, 5, 5, 5, 10], ![24, 264, 264, 264, 504], 26179939/10^8, 39775047/10^8⟩
theorem cell370_ok : cell370.linearCheck = true ∨ cell370.check = true :=
  Or.inl (by decide +kernel)

def cell371 : QuadraticCell :=
  ⟨12, ![0, 5, 5, 5, 11], ![24, 264, 264, 264, 552], 26179939/10^8, 77720445/10^8⟩
theorem cell371_ok : cell371.linearCheck = true ∨ cell371.check = true :=
  Or.inl (by decide +kernel)

def cell372 : QuadraticCell :=
  ⟨12, ![0, 5, 5, 6, 8], ![24, 264, 264, 312, 408], 26179939/10^8, 127226516/10^8⟩
theorem cell372_ok : cell372.linearCheck = true ∨ cell372.check = true :=
  Or.inr (by decide +kernel)

def cell373 : QuadraticCell :=
  ⟨12, ![0, 5, 5, 6, 9], ![24, 264, 264, 312, 456], 26179939/10^8, 80866235/10^8⟩
theorem cell373_ok : cell373.linearCheck = true ∨ cell373.check = true :=
  Or.inl (by decide +kernel)

def cell374 : QuadraticCell :=
  ⟨12, ![0, 5, 5, 6, 10], ![24, 264, 264, 312, 504], 26179939/10^8, 29395347/10^8⟩
theorem cell374_ok : cell374.linearCheck = true ∨ cell374.check = true :=
  Or.inl (by decide +kernel)

def cell375 : QuadraticCell :=
  ⟨12, ![0, 5, 5, 6, 11], ![24, 264, 264, 312, 552], 26179939/10^8, 26105239/10^8⟩
theorem cell375_ok : cell375.linearCheck = true ∨ cell375.check = true :=
  Or.inl (by decide +kernel)

def cell376 : QuadraticCell :=
  ⟨12, ![0, 5, 5, 7, 8], ![24, 264, 264, 360, 408], 26179939/10^8, 129313382/10^8⟩
theorem cell376_ok : cell376.linearCheck = true ∨ cell376.check = true :=
  Or.inr (by decide +kernel)

def cell377 : QuadraticCell :=
  ⟨12, ![0, 5, 5, 7, 9], ![24, 264, 264, 360, 456], 26179939/10^8, 98763376/10^8⟩
theorem cell377_ok : cell377.linearCheck = true ∨ cell377.check = true :=
  Or.inl (by decide +kernel)

def cell378 : QuadraticCell :=
  ⟨12, ![0, 5, 5, 7, 10], ![24, 264, 264, 360, 504], 26179939/10^8, 63866603/10^8⟩
theorem cell378_ok : cell378.linearCheck = true ∨ cell378.check = true :=
  Or.inl (by decide +kernel)

def cell379 : QuadraticCell :=
  ⟨12, ![0, 5, 5, 8, 8], ![24, 264, 264, 408, 408], 26179939/10^8, 125250571/10^8⟩
theorem cell379_ok : cell379.linearCheck = true ∨ cell379.check = true :=
  Or.inr (by decide +kernel)

def cell380 : QuadraticCell :=
  ⟨12, ![0, 5, 5, 8, 9], ![24, 264, 264, 408, 456], 26179939/10^8, 115589685/10^8⟩
theorem cell380_ok : cell380.linearCheck = true ∨ cell380.check = true :=
  Or.inr (by decide +kernel)

def cell381 : QuadraticCell :=
  ⟨12, ![0, 5, 5, 8, 10], ![24, 264, 264, 408, 504], 26179939/10^8, 101809654/10^8⟩
theorem cell381_ok : cell381.linearCheck = true ∨ cell381.check = true :=
  Or.inl (by decide +kernel)

def cell382 : QuadraticCell :=
  ⟨12, ![0, 5, 5, 9, 9], ![24, 264, 264, 456, 456], 26179939/10^8, 128036046/10^8⟩
theorem cell382_ok : cell382.linearCheck = true ∨ cell382.check = true :=
  Or.inr (by decide +kernel)

def cell383 : QuadraticCell :=
  ⟨12, ![0, 5, 5, 9, 10], ![24, 264, 264, 456, 504], 26179939/10^8, 134307393/10^8⟩
theorem cell383_ok : cell383.linearCheck = true ∨ cell383.check = true :=
  Or.inr (by decide +kernel)

def cell384 : QuadraticCell :=
  ⟨12, ![0, 5, 6, 6, 9], ![24, 264, 312, 312, 456], 26179939/10^8, 117727890/10^8⟩
theorem cell384_ok : cell384.linearCheck = true ∨ cell384.check = true :=
  Or.inr (by decide +kernel)

def cell385 : QuadraticCell :=
  ⟨12, ![0, 5, 6, 6, 10], ![24, 264, 312, 312, 504], 26179939/10^8, 74196379/10^8⟩
theorem cell385_ok : cell385.linearCheck = true ∨ cell385.check = true :=
  Or.inl (by decide +kernel)

def cell386 : QuadraticCell :=
  ⟨12, ![0, 5, 10, 10, 10], ![24, 264, 504, 504, 504], 26179939/10^8, 350919327/10^8⟩
theorem cell386_ok : cell386.linearCheck = true ∨ cell386.check = true :=
  Or.inr (by decide +kernel)

def cell387 : QuadraticCell :=
  ⟨12, ![0, 6, 10, 10, 10], ![24, 312, 504, 504, 504], 26179939/10^8, 377394233/10^8⟩
theorem cell387_ok : cell387.linearCheck = true ∨ cell387.check = true :=
  Or.inl (by decide +kernel)

def cell388 : QuadraticCell :=
  ⟨12, ![0, 7, 9, 9, 9], ![24, 360, 456, 456, 456], 26179939/10^8, 391643993/10^8⟩
theorem cell388_ok : cell388.linearCheck = true ∨ cell388.check = true :=
  Or.inl (by decide +kernel)

def cell389 : QuadraticCell :=
  ⟨12, ![0, 7, 9, 9, 10], ![24, 360, 456, 456, 504], 26179939/10^8, 396221892/10^8⟩
theorem cell389_ok : cell389.linearCheck = true ∨ cell389.check = true :=
  Or.inl (by decide +kernel)

def cell390 : QuadraticCell :=
  ⟨12, ![0, 7, 9, 10, 10], ![24, 360, 456, 504, 504], 26179939/10^8, 407378868/10^8⟩
theorem cell390_ok : cell390.linearCheck = true ∨ cell390.check = true :=
  Or.inl (by decide +kernel)

def cell391 : QuadraticCell :=
  ⟨12, ![0, 7, 10, 10, 10], ![24, 360, 504, 504, 504], 26179939/10^8, 424596608/10^8⟩
theorem cell391_ok : cell391.linearCheck = true ∨ cell391.check = true :=
  Or.inl (by decide +kernel)

def cell392 : QuadraticCell :=
  ⟨12, ![0, 8, 8, 8, 9], ![24, 408, 408, 408, 456], 26179939/10^8, 388493603/10^8⟩
theorem cell392_ok : cell392.linearCheck = true ∨ cell392.check = true :=
  Or.inl (by decide +kernel)

def cell393 : QuadraticCell :=
  ⟨12, ![0, 8, 8, 8, 10], ![24, 408, 408, 408, 504], 26179939/10^8, 384618655/10^8⟩
theorem cell393_ok : cell393.linearCheck = true ∨ cell393.check = true :=
  Or.inl (by decide +kernel)

def cell394 : QuadraticCell :=
  ⟨12, ![0, 8, 8, 9, 9], ![24, 408, 408, 456, 456], 26179939/10^8, 410609973/10^8⟩
theorem cell394_ok : cell394.linearCheck = true ∨ cell394.check = true :=
  Or.inl (by decide +kernel)

def cell395 : QuadraticCell :=
  ⟨12, ![0, 8, 8, 9, 10], ![24, 408, 408, 456, 504], 26179939/10^8, 412608526/10^8⟩
theorem cell395_ok : cell395.linearCheck = true ∨ cell395.check = true :=
  Or.inl (by decide +kernel)

def cell396 : QuadraticCell :=
  ⟨12, ![0, 8, 8, 10, 10], ![24, 408, 408, 504, 504], 26179939/10^8, 421010719/10^8⟩
theorem cell396_ok : cell396.linearCheck = true ∨ cell396.check = true :=
  Or.inl (by decide +kernel)

def cell397 : QuadraticCell :=
  ⟨12, ![0, 8, 9, 9, 9], ![24, 408, 456, 456, 456], 26179939/10^8, 437758843/10^8⟩
theorem cell397_ok : cell397.linearCheck = true ∨ cell397.check = true :=
  Or.inl (by decide +kernel)

def cell398 : QuadraticCell :=
  ⟨12, ![0, 8, 9, 9, 10], ![24, 408, 456, 456, 504], 26179939/10^8, 444880958/10^8⟩
theorem cell398_ok : cell398.linearCheck = true ∨ cell398.check = true :=
  Or.inl (by decide +kernel)

def cell399 : QuadraticCell :=
  ⟨12, ![0, 8, 9, 10, 10], ![24, 408, 456, 504, 504], 26179939/10^8, 457781949/10^8⟩
theorem cell399_ok : cell399.linearCheck = true ∨ cell399.check = true :=
  Or.inl (by decide +kernel)

def cell400 : QuadraticCell :=
  ⟨12, ![0, 8, 10, 10, 10], ![24, 408, 504, 504, 504], 26179939/10^8, 475992166/10^8⟩
theorem cell400_ok : cell400.linearCheck = true ∨ cell400.check = true :=
  Or.inl (by decide +kernel)

def cell401 : QuadraticCell :=
  ⟨12, ![0, 9, 9, 9, 9], ![24, 456, 456, 456, 456], 26179939/10^8, 469067205/10^8⟩
theorem cell401_ok : cell401.linearCheck = true ∨ cell401.check = true :=
  Or.inl (by decide +kernel)

def cell402 : QuadraticCell :=
  ⟨12, ![0, 9, 9, 9, 10], ![24, 456, 456, 456, 504], 26179939/10^8, 480573950/10^8⟩
theorem cell402_ok : cell402.linearCheck = true ∨ cell402.check = true :=
  Or.inl (by decide +kernel)

def cell403 : QuadraticCell :=
  ⟨12, ![0, 9, 9, 10, 10], ![24, 456, 456, 504, 504], 26179939/10^8, 497229910/10^8⟩
theorem cell403_ok : cell403.linearCheck = true ∨ cell403.check = true :=
  Or.inl (by decide +kernel)

def cell404 : QuadraticCell :=
  ⟨12, ![0, 9, 10, 10, 10], ![24, 456, 504, 504, 504], 26179939/10^8, 518539130/10^8⟩
theorem cell404_ok : cell404.linearCheck = true ∨ cell404.check = true :=
  Or.inl (by decide +kernel)

def cell405 : QuadraticCell :=
  ⟨12, ![1, 1, 1, 1, 4], ![72, 72, 72, 72, 216], 26179939/10^8, 471621041/10^8⟩
theorem cell405_ok : cell405.linearCheck = true ∨ cell405.check = true :=
  Or.inl (by decide +kernel)

def cell406 : QuadraticCell :=
  ⟨12, ![1, 1, 1, 1, 5], ![72, 72, 72, 72, 264], 26179939/10^8, 421010719/10^8⟩
theorem cell406_ok : cell406.linearCheck = true ∨ cell406.check = true :=
  Or.inl (by decide +kernel)

def cell407 : QuadraticCell :=
  ⟨12, ![1, 1, 1, 1, 6], ![72, 72, 72, 72, 312], 26179939/10^8, 384666080/10^8⟩
theorem cell407_ok : cell407.linearCheck = true ∨ cell407.check = true :=
  Or.inl (by decide +kernel)

def cell408 : QuadraticCell :=
  ⟨12, ![1, 1, 1, 1, 7], ![72, 72, 72, 72, 360], 26179939/10^8, 377394233/10^8⟩
theorem cell408_ok : cell408.linearCheck = true ∨ cell408.check = true :=
  Or.inl (by decide +kernel)

def cell409 : QuadraticCell :=
  ⟨12, ![1, 1, 1, 1, 8], ![72, 72, 72, 72, 408], 26179939/10^8, 402629021/10^8⟩
theorem cell409_ok : cell409.linearCheck = true ∨ cell409.check = true :=
  Or.inl (by decide +kernel)

def cell410 : QuadraticCell :=
  ⟨12, ![1, 1, 1, 1, 9], ![72, 72, 72, 72, 456], 26179939/10^8, 449160243/10^8⟩
theorem cell410_ok : cell410.linearCheck = true ∨ cell410.check = true :=
  Or.inl (by decide +kernel)

def cell411 : QuadraticCell :=
  ⟨12, ![1, 1, 1, 2, 2], ![72, 72, 72, 120, 120], 26179939/10^8, 544703790/10^8⟩
theorem cell411_ok : cell411.linearCheck = true ∨ cell411.check = true :=
  Or.inl (by decide +kernel)

def cell412 : QuadraticCell :=
  ⟨12, ![1, 1, 1, 2, 3], ![72, 72, 72, 120, 168], 26179939/10^8, 511574471/10^8⟩
theorem cell412_ok : cell412.linearCheck = true ∨ cell412.check = true :=
  Or.inl (by decide +kernel)

def cell413 : QuadraticCell :=
  ⟨12, ![1, 1, 1, 2, 4], ![72, 72, 72, 120, 216], 26179939/10^8, 464135947/10^8⟩
theorem cell413_ok : cell413.linearCheck = true ∨ cell413.check = true :=
  Or.inl (by decide +kernel)

def cell414 : QuadraticCell :=
  ⟨12, ![1, 1, 1, 2, 5], ![72, 72, 72, 120, 264], 26179939/10^8, 412608526/10^8⟩
theorem cell414_ok : cell414.linearCheck = true ∨ cell414.check = true :=
  Or.inl (by decide +kernel)

def cell415 : QuadraticCell :=
  ⟨12, ![1, 1, 1, 2, 6], ![72, 72, 72, 120, 312], 26179939/10^8, 371865932/10^8⟩
theorem cell415_ok : cell415.linearCheck = true ∨ cell415.check = true :=
  Or.inr (by decide +kernel)

def cell416 : QuadraticCell :=
  ⟨12, ![1, 1, 1, 2, 7], ![72, 72, 72, 120, 360], 26179939/10^8, 357912935/10^8⟩
theorem cell416_ok : cell416.linearCheck = true ∨ cell416.check = true :=
  Or.inr (by decide +kernel)

def cell417 : QuadraticCell :=
  ⟨12, ![1, 1, 1, 2, 8], ![72, 72, 72, 120, 408], 26179939/10^8, 377394233/10^8⟩
theorem cell417_ok : cell417.linearCheck = true ∨ cell417.check = true :=
  Or.inl (by decide +kernel)

def cell418 : QuadraticCell :=
  ⟨12, ![1, 1, 1, 2, 9], ![72, 72, 72, 120, 456], 26179939/10^8, 421212756/10^8⟩
theorem cell418_ok : cell418.linearCheck = true ∨ cell418.check = true :=
  Or.inl (by decide +kernel)

def cell419 : QuadraticCell :=
  ⟨12, ![1, 1, 1, 2, 10], ![72, 72, 72, 120, 504], 26179939/10^8, 472976160/10^8⟩
theorem cell419_ok : cell419.linearCheck = true ∨ cell419.check = true :=
  Or.inl (by decide +kernel)

def cell420 : QuadraticCell :=
  ⟨12, ![1, 1, 1, 3, 3], ![72, 72, 72, 168, 168], 26179939/10^8, 481740226/10^8⟩
theorem cell420_ok : cell420.linearCheck = true ∨ cell420.check = true :=
  Or.inl (by decide +kernel)

def cell421 : QuadraticCell :=
  ⟨12, ![1, 1, 1, 3, 4], ![72, 72, 72, 168, 216], 26179939/10^8, 436381024/10^8⟩
theorem cell421_ok : cell421.linearCheck = true ∨ cell421.check = true :=
  Or.inl (by decide +kernel)

def cell422 : QuadraticCell :=
  ⟨12, ![1, 1, 1, 3, 5], ![72, 72, 72, 168, 264], 26179939/10^8, 384618655/10^8⟩
theorem cell422_ok : cell422.linearCheck = true ∨ cell422.check = true :=
  Or.inl (by decide +kernel)

def cell423 : QuadraticCell :=
  ⟨12, ![1, 1, 1, 3, 9], ![72, 72, 72, 168, 456], 26179939/10^8, 377394233/10^8⟩
theorem cell423_ok : cell423.linearCheck = true ∨ cell423.check = true :=
  Or.inl (by decide +kernel)

def cell424 : QuadraticCell :=
  ⟨12, ![1, 1, 1, 3, 10], ![72, 72, 72, 168, 504], 26179939/10^8, 429035725/10^8⟩
theorem cell424_ok : cell424.linearCheck = true ∨ cell424.check = true :=
  Or.inl (by decide +kernel)

def cell425 : QuadraticCell :=
  ⟨12, ![1, 1, 1, 4, 4], ![72, 72, 72, 216, 216], 26179939/10^8, 392609393/10^8⟩
theorem cell425_ok : cell425.linearCheck = true ∨ cell425.check = true :=
  Or.inl (by decide +kernel)

def cell426 : QuadraticCell :=
  ⟨12, ![1, 1, 1, 4, 10], ![72, 72, 72, 216, 504], 26179939/10^8, 377394233/10^8⟩
theorem cell426_ok : cell426.linearCheck = true ∨ cell426.check = true :=
  Or.inl (by decide +kernel)

def cell427 : QuadraticCell :=
  ⟨12, ![1, 1, 1, 9, 10], ![72, 72, 72, 456, 504], 26179939/10^8, 411175670/10^8⟩
theorem cell427_ok : cell427.linearCheck = true ∨ cell427.check = true :=
  Or.inl (by decide +kernel)

def cell428 : QuadraticCell :=
  ⟨12, ![1, 1, 2, 2, 2], ![72, 72, 120, 120, 120], 26179939/10^8, 536410724/10^8⟩
theorem cell428_ok : cell428.linearCheck = true ∨ cell428.check = true :=
  Or.inl (by decide +kernel)

def cell429 : QuadraticCell :=
  ⟨12, ![1, 1, 2, 2, 3], ![72, 72, 120, 120, 168], 26179939/10^8, 507329973/10^8⟩
theorem cell429_ok : cell429.linearCheck = true ∨ cell429.check = true :=
  Or.inl (by decide +kernel)

def cell430 : QuadraticCell :=
  ⟨12, ![1, 1, 2, 2, 4], ![72, 72, 120, 120, 216], 26179939/10^8, 462360174/10^8⟩
theorem cell430_ok : cell430.linearCheck = true ∨ cell430.check = true :=
  Or.inl (by decide +kernel)

def cell431 : QuadraticCell :=
  ⟨12, ![1, 1, 2, 2, 5], ![72, 72, 120, 120, 264], 26179939/10^8, 410609973/10^8⟩
theorem cell431_ok : cell431.linearCheck = true ∨ cell431.check = true :=
  Or.inl (by decide +kernel)

def cell432 : QuadraticCell :=
  ⟨12, ![1, 1, 2, 2, 6], ![72, 72, 120, 120, 312], 26179939/10^8, 366004827/10^8⟩
theorem cell432_ok : cell432.linearCheck = true ∨ cell432.check = true :=
  Or.inr (by decide +kernel)

def cell433 : QuadraticCell :=
  ⟨12, ![1, 1, 2, 2, 7], ![72, 72, 120, 120, 360], 26179939/10^8, 345160708/10^8⟩
theorem cell433_ok : cell433.linearCheck = true ∨ cell433.check = true :=
  Or.inr (by decide +kernel)

def cell434 : QuadraticCell :=
  ⟨12, ![1, 1, 2, 2, 8], ![72, 72, 120, 120, 408], 26179939/10^8, 357912935/10^8⟩
theorem cell434_ok : cell434.linearCheck = true ∨ cell434.check = true :=
  Or.inr (by decide +kernel)

def cell435 : QuadraticCell :=
  ⟨12, ![1, 1, 2, 2, 9], ![72, 72, 120, 120, 456], 26179939/10^8, 398063351/10^8⟩
theorem cell435_ok : cell435.linearCheck = true ∨ cell435.check = true :=
  Or.inl (by decide +kernel)

def cell436 : QuadraticCell :=
  ⟨12, ![1, 1, 2, 2, 10], ![72, 72, 120, 120, 504], 26179939/10^8, 449512182/10^8⟩
theorem cell436_ok : cell436.linearCheck = true ∨ cell436.check = true :=
  Or.inl (by decide +kernel)

def cell437 : QuadraticCell :=
  ⟨12, ![1, 1, 2, 3, 3], ![72, 72, 120, 168, 168], 26179939/10^8, 482068381/10^8⟩
theorem cell437_ok : cell437.linearCheck = true ∨ cell437.check = true :=
  Or.inl (by decide +kernel)

def cell438 : QuadraticCell :=
  ⟨12, ![1, 1, 2, 3, 4], ![72, 72, 120, 168, 216], 26179939/10^8, 439800146/10^8⟩
theorem cell438_ok : cell438.linearCheck = true ∨ cell438.check = true :=
  Or.inl (by decide +kernel)

def cell439 : QuadraticCell :=
  ⟨12, ![1, 1, 2, 3, 5], ![72, 72, 120, 168, 264], 26179939/10^8, 388493603/10^8⟩
theorem cell439_ok : cell439.linearCheck = true ∨ cell439.check = true :=
  Or.inl (by decide +kernel)

def cell440 : QuadraticCell :=
  ⟨12, ![1, 1, 2, 3, 10], ![72, 72, 120, 168, 504], 26179939/10^8, 408738821/10^8⟩
theorem cell440_ok : cell440.linearCheck = true ∨ cell440.check = true :=
  Or.inl (by decide +kernel)

def cell441 : QuadraticCell :=
  ⟨12, ![1, 1, 2, 4, 4], ![72, 72, 120, 216, 216], 26179939/10^8, 399771682/10^8⟩
theorem cell441_ok : cell441.linearCheck = true ∨ cell441.check = true :=
  Or.inl (by decide +kernel)

def cell442 : QuadraticCell :=
  ⟨12, ![1, 1, 2, 7, 7], ![72, 72, 120, 360, 360], 26179939/10^8, 158670669/10^8⟩
theorem cell442_ok : cell442.linearCheck = true ∨ cell442.check = true :=
  Or.inr (by decide +kernel)

def cell443 : QuadraticCell :=
  ⟨12, ![1, 1, 2, 10, 10], ![72, 72, 120, 504, 504], 26179939/10^8, 419983262/10^8⟩
theorem cell443_ok : cell443.linearCheck = true ∨ cell443.check = true :=
  Or.inl (by decide +kernel)

def cell444 : QuadraticCell :=
  ⟨12, ![1, 1, 3, 3, 3], ![72, 72, 168, 168, 168], 26179939/10^8, 461253866/10^8⟩
theorem cell444_ok : cell444.linearCheck = true ∨ cell444.check = true :=
  Or.inl (by decide +kernel)

def cell445 : QuadraticCell :=
  ⟨12, ![1, 1, 3, 3, 4], ![72, 72, 168, 168, 216], 26179939/10^8, 422410216/10^8⟩
theorem cell445_ok : cell445.linearCheck = true ∨ cell445.check = true :=
  Or.inl (by decide +kernel)

def cell446 : QuadraticCell :=
  ⟨12, ![1, 1, 3, 4, 4], ![72, 72, 168, 216, 216], 26179939/10^8, 386606564/10^8⟩
theorem cell446_ok : cell446.linearCheck = true ∨ cell446.check = true :=
  Or.inl (by decide +kernel)

def cell447 : QuadraticCell :=
  ⟨12, ![1, 1, 3, 6, 8], ![72, 72, 168, 312, 408], 26179939/10^8, 148359200/10^8⟩
theorem cell447_ok : cell447.linearCheck = true ∨ cell447.check = true :=
  Or.inr (by decide +kernel)

def cell448 : QuadraticCell :=
  ⟨12, ![1, 1, 3, 7, 7], ![72, 72, 168, 360, 360], 26179939/10^8, 121752286/10^8⟩
theorem cell448_ok : cell448.linearCheck = true ∨ cell448.check = true :=
  Or.inr (by decide +kernel)

def cell449 : QuadraticCell :=
  ⟨12, ![1, 1, 3, 7, 8], ![72, 72, 168, 360, 408], 26179939/10^8, 138377590/10^8⟩
theorem cell449_ok : cell449.linearCheck = true ∨ cell449.check = true :=
  Or.inr (by decide +kernel)

def cell450 : QuadraticCell :=
  ⟨12, ![1, 1, 4, 6, 7], ![72, 72, 216, 312, 360], 26179939/10^8, 115589685/10^8⟩
theorem cell450_ok : cell450.linearCheck = true ∨ cell450.check = true :=
  Or.inr (by decide +kernel)

def cell451 : QuadraticCell :=
  ⟨12, ![1, 1, 4, 6, 8], ![72, 72, 216, 312, 408], 26179939/10^8, 101809654/10^8⟩
theorem cell451_ok : cell451.linearCheck = true ∨ cell451.check = true :=
  Or.inl (by decide +kernel)

def cell452 : QuadraticCell :=
  ⟨12, ![1, 1, 4, 6, 9], ![72, 72, 216, 312, 456], 26179939/10^8, 134307393/10^8⟩
theorem cell452_ok : cell452.linearCheck = true ∨ cell452.check = true :=
  Or.inr (by decide +kernel)

def cell453 : QuadraticCell :=
  ⟨12, ![1, 1, 4, 7, 7], ![72, 72, 216, 360, 360], 26179939/10^8, 76536687/10^8⟩
theorem cell453_ok : cell453.linearCheck = true ∨ cell453.check = true :=
  Or.inl (by decide +kernel)

def cell454 : QuadraticCell :=
  ⟨12, ![1, 1, 4, 7, 8], ![72, 72, 216, 360, 408], 26179939/10^8, 86620500/10^8⟩
theorem cell454_ok : cell454.linearCheck = true ∨ cell454.check = true :=
  Or.inl (by decide +kernel)

def cell455 : QuadraticCell :=
  ⟨12, ![1, 1, 4, 8, 8], ![72, 72, 216, 408, 408], 26179939/10^8, 120446425/10^8⟩
theorem cell455_ok : cell455.linearCheck = true ∨ cell455.check = true :=
  Or.inr (by decide +kernel)

def cell456 : QuadraticCell :=
  ⟨12, ![1, 1, 5, 5, 8], ![72, 72, 264, 264, 408], 26179939/10^8, 99145556/10^8⟩
theorem cell456_ok : cell456.linearCheck = true ∨ cell456.check = true :=
  Or.inl (by decide +kernel)

def cell457 : QuadraticCell :=
  ⟨12, ![1, 1, 5, 5, 9], ![72, 72, 264, 264, 456], 26179939/10^8, 121752286/10^8⟩
theorem cell457_ok : cell457.linearCheck = true ∨ cell457.check = true :=
  Or.inr (by decide +kernel)

def cell458 : QuadraticCell :=
  ⟨12, ![1, 1, 5, 6, 7], ![72, 72, 264, 312, 360], 26179939/10^8, 74196379/10^8⟩
theorem cell458_ok : cell458.linearCheck = true ∨ cell458.check = true :=
  Or.inl (by decide +kernel)

def cell459 : QuadraticCell :=
  ⟨12, ![1, 1, 5, 6, 8], ![72, 72, 264, 312, 408], 26179939/10^8, 50093243/10^8⟩
theorem cell459_ok : cell459.linearCheck = true ∨ cell459.check = true :=
  Or.inl (by decide +kernel)

def cell460 : QuadraticCell :=
  ⟨12, ![1, 1, 5, 6, 9], ![72, 72, 264, 312, 456], 26179939/10^8, 86620500/10^8⟩
theorem cell460_ok : cell460.linearCheck = true ∨ cell460.check = true :=
  Or.inl (by decide +kernel)

def cell461 : QuadraticCell :=
  ⟨12, ![1, 1, 5, 6, 10], ![72, 72, 264, 312, 504], 26179939/10^8, 138377590/10^8⟩
theorem cell461_ok : cell461.linearCheck = true ∨ cell461.check = true :=
  Or.inr (by decide +kernel)

def cell462 : QuadraticCell :=
  ⟨12, ![1, 1, 5, 7, 7], ![72, 72, 264, 360, 360], 26179939/10^8, 26105239/10^8⟩
theorem cell462_ok : cell462.linearCheck = true ∨ cell462.check = true :=
  Or.inl (by decide +kernel)

def cell463 : QuadraticCell :=
  ⟨12, ![1, 1, 5, 7, 8], ![72, 72, 264, 360, 408], 26179939/10^8, 48236191/10^8⟩
theorem cell463_ok : cell463.linearCheck = true ∨ cell463.check = true :=
  Or.inl (by decide +kernel)

def cell464 : QuadraticCell :=
  ⟨12, ![1, 1, 5, 7, 9], ![72, 72, 264, 360, 456], 26179939/10^8, 100000001/10^8⟩
theorem cell464_ok : cell464.linearCheck = true ∨ cell464.check = true :=
  Or.inl (by decide +kernel)

def cell465 : QuadraticCell :=
  ⟨12, ![1, 1, 5, 8, 8], ![72, 72, 264, 408, 408], 26179939/10^8, 96596897/10^8⟩
theorem cell465_ok : cell465.linearCheck = true ∨ cell465.check = true :=
  Or.inl (by decide +kernel)

def cell466 : QuadraticCell :=
  ⟨12, ![1, 1, 6, 6, 6], ![72, 72, 312, 312, 312], 26179939/10^8, 80035450/10^8⟩
theorem cell466_ok : cell466.linearCheck = true ∨ cell466.check = true :=
  Or.inl (by decide +kernel)

def cell467 : QuadraticCell :=
  ⟨12, ![1, 1, 6, 6, 7], ![72, 72, 312, 312, 360], 26179939/10^8, 29395347/10^8⟩
theorem cell467_ok : cell467.linearCheck = true ∨ cell467.check = true :=
  Or.inl (by decide +kernel)

def cell468 : QuadraticCell :=
  ⟨12, ![1, 1, 6, 6, 8], ![72, 72, 312, 312, 408], 26179939/10^8, 23405316/10^8⟩
theorem cell468_ok : cell468.linearCheck = true ∨ cell468.check = true :=
  Or.inl (by decide +kernel)

def cell469 : QuadraticCell :=
  ⟨12, ![1, 1, 6, 6, 9], ![72, 72, 312, 312, 456], 26179939/10^8, 74441835/10^8⟩
theorem cell469_ok : cell469.linearCheck = true ∨ cell469.check = true :=
  Or.inl (by decide +kernel)

def cell470 : QuadraticCell :=
  ⟨12, ![1, 1, 6, 6, 10], ![72, 72, 312, 312, 504], 26179939/10^8, 120446425/10^8⟩
theorem cell470_ok : cell470.linearCheck = true ∨ cell470.check = true :=
  Or.inr (by decide +kernel)

def cell471 : QuadraticCell :=
  ⟨12, ![1, 1, 6, 7, 7], ![72, 72, 312, 360, 360], 26179939/10^8, 26105239/10^8⟩
theorem cell471_ok : cell471.linearCheck = true ∨ cell471.check = true :=
  Or.inl (by decide +kernel)

def cell472 : QuadraticCell :=
  ⟨12, ![1, 1, 6, 7, 8], ![72, 72, 312, 360, 408], 26179939/10^8, 70754661/10^8⟩
theorem cell472_ok : cell472.linearCheck = true ∨ cell472.check = true :=
  Or.inl (by decide +kernel)

def cell473 : QuadraticCell :=
  ⟨12, ![1, 1, 6, 7, 9], ![72, 72, 312, 360, 456], 26179939/10^8, 112603251/10^8⟩
theorem cell473_ok : cell473.linearCheck = true ∨ cell473.check = true :=
  Or.inl (by decide +kernel)

def cell474 : QuadraticCell :=
  ⟨12, ![1, 1, 7, 7, 7], ![72, 72, 360, 360, 360], 26179939/10^8, 76536687/10^8⟩
theorem cell474_ok : cell474.linearCheck = true ∨ cell474.check = true :=
  Or.inl (by decide +kernel)

def cell475 : QuadraticCell :=
  ⟨12, ![1, 1, 9, 9, 10], ![72, 72, 456, 456, 504], 26179939/10^8, 383953364/10^8⟩
theorem cell475_ok : cell475.linearCheck = true ∨ cell475.check = true :=
  Or.inl (by decide +kernel)

def cell476 : QuadraticCell :=
  ⟨12, ![1, 2, 2, 2, 2], ![72, 120, 120, 120, 120], 26179939/10^8, 533038173/10^8⟩
theorem cell476_ok : cell476.linearCheck = true ∨ cell476.check = true :=
  Or.inl (by decide +kernel)

def cell477 : QuadraticCell :=
  ⟨12, ![1, 2, 2, 2, 3], ![72, 120, 120, 120, 168], 26179939/10^8, 508348255/10^8⟩
theorem cell477_ok : cell477.linearCheck = true ∨ cell477.check = true :=
  Or.inl (by decide +kernel)

def cell478 : QuadraticCell :=
  ⟨12, ![1, 2, 2, 2, 4], ![72, 120, 120, 120, 216], 26179939/10^8, 466358948/10^8⟩
theorem cell478_ok : cell478.linearCheck = true ∨ cell478.check = true :=
  Or.inl (by decide +kernel)

def cell479 : QuadraticCell :=
  ⟨12, ![1, 2, 2, 2, 5], ![72, 120, 120, 120, 264], 26179939/10^8, 415107562/10^8⟩
theorem cell479_ok : cell479.linearCheck = true ∨ cell479.check = true :=
  Or.inl (by decide +kernel)

def cell480 : QuadraticCell :=
  ⟨12, ![1, 2, 2, 2, 6], ![72, 120, 120, 120, 312], 26179939/10^8, 367414996/10^8⟩
theorem cell480_ok : cell480.linearCheck = true ∨ cell480.check = true :=
  Or.inr (by decide +kernel)

def cell481 : QuadraticCell :=
  ⟨12, ![1, 2, 2, 2, 7], ![72, 120, 120, 120, 360], 26179939/10^8, 339895784/10^8⟩
theorem cell481_ok : cell481.linearCheck = true ∨ cell481.check = true :=
  Or.inr (by decide +kernel)

def cell482 : QuadraticCell :=
  ⟨12, ![1, 2, 2, 2, 9], ![72, 120, 120, 120, 456], 26179939/10^8, 380588572/10^8⟩
theorem cell482_ok : cell482.linearCheck = true ∨ cell482.check = true :=
  Or.inl (by decide +kernel)

def cell483 : QuadraticCell :=
  ⟨12, ![1, 2, 2, 2, 10], ![72, 120, 120, 120, 504], 26179939/10^8, 431016171/10^8⟩
theorem cell483_ok : cell483.linearCheck = true ∨ cell483.check = true :=
  Or.inl (by decide +kernel)

def cell484 : QuadraticCell :=
  ⟨12, ![1, 2, 2, 3, 3], ![72, 120, 120, 168, 168], 26179939/10^8, 487919241/10^8⟩
theorem cell484_ok : cell484.linearCheck = true ∨ cell484.check = true :=
  Or.inl (by decide +kernel)

def cell485 : QuadraticCell :=
  ⟨12, ![1, 2, 2, 3, 4], ![72, 120, 120, 168, 216], 26179939/10^8, 449198088/10^8⟩
theorem cell485_ok : cell485.linearCheck = true ∨ cell485.check = true :=
  Or.inl (by decide +kernel)

def cell486 : QuadraticCell :=
  ⟨12, ![1, 2, 2, 3, 5], ![72, 120, 120, 168, 264], 26179939/10^8, 399101533/10^8⟩
theorem cell486_ok : cell486.linearCheck = true ∨ cell486.check = true :=
  Or.inl (by decide +kernel)

def cell487 : QuadraticCell :=
  ⟨12, ![1, 2, 2, 3, 10], ![72, 120, 120, 168, 504], 26179939/10^8, 394236195/10^8⟩
theorem cell487_ok : cell487.linearCheck = true ∨ cell487.check = true :=
  Or.inl (by decide +kernel)

def cell488 : QuadraticCell :=
  ⟨12, ![1, 2, 2, 4, 4], ![72, 120, 120, 216, 216], 26179939/10^8, 413342041/10^8⟩
theorem cell488_ok : cell488.linearCheck = true ∨ cell488.check = true :=
  Or.inl (by decide +kernel)

def cell489 : QuadraticCell :=
  ⟨12, ![1, 2, 2, 7, 7], ![72, 120, 120, 360, 360], 26179939/10^8, 146865961/10^8⟩
theorem cell489_ok : cell489.linearCheck = true ∨ cell489.check = true :=
  Or.inr (by decide +kernel)

def cell490 : QuadraticCell :=
  ⟨12, ![1, 2, 3, 3, 3], ![72, 120, 168, 168, 168], 26179939/10^8, 472304359/10^8⟩
theorem cell490_ok : cell490.linearCheck = true ∨ cell490.check = true :=
  Or.inl (by decide +kernel)

def cell491 : QuadraticCell :=
  ⟨12, ![1, 2, 3, 3, 4], ![72, 120, 168, 168, 216], 26179939/10^8, 437522754/10^8⟩
theorem cell491_ok : cell491.linearCheck = true ∨ cell491.check = true :=
  Or.inl (by decide +kernel)

def cell492 : QuadraticCell :=
  ⟨12, ![1, 2, 3, 3, 5], ![72, 120, 168, 168, 264], 26179939/10^8, 389369701/10^8⟩
theorem cell492_ok : cell492.linearCheck = true ∨ cell492.check = true :=
  Or.inl (by decide +kernel)

def cell493 : QuadraticCell :=
  ⟨12, ![1, 2, 3, 4, 4], ![72, 120, 168, 216, 216], 26179939/10^8, 406374086/10^8⟩
theorem cell493_ok : cell493.linearCheck = true ∨ cell493.check = true :=
  Or.inl (by decide +kernel)

def cell494 : QuadraticCell :=
  ⟨12, ![1, 2, 3, 6, 8], ![72, 120, 168, 312, 408], 26179939/10^8, 149421317/10^8⟩
theorem cell494_ok : cell494.linearCheck = true ∨ cell494.check = true :=
  Or.inr (by decide +kernel)

def cell495 : QuadraticCell :=
  ⟨12, ![1, 2, 3, 7, 7], ![72, 120, 168, 360, 360], 26179939/10^8, 125928014/10^8⟩
theorem cell495_ok : cell495.linearCheck = true ∨ cell495.check = true :=
  Or.inr (by decide +kernel)

def cell496 : QuadraticCell :=
  ⟨12, ![1, 2, 3, 7, 8], ![72, 120, 168, 360, 408], 26179939/10^8, 121752286/10^8⟩
theorem cell496_ok : cell496.linearCheck = true ∨ cell496.check = true :=
  Or.inr (by decide +kernel)

def cell497 : QuadraticCell :=
  ⟨12, ![1, 2, 4, 4, 4], ![72, 120, 216, 216, 216], 26179939/10^8, 379753365/10^8⟩
theorem cell497_ok : cell497.linearCheck = true ∨ cell497.check = true :=
  Or.inl (by decide +kernel)

def cell498 : QuadraticCell :=
  ⟨12, ![1, 2, 4, 6, 8], ![72, 120, 216, 312, 408], 26179939/10^8, 115589685/10^8⟩
theorem cell498_ok : cell498.linearCheck = true ∨ cell498.check = true :=
  Or.inr (by decide +kernel)

def cell499 : QuadraticCell :=
  ⟨12, ![1, 2, 4, 6, 9], ![72, 120, 216, 312, 456], 26179939/10^8, 128036046/10^8⟩
theorem cell499_ok : cell499.linearCheck = true ∨ cell499.check = true :=
  Or.inr (by decide +kernel)

def cell500 : QuadraticCell :=
  ⟨12, ![1, 2, 4, 7, 7], ![72, 120, 216, 360, 360], 26179939/10^8, 97834563/10^8⟩
theorem cell500_ok : cell500.linearCheck = true ∨ cell500.check = true :=
  Or.inl (by decide +kernel)

def cell501 : QuadraticCell :=
  ⟨12, ![1, 2, 4, 7, 8], ![72, 120, 216, 360, 408], 26179939/10^8, 76536687/10^8⟩
theorem cell501_ok : cell501.linearCheck = true ∨ cell501.check = true :=
  Or.inl (by decide +kernel)

def cell502 : QuadraticCell :=
  ⟨12, ![1, 2, 4, 7, 9], ![72, 120, 216, 360, 456], 26179939/10^8, 107562123/10^8⟩
theorem cell502_ok : cell502.linearCheck = true ∨ cell502.check = true :=
  Or.inl (by decide +kernel)

def cell503 : QuadraticCell :=
  ⟨12, ![1, 2, 4, 8, 8], ![72, 120, 216, 408, 408], 26179939/10^8, 86620500/10^8⟩
theorem cell503_ok : cell503.linearCheck = true ∨ cell503.check = true :=
  Or.inl (by decide +kernel)

def cell504 : QuadraticCell :=
  ⟨12, ![1, 2, 5, 5, 8], ![72, 120, 264, 264, 408], 26179939/10^8, 124519488/10^8⟩
theorem cell504_ok : cell504.linearCheck = true ∨ cell504.check = true :=
  Or.inr (by decide +kernel)

def cell505 : QuadraticCell :=
  ⟨12, ![1, 2, 5, 5, 9], ![72, 120, 264, 264, 456], 26179939/10^8, 125928014/10^8⟩
theorem cell505_ok : cell505.linearCheck = true ∨ cell505.check = true :=
  Or.inr (by decide +kernel)

def cell506 : QuadraticCell :=
  ⟨12, ![1, 2, 5, 6, 8], ![72, 120, 264, 312, 408], 26179939/10^8, 74196379/10^8⟩
theorem cell506_ok : cell506.linearCheck = true ∨ cell506.check = true :=
  Or.inl (by decide +kernel)

def cell507 : QuadraticCell :=
  ⟨12, ![1, 2, 5, 6, 9], ![72, 120, 264, 312, 456], 26179939/10^8, 76536687/10^8⟩
theorem cell507_ok : cell507.linearCheck = true ∨ cell507.check = true :=
  Or.inl (by decide +kernel)

def cell508 : QuadraticCell :=
  ⟨12, ![1, 2, 5, 6, 10], ![72, 120, 264, 312, 504], 26179939/10^8, 121752286/10^8⟩
theorem cell508_ok : cell508.linearCheck = true ∨ cell508.check = true :=
  Or.inr (by decide +kernel)

def cell509 : QuadraticCell :=
  ⟨12, ![1, 2, 5, 7, 7], ![72, 120, 264, 360, 360], 26179939/10^8, 66296462/10^8⟩
theorem cell509_ok : cell509.linearCheck = true ∨ cell509.check = true :=
  Or.inl (by decide +kernel)

def cell510 : QuadraticCell :=
  ⟨12, ![1, 2, 5, 7, 8], ![72, 120, 264, 360, 408], 26179939/10^8, 26105239/10^8⟩
theorem cell510_ok : cell510.linearCheck = true ∨ cell510.check = true :=
  Or.inl (by decide +kernel)

def cell511 : QuadraticCell :=
  ⟨12, ![1, 2, 5, 7, 9], ![72, 120, 264, 360, 456], 26179939/10^8, 60940441/10^8⟩
theorem cell511_ok : cell511.linearCheck = true ∨ cell511.check = true :=
  Or.inl (by decide +kernel)

def cell512 : QuadraticCell :=
  ⟨12, ![1, 2, 5, 7, 10], ![72, 120, 264, 360, 504], 26179939/10^8, 112603251/10^8⟩
theorem cell512_ok : cell512.linearCheck = true ∨ cell512.check = true :=
  Or.inl (by decide +kernel)

def cell513 : QuadraticCell :=
  ⟨12, ![1, 2, 5, 8, 8], ![72, 120, 264, 408, 408], 26179939/10^8, 48236191/10^8⟩
theorem cell513_ok : cell513.linearCheck = true ∨ cell513.check = true :=
  Or.inl (by decide +kernel)

def cell514 : QuadraticCell :=
  ⟨12, ![1, 2, 5, 8, 9], ![72, 120, 264, 408, 456], 26179939/10^8, 100000001/10^8⟩
theorem cell514_ok : cell514.linearCheck = true ∨ cell514.check = true :=
  Or.inl (by decide +kernel)

def cell515 : QuadraticCell :=
  ⟨12, ![1, 2, 6, 6, 7], ![72, 120, 312, 312, 360], 26179939/10^8, 80866235/10^8⟩
theorem cell515_ok : cell515.linearCheck = true ∨ cell515.check = true :=
  Or.inl (by decide +kernel)

def cell516 : QuadraticCell :=
  ⟨12, ![1, 2, 6, 6, 8], ![72, 120, 312, 312, 408], 26179939/10^8, 29395347/10^8⟩
theorem cell516_ok : cell516.linearCheck = true ∨ cell516.check = true :=
  Or.inl (by decide +kernel)

def cell517 : QuadraticCell :=
  ⟨12, ![1, 2, 6, 6, 9], ![72, 120, 312, 312, 456], 26179939/10^8, 34883352/10^8⟩
theorem cell517_ok : cell517.linearCheck = true ∨ cell517.check = true :=
  Or.inl (by decide +kernel)

def cell518 : QuadraticCell :=
  ⟨12, ![1, 2, 6, 6, 10], ![72, 120, 312, 312, 504], 26179939/10^8, 86620500/10^8⟩
theorem cell518_ok : cell518.linearCheck = true ∨ cell518.check = true :=
  Or.inl (by decide +kernel)

def cell519 : QuadraticCell :=
  ⟨12, ![1, 2, 6, 7, 7], ![72, 120, 312, 360, 360], 26179939/10^8, 41421357/10^8⟩
theorem cell519_ok : cell519.linearCheck = true ∨ cell519.check = true :=
  Or.inl (by decide +kernel)

def cell520 : QuadraticCell :=
  ⟨12, ![1, 2, 6, 7, 8], ![72, 120, 312, 360, 408], 26179939/10^8, 26105239/10^8⟩
theorem cell520_ok : cell520.linearCheck = true ∨ cell520.check = true :=
  Or.inl (by decide +kernel)

def cell521 : QuadraticCell :=
  ⟨12, ![1, 2, 6, 7, 9], ![72, 120, 312, 360, 456], 26179939/10^8, 60940441/10^8⟩
theorem cell521_ok : cell521.linearCheck = true ∨ cell521.check = true :=
  Or.inl (by decide +kernel)

def cell522 : QuadraticCell :=
  ⟨12, ![1, 2, 6, 7, 10], ![72, 120, 312, 360, 504], 26179939/10^8, 100000001/10^8⟩
theorem cell522_ok : cell522.linearCheck = true ∨ cell522.check = true :=
  Or.inl (by decide +kernel)

def cell523 : QuadraticCell :=
  ⟨12, ![1, 2, 6, 8, 8], ![72, 120, 312, 408, 408], 26179939/10^8, 70754661/10^8⟩
theorem cell523_ok : cell523.linearCheck = true ∨ cell523.check = true :=
  Or.inl (by decide +kernel)

def cell524 : QuadraticCell :=
  ⟨12, ![1, 2, 6, 8, 9], ![72, 120, 312, 408, 456], 26179939/10^8, 112603251/10^8⟩
theorem cell524_ok : cell524.linearCheck = true ∨ cell524.check = true :=
  Or.inl (by decide +kernel)

def cell525 : QuadraticCell :=
  ⟨12, ![1, 2, 7, 7, 7], ![72, 120, 360, 360, 360], 26179939/10^8, 47445690/10^8⟩
theorem cell525_ok : cell525.linearCheck = true ∨ cell525.check = true :=
  Or.inl (by decide +kernel)

def cell526 : QuadraticCell :=
  ⟨12, ![1, 2, 7, 7, 8], ![72, 120, 360, 360, 408], 26179939/10^8, 76536687/10^8⟩
theorem cell526_ok : cell526.linearCheck = true ∨ cell526.check = true :=
  Or.inl (by decide +kernel)

def cell527 : QuadraticCell :=
  ⟨12, ![1, 2, 7, 7, 9], ![72, 120, 360, 360, 456], 26179939/10^8, 107562123/10^8⟩
theorem cell527_ok : cell527.linearCheck = true ∨ cell527.check = true :=
  Or.inl (by decide +kernel)

def cell528 : QuadraticCell :=
  ⟨12, ![1, 3, 3, 3, 3], ![72, 168, 168, 168, 168], 26179939/10^8, 461992006/10^8⟩
theorem cell528_ok : cell528.linearCheck = true ∨ cell528.check = true :=
  Or.inl (by decide +kernel)

def cell529 : QuadraticCell :=
  ⟨12, ![1, 3, 3, 3, 4], ![72, 168, 168, 168, 216], 26179939/10^8, 431778164/10^8⟩
theorem cell529_ok : cell529.linearCheck = true ∨ cell529.check = true :=
  Or.inl (by decide +kernel)

def cell530 : QuadraticCell :=
  ⟨12, ![1, 3, 3, 3, 5], ![72, 168, 168, 168, 264], 26179939/10^8, 386386436/10^8⟩
theorem cell530_ok : cell530.linearCheck = true ∨ cell530.check = true :=
  Or.inl (by decide +kernel)

def cell531 : QuadraticCell :=
  ⟨12, ![1, 3, 3, 4, 4], ![72, 168, 168, 216, 216], 26179939/10^8, 405939818/10^8⟩
theorem cell531_ok : cell531.linearCheck = true ∨ cell531.check = true :=
  Or.inl (by decide +kernel)

def cell532 : QuadraticCell :=
  ⟨12, ![1, 3, 3, 7, 7], ![72, 168, 168, 360, 360], 26179939/10^8, 124519488/10^8⟩
theorem cell532_ok : cell532.linearCheck = true ∨ cell532.check = true :=
  Or.inr (by decide +kernel)

def cell533 : QuadraticCell :=
  ⟨12, ![1, 3, 3, 7, 8], ![72, 168, 168, 360, 408], 26179939/10^8, 99145556/10^8⟩
theorem cell533_ok : cell533.linearCheck = true ∨ cell533.check = true :=
  Or.inl (by decide +kernel)

def cell534 : QuadraticCell :=
  ⟨12, ![1, 3, 3, 7, 9], ![72, 168, 168, 360, 456], 26179939/10^8, 121752286/10^8⟩
theorem cell534_ok : cell534.linearCheck = true ∨ cell534.check = true :=
  Or.inr (by decide +kernel)

def cell535 : QuadraticCell :=
  ⟨12, ![1, 3, 3, 8, 8], ![72, 168, 168, 408, 408], 26179939/10^8, 97537497/10^8⟩
theorem cell535_ok : cell535.linearCheck = true ∨ cell535.check = true :=
  Or.inl (by decide +kernel)

def cell536 : QuadraticCell :=
  ⟨12, ![1, 3, 4, 4, 4], ![72, 168, 216, 216, 216], 26179939/10^8, 385358109/10^8⟩
theorem cell536_ok : cell536.linearCheck = true ∨ cell536.check = true :=
  Or.inl (by decide +kernel)

def cell537 : QuadraticCell :=
  ⟨12, ![1, 3, 4, 6, 8], ![72, 168, 216, 312, 408], 26179939/10^8, 125250571/10^8⟩
theorem cell537_ok : cell537.linearCheck = true ∨ cell537.check = true :=
  Or.inr (by decide +kernel)

def cell538 : QuadraticCell :=
  ⟨12, ![1, 3, 4, 6, 9], ![72, 168, 216, 312, 456], 26179939/10^8, 115589685/10^8⟩
theorem cell538_ok : cell538.linearCheck = true ∨ cell538.check = true :=
  Or.inr (by decide +kernel)

def cell539 : QuadraticCell :=
  ⟨12, ![1, 3, 4, 7, 7], ![72, 168, 216, 360, 360], 26179939/10^8, 117727890/10^8⟩
theorem cell539_ok : cell539.linearCheck = true ∨ cell539.check = true :=
  Or.inr (by decide +kernel)

def cell540 : QuadraticCell :=
  ⟨12, ![1, 3, 4, 7, 8], ![72, 168, 216, 360, 408], 26179939/10^8, 74196379/10^8⟩
theorem cell540_ok : cell540.linearCheck = true ∨ cell540.check = true :=
  Or.inl (by decide +kernel)

def cell541 : QuadraticCell :=
  ⟨12, ![1, 3, 4, 7, 9], ![72, 168, 216, 360, 456], 26179939/10^8, 76536687/10^8⟩
theorem cell541_ok : cell541.linearCheck = true ∨ cell541.check = true :=
  Or.inl (by decide +kernel)

def cell542 : QuadraticCell :=
  ⟨12, ![1, 3, 4, 7, 10], ![72, 168, 216, 360, 504], 26179939/10^8, 121752286/10^8⟩
theorem cell542_ok : cell542.linearCheck = true ∨ cell542.check = true :=
  Or.inr (by decide +kernel)

def cell543 : QuadraticCell :=
  ⟨12, ![1, 3, 4, 8, 8], ![72, 168, 216, 408, 408], 26179939/10^8, 50093243/10^8⟩
theorem cell543_ok : cell543.linearCheck = true ∨ cell543.check = true :=
  Or.inl (by decide +kernel)

def cell544 : QuadraticCell :=
  ⟨12, ![1, 3, 4, 8, 9], ![72, 168, 216, 408, 456], 26179939/10^8, 86620500/10^8⟩
theorem cell544_ok : cell544.linearCheck = true ∨ cell544.check = true :=
  Or.inl (by decide +kernel)

def cell545 : QuadraticCell :=
  ⟨12, ![1, 3, 5, 5, 9], ![72, 168, 264, 264, 456], 26179939/10^8, 124519488/10^8⟩
theorem cell545_ok : cell545.linearCheck = true ∨ cell545.check = true :=
  Or.inr (by decide +kernel)

def cell546 : QuadraticCell :=
  ⟨12, ![1, 3, 5, 6, 8], ![72, 168, 264, 312, 408], 26179939/10^8, 102524753/10^8⟩
theorem cell546_ok : cell546.linearCheck = true ∨ cell546.check = true :=
  Or.inl (by decide +kernel)

def cell547 : QuadraticCell :=
  ⟨12, ![1, 3, 5, 6, 9], ![72, 168, 264, 312, 456], 26179939/10^8, 74196379/10^8⟩
theorem cell547_ok : cell547.linearCheck = true ∨ cell547.check = true :=
  Or.inl (by decide +kernel)

def cell548 : QuadraticCell :=
  ⟨12, ![1, 3, 5, 6, 10], ![72, 168, 264, 312, 504], 26179939/10^8, 99145556/10^8⟩
theorem cell548_ok : cell548.linearCheck = true ∨ cell548.check = true :=
  Or.inl (by decide +kernel)

def cell549 : QuadraticCell :=
  ⟨12, ![1, 3, 5, 7, 7], ![72, 168, 264, 360, 360], 26179939/10^8, 106597220/10^8⟩
theorem cell549_ok : cell549.linearCheck = true ∨ cell549.check = true :=
  Or.inl (by decide +kernel)

def cell550 : QuadraticCell :=
  ⟨12, ![1, 3, 5, 7, 8], ![72, 168, 264, 360, 408], 26179939/10^8, 54847186/10^8⟩
theorem cell550_ok : cell550.linearCheck = true ∨ cell550.check = true :=
  Or.inl (by decide +kernel)

def cell551 : QuadraticCell :=
  ⟨12, ![1, 3, 5, 7, 9], ![72, 168, 264, 360, 456], 26179939/10^8, 26105239/10^8⟩
theorem cell551_ok : cell551.linearCheck = true ∨ cell551.check = true :=
  Or.inl (by decide +kernel)

def cell552 : QuadraticCell :=
  ⟨12, ![1, 3, 5, 7, 10], ![72, 168, 264, 360, 504], 26179939/10^8, 70754661/10^8⟩
theorem cell552_ok : cell552.linearCheck = true ∨ cell552.check = true :=
  Or.inl (by decide +kernel)

def cell553 : QuadraticCell :=
  ⟨12, ![1, 3, 5, 8, 8], ![72, 168, 264, 408, 408], 26179939/10^8, 3527621/10^8⟩
theorem cell553_ok : cell553.linearCheck = true ∨ cell553.check = true :=
  Or.inl (by decide +kernel)

def cell554 : QuadraticCell :=
  ⟨12, ![1, 3, 5, 8, 9], ![72, 168, 264, 408, 456], 26179939/10^8, 48236191/10^8⟩
theorem cell554_ok : cell554.linearCheck = true ∨ cell554.check = true :=
  Or.inl (by decide +kernel)

def cell555 : QuadraticCell :=
  ⟨12, ![1, 3, 5, 8, 10], ![72, 168, 264, 408, 504], 26179939/10^8, 96596897/10^8⟩
theorem cell555_ok : cell555.linearCheck = true ∨ cell555.check = true :=
  Or.inl (by decide +kernel)

def cell556 : QuadraticCell :=
  ⟨12, ![1, 3, 5, 9, 9], ![72, 168, 264, 456, 456], 26179939/10^8, 100000001/10^8⟩
theorem cell556_ok : cell556.linearCheck = true ∨ cell556.check = true :=
  Or.inl (by decide +kernel)

def cell557 : QuadraticCell :=
  ⟨12, ![1, 3, 6, 6, 8], ![72, 168, 312, 312, 408], 26179939/10^8, 76617940/10^8⟩
theorem cell557_ok : cell557.linearCheck = true ∨ cell557.check = true :=
  Or.inl (by decide +kernel)

def cell558 : QuadraticCell :=
  ⟨12, ![1, 3, 6, 6, 9], ![72, 168, 312, 312, 456], 26179939/10^8, 29395347/10^8⟩
theorem cell558_ok : cell558.linearCheck = true ∨ cell558.check = true :=
  Or.inl (by decide +kernel)

def cell559 : QuadraticCell :=
  ⟨12, ![1, 3, 6, 6, 10], ![72, 168, 312, 312, 504], 26179939/10^8, 50093243/10^8⟩
theorem cell559_ok : cell559.linearCheck = true ∨ cell559.check = true :=
  Or.inl (by decide +kernel)

def cell560 : QuadraticCell :=
  ⟨12, ![1, 3, 6, 7, 7], ![72, 168, 312, 360, 360], 26179939/10^8, 93185167/10^8⟩
theorem cell560_ok : cell560.linearCheck = true ∨ cell560.check = true :=
  Or.inl (by decide +kernel)

def cell561 : QuadraticCell :=
  ⟨12, ![1, 3, 6, 7, 8], ![72, 168, 312, 360, 408], 26179939/10^8, 54847186/10^8⟩
theorem cell561_ok : cell561.linearCheck = true ∨ cell561.check = true :=
  Or.inl (by decide +kernel)

def cell562 : QuadraticCell :=
  ⟨12, ![1, 3, 6, 7, 9], ![72, 168, 312, 360, 456], 26179939/10^8, 26105239/10^8⟩
theorem cell562_ok : cell562.linearCheck = true ∨ cell562.check = true :=
  Or.inl (by decide +kernel)

def cell563 : QuadraticCell :=
  ⟨12, ![1, 3, 6, 7, 10], ![72, 168, 312, 360, 504], 26179939/10^8, 48236191/10^8⟩
theorem cell563_ok : cell563.linearCheck = true ∨ cell563.check = true :=
  Or.inl (by decide +kernel)

def cell564 : QuadraticCell :=
  ⟨12, ![1, 3, 6, 8, 8], ![72, 168, 312, 408, 408], 26179939/10^8, 51883872/10^8⟩
theorem cell564_ok : cell564.linearCheck = true ∨ cell564.check = true :=
  Or.inl (by decide +kernel)

def cell565 : QuadraticCell :=
  ⟨12, ![1, 3, 6, 8, 9], ![72, 168, 312, 408, 456], 26179939/10^8, 70754661/10^8⟩
theorem cell565_ok : cell565.linearCheck = true ∨ cell565.check = true :=
  Or.inl (by decide +kernel)

def cell566 : QuadraticCell :=
  ⟨12, ![1, 3, 6, 9, 9], ![72, 168, 312, 456, 456], 26179939/10^8, 112603251/10^8⟩
theorem cell566_ok : cell566.linearCheck = true ∨ cell566.check = true :=
  Or.inl (by decide +kernel)

def cell567 : QuadraticCell :=
  ⟨12, ![1, 3, 7, 7, 7], ![72, 168, 360, 360, 360], 26179939/10^8, 80866235/10^8⟩
theorem cell567_ok : cell567.linearCheck = true ∨ cell567.check = true :=
  Or.inl (by decide +kernel)

def cell568 : QuadraticCell :=
  ⟨12, ![1, 3, 7, 7, 8], ![72, 168, 360, 360, 408], 26179939/10^8, 74196379/10^8⟩
theorem cell568_ok : cell568.linearCheck = true ∨ cell568.check = true :=
  Or.inl (by decide +kernel)

def cell569 : QuadraticCell :=
  ⟨12, ![1, 3, 7, 7, 9], ![72, 168, 360, 360, 456], 26179939/10^8, 76536687/10^8⟩
theorem cell569_ok : cell569.linearCheck = true ∨ cell569.check = true :=
  Or.inl (by decide +kernel)

def cell570 : QuadraticCell :=
  ⟨12, ![1, 3, 7, 7, 10], ![72, 168, 360, 360, 504], 26179939/10^8, 86620500/10^8⟩
theorem cell570_ok : cell570.linearCheck = true ∨ cell570.check = true :=
  Or.inl (by decide +kernel)

def cell571 : QuadraticCell :=
  ⟨12, ![1, 3, 7, 8, 8], ![72, 168, 360, 408, 408], 26179939/10^8, 99145556/10^8⟩
theorem cell571_ok : cell571.linearCheck = true ∨ cell571.check = true :=
  Or.inl (by decide +kernel)

def cell572 : QuadraticCell :=
  ⟨12, ![1, 3, 7, 8, 9], ![72, 168, 360, 408, 456], 26179939/10^8, 121752286/10^8⟩
theorem cell572_ok : cell572.linearCheck = true ∨ cell572.check = true :=
  Or.inr (by decide +kernel)

def cell573 : QuadraticCell :=
  ⟨12, ![1, 4, 4, 6, 8], ![72, 216, 216, 312, 408], 26179939/10^8, 129313382/10^8⟩
theorem cell573_ok : cell573.linearCheck = true ∨ cell573.check = true :=
  Or.inr (by decide +kernel)

def cell574 : QuadraticCell :=
  ⟨12, ![1, 4, 4, 6, 9], ![72, 216, 216, 312, 456], 26179939/10^8, 98763376/10^8⟩
theorem cell574_ok : cell574.linearCheck = true ∨ cell574.check = true :=
  Or.inl (by decide +kernel)

def cell575 : QuadraticCell :=
  ⟨12, ![1, 4, 4, 6, 10], ![72, 216, 216, 312, 504], 26179939/10^8, 115589685/10^8⟩
theorem cell575_ok : cell575.linearCheck = true ∨ cell575.check = true :=
  Or.inr (by decide +kernel)

def cell576 : QuadraticCell :=
  ⟨12, ![1, 4, 4, 7, 8], ![72, 216, 216, 360, 408], 26179939/10^8, 80866235/10^8⟩
theorem cell576_ok : cell576.linearCheck = true ∨ cell576.check = true :=
  Or.inl (by decide +kernel)

def cell577 : QuadraticCell :=
  ⟨12, ![1, 4, 4, 7, 9], ![72, 216, 216, 360, 456], 26179939/10^8, 47445690/10^8⟩
theorem cell577_ok : cell577.linearCheck = true ∨ cell577.check = true :=
  Or.inl (by decide +kernel)

def cell578 : QuadraticCell :=
  ⟨12, ![1, 4, 4, 7, 10], ![72, 216, 216, 360, 504], 26179939/10^8, 76536687/10^8⟩
theorem cell578_ok : cell578.linearCheck = true ∨ cell578.check = true :=
  Or.inl (by decide +kernel)

def cell579 : QuadraticCell :=
  ⟨12, ![1, 4, 4, 8, 8], ![72, 216, 216, 408, 408], 26179939/10^8, 29395347/10^8⟩
theorem cell579_ok : cell579.linearCheck = true ∨ cell579.check = true :=
  Or.inl (by decide +kernel)

def cell580 : QuadraticCell :=
  ⟨12, ![1, 4, 4, 8, 9], ![72, 216, 216, 408, 456], 26179939/10^8, 34883352/10^8⟩
theorem cell580_ok : cell580.linearCheck = true ∨ cell580.check = true :=
  Or.inl (by decide +kernel)

def cell581 : QuadraticCell :=
  ⟨12, ![1, 4, 4, 9, 9], ![72, 216, 216, 456, 456], 26179939/10^8, 83238177/10^8⟩
theorem cell581_ok : cell581.linearCheck = true ∨ cell581.check = true :=
  Or.inl (by decide +kernel)

def cell582 : QuadraticCell :=
  ⟨12, ![1, 4, 5, 5, 9], ![72, 216, 264, 264, 456], 26179939/10^8, 117727890/10^8⟩
theorem cell582_ok : cell582.linearCheck = true ∨ cell582.check = true :=
  Or.inr (by decide +kernel)

def cell583 : QuadraticCell :=
  ⟨12, ![1, 4, 5, 6, 8], ![72, 216, 264, 312, 408], 26179939/10^8, 127226516/10^8⟩
theorem cell583_ok : cell583.linearCheck = true ∨ cell583.check = true :=
  Or.inr (by decide +kernel)

def cell584 : QuadraticCell :=
  ⟨12, ![1, 4, 5, 6, 9], ![72, 216, 264, 312, 456], 26179939/10^8, 80866235/10^8⟩
theorem cell584_ok : cell584.linearCheck = true ∨ cell584.check = true :=
  Or.inl (by decide +kernel)

def cell585 : QuadraticCell :=
  ⟨12, ![1, 4, 5, 6, 10], ![72, 216, 264, 312, 504], 26179939/10^8, 74196379/10^8⟩
theorem cell585_ok : cell585.linearCheck = true ∨ cell585.check = true :=
  Or.inl (by decide +kernel)

def cell586 : QuadraticCell :=
  ⟨12, ![1, 4, 5, 7, 8], ![72, 216, 264, 360, 408], 26179939/10^8, 93185167/10^8⟩
theorem cell586_ok : cell586.linearCheck = true ∨ cell586.check = true :=
  Or.inl (by decide +kernel)

def cell587 : QuadraticCell :=
  ⟨12, ![1, 4, 5, 7, 9], ![72, 216, 264, 360, 456], 26179939/10^8, 41421357/10^8⟩
theorem cell587_ok : cell587.linearCheck = true ∨ cell587.check = true :=
  Or.inl (by decide +kernel)

def cell588 : QuadraticCell :=
  ⟨12, ![1, 4, 5, 7, 10], ![72, 216, 264, 360, 504], 26179939/10^8, 26105239/10^8⟩
theorem cell588_ok : cell588.linearCheck = true ∨ cell588.check = true :=
  Or.inl (by decide +kernel)

def cell589 : QuadraticCell :=
  ⟨12, ![1, 4, 5, 8, 8], ![72, 216, 264, 408, 408], 26179939/10^8, 54847186/10^8⟩
theorem cell589_ok : cell589.linearCheck = true ∨ cell589.check = true :=
  Or.inl (by decide +kernel)

def cell590 : QuadraticCell :=
  ⟨12, ![1, 4, 5, 8, 9], ![72, 216, 264, 408, 456], 26179939/10^8, 26105239/10^8⟩
theorem cell590_ok : cell590.linearCheck = true ∨ cell590.check = true :=
  Or.inl (by decide +kernel)

def cell591 : QuadraticCell :=
  ⟨12, ![1, 4, 5, 9, 9], ![72, 216, 264, 456, 456], 26179939/10^8, 60940441/10^8⟩
theorem cell591_ok : cell591.linearCheck = true ∨ cell591.check = true :=
  Or.inl (by decide +kernel)

def cell592 : QuadraticCell :=
  ⟨12, ![1, 4, 6, 6, 8], ![72, 216, 312, 312, 408], 26179939/10^8, 119268865/10^8⟩
theorem cell592_ok : cell592.linearCheck = true ∨ cell592.check = true :=
  Or.inr (by decide +kernel)

def cell593 : QuadraticCell :=
  ⟨12, ![1, 4, 6, 6, 9], ![72, 216, 312, 312, 456], 26179939/10^8, 67659617/10^8⟩
theorem cell593_ok : cell593.linearCheck = true ∨ cell593.check = true :=
  Or.inl (by decide +kernel)

def cell594 : QuadraticCell :=
  ⟨12, ![1, 4, 6, 6, 10], ![72, 216, 312, 312, 504], 26179939/10^8, 29395347/10^8⟩
theorem cell594_ok : cell594.linearCheck = true ∨ cell594.check = true :=
  Or.inl (by decide +kernel)

def cell595 : QuadraticCell :=
  ⟨12, ![1, 4, 6, 7, 8], ![72, 216, 312, 360, 408], 26179939/10^8, 106597220/10^8⟩
theorem cell595_ok : cell595.linearCheck = true ∨ cell595.check = true :=
  Or.inl (by decide +kernel)

def cell596 : QuadraticCell :=
  ⟨12, ![1, 4, 6, 7, 9], ![72, 216, 312, 360, 456], 26179939/10^8, 66296462/10^8⟩
theorem cell596_ok : cell596.linearCheck = true ∨ cell596.check = true :=
  Or.inl (by decide +kernel)

def cell597 : QuadraticCell :=
  ⟨12, ![1, 4, 6, 8, 8], ![72, 216, 312, 408, 408], 26179939/10^8, 91472389/10^8⟩
theorem cell597_ok : cell597.linearCheck = true ∨ cell597.check = true :=
  Or.inl (by decide +kernel)

def cell598 : QuadraticCell :=
  ⟨12, ![1, 4, 6, 8, 9], ![72, 216, 312, 408, 456], 26179939/10^8, 77720445/10^8⟩
theorem cell598_ok : cell598.linearCheck = true ∨ cell598.check = true :=
  Or.inl (by decide +kernel)

def cell599 : QuadraticCell :=
  ⟨12, ![1, 4, 6, 9, 9], ![72, 216, 312, 456, 456], 26179939/10^8, 95250834/10^8⟩
theorem cell599_ok : cell599.linearCheck = true ∨ cell599.check = true :=
  Or.inl (by decide +kernel)

def cell600 : QuadraticCell :=
  ⟨12, ![1, 4, 7, 7, 7], ![72, 216, 360, 360, 360], 26179939/10^8, 132565430/10^8⟩
theorem cell600_ok : cell600.linearCheck = true ∨ cell600.check = true :=
  Or.inr (by decide +kernel)

def cell601 : QuadraticCell :=
  ⟨12, ![1, 4, 7, 7, 8], ![72, 216, 360, 360, 408], 26179939/10^8, 117727890/10^8⟩
theorem cell601_ok : cell601.linearCheck = true ∨ cell601.check = true :=
  Or.inr (by decide +kernel)

def cell602 : QuadraticCell :=
  ⟨12, ![1, 4, 7, 7, 9], ![72, 216, 360, 360, 456], 26179939/10^8, 97834563/10^8⟩
theorem cell602_ok : cell602.linearCheck = true ∨ cell602.check = true :=
  Or.inl (by decide +kernel)

def cell603 : QuadraticCell :=
  ⟨12, ![1, 4, 7, 8, 8], ![72, 216, 360, 408, 408], 26179939/10^8, 124519488/10^8⟩
theorem cell603_ok : cell603.linearCheck = true ∨ cell603.check = true :=
  Or.inr (by decide +kernel)

def cell604 : QuadraticCell :=
  ⟨12, ![1, 4, 7, 8, 9], ![72, 216, 360, 408, 456], 26179939/10^8, 125928014/10^8⟩
theorem cell604_ok : cell604.linearCheck = true ∨ cell604.check = true :=
  Or.inr (by decide +kernel)

def cell605 : QuadraticCell :=
  ⟨12, ![1, 5, 5, 5, 9], ![72, 264, 264, 264, 456], 26179939/10^8, 106597220/10^8⟩
theorem cell605_ok : cell605.linearCheck = true ∨ cell605.check = true :=
  Or.inl (by decide +kernel)

def cell606 : QuadraticCell :=
  ⟨12, ![1, 5, 5, 5, 10], ![72, 264, 264, 264, 504], 26179939/10^8, 91472389/10^8⟩
theorem cell606_ok : cell606.linearCheck = true ∨ cell606.check = true :=
  Or.inl (by decide +kernel)

def cell607 : QuadraticCell :=
  ⟨12, ![1, 5, 5, 6, 9], ![72, 264, 264, 312, 456], 26179939/10^8, 93185167/10^8⟩
theorem cell607_ok : cell607.linearCheck = true ∨ cell607.check = true :=
  Or.inl (by decide +kernel)

def cell608 : QuadraticCell :=
  ⟨12, ![1, 5, 5, 6, 10], ![72, 264, 264, 312, 504], 26179939/10^8, 54847186/10^8⟩
theorem cell608_ok : cell608.linearCheck = true ∨ cell608.check = true :=
  Or.inl (by decide +kernel)

def cell609 : QuadraticCell :=
  ⟨12, ![1, 5, 5, 7, 8], ![72, 264, 264, 360, 408], 26179939/10^8, 127226516/10^8⟩
theorem cell609_ok : cell609.linearCheck = true ∨ cell609.check = true :=
  Or.inr (by decide +kernel)

def cell610 : QuadraticCell :=
  ⟨12, ![1, 5, 5, 7, 9], ![72, 264, 264, 360, 456], 26179939/10^8, 80866235/10^8⟩
theorem cell610_ok : cell610.linearCheck = true ∨ cell610.check = true :=
  Or.inl (by decide +kernel)

def cell611 : QuadraticCell :=
  ⟨12, ![1, 5, 5, 8, 8], ![72, 264, 264, 408, 408], 26179939/10^8, 102524753/10^8⟩
theorem cell611_ok : cell611.linearCheck = true ∨ cell611.check = true :=
  Or.inl (by decide +kernel)

def cell612 : QuadraticCell :=
  ⟨12, ![1, 5, 5, 8, 9], ![72, 264, 264, 408, 456], 26179939/10^8, 74196379/10^8⟩
theorem cell612_ok : cell612.linearCheck = true ∨ cell612.check = true :=
  Or.inl (by decide +kernel)

def cell613 : QuadraticCell :=
  ⟨12, ![1, 5, 5, 9, 9], ![72, 264, 264, 456, 456], 26179939/10^8, 76536687/10^8⟩
theorem cell613_ok : cell613.linearCheck = true ∨ cell613.check = true :=
  Or.inl (by decide +kernel)

def cell614 : QuadraticCell :=
  ⟨12, ![1, 5, 6, 6, 9], ![72, 264, 312, 312, 456], 26179939/10^8, 106597220/10^8⟩
theorem cell614_ok : cell614.linearCheck = true ∨ cell614.check = true :=
  Or.inl (by decide +kernel)

def cell615 : QuadraticCell :=
  ⟨12, ![1, 5, 6, 7, 9], ![72, 264, 312, 360, 456], 26179939/10^8, 117727890/10^8⟩
theorem cell615_ok : cell615.linearCheck = true ∨ cell615.check = true :=
  Or.inr (by decide +kernel)

def cell616 : QuadraticCell :=
  ⟨12, ![1, 5, 6, 8, 9], ![72, 264, 312, 408, 456], 26179939/10^8, 124519488/10^8⟩
theorem cell616_ok : cell616.linearCheck = true ∨ cell616.check = true :=
  Or.inr (by decide +kernel)

def cell617 : QuadraticCell :=
  ⟨12, ![1, 5, 6, 9, 9], ![72, 264, 312, 456, 456], 26179939/10^8, 125928014/10^8⟩
theorem cell617_ok : cell617.linearCheck = true ∨ cell617.check = true :=
  Or.inr (by decide +kernel)

def cell618 : QuadraticCell :=
  ⟨12, ![1, 6, 6, 6, 9], ![72, 312, 312, 312, 456], 26179939/10^8, 139289064/10^8⟩
theorem cell618_ok : cell618.linearCheck = true ∨ cell618.check = true :=
  Or.inr (by decide +kernel)

def cell619 : QuadraticCell :=
  ⟨12, ![1, 8, 9, 9, 9], ![72, 408, 456, 456, 456], 26179939/10^8, 386181195/10^8⟩
theorem cell619_ok : cell619.linearCheck = true ∨ cell619.check = true :=
  Or.inl (by decide +kernel)

def cell620 : QuadraticCell :=
  ⟨12, ![1, 9, 9, 9, 9], ![72, 456, 456, 456, 456], 26179939/10^8, 418147894/10^8⟩
theorem cell620_ok : cell620.linearCheck = true ∨ cell620.check = true :=
  Or.inl (by decide +kernel)

def cell621 : QuadraticCell :=
  ⟨12, ![2, 2, 2, 2, 4], ![120, 120, 120, 120, 216], 26179939/10^8, 475986754/10^8⟩
theorem cell621_ok : cell621.linearCheck = true ∨ cell621.check = true :=
  Or.inl (by decide +kernel)

def cell622 : QuadraticCell :=
  ⟨12, ![2, 2, 2, 2, 5], ![120, 120, 120, 120, 264], 26179939/10^8, 425895538/10^8⟩
theorem cell622_ok : cell622.linearCheck = true ∨ cell622.check = true :=
  Or.inl (by decide +kernel)

def cell623 : QuadraticCell :=
  ⟨12, ![2, 2, 2, 2, 6], ![120, 120, 120, 120, 312], 26179939/10^8, 376014639/10^8⟩
theorem cell623_ok : cell623.linearCheck = true ∨ cell623.check = true :=
  Or.inl (by decide +kernel)

def cell624 : QuadraticCell :=
  ⟨12, ![2, 2, 2, 2, 7], ![120, 120, 120, 120, 360], 26179939/10^8, 342463659/10^8⟩
theorem cell624_ok : cell624.linearCheck = true ∨ cell624.check = true :=
  Or.inr (by decide +kernel)

def cell625 : QuadraticCell :=
  ⟨12, ![2, 2, 2, 2, 8], ![120, 120, 120, 120, 408], 26179939/10^8, 339895784/10^8⟩
theorem cell625_ok : cell625.linearCheck = true ∨ cell625.check = true :=
  Or.inr (by decide +kernel)

def cell626 : QuadraticCell :=
  ⟨12, ![2, 2, 2, 2, 9], ![120, 120, 120, 120, 456], 26179939/10^8, 369594202/10^8⟩
theorem cell626_ok : cell626.linearCheck = true ∨ cell626.check = true :=
  Or.inr (by decide +kernel)

def cell627 : QuadraticCell :=
  ⟨12, ![2, 2, 2, 3, 4], ![120, 120, 120, 168, 216], 26179939/10^8, 464211870/10^8⟩
theorem cell627_ok : cell627.linearCheck = true ∨ cell627.check = true :=
  Or.inl (by decide +kernel)

def cell628 : QuadraticCell :=
  ⟨12, ![2, 2, 2, 3, 5], ![120, 120, 120, 168, 264], 26179939/10^8, 415927604/10^8⟩
theorem cell628_ok : cell628.linearCheck = true ∨ cell628.check = true :=
  Or.inl (by decide +kernel)

def cell629 : QuadraticCell :=
  ⟨12, ![2, 2, 2, 3, 6], ![120, 120, 120, 168, 312], 26179939/10^8, 364685852/10^8⟩
theorem cell629_ok : cell629.linearCheck = true ∨ cell629.check = true :=
  Or.inr (by decide +kernel)

def cell630 : QuadraticCell :=
  ⟨12, ![2, 2, 2, 3, 7], ![120, 120, 120, 168, 360], 26179939/10^8, 325899720/10^8⟩
theorem cell630_ok : cell630.linearCheck = true ∨ cell630.check = true :=
  Or.inr (by decide +kernel)

def cell631 : QuadraticCell :=
  ⟨12, ![2, 2, 2, 4, 4], ![120, 120, 120, 216, 216], 26179939/10^8, 432718006/10^8⟩
theorem cell631_ok : cell631.linearCheck = true ∨ cell631.check = true :=
  Or.inl (by decide +kernel)

def cell632 : QuadraticCell :=
  ⟨12, ![2, 2, 2, 4, 5], ![120, 120, 120, 216, 264], 26179939/10^8, 386508732/10^8⟩
theorem cell632_ok : cell632.linearCheck = true ∨ cell632.check = true :=
  Or.inl (by decide +kernel)

def cell633 : QuadraticCell :=
  ⟨12, ![2, 2, 2, 7, 7], ![120, 120, 120, 360, 360], 26179939/10^8, 152714844/10^8⟩
theorem cell633_ok : cell633.linearCheck = true ∨ cell633.check = true :=
  Or.inr (by decide +kernel)

def cell634 : QuadraticCell :=
  ⟨12, ![2, 2, 2, 7, 8], ![120, 120, 120, 360, 408], 26179939/10^8, 146865961/10^8⟩
theorem cell634_ok : cell634.linearCheck = true ∨ cell634.check = true :=
  Or.inr (by decide +kernel)

def cell635 : QuadraticCell :=
  ⟨12, ![2, 2, 3, 3, 4], ![120, 120, 168, 168, 216], 26179939/10^8, 458018465/10^8⟩
theorem cell635_ok : cell635.linearCheck = true ∨ cell635.check = true :=
  Or.inl (by decide +kernel)

def cell636 : QuadraticCell :=
  ⟨12, ![2, 2, 3, 3, 5], ![120, 120, 168, 168, 264], 26179939/10^8, 412266319/10^8⟩
theorem cell636_ok : cell636.linearCheck = true ∨ cell636.check = true :=
  Or.inl (by decide +kernel)

def cell637 : QuadraticCell :=
  ⟨12, ![2, 2, 3, 3, 6], ![120, 120, 168, 168, 312], 26179939/10^8, 360504531/10^8⟩
theorem cell637_ok : cell637.linearCheck = true ∨ cell637.check = true :=
  Or.inr (by decide +kernel)

def cell638 : QuadraticCell :=
  ⟨12, ![2, 2, 3, 4, 4], ![120, 120, 168, 216, 216], 26179939/10^8, 431479018/10^8⟩
theorem cell638_ok : cell638.linearCheck = true ∨ cell638.check = true :=
  Or.inl (by decide +kernel)

def cell639 : QuadraticCell :=
  ⟨12, ![2, 2, 3, 4, 5], ![120, 120, 168, 216, 264], 26179939/10^8, 388584306/10^8⟩
theorem cell639_ok : cell639.linearCheck = true ∨ cell639.check = true :=
  Or.inl (by decide +kernel)

def cell640 : QuadraticCell :=
  ⟨12, ![2, 2, 3, 7, 8], ![120, 120, 168, 360, 408], 26179939/10^8, 125928014/10^8⟩
theorem cell640_ok : cell640.linearCheck = true ∨ cell640.check = true :=
  Or.inr (by decide +kernel)

def cell641 : QuadraticCell :=
  ⟨12, ![2, 2, 3, 8, 8], ![120, 120, 168, 408, 408], 26179939/10^8, 121752286/10^8⟩
theorem cell641_ok : cell641.linearCheck = true ∨ cell641.check = true :=
  Or.inr (by decide +kernel)

def cell642 : QuadraticCell :=
  ⟨12, ![2, 2, 4, 4, 4], ![120, 120, 216, 216, 216], 26179939/10^8, 409788184/10^8⟩
theorem cell642_ok : cell642.linearCheck = true ∨ cell642.check = true :=
  Or.inl (by decide +kernel)

def cell643 : QuadraticCell :=
  ⟨12, ![2, 2, 4, 6, 9], ![120, 120, 216, 312, 456], 26179939/10^8, 141799035/10^8⟩
theorem cell643_ok : cell643.linearCheck = true ∨ cell643.check = true :=
  Or.inr (by decide +kernel)

def cell644 : QuadraticCell :=
  ⟨12, ![2, 2, 4, 7, 8], ![120, 120, 216, 360, 408], 26179939/10^8, 97834563/10^8⟩
theorem cell644_ok : cell644.linearCheck = true ∨ cell644.check = true :=
  Or.inl (by decide +kernel)

def cell645 : QuadraticCell :=
  ⟨12, ![2, 2, 4, 7, 9], ![120, 120, 216, 360, 456], 26179939/10^8, 103161676/10^8⟩
theorem cell645_ok : cell645.linearCheck = true ∨ cell645.check = true :=
  Or.inl (by decide +kernel)

def cell646 : QuadraticCell :=
  ⟨12, ![2, 2, 4, 8, 8], ![120, 120, 216, 408, 408], 26179939/10^8, 76536687/10^8⟩
theorem cell646_ok : cell646.linearCheck = true ∨ cell646.check = true :=
  Or.inl (by decide +kernel)

def cell647 : QuadraticCell :=
  ⟨12, ![2, 2, 4, 8, 9], ![120, 120, 216, 408, 456], 26179939/10^8, 107562123/10^8⟩
theorem cell647_ok : cell647.linearCheck = true ∨ cell647.check = true :=
  Or.inl (by decide +kernel)

def cell648 : QuadraticCell :=
  ⟨12, ![2, 2, 5, 6, 8], ![120, 120, 264, 312, 408], 26179939/10^8, 117727890/10^8⟩
theorem cell648_ok : cell648.linearCheck = true ∨ cell648.check = true :=
  Or.inr (by decide +kernel)

def cell649 : QuadraticCell :=
  ⟨12, ![2, 2, 5, 6, 9], ![120, 120, 264, 312, 456], 26179939/10^8, 97834563/10^8⟩
theorem cell649_ok : cell649.linearCheck = true ∨ cell649.check = true :=
  Or.inl (by decide +kernel)

def cell650 : QuadraticCell :=
  ⟨12, ![2, 2, 5, 7, 8], ![120, 120, 264, 360, 408], 26179939/10^8, 66296462/10^8⟩
theorem cell650_ok : cell650.linearCheck = true ∨ cell650.check = true :=
  Or.inl (by decide +kernel)

def cell651 : QuadraticCell :=
  ⟨12, ![2, 2, 5, 7, 9], ![120, 120, 264, 360, 456], 26179939/10^8, 52786915/10^8⟩
theorem cell651_ok : cell651.linearCheck = true ∨ cell651.check = true :=
  Or.inl (by decide +kernel)

def cell652 : QuadraticCell :=
  ⟨12, ![2, 2, 5, 8, 8], ![120, 120, 264, 408, 408], 26179939/10^8, 26105239/10^8⟩
theorem cell652_ok : cell652.linearCheck = true ∨ cell652.check = true :=
  Or.inl (by decide +kernel)

def cell653 : QuadraticCell :=
  ⟨12, ![2, 2, 5, 8, 9], ![120, 120, 264, 408, 456], 26179939/10^8, 60940441/10^8⟩
theorem cell653_ok : cell653.linearCheck = true ∨ cell653.check = true :=
  Or.inl (by decide +kernel)

def cell654 : QuadraticCell :=
  ⟨12, ![2, 2, 5, 9, 9], ![120, 120, 264, 456, 456], 26179939/10^8, 110022612/10^8⟩
theorem cell654_ok : cell654.linearCheck = true ∨ cell654.check = true :=
  Or.inl (by decide +kernel)

def cell655 : QuadraticCell :=
  ⟨12, ![2, 2, 6, 6, 8], ![120, 120, 312, 312, 408], 26179939/10^8, 80866235/10^8⟩
theorem cell655_ok : cell655.linearCheck = true ∨ cell655.check = true :=
  Or.inl (by decide +kernel)

def cell656 : QuadraticCell :=
  ⟨12, ![2, 2, 6, 6, 9], ![120, 120, 312, 312, 456], 26179939/10^8, 47445690/10^8⟩
theorem cell656_ok : cell656.linearCheck = true ∨ cell656.check = true :=
  Or.inl (by decide +kernel)

def cell657 : QuadraticCell :=
  ⟨12, ![2, 2, 6, 7, 7], ![120, 120, 312, 360, 360], 26179939/10^8, 90049752/10^8⟩
theorem cell657_ok : cell657.linearCheck = true ∨ cell657.check = true :=
  Or.inl (by decide +kernel)

def cell658 : QuadraticCell :=
  ⟨12, ![2, 2, 6, 7, 8], ![120, 120, 312, 360, 408], 26179939/10^8, 41421357/10^8⟩
theorem cell658_ok : cell658.linearCheck = true ∨ cell658.check = true :=
  Or.inl (by decide +kernel)

def cell659 : QuadraticCell :=
  ⟨12, ![2, 2, 6, 7, 9], ![120, 120, 312, 360, 456], 26179939/10^8, 10342455/10^8⟩
theorem cell659_ok : cell659.linearCheck = true ∨ cell659.check = true :=
  Or.inl (by decide +kernel)

def cell660 : QuadraticCell :=
  ⟨12, ![2, 2, 6, 8, 8], ![120, 120, 312, 408, 408], 26179939/10^8, 26105239/10^8⟩
theorem cell660_ok : cell660.linearCheck = true ∨ cell660.check = true :=
  Or.inl (by decide +kernel)

def cell661 : QuadraticCell :=
  ⟨12, ![2, 2, 6, 8, 9], ![120, 120, 312, 408, 456], 26179939/10^8, 60940441/10^8⟩
theorem cell661_ok : cell661.linearCheck = true ∨ cell661.check = true :=
  Or.inl (by decide +kernel)

def cell662 : QuadraticCell :=
  ⟨12, ![2, 2, 7, 7, 7], ![120, 120, 360, 360, 360], 26179939/10^8, 63271687/10^8⟩
theorem cell662_ok : cell662.linearCheck = true ∨ cell662.check = true :=
  Or.inl (by decide +kernel)

def cell663 : QuadraticCell :=
  ⟨12, ![2, 2, 7, 7, 8], ![120, 120, 360, 360, 408], 26179939/10^8, 47445690/10^8⟩
theorem cell663_ok : cell663.linearCheck = true ∨ cell663.check = true :=
  Or.inl (by decide +kernel)

def cell664 : QuadraticCell :=
  ⟨12, ![2, 2, 7, 7, 9], ![120, 120, 360, 360, 456], 26179939/10^8, 57635259/10^8⟩
theorem cell664_ok : cell664.linearCheck = true ∨ cell664.check = true :=
  Or.inl (by decide +kernel)

def cell665 : QuadraticCell :=
  ⟨12, ![2, 2, 7, 8, 8], ![120, 120, 360, 408, 408], 26179939/10^8, 76536687/10^8⟩
theorem cell665_ok : cell665.linearCheck = true ∨ cell665.check = true :=
  Or.inl (by decide +kernel)

def cell666 : QuadraticCell :=
  ⟨12, ![2, 2, 7, 8, 9], ![120, 120, 360, 408, 456], 26179939/10^8, 107562123/10^8⟩
theorem cell666_ok : cell666.linearCheck = true ∨ cell666.check = true :=
  Or.inl (by decide +kernel)

def cell667 : QuadraticCell :=
  ⟨12, ![2, 3, 3, 3, 4], ![120, 168, 168, 168, 216], 26179939/10^8, 457633208/10^8⟩
theorem cell667_ok : cell667.linearCheck = true ∨ cell667.check = true :=
  Or.inl (by decide +kernel)

def cell668 : QuadraticCell :=
  ⟨12, ![2, 3, 3, 3, 5], ![120, 168, 168, 168, 264], 26179939/10^8, 415078605/10^8⟩
theorem cell668_ok : cell668.linearCheck = true ∨ cell668.check = true :=
  Or.inl (by decide +kernel)

def cell669 : QuadraticCell :=
  ⟨12, ![2, 3, 3, 3, 6], ![120, 168, 168, 168, 312], 26179939/10^8, 363717263/10^8⟩
theorem cell669_ok : cell669.linearCheck = true ∨ cell669.check = true :=
  Or.inr (by decide +kernel)

def cell670 : QuadraticCell :=
  ⟨12, ![2, 3, 3, 4, 4], ![120, 168, 168, 216, 216], 26179939/10^8, 436419978/10^8⟩
theorem cell670_ok : cell670.linearCheck = true ∨ cell670.check = true :=
  Or.inl (by decide +kernel)

def cell671 : QuadraticCell :=
  ⟨12, ![2, 3, 3, 4, 5], ![120, 168, 168, 216, 264], 26179939/10^8, 397448750/10^8⟩
theorem cell671_ok : cell671.linearCheck = true ∨ cell671.check = true :=
  Or.inl (by decide +kernel)

def cell672 : QuadraticCell :=
  ⟨12, ![2, 3, 3, 7, 8], ![120, 168, 168, 360, 408], 26179939/10^8, 124519488/10^8⟩
theorem cell672_ok : cell672.linearCheck = true ∨ cell672.check = true :=
  Or.inr (by decide +kernel)

def cell673 : QuadraticCell :=
  ⟨12, ![2, 3, 3, 7, 9], ![120, 168, 168, 360, 456], 26179939/10^8, 125928014/10^8⟩
theorem cell673_ok : cell673.linearCheck = true ∨ cell673.check = true :=
  Or.inr (by decide +kernel)

def cell674 : QuadraticCell :=
  ⟨12, ![2, 3, 3, 8, 8], ![120, 168, 168, 408, 408], 26179939/10^8, 99145556/10^8⟩
theorem cell674_ok : cell674.linearCheck = true ∨ cell674.check = true :=
  Or.inl (by decide +kernel)

def cell675 : QuadraticCell :=
  ⟨12, ![2, 3, 3, 8, 9], ![120, 168, 168, 408, 456], 26179939/10^8, 121752286/10^8⟩
theorem cell675_ok : cell675.linearCheck = true ∨ cell675.check = true :=
  Or.inr (by decide +kernel)

def cell676 : QuadraticCell :=
  ⟨12, ![2, 3, 4, 4, 4], ![120, 168, 216, 216, 216], 26179939/10^8, 420542062/10^8⟩
theorem cell676_ok : cell676.linearCheck = true ∨ cell676.check = true :=
  Or.inl (by decide +kernel)

def cell677 : QuadraticCell :=
  ⟨12, ![2, 3, 4, 4, 5], ![120, 168, 216, 216, 264], 26179939/10^8, 386004862/10^8⟩
theorem cell677_ok : cell677.linearCheck = true ∨ cell677.check = true :=
  Or.inl (by decide +kernel)

def cell678 : QuadraticCell :=
  ⟨12, ![2, 3, 4, 6, 9], ![120, 168, 216, 312, 456], 26179939/10^8, 147362576/10^8⟩
theorem cell678_ok : cell678.linearCheck = true ∨ cell678.check = true :=
  Or.inr (by decide +kernel)

def cell679 : QuadraticCell :=
  ⟨12, ![2, 3, 4, 7, 8], ![120, 168, 216, 360, 408], 26179939/10^8, 117727890/10^8⟩
theorem cell679_ok : cell679.linearCheck = true ∨ cell679.check = true :=
  Or.inr (by decide +kernel)

def cell680 : QuadraticCell :=
  ⟨12, ![2, 3, 4, 7, 9], ![120, 168, 216, 360, 456], 26179939/10^8, 97834563/10^8⟩
theorem cell680_ok : cell680.linearCheck = true ∨ cell680.check = true :=
  Or.inl (by decide +kernel)

def cell681 : QuadraticCell :=
  ⟨12, ![2, 3, 4, 8, 8], ![120, 168, 216, 408, 408], 26179939/10^8, 74196379/10^8⟩
theorem cell681_ok : cell681.linearCheck = true ∨ cell681.check = true :=
  Or.inl (by decide +kernel)

def cell682 : QuadraticCell :=
  ⟨12, ![2, 3, 4, 8, 9], ![120, 168, 216, 408, 456], 26179939/10^8, 76536687/10^8⟩
theorem cell682_ok : cell682.linearCheck = true ∨ cell682.check = true :=
  Or.inl (by decide +kernel)

def cell683 : QuadraticCell :=
  ⟨12, ![2, 3, 5, 6, 9], ![120, 168, 264, 312, 456], 26179939/10^8, 117727890/10^8⟩
theorem cell683_ok : cell683.linearCheck = true ∨ cell683.check = true :=
  Or.inr (by decide +kernel)

def cell684 : QuadraticCell :=
  ⟨12, ![2, 3, 5, 7, 8], ![120, 168, 264, 360, 408], 26179939/10^8, 106597220/10^8⟩
theorem cell684_ok : cell684.linearCheck = true ∨ cell684.check = true :=
  Or.inl (by decide +kernel)

def cell685 : QuadraticCell :=
  ⟨12, ![2, 3, 5, 7, 9], ![120, 168, 264, 360, 456], 26179939/10^8, 66296462/10^8⟩
theorem cell685_ok : cell685.linearCheck = true ∨ cell685.check = true :=
  Or.inl (by decide +kernel)

def cell686 : QuadraticCell :=
  ⟨12, ![2, 3, 5, 8, 8], ![120, 168, 264, 408, 408], 26179939/10^8, 54847186/10^8⟩
theorem cell686_ok : cell686.linearCheck = true ∨ cell686.check = true :=
  Or.inl (by decide +kernel)

def cell687 : QuadraticCell :=
  ⟨12, ![2, 3, 5, 8, 9], ![120, 168, 264, 408, 456], 26179939/10^8, 26105239/10^8⟩
theorem cell687_ok : cell687.linearCheck = true ∨ cell687.check = true :=
  Or.inl (by decide +kernel)

def cell688 : QuadraticCell :=
  ⟨12, ![2, 3, 6, 6, 9], ![120, 168, 312, 312, 456], 26179939/10^8, 80866235/10^8⟩
theorem cell688_ok : cell688.linearCheck = true ∨ cell688.check = true :=
  Or.inl (by decide +kernel)

def cell689 : QuadraticCell :=
  ⟨12, ![2, 3, 6, 7, 8], ![120, 168, 312, 360, 408], 26179939/10^8, 93185167/10^8⟩
theorem cell689_ok : cell689.linearCheck = true ∨ cell689.check = true :=
  Or.inl (by decide +kernel)

def cell690 : QuadraticCell :=
  ⟨12, ![2, 3, 6, 7, 9], ![120, 168, 312, 360, 456], 26179939/10^8, 41421357/10^8⟩
theorem cell690_ok : cell690.linearCheck = true ∨ cell690.check = true :=
  Or.inl (by decide +kernel)

def cell691 : QuadraticCell :=
  ⟨12, ![2, 3, 6, 8, 8], ![120, 168, 312, 408, 408], 26179939/10^8, 54847186/10^8⟩
theorem cell691_ok : cell691.linearCheck = true ∨ cell691.check = true :=
  Or.inl (by decide +kernel)

def cell692 : QuadraticCell :=
  ⟨12, ![2, 3, 7, 7, 7], ![120, 168, 360, 360, 360], 26179939/10^8, 113721489/10^8⟩
theorem cell692_ok : cell692.linearCheck = true ∨ cell692.check = true :=
  Or.inl (by decide +kernel)

def cell693 : QuadraticCell :=
  ⟨12, ![2, 3, 7, 7, 8], ![120, 168, 360, 360, 408], 26179939/10^8, 80866235/10^8⟩
theorem cell693_ok : cell693.linearCheck = true ∨ cell693.check = true :=
  Or.inl (by decide +kernel)

def cell694 : QuadraticCell :=
  ⟨12, ![2, 3, 7, 7, 9], ![120, 168, 360, 360, 456], 26179939/10^8, 47445690/10^8⟩
theorem cell694_ok : cell694.linearCheck = true ∨ cell694.check = true :=
  Or.inl (by decide +kernel)

def cell695 : QuadraticCell :=
  ⟨12, ![2, 3, 7, 8, 8], ![120, 168, 360, 408, 408], 26179939/10^8, 74196379/10^8⟩
theorem cell695_ok : cell695.linearCheck = true ∨ cell695.check = true :=
  Or.inl (by decide +kernel)

def cell696 : QuadraticCell :=
  ⟨12, ![2, 3, 8, 8, 8], ![120, 168, 408, 408, 408], 26179939/10^8, 99145556/10^8⟩
theorem cell696_ok : cell696.linearCheck = true ∨ cell696.check = true :=
  Or.inl (by decide +kernel)

def cell697 : QuadraticCell :=
  ⟨12, ![2, 4, 4, 4, 4], ![120, 216, 216, 216, 216], 26179939/10^8, 410618848/10^8⟩
theorem cell697_ok : cell697.linearCheck = true ∨ cell697.check = true :=
  Or.inl (by decide +kernel)

def cell698 : QuadraticCell :=
  ⟨12, ![2, 4, 4, 4, 5], ![120, 216, 216, 216, 264], 26179939/10^8, 381304317/10^8⟩
theorem cell698_ok : cell698.linearCheck = true ∨ cell698.check = true :=
  Or.inl (by decide +kernel)

def cell699 : QuadraticCell :=
  ⟨12, ![2, 4, 4, 7, 9], ![120, 216, 216, 360, 456], 26179939/10^8, 92974849/10^8⟩
theorem cell699_ok : cell699.linearCheck = true ∨ cell699.check = true :=
  Or.inl (by decide +kernel)

def cell700 : QuadraticCell :=
  ⟨12, ![2, 4, 4, 8, 8], ![120, 216, 216, 408, 408], 26179939/10^8, 80866235/10^8⟩
theorem cell700_ok : cell700.linearCheck = true ∨ cell700.check = true :=
  Or.inl (by decide +kernel)

def cell701 : QuadraticCell :=
  ⟨12, ![2, 4, 5, 6, 9], ![120, 216, 264, 312, 456], 26179939/10^8, 132565430/10^8⟩
theorem cell701_ok : cell701.linearCheck = true ∨ cell701.check = true :=
  Or.inr (by decide +kernel)

def cell702 : QuadraticCell :=
  ⟨12, ![2, 4, 5, 7, 9], ![120, 216, 264, 360, 456], 26179939/10^8, 90049752/10^8⟩
theorem cell702_ok : cell702.linearCheck = true ∨ cell702.check = true :=
  Or.inl (by decide +kernel)

def cell703 : QuadraticCell :=
  ⟨12, ![2, 4, 5, 8, 8], ![120, 216, 264, 408, 408], 26179939/10^8, 93185167/10^8⟩
theorem cell703_ok : cell703.linearCheck = true ∨ cell703.check = true :=
  Or.inl (by decide +kernel)

def cell704 : QuadraticCell :=
  ⟨12, ![2, 4, 6, 6, 9], ![120, 216, 312, 312, 456], 26179939/10^8, 113721489/10^8⟩
theorem cell704_ok : cell704.linearCheck = true ∨ cell704.check = true :=
  Or.inl (by decide +kernel)

def cell705 : QuadraticCell :=
  ⟨12, ![2, 4, 6, 8, 8], ![120, 216, 312, 408, 408], 26179939/10^8, 106597220/10^8⟩
theorem cell705_ok : cell705.linearCheck = true ∨ cell705.check = true :=
  Or.inl (by decide +kernel)

def cell706 : QuadraticCell :=
  ⟨12, ![2, 4, 7, 7, 8], ![120, 216, 360, 360, 408], 26179939/10^8, 132565430/10^8⟩
theorem cell706_ok : cell706.linearCheck = true ∨ cell706.check = true :=
  Or.inr (by decide +kernel)

def cell707 : QuadraticCell :=
  ⟨12, ![2, 4, 7, 8, 8], ![120, 216, 360, 408, 408], 26179939/10^8, 117727890/10^8⟩
theorem cell707_ok : cell707.linearCheck = true ∨ cell707.check = true :=
  Or.inr (by decide +kernel)

def cell708 : QuadraticCell :=
  ⟨12, ![2, 4, 8, 8, 8], ![120, 216, 408, 408, 408], 26179939/10^8, 124519488/10^8⟩
theorem cell708_ok : cell708.linearCheck = true ∨ cell708.check = true :=
  Or.inr (by decide +kernel)

def cell709 : QuadraticCell :=
  ⟨12, ![2, 5, 5, 6, 9], ![120, 264, 264, 312, 456], 26179939/10^8, 140419801/10^8⟩
theorem cell709_ok : cell709.linearCheck = true ∨ cell709.check = true :=
  Or.inr (by decide +kernel)

def cell710 : QuadraticCell :=
  ⟨12, ![3, 3, 3, 3, 4], ![168, 168, 168, 168, 216], 26179939/10^8, 463070594/10^8⟩
theorem cell710_ok : cell710.linearCheck = true ∨ cell710.check = true :=
  Or.inl (by decide +kernel)

def cell711 : QuadraticCell :=
  ⟨12, ![3, 3, 3, 3, 5], ![168, 168, 168, 168, 264], 26179939/10^8, 424235739/10^8⟩
theorem cell711_ok : cell711.linearCheck = true ∨ cell711.check = true :=
  Or.inl (by decide +kernel)

def cell712 : QuadraticCell :=
  ⟨12, ![3, 3, 3, 3, 6], ![168, 168, 168, 168, 312], 26179939/10^8, 374133614/10^8⟩
theorem cell712_ok : cell712.linearCheck = true ∨ cell712.check = true :=
  Or.inr (by decide +kernel)

def cell713 : QuadraticCell :=
  ⟨12, ![3, 3, 3, 3, 7], ![168, 168, 168, 168, 360], 26179939/10^8, 324272019/10^8⟩
theorem cell713_ok : cell713.linearCheck = true ∨ cell713.check = true :=
  Or.inr (by decide +kernel)

def cell714 : QuadraticCell :=
  ⟨12, ![3, 3, 3, 4, 4], ![168, 168, 168, 216, 216], 26179939/10^8, 447336155/10^8⟩
theorem cell714_ok : cell714.linearCheck = true ∨ cell714.check = true :=
  Or.inl (by decide +kernel)

def cell715 : QuadraticCell :=
  ⟨12, ![3, 3, 3, 4, 5], ![168, 168, 168, 216, 264], 26179939/10^8, 412664803/10^8⟩
theorem cell715_ok : cell715.linearCheck = true ∨ cell715.check = true :=
  Or.inl (by decide +kernel)

def cell716 : QuadraticCell :=
  ⟨12, ![3, 3, 3, 4, 6], ![168, 168, 168, 216, 312], 26179939/10^8, 364652891/10^8⟩
theorem cell716_ok : cell716.linearCheck = true ∨ cell716.check = true :=
  Or.inr (by decide +kernel)

def cell717 : QuadraticCell :=
  ⟨12, ![3, 3, 3, 5, 5], ![168, 168, 168, 264, 264], 26179939/10^8, 381881954/10^8⟩
theorem cell717_ok : cell717.linearCheck = true ∨ cell717.check = true :=
  Or.inl (by decide +kernel)

def cell718 : QuadraticCell :=
  ⟨12, ![3, 3, 3, 8, 8], ![168, 168, 168, 408, 408], 26179939/10^8, 100970527/10^8⟩
theorem cell718_ok : cell718.linearCheck = true ∨ cell718.check = true :=
  Or.inl (by decide +kernel)

def cell719 : QuadraticCell :=
  ⟨12, ![3, 3, 4, 4, 4], ![168, 168, 216, 216, 216], 26179939/10^8, 437200047/10^8⟩
theorem cell719_ok : cell719.linearCheck = true ∨ cell719.check = true :=
  Or.inl (by decide +kernel)

def cell720 : QuadraticCell :=
  ⟨12, ![3, 3, 4, 4, 5], ![168, 168, 216, 216, 264], 26179939/10^8, 407391090/10^8⟩
theorem cell720_ok : cell720.linearCheck = true ∨ cell720.check = true :=
  Or.inl (by decide +kernel)

def cell721 : QuadraticCell :=
  ⟨12, ![3, 3, 4, 4, 6], ![168, 168, 216, 216, 312], 26179939/10^8, 362389961/10^8⟩
theorem cell721_ok : cell721.linearCheck = true ∨ cell721.check = true :=
  Or.inr (by decide +kernel)

def cell722 : QuadraticCell :=
  ⟨12, ![3, 3, 4, 5, 5], ![168, 168, 216, 264, 264], 26179939/10^8, 382295833/10^8⟩
theorem cell722_ok : cell722.linearCheck = true ∨ cell722.check = true :=
  Or.inl (by decide +kernel)

def cell723 : QuadraticCell :=
  ⟨12, ![3, 3, 4, 8, 8], ![168, 168, 216, 408, 408], 26179939/10^8, 102524753/10^8⟩
theorem cell723_ok : cell723.linearCheck = true ∨ cell723.check = true :=
  Or.inl (by decide +kernel)

def cell724 : QuadraticCell :=
  ⟨12, ![3, 3, 5, 8, 8], ![168, 168, 264, 408, 408], 26179939/10^8, 103411451/10^8⟩
theorem cell724_ok : cell724.linearCheck = true ∨ cell724.check = true :=
  Or.inl (by decide +kernel)

def cell725 : QuadraticCell :=
  ⟨12, ![3, 4, 4, 4, 4], ![168, 216, 216, 216, 216], 26179939/10^8, 433055550/10^8⟩
theorem cell725_ok : cell725.linearCheck = true ∨ cell725.check = true :=
  Or.inl (by decide +kernel)

def cell726 : QuadraticCell :=
  ⟨12, ![3, 4, 4, 4, 5], ![168, 216, 216, 216, 264], 26179939/10^8, 408658470/10^8⟩
theorem cell726_ok : cell726.linearCheck = true ∨ cell726.check = true :=
  Or.inl (by decide +kernel)

def cell727 : QuadraticCell :=
  ⟨12, ![3, 4, 4, 4, 6], ![168, 216, 216, 216, 312], 26179939/10^8, 367478190/10^8⟩
theorem cell727_ok : cell727.linearCheck = true ∨ cell727.check = true :=
  Or.inr (by decide +kernel)

def cell728 : QuadraticCell :=
  ⟨12, ![3, 4, 4, 5, 5], ![168, 216, 216, 264, 264], 26179939/10^8, 389647745/10^8⟩
theorem cell728_ok : cell728.linearCheck = true ∨ cell728.check = true :=
  Or.inl (by decide +kernel)

def cell729 : QuadraticCell :=
  ⟨12, ![3, 4, 5, 5, 5], ![168, 216, 264, 264, 264], 26179939/10^8, 376839446/10^8⟩
theorem cell729_ok : cell729.linearCheck = true ∨ cell729.check = true :=
  Or.inl (by decide +kernel)

def cell730 : QuadraticCell :=
  ⟨12, ![3, 5, 5, 5, 5], ![168, 264, 264, 264, 264], 26179939/10^8, 370876739/10^8⟩
theorem cell730_ok : cell730.linearCheck = true ∨ cell730.check = true :=
  Or.inr (by decide +kernel)

def cell731 : QuadraticCell :=
  ⟨12, ![4, 4, 4, 4, 4], ![216, 216, 216, 216, 216], 26179939/10^8, 435073927/10^8⟩
theorem cell731_ok : cell731.linearCheck = true ∨ cell731.check = true :=
  Or.inl (by decide +kernel)

def cell732 : QuadraticCell :=
  ⟨12, ![4, 4, 4, 4, 5], ![216, 216, 216, 216, 264], 26179939/10^8, 416407221/10^8⟩
theorem cell732_ok : cell732.linearCheck = true ∨ cell732.check = true :=
  Or.inl (by decide +kernel)

def cell733 : QuadraticCell :=
  ⟨12, ![4, 4, 4, 4, 6], ![216, 216, 216, 216, 312], 26179939/10^8, 379622103/10^8⟩
theorem cell733_ok : cell733.linearCheck = true ∨ cell733.check = true :=
  Or.inl (by decide +kernel)

def cell734 : QuadraticCell :=
  ⟨12, ![4, 4, 4, 5, 5], ![216, 216, 216, 264, 264], 26179939/10^8, 403558682/10^8⟩
theorem cell734_ok : cell734.linearCheck = true ∨ cell734.check = true :=
  Or.inl (by decide +kernel)

def cell735 : QuadraticCell :=
  ⟨12, ![4, 4, 4, 5, 6], ![216, 216, 216, 264, 312], 26179939/10^8, 371777612/10^8⟩
theorem cell735_ok : cell735.linearCheck = true ∨ cell735.check = true :=
  Or.inr (by decide +kernel)

def cell736 : QuadraticCell :=
  ⟨12, ![4, 4, 5, 5, 5], ![216, 216, 264, 264, 264], 26179939/10^8, 397093477/10^8⟩
theorem cell736_ok : cell736.linearCheck = true ∨ cell736.check = true :=
  Or.inl (by decide +kernel)

def cell737 : QuadraticCell :=
  ⟨12, ![4, 4, 5, 5, 6], ![216, 216, 264, 264, 312], 26179939/10^8, 371056908/10^8⟩
theorem cell737_ok : cell737.linearCheck = true ∨ cell737.check = true :=
  Or.inr (by decide +kernel)

def cell738 : QuadraticCell :=
  ⟨12, ![4, 5, 5, 5, 5], ![216, 264, 264, 264, 264], 26179939/10^8, 397323335/10^8⟩
theorem cell738_ok : cell738.linearCheck = true ∨ cell738.check = true :=
  Or.inl (by decide +kernel)

def cell739 : QuadraticCell :=
  ⟨12, ![4, 5, 5, 5, 6], ![216, 264, 264, 264, 312], 26179939/10^8, 377500792/10^8⟩
theorem cell739_ok : cell739.linearCheck = true ∨ cell739.check = true :=
  Or.inl (by decide +kernel)

def cell740 : QuadraticCell :=
  ⟨12, ![4, 5, 5, 5, 7], ![216, 264, 264, 264, 360], 26179939/10^8, 340178930/10^8⟩
theorem cell740_ok : cell740.linearCheck = true ∨ cell740.check = true :=
  Or.inr (by decide +kernel)

def cell741 : QuadraticCell :=
  ⟨12, ![4, 5, 5, 6, 6], ![216, 264, 264, 312, 312], 26179939/10^8, 364014901/10^8⟩
theorem cell741_ok : cell741.linearCheck = true ∨ cell741.check = true :=
  Or.inr (by decide +kernel)

def cell742 : QuadraticCell :=
  ⟨12, ![4, 5, 6, 6, 6], ![216, 264, 312, 312, 312], 26179939/10^8, 357583322/10^8⟩
theorem cell742_ok : cell742.linearCheck = true ∨ cell742.check = true :=
  Or.inr (by decide +kernel)

def cell743 : QuadraticCell :=
  ⟨12, ![4, 6, 6, 6, 6], ![216, 312, 312, 312, 312], 26179939/10^8, 358585833/10^8⟩
theorem cell743_ok : cell743.linearCheck = true ∨ cell743.check = true :=
  Or.inr (by decide +kernel)

def cell744 : QuadraticCell :=
  ⟨12, ![5, 5, 5, 5, 5], ![264, 264, 264, 264, 264], 26179939/10^8, 404236836/10^8⟩
theorem cell744_ok : cell744.linearCheck = true ∨ cell744.check = true :=
  Or.inl (by decide +kernel)

def cell745 : QuadraticCell :=
  ⟨12, ![5, 5, 5, 5, 6], ![264, 264, 264, 264, 312], 26179939/10^8, 390754977/10^8⟩
theorem cell745_ok : cell745.linearCheck = true ∨ cell745.check = true :=
  Or.inl (by decide +kernel)

def cell746 : QuadraticCell :=
  ⟨12, ![5, 5, 5, 6, 6], ![264, 264, 264, 312, 312], 26179939/10^8, 383836512/10^8⟩
theorem cell746_ok : cell746.linearCheck = true ∨ cell746.check = true :=
  Or.inl (by decide +kernel)

def part0 : List QuadraticCell := [cell0, cell1, cell2, cell3, cell4, cell5, cell6, cell7, cell8, cell9, cell10, cell11]
theorem part0_ok (c : QuadraticCell) (h : c ∈ part0) : c.linearCheck = true ∨ c.check = true := by
  simp only [part0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell0_ok
  · exact cell1_ok
  · exact cell2_ok
  · exact cell3_ok
  · exact cell4_ok
  · exact cell5_ok
  · exact cell6_ok
  · exact cell7_ok
  · exact cell8_ok
  · exact cell9_ok
  · exact cell10_ok
  · exact cell11_ok

def part1 : List QuadraticCell := [cell12, cell13, cell14, cell15, cell16, cell17, cell18, cell19, cell20, cell21, cell22, cell23]
theorem part1_ok (c : QuadraticCell) (h : c ∈ part1) : c.linearCheck = true ∨ c.check = true := by
  simp only [part1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell12_ok
  · exact cell13_ok
  · exact cell14_ok
  · exact cell15_ok
  · exact cell16_ok
  · exact cell17_ok
  · exact cell18_ok
  · exact cell19_ok
  · exact cell20_ok
  · exact cell21_ok
  · exact cell22_ok
  · exact cell23_ok

def part2 : List QuadraticCell := [cell24, cell25, cell26, cell27, cell28, cell29, cell30, cell31, cell32, cell33, cell34, cell35]
theorem part2_ok (c : QuadraticCell) (h : c ∈ part2) : c.linearCheck = true ∨ c.check = true := by
  simp only [part2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell24_ok
  · exact cell25_ok
  · exact cell26_ok
  · exact cell27_ok
  · exact cell28_ok
  · exact cell29_ok
  · exact cell30_ok
  · exact cell31_ok
  · exact cell32_ok
  · exact cell33_ok
  · exact cell34_ok
  · exact cell35_ok

def part3 : List QuadraticCell := [cell36, cell37, cell38, cell39, cell40, cell41, cell42, cell43, cell44, cell45, cell46, cell47]
theorem part3_ok (c : QuadraticCell) (h : c ∈ part3) : c.linearCheck = true ∨ c.check = true := by
  simp only [part3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell36_ok
  · exact cell37_ok
  · exact cell38_ok
  · exact cell39_ok
  · exact cell40_ok
  · exact cell41_ok
  · exact cell42_ok
  · exact cell43_ok
  · exact cell44_ok
  · exact cell45_ok
  · exact cell46_ok
  · exact cell47_ok

def part4 : List QuadraticCell := [cell48, cell49, cell50, cell51, cell52, cell53, cell54, cell55, cell56, cell57, cell58, cell59]
theorem part4_ok (c : QuadraticCell) (h : c ∈ part4) : c.linearCheck = true ∨ c.check = true := by
  simp only [part4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell48_ok
  · exact cell49_ok
  · exact cell50_ok
  · exact cell51_ok
  · exact cell52_ok
  · exact cell53_ok
  · exact cell54_ok
  · exact cell55_ok
  · exact cell56_ok
  · exact cell57_ok
  · exact cell58_ok
  · exact cell59_ok

def part5 : List QuadraticCell := [cell60, cell61, cell62, cell63, cell64, cell65, cell66, cell67, cell68, cell69, cell70, cell71]
theorem part5_ok (c : QuadraticCell) (h : c ∈ part5) : c.linearCheck = true ∨ c.check = true := by
  simp only [part5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell60_ok
  · exact cell61_ok
  · exact cell62_ok
  · exact cell63_ok
  · exact cell64_ok
  · exact cell65_ok
  · exact cell66_ok
  · exact cell67_ok
  · exact cell68_ok
  · exact cell69_ok
  · exact cell70_ok
  · exact cell71_ok

def part6 : List QuadraticCell := [cell72, cell73, cell74, cell75, cell76, cell77, cell78, cell79, cell80, cell81, cell82, cell83]
theorem part6_ok (c : QuadraticCell) (h : c ∈ part6) : c.linearCheck = true ∨ c.check = true := by
  simp only [part6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell72_ok
  · exact cell73_ok
  · exact cell74_ok
  · exact cell75_ok
  · exact cell76_ok
  · exact cell77_ok
  · exact cell78_ok
  · exact cell79_ok
  · exact cell80_ok
  · exact cell81_ok
  · exact cell82_ok
  · exact cell83_ok

def part7 : List QuadraticCell := [cell84, cell85, cell86, cell87, cell88, cell89, cell90, cell91, cell92, cell93, cell94, cell95]
theorem part7_ok (c : QuadraticCell) (h : c ∈ part7) : c.linearCheck = true ∨ c.check = true := by
  simp only [part7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell84_ok
  · exact cell85_ok
  · exact cell86_ok
  · exact cell87_ok
  · exact cell88_ok
  · exact cell89_ok
  · exact cell90_ok
  · exact cell91_ok
  · exact cell92_ok
  · exact cell93_ok
  · exact cell94_ok
  · exact cell95_ok

def part8 : List QuadraticCell := [cell96, cell97, cell98, cell99, cell100, cell101, cell102, cell103, cell104, cell105, cell106, cell107]
theorem part8_ok (c : QuadraticCell) (h : c ∈ part8) : c.linearCheck = true ∨ c.check = true := by
  simp only [part8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell96_ok
  · exact cell97_ok
  · exact cell98_ok
  · exact cell99_ok
  · exact cell100_ok
  · exact cell101_ok
  · exact cell102_ok
  · exact cell103_ok
  · exact cell104_ok
  · exact cell105_ok
  · exact cell106_ok
  · exact cell107_ok

def part9 : List QuadraticCell := [cell108, cell109, cell110, cell111, cell112, cell113, cell114, cell115, cell116, cell117, cell118, cell119]
theorem part9_ok (c : QuadraticCell) (h : c ∈ part9) : c.linearCheck = true ∨ c.check = true := by
  simp only [part9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell108_ok
  · exact cell109_ok
  · exact cell110_ok
  · exact cell111_ok
  · exact cell112_ok
  · exact cell113_ok
  · exact cell114_ok
  · exact cell115_ok
  · exact cell116_ok
  · exact cell117_ok
  · exact cell118_ok
  · exact cell119_ok

def part10 : List QuadraticCell := [cell120, cell121, cell122, cell123, cell124, cell125, cell126, cell127, cell128, cell129, cell130, cell131]
theorem part10_ok (c : QuadraticCell) (h : c ∈ part10) : c.linearCheck = true ∨ c.check = true := by
  simp only [part10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell120_ok
  · exact cell121_ok
  · exact cell122_ok
  · exact cell123_ok
  · exact cell124_ok
  · exact cell125_ok
  · exact cell126_ok
  · exact cell127_ok
  · exact cell128_ok
  · exact cell129_ok
  · exact cell130_ok
  · exact cell131_ok

def part11 : List QuadraticCell := [cell132, cell133, cell134, cell135, cell136, cell137, cell138, cell139, cell140, cell141, cell142, cell143]
theorem part11_ok (c : QuadraticCell) (h : c ∈ part11) : c.linearCheck = true ∨ c.check = true := by
  simp only [part11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell132_ok
  · exact cell133_ok
  · exact cell134_ok
  · exact cell135_ok
  · exact cell136_ok
  · exact cell137_ok
  · exact cell138_ok
  · exact cell139_ok
  · exact cell140_ok
  · exact cell141_ok
  · exact cell142_ok
  · exact cell143_ok

def part12 : List QuadraticCell := [cell144, cell145, cell146, cell147, cell148, cell149, cell150, cell151, cell152, cell153, cell154, cell155]
theorem part12_ok (c : QuadraticCell) (h : c ∈ part12) : c.linearCheck = true ∨ c.check = true := by
  simp only [part12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell144_ok
  · exact cell145_ok
  · exact cell146_ok
  · exact cell147_ok
  · exact cell148_ok
  · exact cell149_ok
  · exact cell150_ok
  · exact cell151_ok
  · exact cell152_ok
  · exact cell153_ok
  · exact cell154_ok
  · exact cell155_ok

def part13 : List QuadraticCell := [cell156, cell157, cell158, cell159, cell160, cell161, cell162, cell163, cell164, cell165, cell166, cell167]
theorem part13_ok (c : QuadraticCell) (h : c ∈ part13) : c.linearCheck = true ∨ c.check = true := by
  simp only [part13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell156_ok
  · exact cell157_ok
  · exact cell158_ok
  · exact cell159_ok
  · exact cell160_ok
  · exact cell161_ok
  · exact cell162_ok
  · exact cell163_ok
  · exact cell164_ok
  · exact cell165_ok
  · exact cell166_ok
  · exact cell167_ok

def part14 : List QuadraticCell := [cell168, cell169, cell170, cell171, cell172, cell173, cell174, cell175, cell176, cell177, cell178, cell179]
theorem part14_ok (c : QuadraticCell) (h : c ∈ part14) : c.linearCheck = true ∨ c.check = true := by
  simp only [part14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell168_ok
  · exact cell169_ok
  · exact cell170_ok
  · exact cell171_ok
  · exact cell172_ok
  · exact cell173_ok
  · exact cell174_ok
  · exact cell175_ok
  · exact cell176_ok
  · exact cell177_ok
  · exact cell178_ok
  · exact cell179_ok

def part15 : List QuadraticCell := [cell180, cell181, cell182, cell183, cell184, cell185, cell186, cell187, cell188, cell189, cell190, cell191]
theorem part15_ok (c : QuadraticCell) (h : c ∈ part15) : c.linearCheck = true ∨ c.check = true := by
  simp only [part15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell180_ok
  · exact cell181_ok
  · exact cell182_ok
  · exact cell183_ok
  · exact cell184_ok
  · exact cell185_ok
  · exact cell186_ok
  · exact cell187_ok
  · exact cell188_ok
  · exact cell189_ok
  · exact cell190_ok
  · exact cell191_ok

def part16 : List QuadraticCell := [cell192, cell193, cell194, cell195, cell196, cell197, cell198, cell199, cell200, cell201, cell202, cell203]
theorem part16_ok (c : QuadraticCell) (h : c ∈ part16) : c.linearCheck = true ∨ c.check = true := by
  simp only [part16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell192_ok
  · exact cell193_ok
  · exact cell194_ok
  · exact cell195_ok
  · exact cell196_ok
  · exact cell197_ok
  · exact cell198_ok
  · exact cell199_ok
  · exact cell200_ok
  · exact cell201_ok
  · exact cell202_ok
  · exact cell203_ok

def part17 : List QuadraticCell := [cell204, cell205, cell206, cell207, cell208, cell209, cell210, cell211, cell212, cell213, cell214, cell215]
theorem part17_ok (c : QuadraticCell) (h : c ∈ part17) : c.linearCheck = true ∨ c.check = true := by
  simp only [part17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell204_ok
  · exact cell205_ok
  · exact cell206_ok
  · exact cell207_ok
  · exact cell208_ok
  · exact cell209_ok
  · exact cell210_ok
  · exact cell211_ok
  · exact cell212_ok
  · exact cell213_ok
  · exact cell214_ok
  · exact cell215_ok

def part18 : List QuadraticCell := [cell216, cell217, cell218, cell219, cell220, cell221, cell222, cell223, cell224, cell225, cell226, cell227]
theorem part18_ok (c : QuadraticCell) (h : c ∈ part18) : c.linearCheck = true ∨ c.check = true := by
  simp only [part18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell216_ok
  · exact cell217_ok
  · exact cell218_ok
  · exact cell219_ok
  · exact cell220_ok
  · exact cell221_ok
  · exact cell222_ok
  · exact cell223_ok
  · exact cell224_ok
  · exact cell225_ok
  · exact cell226_ok
  · exact cell227_ok

def part19 : List QuadraticCell := [cell228, cell229, cell230, cell231, cell232, cell233, cell234, cell235, cell236, cell237, cell238, cell239]
theorem part19_ok (c : QuadraticCell) (h : c ∈ part19) : c.linearCheck = true ∨ c.check = true := by
  simp only [part19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell228_ok
  · exact cell229_ok
  · exact cell230_ok
  · exact cell231_ok
  · exact cell232_ok
  · exact cell233_ok
  · exact cell234_ok
  · exact cell235_ok
  · exact cell236_ok
  · exact cell237_ok
  · exact cell238_ok
  · exact cell239_ok

def part20 : List QuadraticCell := [cell240, cell241, cell242, cell243, cell244, cell245, cell246, cell247, cell248, cell249, cell250, cell251]
theorem part20_ok (c : QuadraticCell) (h : c ∈ part20) : c.linearCheck = true ∨ c.check = true := by
  simp only [part20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell240_ok
  · exact cell241_ok
  · exact cell242_ok
  · exact cell243_ok
  · exact cell244_ok
  · exact cell245_ok
  · exact cell246_ok
  · exact cell247_ok
  · exact cell248_ok
  · exact cell249_ok
  · exact cell250_ok
  · exact cell251_ok

def part21 : List QuadraticCell := [cell252, cell253, cell254, cell255, cell256, cell257, cell258, cell259, cell260, cell261, cell262, cell263]
theorem part21_ok (c : QuadraticCell) (h : c ∈ part21) : c.linearCheck = true ∨ c.check = true := by
  simp only [part21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell252_ok
  · exact cell253_ok
  · exact cell254_ok
  · exact cell255_ok
  · exact cell256_ok
  · exact cell257_ok
  · exact cell258_ok
  · exact cell259_ok
  · exact cell260_ok
  · exact cell261_ok
  · exact cell262_ok
  · exact cell263_ok

def part22 : List QuadraticCell := [cell264, cell265, cell266, cell267, cell268, cell269, cell270, cell271, cell272, cell273, cell274, cell275]
theorem part22_ok (c : QuadraticCell) (h : c ∈ part22) : c.linearCheck = true ∨ c.check = true := by
  simp only [part22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell264_ok
  · exact cell265_ok
  · exact cell266_ok
  · exact cell267_ok
  · exact cell268_ok
  · exact cell269_ok
  · exact cell270_ok
  · exact cell271_ok
  · exact cell272_ok
  · exact cell273_ok
  · exact cell274_ok
  · exact cell275_ok

def part23 : List QuadraticCell := [cell276, cell277, cell278, cell279, cell280, cell281, cell282, cell283, cell284, cell285, cell286, cell287]
theorem part23_ok (c : QuadraticCell) (h : c ∈ part23) : c.linearCheck = true ∨ c.check = true := by
  simp only [part23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell276_ok
  · exact cell277_ok
  · exact cell278_ok
  · exact cell279_ok
  · exact cell280_ok
  · exact cell281_ok
  · exact cell282_ok
  · exact cell283_ok
  · exact cell284_ok
  · exact cell285_ok
  · exact cell286_ok
  · exact cell287_ok

def part24 : List QuadraticCell := [cell288, cell289, cell290, cell291, cell292, cell293, cell294, cell295, cell296, cell297, cell298, cell299]
theorem part24_ok (c : QuadraticCell) (h : c ∈ part24) : c.linearCheck = true ∨ c.check = true := by
  simp only [part24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell288_ok
  · exact cell289_ok
  · exact cell290_ok
  · exact cell291_ok
  · exact cell292_ok
  · exact cell293_ok
  · exact cell294_ok
  · exact cell295_ok
  · exact cell296_ok
  · exact cell297_ok
  · exact cell298_ok
  · exact cell299_ok

def part25 : List QuadraticCell := [cell300, cell301, cell302, cell303, cell304, cell305, cell306, cell307, cell308, cell309, cell310, cell311]
theorem part25_ok (c : QuadraticCell) (h : c ∈ part25) : c.linearCheck = true ∨ c.check = true := by
  simp only [part25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell300_ok
  · exact cell301_ok
  · exact cell302_ok
  · exact cell303_ok
  · exact cell304_ok
  · exact cell305_ok
  · exact cell306_ok
  · exact cell307_ok
  · exact cell308_ok
  · exact cell309_ok
  · exact cell310_ok
  · exact cell311_ok

def part26 : List QuadraticCell := [cell312, cell313, cell314, cell315, cell316, cell317, cell318, cell319, cell320, cell321, cell322, cell323]
theorem part26_ok (c : QuadraticCell) (h : c ∈ part26) : c.linearCheck = true ∨ c.check = true := by
  simp only [part26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell312_ok
  · exact cell313_ok
  · exact cell314_ok
  · exact cell315_ok
  · exact cell316_ok
  · exact cell317_ok
  · exact cell318_ok
  · exact cell319_ok
  · exact cell320_ok
  · exact cell321_ok
  · exact cell322_ok
  · exact cell323_ok

def part27 : List QuadraticCell := [cell324, cell325, cell326, cell327, cell328, cell329, cell330, cell331, cell332, cell333, cell334, cell335]
theorem part27_ok (c : QuadraticCell) (h : c ∈ part27) : c.linearCheck = true ∨ c.check = true := by
  simp only [part27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell324_ok
  · exact cell325_ok
  · exact cell326_ok
  · exact cell327_ok
  · exact cell328_ok
  · exact cell329_ok
  · exact cell330_ok
  · exact cell331_ok
  · exact cell332_ok
  · exact cell333_ok
  · exact cell334_ok
  · exact cell335_ok

def part28 : List QuadraticCell := [cell336, cell337, cell338, cell339, cell340, cell341, cell342, cell343, cell344, cell345, cell346, cell347]
theorem part28_ok (c : QuadraticCell) (h : c ∈ part28) : c.linearCheck = true ∨ c.check = true := by
  simp only [part28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell336_ok
  · exact cell337_ok
  · exact cell338_ok
  · exact cell339_ok
  · exact cell340_ok
  · exact cell341_ok
  · exact cell342_ok
  · exact cell343_ok
  · exact cell344_ok
  · exact cell345_ok
  · exact cell346_ok
  · exact cell347_ok

def part29 : List QuadraticCell := [cell348, cell349, cell350, cell351, cell352, cell353, cell354, cell355, cell356, cell357, cell358, cell359]
theorem part29_ok (c : QuadraticCell) (h : c ∈ part29) : c.linearCheck = true ∨ c.check = true := by
  simp only [part29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell348_ok
  · exact cell349_ok
  · exact cell350_ok
  · exact cell351_ok
  · exact cell352_ok
  · exact cell353_ok
  · exact cell354_ok
  · exact cell355_ok
  · exact cell356_ok
  · exact cell357_ok
  · exact cell358_ok
  · exact cell359_ok

def part30 : List QuadraticCell := [cell360, cell361, cell362, cell363, cell364, cell365, cell366, cell367, cell368, cell369, cell370, cell371]
theorem part30_ok (c : QuadraticCell) (h : c ∈ part30) : c.linearCheck = true ∨ c.check = true := by
  simp only [part30, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell360_ok
  · exact cell361_ok
  · exact cell362_ok
  · exact cell363_ok
  · exact cell364_ok
  · exact cell365_ok
  · exact cell366_ok
  · exact cell367_ok
  · exact cell368_ok
  · exact cell369_ok
  · exact cell370_ok
  · exact cell371_ok

def part31 : List QuadraticCell := [cell372, cell373, cell374, cell375, cell376, cell377, cell378, cell379, cell380, cell381, cell382, cell383]
theorem part31_ok (c : QuadraticCell) (h : c ∈ part31) : c.linearCheck = true ∨ c.check = true := by
  simp only [part31, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell372_ok
  · exact cell373_ok
  · exact cell374_ok
  · exact cell375_ok
  · exact cell376_ok
  · exact cell377_ok
  · exact cell378_ok
  · exact cell379_ok
  · exact cell380_ok
  · exact cell381_ok
  · exact cell382_ok
  · exact cell383_ok

def part32 : List QuadraticCell := [cell384, cell385, cell386, cell387, cell388, cell389, cell390, cell391, cell392, cell393, cell394, cell395]
theorem part32_ok (c : QuadraticCell) (h : c ∈ part32) : c.linearCheck = true ∨ c.check = true := by
  simp only [part32, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell384_ok
  · exact cell385_ok
  · exact cell386_ok
  · exact cell387_ok
  · exact cell388_ok
  · exact cell389_ok
  · exact cell390_ok
  · exact cell391_ok
  · exact cell392_ok
  · exact cell393_ok
  · exact cell394_ok
  · exact cell395_ok

def part33 : List QuadraticCell := [cell396, cell397, cell398, cell399, cell400, cell401, cell402, cell403, cell404, cell405, cell406, cell407]
theorem part33_ok (c : QuadraticCell) (h : c ∈ part33) : c.linearCheck = true ∨ c.check = true := by
  simp only [part33, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell396_ok
  · exact cell397_ok
  · exact cell398_ok
  · exact cell399_ok
  · exact cell400_ok
  · exact cell401_ok
  · exact cell402_ok
  · exact cell403_ok
  · exact cell404_ok
  · exact cell405_ok
  · exact cell406_ok
  · exact cell407_ok

def part34 : List QuadraticCell := [cell408, cell409, cell410, cell411, cell412, cell413, cell414, cell415, cell416, cell417, cell418, cell419]
theorem part34_ok (c : QuadraticCell) (h : c ∈ part34) : c.linearCheck = true ∨ c.check = true := by
  simp only [part34, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell408_ok
  · exact cell409_ok
  · exact cell410_ok
  · exact cell411_ok
  · exact cell412_ok
  · exact cell413_ok
  · exact cell414_ok
  · exact cell415_ok
  · exact cell416_ok
  · exact cell417_ok
  · exact cell418_ok
  · exact cell419_ok

def part35 : List QuadraticCell := [cell420, cell421, cell422, cell423, cell424, cell425, cell426, cell427, cell428, cell429, cell430, cell431]
theorem part35_ok (c : QuadraticCell) (h : c ∈ part35) : c.linearCheck = true ∨ c.check = true := by
  simp only [part35, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell420_ok
  · exact cell421_ok
  · exact cell422_ok
  · exact cell423_ok
  · exact cell424_ok
  · exact cell425_ok
  · exact cell426_ok
  · exact cell427_ok
  · exact cell428_ok
  · exact cell429_ok
  · exact cell430_ok
  · exact cell431_ok

def part36 : List QuadraticCell := [cell432, cell433, cell434, cell435, cell436, cell437, cell438, cell439, cell440, cell441, cell442, cell443]
theorem part36_ok (c : QuadraticCell) (h : c ∈ part36) : c.linearCheck = true ∨ c.check = true := by
  simp only [part36, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell432_ok
  · exact cell433_ok
  · exact cell434_ok
  · exact cell435_ok
  · exact cell436_ok
  · exact cell437_ok
  · exact cell438_ok
  · exact cell439_ok
  · exact cell440_ok
  · exact cell441_ok
  · exact cell442_ok
  · exact cell443_ok

def part37 : List QuadraticCell := [cell444, cell445, cell446, cell447, cell448, cell449, cell450, cell451, cell452, cell453, cell454, cell455]
theorem part37_ok (c : QuadraticCell) (h : c ∈ part37) : c.linearCheck = true ∨ c.check = true := by
  simp only [part37, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell444_ok
  · exact cell445_ok
  · exact cell446_ok
  · exact cell447_ok
  · exact cell448_ok
  · exact cell449_ok
  · exact cell450_ok
  · exact cell451_ok
  · exact cell452_ok
  · exact cell453_ok
  · exact cell454_ok
  · exact cell455_ok

def part38 : List QuadraticCell := [cell456, cell457, cell458, cell459, cell460, cell461, cell462, cell463, cell464, cell465, cell466, cell467]
theorem part38_ok (c : QuadraticCell) (h : c ∈ part38) : c.linearCheck = true ∨ c.check = true := by
  simp only [part38, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell456_ok
  · exact cell457_ok
  · exact cell458_ok
  · exact cell459_ok
  · exact cell460_ok
  · exact cell461_ok
  · exact cell462_ok
  · exact cell463_ok
  · exact cell464_ok
  · exact cell465_ok
  · exact cell466_ok
  · exact cell467_ok

def part39 : List QuadraticCell := [cell468, cell469, cell470, cell471, cell472, cell473, cell474, cell475, cell476, cell477, cell478, cell479]
theorem part39_ok (c : QuadraticCell) (h : c ∈ part39) : c.linearCheck = true ∨ c.check = true := by
  simp only [part39, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell468_ok
  · exact cell469_ok
  · exact cell470_ok
  · exact cell471_ok
  · exact cell472_ok
  · exact cell473_ok
  · exact cell474_ok
  · exact cell475_ok
  · exact cell476_ok
  · exact cell477_ok
  · exact cell478_ok
  · exact cell479_ok

def part40 : List QuadraticCell := [cell480, cell481, cell482, cell483, cell484, cell485, cell486, cell487, cell488, cell489, cell490, cell491]
theorem part40_ok (c : QuadraticCell) (h : c ∈ part40) : c.linearCheck = true ∨ c.check = true := by
  simp only [part40, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell480_ok
  · exact cell481_ok
  · exact cell482_ok
  · exact cell483_ok
  · exact cell484_ok
  · exact cell485_ok
  · exact cell486_ok
  · exact cell487_ok
  · exact cell488_ok
  · exact cell489_ok
  · exact cell490_ok
  · exact cell491_ok

def part41 : List QuadraticCell := [cell492, cell493, cell494, cell495, cell496, cell497, cell498, cell499, cell500, cell501, cell502, cell503]
theorem part41_ok (c : QuadraticCell) (h : c ∈ part41) : c.linearCheck = true ∨ c.check = true := by
  simp only [part41, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell492_ok
  · exact cell493_ok
  · exact cell494_ok
  · exact cell495_ok
  · exact cell496_ok
  · exact cell497_ok
  · exact cell498_ok
  · exact cell499_ok
  · exact cell500_ok
  · exact cell501_ok
  · exact cell502_ok
  · exact cell503_ok

def part42 : List QuadraticCell := [cell504, cell505, cell506, cell507, cell508, cell509, cell510, cell511, cell512, cell513, cell514, cell515]
theorem part42_ok (c : QuadraticCell) (h : c ∈ part42) : c.linearCheck = true ∨ c.check = true := by
  simp only [part42, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell504_ok
  · exact cell505_ok
  · exact cell506_ok
  · exact cell507_ok
  · exact cell508_ok
  · exact cell509_ok
  · exact cell510_ok
  · exact cell511_ok
  · exact cell512_ok
  · exact cell513_ok
  · exact cell514_ok
  · exact cell515_ok

def part43 : List QuadraticCell := [cell516, cell517, cell518, cell519, cell520, cell521, cell522, cell523, cell524, cell525, cell526, cell527]
theorem part43_ok (c : QuadraticCell) (h : c ∈ part43) : c.linearCheck = true ∨ c.check = true := by
  simp only [part43, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell516_ok
  · exact cell517_ok
  · exact cell518_ok
  · exact cell519_ok
  · exact cell520_ok
  · exact cell521_ok
  · exact cell522_ok
  · exact cell523_ok
  · exact cell524_ok
  · exact cell525_ok
  · exact cell526_ok
  · exact cell527_ok

def part44 : List QuadraticCell := [cell528, cell529, cell530, cell531, cell532, cell533, cell534, cell535, cell536, cell537, cell538, cell539]
theorem part44_ok (c : QuadraticCell) (h : c ∈ part44) : c.linearCheck = true ∨ c.check = true := by
  simp only [part44, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell528_ok
  · exact cell529_ok
  · exact cell530_ok
  · exact cell531_ok
  · exact cell532_ok
  · exact cell533_ok
  · exact cell534_ok
  · exact cell535_ok
  · exact cell536_ok
  · exact cell537_ok
  · exact cell538_ok
  · exact cell539_ok

def part45 : List QuadraticCell := [cell540, cell541, cell542, cell543, cell544, cell545, cell546, cell547, cell548, cell549, cell550, cell551]
theorem part45_ok (c : QuadraticCell) (h : c ∈ part45) : c.linearCheck = true ∨ c.check = true := by
  simp only [part45, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell540_ok
  · exact cell541_ok
  · exact cell542_ok
  · exact cell543_ok
  · exact cell544_ok
  · exact cell545_ok
  · exact cell546_ok
  · exact cell547_ok
  · exact cell548_ok
  · exact cell549_ok
  · exact cell550_ok
  · exact cell551_ok

def part46 : List QuadraticCell := [cell552, cell553, cell554, cell555, cell556, cell557, cell558, cell559, cell560, cell561, cell562, cell563]
theorem part46_ok (c : QuadraticCell) (h : c ∈ part46) : c.linearCheck = true ∨ c.check = true := by
  simp only [part46, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell552_ok
  · exact cell553_ok
  · exact cell554_ok
  · exact cell555_ok
  · exact cell556_ok
  · exact cell557_ok
  · exact cell558_ok
  · exact cell559_ok
  · exact cell560_ok
  · exact cell561_ok
  · exact cell562_ok
  · exact cell563_ok

def part47 : List QuadraticCell := [cell564, cell565, cell566, cell567, cell568, cell569, cell570, cell571, cell572, cell573, cell574, cell575]
theorem part47_ok (c : QuadraticCell) (h : c ∈ part47) : c.linearCheck = true ∨ c.check = true := by
  simp only [part47, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell564_ok
  · exact cell565_ok
  · exact cell566_ok
  · exact cell567_ok
  · exact cell568_ok
  · exact cell569_ok
  · exact cell570_ok
  · exact cell571_ok
  · exact cell572_ok
  · exact cell573_ok
  · exact cell574_ok
  · exact cell575_ok

def part48 : List QuadraticCell := [cell576, cell577, cell578, cell579, cell580, cell581, cell582, cell583, cell584, cell585, cell586, cell587]
theorem part48_ok (c : QuadraticCell) (h : c ∈ part48) : c.linearCheck = true ∨ c.check = true := by
  simp only [part48, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell576_ok
  · exact cell577_ok
  · exact cell578_ok
  · exact cell579_ok
  · exact cell580_ok
  · exact cell581_ok
  · exact cell582_ok
  · exact cell583_ok
  · exact cell584_ok
  · exact cell585_ok
  · exact cell586_ok
  · exact cell587_ok

def part49 : List QuadraticCell := [cell588, cell589, cell590, cell591, cell592, cell593, cell594, cell595, cell596, cell597, cell598, cell599]
theorem part49_ok (c : QuadraticCell) (h : c ∈ part49) : c.linearCheck = true ∨ c.check = true := by
  simp only [part49, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell588_ok
  · exact cell589_ok
  · exact cell590_ok
  · exact cell591_ok
  · exact cell592_ok
  · exact cell593_ok
  · exact cell594_ok
  · exact cell595_ok
  · exact cell596_ok
  · exact cell597_ok
  · exact cell598_ok
  · exact cell599_ok

def part50 : List QuadraticCell := [cell600, cell601, cell602, cell603, cell604, cell605, cell606, cell607, cell608, cell609, cell610, cell611]
theorem part50_ok (c : QuadraticCell) (h : c ∈ part50) : c.linearCheck = true ∨ c.check = true := by
  simp only [part50, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell600_ok
  · exact cell601_ok
  · exact cell602_ok
  · exact cell603_ok
  · exact cell604_ok
  · exact cell605_ok
  · exact cell606_ok
  · exact cell607_ok
  · exact cell608_ok
  · exact cell609_ok
  · exact cell610_ok
  · exact cell611_ok

def part51 : List QuadraticCell := [cell612, cell613, cell614, cell615, cell616, cell617, cell618, cell619, cell620, cell621, cell622, cell623]
theorem part51_ok (c : QuadraticCell) (h : c ∈ part51) : c.linearCheck = true ∨ c.check = true := by
  simp only [part51, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell612_ok
  · exact cell613_ok
  · exact cell614_ok
  · exact cell615_ok
  · exact cell616_ok
  · exact cell617_ok
  · exact cell618_ok
  · exact cell619_ok
  · exact cell620_ok
  · exact cell621_ok
  · exact cell622_ok
  · exact cell623_ok

def part52 : List QuadraticCell := [cell624, cell625, cell626, cell627, cell628, cell629, cell630, cell631, cell632, cell633, cell634, cell635]
theorem part52_ok (c : QuadraticCell) (h : c ∈ part52) : c.linearCheck = true ∨ c.check = true := by
  simp only [part52, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell624_ok
  · exact cell625_ok
  · exact cell626_ok
  · exact cell627_ok
  · exact cell628_ok
  · exact cell629_ok
  · exact cell630_ok
  · exact cell631_ok
  · exact cell632_ok
  · exact cell633_ok
  · exact cell634_ok
  · exact cell635_ok

def part53 : List QuadraticCell := [cell636, cell637, cell638, cell639, cell640, cell641, cell642, cell643, cell644, cell645, cell646, cell647]
theorem part53_ok (c : QuadraticCell) (h : c ∈ part53) : c.linearCheck = true ∨ c.check = true := by
  simp only [part53, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell636_ok
  · exact cell637_ok
  · exact cell638_ok
  · exact cell639_ok
  · exact cell640_ok
  · exact cell641_ok
  · exact cell642_ok
  · exact cell643_ok
  · exact cell644_ok
  · exact cell645_ok
  · exact cell646_ok
  · exact cell647_ok

def part54 : List QuadraticCell := [cell648, cell649, cell650, cell651, cell652, cell653, cell654, cell655, cell656, cell657, cell658, cell659]
theorem part54_ok (c : QuadraticCell) (h : c ∈ part54) : c.linearCheck = true ∨ c.check = true := by
  simp only [part54, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell648_ok
  · exact cell649_ok
  · exact cell650_ok
  · exact cell651_ok
  · exact cell652_ok
  · exact cell653_ok
  · exact cell654_ok
  · exact cell655_ok
  · exact cell656_ok
  · exact cell657_ok
  · exact cell658_ok
  · exact cell659_ok

def part55 : List QuadraticCell := [cell660, cell661, cell662, cell663, cell664, cell665, cell666, cell667, cell668, cell669, cell670, cell671]
theorem part55_ok (c : QuadraticCell) (h : c ∈ part55) : c.linearCheck = true ∨ c.check = true := by
  simp only [part55, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell660_ok
  · exact cell661_ok
  · exact cell662_ok
  · exact cell663_ok
  · exact cell664_ok
  · exact cell665_ok
  · exact cell666_ok
  · exact cell667_ok
  · exact cell668_ok
  · exact cell669_ok
  · exact cell670_ok
  · exact cell671_ok

def part56 : List QuadraticCell := [cell672, cell673, cell674, cell675, cell676, cell677, cell678, cell679, cell680, cell681, cell682, cell683]
theorem part56_ok (c : QuadraticCell) (h : c ∈ part56) : c.linearCheck = true ∨ c.check = true := by
  simp only [part56, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell672_ok
  · exact cell673_ok
  · exact cell674_ok
  · exact cell675_ok
  · exact cell676_ok
  · exact cell677_ok
  · exact cell678_ok
  · exact cell679_ok
  · exact cell680_ok
  · exact cell681_ok
  · exact cell682_ok
  · exact cell683_ok

def part57 : List QuadraticCell := [cell684, cell685, cell686, cell687, cell688, cell689, cell690, cell691, cell692, cell693, cell694, cell695]
theorem part57_ok (c : QuadraticCell) (h : c ∈ part57) : c.linearCheck = true ∨ c.check = true := by
  simp only [part57, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell684_ok
  · exact cell685_ok
  · exact cell686_ok
  · exact cell687_ok
  · exact cell688_ok
  · exact cell689_ok
  · exact cell690_ok
  · exact cell691_ok
  · exact cell692_ok
  · exact cell693_ok
  · exact cell694_ok
  · exact cell695_ok

def part58 : List QuadraticCell := [cell696, cell697, cell698, cell699, cell700, cell701, cell702, cell703, cell704, cell705, cell706, cell707]
theorem part58_ok (c : QuadraticCell) (h : c ∈ part58) : c.linearCheck = true ∨ c.check = true := by
  simp only [part58, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell696_ok
  · exact cell697_ok
  · exact cell698_ok
  · exact cell699_ok
  · exact cell700_ok
  · exact cell701_ok
  · exact cell702_ok
  · exact cell703_ok
  · exact cell704_ok
  · exact cell705_ok
  · exact cell706_ok
  · exact cell707_ok

def part59 : List QuadraticCell := [cell708, cell709, cell710, cell711, cell712, cell713, cell714, cell715, cell716, cell717, cell718, cell719]
theorem part59_ok (c : QuadraticCell) (h : c ∈ part59) : c.linearCheck = true ∨ c.check = true := by
  simp only [part59, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell708_ok
  · exact cell709_ok
  · exact cell710_ok
  · exact cell711_ok
  · exact cell712_ok
  · exact cell713_ok
  · exact cell714_ok
  · exact cell715_ok
  · exact cell716_ok
  · exact cell717_ok
  · exact cell718_ok
  · exact cell719_ok

def part60 : List QuadraticCell := [cell720, cell721, cell722, cell723, cell724, cell725, cell726, cell727, cell728, cell729, cell730, cell731]
theorem part60_ok (c : QuadraticCell) (h : c ∈ part60) : c.linearCheck = true ∨ c.check = true := by
  simp only [part60, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell720_ok
  · exact cell721_ok
  · exact cell722_ok
  · exact cell723_ok
  · exact cell724_ok
  · exact cell725_ok
  · exact cell726_ok
  · exact cell727_ok
  · exact cell728_ok
  · exact cell729_ok
  · exact cell730_ok
  · exact cell731_ok

def part61 : List QuadraticCell := [cell732, cell733, cell734, cell735, cell736, cell737, cell738, cell739, cell740, cell741, cell742, cell743]
theorem part61_ok (c : QuadraticCell) (h : c ∈ part61) : c.linearCheck = true ∨ c.check = true := by
  simp only [part61, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell732_ok
  · exact cell733_ok
  · exact cell734_ok
  · exact cell735_ok
  · exact cell736_ok
  · exact cell737_ok
  · exact cell738_ok
  · exact cell739_ok
  · exact cell740_ok
  · exact cell741_ok
  · exact cell742_ok
  · exact cell743_ok

def part62 : List QuadraticCell := [cell744, cell745, cell746]
theorem part62_ok (c : QuadraticCell) (h : c ∈ part62) : c.linearCheck = true ∨ c.check = true := by
  simp only [part62, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact cell744_ok
  · exact cell745_ok
  · exact cell746_ok

def groups : List (List QuadraticCell) := [part0, part1, part2, part3, part4, part5, part6, part7, part8, part9, part10, part11, part12, part13, part14, part15, part16, part17, part18, part19, part20, part21, part22, part23, part24, part25, part26, part27, part28, part29, part30, part31, part32, part33, part34, part35, part36, part37, part38, part39, part40, part41, part42, part43, part44, part45, part46, part47, part48, part49, part50, part51, part52, part53, part54, part55, part56, part57, part58, part59, part60, part61, part62]
theorem all_physical (c : QuadraticCell) (h : c ∈ groups.flatten) (θ : Fin 5 → ℝ)
    (hθ : ∀ i, |θ i - (2*(c.digits i : ℝ)+1)*Real.pi/c.level| ≤ Real.pi/c.level) :
    Complex.normSq (1 + ∑ i, TaoQuadratic.rot (θ i)) ≠ 6 := by
  apply c.physical_either _ θ hθ
  obtain ⟨g, hg, hc⟩ := List.mem_flatten.mp h
  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact part32_ok c hc
  · exact part33_ok c hc
  · exact part34_ok c hc
  · exact part35_ok c hc
  · exact part36_ok c hc
  · exact part37_ok c hc
  · exact part38_ok c hc
  · exact part39_ok c hc
  · exact part40_ok c hc
  · exact part41_ok c hc
  · exact part42_ok c hc
  · exact part43_ok c hc
  · exact part44_ok c hc
  · exact part45_ok c hc
  · exact part46_ok c hc
  · exact part47_ok c hc
  · exact part48_ok c hc
  · exact part49_ok c hc
  · exact part50_ok c hc
  · exact part51_ok c hc
  · exact part52_ok c hc
  · exact part53_ok c hc
  · exact part54_ok c hc
  · exact part55_ok c hc
  · exact part56_ok c hc
  · exact part57_ok c hc
  · exact part58_ok c hc
  · exact part59_ok c hc
  · exact part60_ok c hc
  · exact part61_ok c hc
  · exact part62_ok c hc
run_cmd
  for ax in (← Lean.collectAxioms ``all_physical) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in the physical profile batch: {ax}"
end Profiles12_0_747
end QatlibOpenQuestions.MUB6.TaoPhaseGrid
