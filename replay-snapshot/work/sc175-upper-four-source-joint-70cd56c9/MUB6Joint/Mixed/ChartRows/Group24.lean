import MUB6Joint.Mixed.SourceRow
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group24
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
namespace MUB6Joint.MixedFourier.ChartRows.Group24
open QatlibOpenQuestions.MUB6.FourierSeedReuse

private def frame2774 : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of ![![(-104765877166421/147573952589676412928), (-7896107718423399/36028797018963968), (2486444553935967/4503599627370496), (-8974017778980217/9007199254740992)], ![(-3396158949408149/4611686018427387904), (3787756147063017/9007199254740992), (2558300592301703/18014398509481984), (-1573604883434863/2251799813685248)], ![(-6752630114570985/288230376151711744), (-2401779945610797/36028797018963968), (-4669584579947361/9007199254740992), (-1411521564845313/2251799813685248)], ![(6847018717315673/288230376151711744), (-3798439101813835/72057594037927936), (-4565409973738057/9007199254740992), (-5763650295400763/9007199254740992)]]

/-- Original dyadic parameter map and orientation for published seed 2774. -/
def row2774 : SourceRow where
  entry := (2774, ⟨Group24.seed2774, Group24.seed2774_checked⟩)
  theta := ![(-568164739067487/562949953421312), (-6974837976027057/2251799813685248), (-4782381022677939/2251799813685248), (-497372695471763/18014398509481984)]
  frame := frame2774
  orient := 1
  det_ne_zero := by
    rw [Matrix.det_succ_row_zero (n := 3) frame2774]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three]
    decide +kernel

/-- The source charts in the same order as the enclosure checks. -/
def rows : List SourceRow := [row2774]

/-- The chart entries have exactly the published identifiers and checked phase witnesses. -/
theorem same_entries : rows.map SourceRow.entry = Group24.records := rfl

run_cmd do
  for decl in #[``row2774, ``same_entries] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"
end MUB6Joint.MixedFourier.ChartRows.Group24
