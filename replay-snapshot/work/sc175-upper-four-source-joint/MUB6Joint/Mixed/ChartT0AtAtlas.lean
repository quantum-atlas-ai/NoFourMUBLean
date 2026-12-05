import MUB6Joint.Mixed.Coverage97FromRootChecks
import MUB6Joint.Mixed.ChartT0
import Mathlib.Tactic.FinCases
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true

namespace MUB6Joint.MixedFourier.Checked97
open NoFourMUBs.SeedAtlas NoFourMUBs.SeedAtlas.Mixed.EdgeX
open QatlibOpenQuestions.MUB6.FourierSeedReuse
open QatlibOpenQuestions.OpenQuestions.MUB6.AtlasAffineTransfer

variable (roots : SourceTube.RootChecks)
variable (c1 : ∀ i : Fin charts.length, (charts.get i).Matched)
variable (other : (j : Fin 2775) → j ∉ Set.range ids → SeedBallCert)

/-- Exact data equality identifies a source chart with the certificate at its
published position in the assembled Fourier atlas. -/
theorem realizes_at (i : Fin charts.length) (a : RationalChart)
    (hr : (charts.get i).entry.2.val.radius = a.radius)
    (hc : ∀ j, (charts.get i).theta j = a.center j)
    (hf : ∀ j k, (charts.get i).frame j k = a.frame j k)
    (ho : ((charts.get i).orient : ℤ) = a.orientation) :
    AffineCaps.RealizesChart a (rows roots c1 other (ids i)) := by
  rw [rows_at_fourier]
  exact AffineCaps.realizes_affine a (charts.get i) (excludes_affine roots i) (c1 i) hr hc hf ho

end MUB6Joint.MixedFourier.Checked97
