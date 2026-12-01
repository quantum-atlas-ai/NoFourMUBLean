import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasSignedEnclosure
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
open QatlibOpenQuestions.MUB6.SeedAtlas.ObservedSides

#print axioms both
#print axioms from_matched_center
#print axioms chart_continuousOn
#print axioms signed_enclosure
#print axioms published_signed_enclosure
run_cmd do
  for n in [``axes,``both,``continuous_side,``row_column_witness,``joined_center_blocks,``from_matched_center,
      ``source_domain,``source_phase_error,``chart_continuousOn,``physical_representative,``signed_enclosure,``published_signed_enclosure] do
    for a in ← Lean.collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains a do
        throwError "{n} uses {a}"
