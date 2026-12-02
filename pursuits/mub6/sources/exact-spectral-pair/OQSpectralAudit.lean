import MUB6.MasterProof
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Consume the exact Tao finite list and the separate certificate of the Fourier graph. -/

set_option autoImplicit false
set_option warningAsError true

namespace OQSpectralAudit

open MUB6

/-- No two different indices in the published 90-vector list have orthogonal exact coordinates. -/
theorem tao_list_no_orthogonal_pair (i j : Fin 90) (hij : i ≠ j) :
    isOrthoPair (s6Vectors.getD i.val []) (s6Vectors.getD j.val []) = false :=
  s6_no_orthogonal_pair_exact i.val j.val i.isLt j.isLt (fun h => hij (Fin.ext h))

example : f6Codes.length = 48 := f6_code_count
example : bases16.length = 16 := f6_base_count

open Lean in
run_cmd do
  for target in #[``tao_list_no_orthogonal_pair, ``s6_all_unbiased,
      ``f6_bases_valid, ``f6_no_mub_pair] do
    for axiomName in ← collectAxioms target do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{target} depends on {axiomName}"

end OQSpectralAudit
