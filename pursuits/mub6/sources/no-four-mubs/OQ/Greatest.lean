import NoFourMUBs.OQ.Global
import NoFourMUBs.OQ.ThreeMatrixBases
import Lean.Util.CollectAxioms

/-! The exact matrix-family maximum on the paper's native lock and its single atlas premise. -/

set_option autoImplicit false
set_option warningAsError true
namespace NoFourMUBs.OQ

theorem greatest_three_of_certificate (C : SeedAtlas.EdgeX.EdgeAtlasCertificate) :
    IsGreatest {k : ℕ | MatrixCount k} 3 := by
  exact greatest_three_of_no_four (noFourMatrixBases C)

#print axioms greatest_three_of_certificate
run_cmd
  for ax in (← Lean.collectAxioms ``greatest_three_of_certificate) do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom in the native exact maximum: {ax}"

end NoFourMUBs.OQ
