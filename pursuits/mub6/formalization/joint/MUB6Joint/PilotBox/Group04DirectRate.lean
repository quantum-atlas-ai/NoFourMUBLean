import MUB6Joint.PilotBox.DirectRateBudget
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group04
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 30000

namespace MUB6Joint.PilotBox.Group04DirectRate
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- The first four original Gram jets and the physical fifth-ray remainder. -/
def residual (r z f1 f2 f3 f4 : ℚ) : ℚ :=
  let q := (1 + 1/10^10 : ℚ) * z
  let s := (1 + 1/10^8 : ℚ) + r*q
  let fifth := 16 * (70*s^3*q + 10*s^5 + 75*q^2*s)
  f1*r + f2*r^2/2 + f3*r^3/6 + f4*r^4/24 + fifth*r^5/120

/-- The quadratic continuation parameters at the original seed 2681. -/
def input2681 : QuadraticNumeric.Entry :=
  DirectRateBudget.update
    ⟨(5764607523034235/288230376151711744), (787811453661517/288230376151711744), (503/1048576), (368457/32768), 0,
      residual (5764607523034235/288230376151711744) (368457/32768) (1/65536) (1/32768) (7134441/32768) (5509041/32768)⟩
    (1025277/65536) (7429349/65536)

/-- The direct estimates pass the scalar check at the original radius for seed 2681. -/
theorem original2681 : (QuadraticScalars.ofDirect input2681).passes = true ∧
    (QuadraticScalars.ofDirect input2681).r = Group04.seed2681.radius ∧
    (QuadraticScalars.ofDirect input2681).budget = Group04.seed2681.normal :=
  ⟨QuadraticScalars.passes _ (by unfold QuadraticNumeric.Entry.Valid; decide +kernel), rfl, rfl⟩

#print axioms original2681

/-- The quadratic continuation parameters at the original seed 2683. -/
def input2683 : QuadraticNumeric.Entry :=
  DirectRateBudget.update
    ⟨(5764607523034235/288230376151711744), (8818768680036825/2305843009213693952), (129/131072), (929183/65536), 0,
      residual (5764607523034235/288230376151711744) (929183/65536) (1/65536) (3/65536) (11354419/32768) (9234421/32768)⟩
    (1317183/65536) (11035593/65536)

/-- The direct estimates pass the scalar check at the original radius for seed 2683. -/
theorem original2683 : (QuadraticScalars.ofDirect input2683).passes = true ∧
    (QuadraticScalars.ofDirect input2683).r = Group04.seed2683.radius ∧
    (QuadraticScalars.ofDirect input2683).budget = Group04.seed2683.normal :=
  ⟨QuadraticScalars.passes _ (by unfold QuadraticNumeric.Entry.Valid; decide +kernel), rfl, rfl⟩

#print axioms original2683

/-- The quadratic continuation parameters at the original seed 2685. -/
def input2685 : QuadraticNumeric.Entry :=
  DirectRateBudget.update
    ⟨(5764607523034235/288230376151711744), (4714330476556319/1152921504606846976), (1205/1048576), (962079/65536), 0,
      residual (5764607523034235/288230376151711744) (962079/65536) (1/65536) (3/65536) (3049019/8192) (18424817/65536)⟩
    (1339143/65536) (6320241/32768)

/-- The direct estimates pass the scalar check at the original radius for seed 2685. -/
theorem original2685 : (QuadraticScalars.ofDirect input2685).passes = true ∧
    (QuadraticScalars.ofDirect input2685).r = Group04.seed2685.radius ∧
    (QuadraticScalars.ofDirect input2685).budget = Group04.seed2685.normal :=
  ⟨QuadraticScalars.passes _ (by unfold QuadraticNumeric.Entry.Valid; decide +kernel), rfl, rfl⟩

#print axioms original2685

/-- The quadratic continuation parameters at the original seed 2687. -/
def input2687 : QuadraticNumeric.Entry :=
  DirectRateBudget.update
    ⟨(5764607523034235/288230376151711744), (5262686273827783/1152921504606846976), (191/131072), (127113/8192), 0,
      residual (5764607523034235/288230376151711744) (127113/8192) (1/65536) (3/65536) (13653915/32768) (21317801/65536)⟩
    (88417/4096) (14148753/65536)

/-- The direct estimates pass the scalar check at the original radius for seed 2687. -/
theorem original2687 : (QuadraticScalars.ofDirect input2687).passes = true ∧
    (QuadraticScalars.ofDirect input2687).r = Group04.seed2687.radius ∧
    (QuadraticScalars.ofDirect input2687).budget = Group04.seed2687.normal :=
  ⟨QuadraticScalars.passes _ (by unfold QuadraticNumeric.Entry.Valid; decide +kernel), rfl, rfl⟩

#print axioms original2687

run_cmd do
  for target in #[``original2681, ``original2683, ``original2685, ``original2687] do
    for ax in ← Lean.collectAxioms target do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end MUB6Joint.PilotBox.Group04DirectRate
