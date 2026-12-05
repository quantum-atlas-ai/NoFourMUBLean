import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group00
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.SideSigns.Cap2346Sides
open QatlibOpenQuestions.MUB6.FourierSeedReuse

/-- Ordered cap rows, followed by the original ascending complement. -/
def rows : Fin 6 → Fin 6 := ![2, 1, 0, 3, 4, 5]

/-- Ordered cap columns, followed by the original ascending complement. -/
def cols : Fin 6 → Fin 6 := ![5, 1, 4, 0, 2, 3]

/-- Read the original coefficient data in the prescribed corner ordering.
The side-bound calculation uses the phase table, direction coefficients and radii. -/
def reordered : Witness :=
  let source := Group00.seed2346
  { source with
    phases := fun i j => source.phases (rows i) (cols j)
    frame := { source.frame with u := fun i j k => source.frame.u (rows i) (cols j) k } }

end MUB6Joint.SideSigns.Cap2346Sides
