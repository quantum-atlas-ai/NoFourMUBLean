module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasForcedCompletion
public import Mathlib.LinearAlgebra.Matrix.Notation

import Lean.Util.CollectAxioms

/-!
# Seed 3 proposed full matrix and exact right-inverse residuals
oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed3

open Matrix Orientation

abbrev I6 := Fin 6

def centerRe : Matrix I6 I6 ℤ := Matrix.of ![
  ![2147483648, 2147483648, 2147483648, 2147483648, 2147483648, 2147483648],
  ![2147483648, 1999022450, -1143826105, 1211481447, -2108970084, -2105191356],
  ![2147483648, -1104006834, -684847232, -1206209296, 2132910675, -1285330961],
  ![2147483648, -601578419, -1373858476, -1272713562, 2061418413, -960751604],
  ![2147483648, -827078684, -1046315152, 1265745216, -2146577841, 606742813],
  ![2147483648, -1613842161, 2101363318, -2145787453, -2086264811, 1597047459]]

def centerIm : Matrix I6 I6 ℤ := Matrix.of ![
  ![0, 0, 0, 0, 0, 0],
  ![0, -784598791, -1817511447, 1773132460, 404884187, 424093590],
  ![0, -1841970393, 2035355076, 1776723150, -249756027, -1720351807],
  ![0, 2061501740, -1650514740, -1729706971, -601863892, 1920583863],
  ![0, 1981824126, 1875342801, -1734812689, -62366574, -2059987664],
  ![0, -1416756683, -442671691, -85335950, 509102306, 1435662018]]

def yRe : Matrix I I ℤ := Matrix.of ![
  ![1073976628, 45915322, 1027591698],
  ![1194199739, -887293278, -306906461],
  ![5685058, 1139387891, -1145072949]]

def yIm : Matrix I I ℤ := Matrix.of ![
  ![711185173, 21239610, -732424783],
  ![491817399, 828625691, -1320443091],
  ![-3721503, 496089724, -492368221]]


def rat (a : ℤ) : ℚ := (a:ℚ)/2^31
def top (i : I) : I6 := Fin.castAdd 3 i
def bottom (i : I) : I6 := Fin.natAdd 3 i

def centerBox (eps : ℚ) (i j : I6) : CBox := boxOf (rat (centerRe i j)) (rat (centerIm i j)) eps
def centerValue (i j : I6) : ℂ := point (rat (centerRe i j)) (rat (centerIm i j))
def eBox : BoxMat := fun i j => centerBox (1/2^29) (top i) (top j)
def bBox : BoxMat := fun i j => centerBox (1/2^29) (top i) (bottom j)
def cBox : BoxMat := fun i j => centerBox (1/2^29) (bottom i) (top j)
def dBox : BoxMat := fun i j => centerBox 0 (bottom i) (bottom j)
def yBox : BoxMat := fun i j => boxOf (rat (yRe i j)) (rat (yIm i j)) 0
def dValue : Mat := fun i j => centerValue (bottom i) (bottom j)
def yValue : Mat := fun i j => point (rat (yRe i j)) (rat (yIm i j))

theorem d_value_mem : InBox dBox dValue := fun i j => point_mem (rat (centerRe (bottom i) (bottom j))) (rat (centerIm (bottom i) (bottom j)))
theorem y_value_mem : InBox yBox yValue := fun i j => point_mem (rat (yRe i j)) (rat (yIm i j))

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem residual_test : ∀ i j, mag (zeroBox-abox cBox (adjBox eBox) i j-abox dBox (adjBox bBox) i j)≤1/2^20 :=
  by decide +kernel
theorem inverse_size : ∀ i j, mag (yBox i j)≤1 := by decide +kernel
theorem inverse_residual : ∀ i j, mag (identityBox i j-abox (adjBox bBox) yBox i j)≤1/24 := by decide +kernel

theorem forced_in_box (b c e : Mat) (hb : InBox bBox b) (hc : InBox cBox c)
    (he : InBox eBox e) (det : IsUnit (bᴴ).det) :
    ∀ i j, ‖forced b c e i j-dValue i j‖≤4*((1:ℝ)/2^20) :=
  boxed_near e b c eBox bBox cBox dBox yBox dValue yValue he hb hc d_value_mem y_value_mem
    det residual_test inverse_size inverse_residual

end QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed3

run_cmd do
  for decl in [``QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed3.residual_test, ``QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed3.inverse_size, ``QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed3.inverse_residual, ``QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed3.forced_in_box] do
    let axs ← Lean.collectAxioms decl
    Lean.logInfo m!"{decl}: {axs}"
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
