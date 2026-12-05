module

public import QatlibOpenQuestions.OpenQuestions.MUB6.SeedAtlasForcedCompletion
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The first center's proposed full matrix and exact right-inverse residuals
oq_supports: mub6
-/

@[expose] public section

namespace QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed0

open Matrix Orientation

abbrev I6 := Fin 6

def centerRe : Matrix I6 I6 ℤ := Matrix.of ![
  ![2147483648, 2147483648, 2147483648, 2147483648, 2147483648, 2147483648],
  ![2147483648, 1917595000, -1108717445, 1208282301, -2058151793, -2106491711],
  ![2147483648, -1201643981, -551143905, -1199766144, 2114530356, -1309459974],
  ![2147483648, -390855683, -1423415544, -1373417153, 2003989215, -963784483],
  ![2147483648, -806771219, -1168108694, 1351796342, -2146403116, 622003039],
  ![2147483648, -1665807765, 2103901940, -2134378993, -2061448310, 1610249481]]

def centerIm : Matrix I6 I6 ℤ := Matrix.of ![
  ![0, 0, 0, 0, 0, 0],
  ![0, -966703386, -1839138833, 1775314028, 612941444, 417586746],
  ![0, -1779813968, 2075554483, 1781080351, -374763113, -1702057753],
  ![0, 2111614987, -1607972080, -1650881989, -771824619, 1919063701],
  ![0, 1990177434, 1802001137, -1668631975, -68115196, -2055431399],
  ![0, -1355275067, -430444708, -236880415, 601761484, 1420838706]]

def yRe : Matrix I I ℤ := Matrix.of ![
  ![1071006888, 54630094, 1021846667],
  ![1178508960, -805925905, -372583055],
  ![-56070413, 1157164600, -1101094186]]

def yIm : Matrix I I ℤ := Matrix.of ![
  ![712140242, 20361199, -732501441],
  ![422488999, 872918323, -1295407322],
  ![39539311, 390263999, -429803311]]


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

end QatlibOpenQuestions.MUB6.SeedAtlas.ForcedCompletion.Seed0
