import MUB6Joint.CenterNorm.Group000
import MUB6Joint.CenterNorm.Group001
import MUB6Joint.CenterNorm.Group002
import MUB6Joint.CenterNorm.Group003
import MUB6Joint.CenterNorm.Group004
import MUB6Joint.CenterNorm.Group005
import MUB6Joint.CenterNorm.Group006
import MUB6Joint.CenterNorm.Group007
import MUB6Joint.CenterNorm.Group008
import MUB6Joint.CenterNorm.Group009
import MUB6Joint.CenterNorm.Group010
import MUB6Joint.CenterNorm.Group011
import MUB6Joint.CenterNorm.Group012
import MUB6Joint.CenterNorm.Group013
import MUB6Joint.CenterNorm.Group014
import MUB6Joint.CenterNorm.Group015
import MUB6Joint.CenterNorm.Group016
import MUB6Joint.CenterNorm.Group017
import MUB6Joint.CenterNorm.Group018
import MUB6Joint.CenterNorm.Group019
import MUB6Joint.CenterNorm.Group020
import MUB6Joint.CenterNorm.Group021
import MUB6Joint.CenterNorm.Group022
import MUB6Joint.CenterNorm.Group023
import MUB6Joint.CenterNorm.Group024
import MUB6Joint.CenterNorm.Group025
import MUB6Joint.CenterNorm.Group026
import MUB6Joint.CenterNorm.Group027
import MUB6Joint.CenterNorm.Group028
import MUB6Joint.CenterNorm.Group029
import MUB6Joint.CenterNorm.Group030
import MUB6Joint.CenterNorm.Group031
import MUB6Joint.CenterNorm.Group032
import MUB6Joint.CenterNorm.Group033
import MUB6Joint.CenterNorm.Group034
import MUB6Joint.CenterNorm.Group035
import MUB6Joint.CenterNorm.Group036
import MUB6Joint.CenterNorm.Group037
import MUB6Joint.CenterNorm.Group038
import MUB6Joint.CenterNorm.Group039
import MUB6Joint.CenterNorm.Group040
import MUB6Joint.CenterNorm.Group041
import MUB6Joint.CenterNorm.Group042
import MUB6Joint.CenterNorm.Group043
import MUB6Joint.CenterNorm.Group044
import MUB6Joint.CenterNorm.Group045
import MUB6Joint.CenterNorm.Group046
import MUB6Joint.CenterNorm.Group047
import MUB6Joint.CenterNorm.Group048
import MUB6Joint.CenterNorm.Group049
import MUB6Joint.CenterNorm.Group050
import MUB6Joint.CenterNorm.Group051
import MUB6Joint.CenterNorm.Group052
import MUB6Joint.CenterNorm.Group053
import MUB6Joint.CenterNorm.Group054
import MUB6Joint.CenterNorm.Group055
import MUB6Joint.CenterNorm.Group056
import MUB6Joint.CenterNorm.Group057
import MUB6Joint.CenterNorm.Group058
import MUB6Joint.CenterNorm.Group059
import MUB6Joint.CenterNorm.Group060
import MUB6Joint.CenterNorm.Group061
import MUB6Joint.CenterNorm.Group062
import MUB6Joint.CenterNorm.Group063
import MUB6Joint.CenterNorm.Group064
import MUB6Joint.CenterNorm.Group065
import MUB6Joint.CenterNorm.Group066
import MUB6Joint.CenterNorm.Group067
import MUB6Joint.CenterNorm.Group068
import MUB6Joint.CenterNorm.Group069
import MUB6Joint.CenterNorm.Group070
import MUB6Joint.CenterNorm.Group071
import MUB6Joint.CenterNorm.Group072
import MUB6Joint.CenterNorm.Group073
import MUB6Joint.CenterNorm.Group074
import MUB6Joint.CenterNorm.Group075
import MUB6Joint.CenterNorm.Group076
import MUB6Joint.CenterNorm.Group077
import MUB6Joint.CenterNorm.Group078
import MUB6Joint.CenterNorm.Group079
import MUB6Joint.CenterNorm.Group080
import MUB6Joint.CenterNorm.Group081
import MUB6Joint.CenterNorm.Group082
import MUB6Joint.CenterNorm.Group083
import MUB6Joint.CenterNorm.Group084
import MUB6Joint.CenterNorm.Group085
import MUB6Joint.CenterNorm.Group086
import MUB6Joint.CenterNorm.Group087
import MUB6Joint.CenterNorm.Group088
import MUB6Joint.CenterNorm.Group089
import MUB6Joint.CenterNorm.Group090
import MUB6Joint.CenterNorm.Group091
import MUB6Joint.CenterNorm.Group092
import MUB6Joint.CenterNorm.Group093
import MUB6Joint.CenterNorm.Group094
import MUB6Joint.CenterNorm.Group095
import MUB6Joint.CenterNorm.Group096
import MUB6Joint.CenterNorm.Group097
import MUB6Joint.CenterNorm.Group098
import MUB6Joint.CenterNorm.Group099
import MUB6Joint.CenterNorm.Group100
import MUB6Joint.CenterNorm.Group101
import MUB6Joint.CenterNorm.Group102
import MUB6Joint.CenterNorm.Group103
import MUB6Joint.CenterNorm.Group104
import MUB6Joint.CenterNorm.Group105
import MUB6Joint.CenterNorm.Group106
import MUB6Joint.CenterNorm.Group107
import MUB6Joint.CenterNorm.Group108
import MUB6Joint.CenterNorm.Group109
import MUB6Joint.CenterNorm.Group110
import Lean.Util.CollectAxioms

set_option autoImplicit false
set_option warningAsError true
namespace MUB6Joint.CenterNorm.Whole
open NoFourMUBs.StageC NoFourMUBs.KernelAtlas Hadamard6

/-- The 111 blocks of 25 published centers, in release order. -/
def centers (k : Fin 2775) : {t : Tab // e0OK t (1/134217728) = true} :=
  let groups : Fin 111 → Fin 25 → {t : Tab // e0OK t (1/134217728) = true} :=
    ![Group000.centers,
   Group001.centers,
   Group002.centers,
   Group003.centers,
   Group004.centers,
   Group005.centers,
   Group006.centers,
   Group007.centers,
   Group008.centers,
   Group009.centers,
   Group010.centers,
   Group011.centers,
   Group012.centers,
   Group013.centers,
   Group014.centers,
   Group015.centers,
   Group016.centers,
   Group017.centers,
   Group018.centers,
   Group019.centers,
   Group020.centers,
   Group021.centers,
   Group022.centers,
   Group023.centers,
   Group024.centers,
   Group025.centers,
   Group026.centers,
   Group027.centers,
   Group028.centers,
   Group029.centers,
   Group030.centers,
   Group031.centers,
   Group032.centers,
   Group033.centers,
   Group034.centers,
   Group035.centers,
   Group036.centers,
   Group037.centers,
   Group038.centers,
   Group039.centers,
   Group040.centers,
   Group041.centers,
   Group042.centers,
   Group043.centers,
   Group044.centers,
   Group045.centers,
   Group046.centers,
   Group047.centers,
   Group048.centers,
   Group049.centers,
   Group050.centers,
   Group051.centers,
   Group052.centers,
   Group053.centers,
   Group054.centers,
   Group055.centers,
   Group056.centers,
   Group057.centers,
   Group058.centers,
   Group059.centers,
   Group060.centers,
   Group061.centers,
   Group062.centers,
   Group063.centers,
   Group064.centers,
   Group065.centers,
   Group066.centers,
   Group067.centers,
   Group068.centers,
   Group069.centers,
   Group070.centers,
   Group071.centers,
   Group072.centers,
   Group073.centers,
   Group074.centers,
   Group075.centers,
   Group076.centers,
   Group077.centers,
   Group078.centers,
   Group079.centers,
   Group080.centers,
   Group081.centers,
   Group082.centers,
   Group083.centers,
   Group084.centers,
   Group085.centers,
   Group086.centers,
   Group087.centers,
   Group088.centers,
   Group089.centers,
   Group090.centers,
   Group091.centers,
   Group092.centers,
   Group093.centers,
   Group094.centers,
   Group095.centers,
   Group096.centers,
   Group097.centers,
   Group098.centers,
   Group099.centers,
   Group100.centers,
   Group101.centers,
   Group102.centers,
   Group103.centers,
   Group104.centers,
   Group105.centers,
   Group106.centers,
   Group107.centers,
   Group108.centers,
   Group109.centers,
   Group110.centers]
  groups (Fin.ofNat 111 (k.val / 25)) (Fin.ofNat 25 k.val)

/-- The normalized center operator on every complex vector. -/
theorem bound (k : Fin 2775) (z : I6 → ℂ) :
    cnorm (Qop ((1/(2*Real.pi)) • Pmat (centers k).val.pq) z) ≤ (1000000001/1000000000 : ℝ) * cnorm z := by
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    opnorm_sound (K := (1000000001/1000000000 : ℚ)) (centers k).property (by decide +kernel) (by decide +kernel) z

#print axioms bound
run_cmd do
  for ax in ← Lean.collectAxioms ``bound do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected axiom {ax}"

end MUB6Joint.CenterNorm.Whole
