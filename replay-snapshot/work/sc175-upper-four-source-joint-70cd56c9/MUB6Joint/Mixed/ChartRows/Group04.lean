import MUB6Joint.Mixed.SourceRow
import QatlibOpenQuestions.OpenQuestions.MUB6.FourierSeedEnclosures.Group04
import Lean.Util.CollectAxioms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 32000
namespace MUB6Joint.MixedFourier.ChartRows.Group04
open QatlibOpenQuestions.MUB6.FourierSeedReuse

private def frame2681 : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of ![![(-7425954204701907/36893488147419103232), (-8017636285335101/36028797018963968), (-4921385156249535/9007199254740992), (-1129019907957427/1125899906842624)], ![(2562016649728909/1152921504606846976), (3813965101378443/9007199254740992), (-1307226539027853/9007199254740992), (-6311240162220535/9007199254740992)], ![(2536064249057877/72057594037927936), (-1312425100963559/18014398509481984), (1175248427976145/2251799813685248), (-5596199189359599/9007199254740992)], ![(-5188185976487063/144115188075855872), (-6318419461609227/144115188075855872), (2271329516728721/4503599627370496), (-363130626924019/562949953421312)]]

private def frameInt2681 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![![-7425954204701907, -8210059556183143424, -20157993599998095360, -36995724343948967936], ![81984532791325088, 15622001055246102528, -5354399903858085888, -25850839704455311360], ![1298464895517633024, -2687846606773368832, 19255270243961159680, -22922031879616917504], ![-1328175609980688128, -1617515382171962112, 18606731401041682432, -23798128766092509184]]

/-- Original dyadic parameter map and orientation for published seed 2681. -/
def row2681 : SourceRow where
  entry := (2681, ⟨Group04.seed2681, Group04.seed2681_checked⟩)
  theta := ![(-8887114407527477/9007199254740992), (-3427499200899229/1125899906842624), (-2345255023526749/1125899906842624), (586295872130807/36028797018963968)]
  frame := frame2681
  orient := 1
  det_ne_zero := by
    have scaled : frame2681 = (1 / 36893488147419103232 : ℚ) •
        (frameInt2681.map (Int.castRingHom ℚ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    have nonsingular : (frameInt2681.det : ℤ) ≠ 0 := by
      rw [Matrix.det_succ_row_zero (n := 3) frameInt2681]
      simp only [Fin.sum_univ_four, Matrix.det_fin_three]
      decide +kernel
    have cast_nonsingular : (frameInt2681.map (Int.castRingHom ℚ)).det ≠ 0 := by
      rw [← RingHom.map_det]
      exact_mod_cast nonsingular
    rw [scaled, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) cast_nonsingular

private def frame2683 : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of ![![(-8297053517838067/288230376151711744), (-2019814926870043/288230376151711744), (654203275174653/18014398509481984), (-7359968999777941/9007199254740992)], ![(130160261410995/4503599627370496), (-118721085574411/18014398509481984), (-1461538712689621/1152921504606846976), (-7340415516086963/9007199254740992)], ![(7651808287794457/9223372036854775808), (-3404151021579935/9007199254740992), (3396989418496875/4503599627370496), (2468975426481981/72057594037927936)], ![(6412733922455593/9223372036854775808), (7832239014840383/18014398509481984), (5910876457926787/9007199254740992), (4912916520446373/1152921504606846976)]]

private def frameInt2683 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![![-265505712570818144, -64634077659841376, 334952076889422336, -7536608255772611584], ![266568215369717760, -60785195814098432, -11692309701516968, -7516585488473050112], ![7651808287794457, -3485850646097853440, 6957034329081600000, 316028854589693568], ![6412733922455593, 4010106375598276096, 6052737492917029888, 39303332163570984]]

/-- Original dyadic parameter map and orientation for published seed 2683. -/
def row2683 : SourceRow where
  entry := (2683, ⟨Group04.seed2683, Group04.seed2683_checked⟩)
  theta := ![(4774336681197197/2251799813685248), (-2324803604923575/1125899906842624), (3424708503301881/1125899906842624), (6971503515940183/2251799813685248)]
  frame := frame2683
  orient := 1
  det_ne_zero := by
    have scaled : frame2683 = (1 / 9223372036854775808 : ℚ) •
        (frameInt2683.map (Int.castRingHom ℚ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    have nonsingular : (frameInt2683.det : ℤ) ≠ 0 := by
      rw [Matrix.det_succ_row_zero (n := 3) frameInt2683]
      simp only [Fin.sum_univ_four, Matrix.det_fin_three]
      decide +kernel
    have cast_nonsingular : (frameInt2683.map (Int.castRingHom ℚ)).det ≠ 0 := by
      rw [← RingHom.map_det]
      exact_mod_cast nonsingular
    rw [scaled, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) cast_nonsingular

private def frame2685 : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of ![![(-4991519606603643/9223372036854775808), (1868304293723259/4503599627370496), (1569201637210225/2251799813685248), (-2294898645137805/144115188075855872)], ![(3983346462453943/144115188075855872), (3543072234338723/288230376151711744), (1780142572932317/288230376151711744), (7351410544369881/9007199254740992)], ![(-8745989047968533/73786976294838206464), (-7261852895232465/18014398509481984), (1614952018481169/2251799813685248), (5889837197976743/288230376151711744)], ![(-7970775889570441/288230376151711744), (6797189649317739/1152921504606846976), (-6074974477524909/576460752303423488), (918707854652989/1125899906842624)]]

private def frameInt2685 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![![-39932156852829144, 30610297548361875456, 51419599248104652800, -1174988106310556160], ![2039473388776418816, 907026491990713088, 455716498670673152, 60222755179478065152], ![-8745989047968533, -29744549458872176640, 52918747741590945792, 1507798322682046208], ![-2040518627730032896, 435020137556335296, -777596733123188352, 60208437962538287104]]

/-- Original dyadic parameter map and orientation for published seed 2685. -/
def row2685 : SourceRow where
  entry := (2685, ⟨Group04.seed2685, Group04.seed2685_checked⟩)
  theta := ![(-6921092524614163/2251799813685248), (-4565999854318775/2251799813685248), (-6920098162079317/2251799813685248), (2431349767401349/1125899906842624)]
  frame := frame2685
  orient := 1
  det_ne_zero := by
    have scaled : frame2685 = (1 / 73786976294838206464 : ℚ) •
        (frameInt2685.map (Int.castRingHom ℚ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    have nonsingular : (frameInt2685.det : ℤ) ≠ 0 := by
      rw [Matrix.det_succ_row_zero (n := 3) frameInt2685]
      simp only [Fin.sum_univ_four, Matrix.det_fin_three]
      decide +kernel
    have cast_nonsingular : (frameInt2685.map (Int.castRingHom ℚ)).det ≠ 0 := by
      rw [← RingHom.map_det]
      exact_mod_cast nonsingular
    rw [scaled, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) cast_nonsingular

private def frame2687 : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of ![![(-8400259156740569/147573952589676412928), (7466513860176055/36028797018963968), (-4965293306932569/9007199254740992), (-4547395693849901/4503599627370496)], ![(-256180380738465/144115188075855872), (-7386903093552093/18014398509481984), (-5351738574359243/36028797018963968), (-2980865210204295/4503599627370496)], ![(7852241885217771/288230376151711744), (1294841750998119/36028797018963968), (2304716470217993/4503599627370496), (-5711617932718717/9007199254740992)], ![(-7577558253030015/288230376151711744), (4649103935426609/72057594037927936), (4877739073346941/9007199254740992), (-2747932210511705/4503599627370496)]]

private def frameInt2687 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of ![![-8400259156740569, 30582840771281121280, -81351365540783210496, -149009062096073555968], ![-262328709876188160, -60513510142378745856, -21920721200575459328, -97676991207974338560], ![4020347845231498752, 5303671812088295424, 75520949296103194624, -93579148209663459328], ![-3879709825551367680, 9521364859753695232, 79916876977716281344, -90044242674047549440]]

/-- Original dyadic parameter map and orientation for published seed 2687. -/
def row2687 : SourceRow where
  entry := (2687, ⟨Group04.seed2687, Group04.seed2687_checked⟩)
  theta := ![(-8580376921329365/9007199254740992), (-1727489802674739/562949953421312), (-4665628861363669/2251799813685248), (2593618067192335/144115188075855872)]
  frame := frame2687
  orient := 1
  det_ne_zero := by
    have scaled : frame2687 = (1 / 147573952589676412928 : ℚ) •
        (frameInt2687.map (Int.castRingHom ℚ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> decide +kernel
    have nonsingular : (frameInt2687.det : ℤ) ≠ 0 := by
      rw [Matrix.det_succ_row_zero (n := 3) frameInt2687]
      simp only [Fin.sum_univ_four, Matrix.det_fin_three]
      decide +kernel
    have cast_nonsingular : (frameInt2687.map (Int.castRingHom ℚ)).det ≠ 0 := by
      rw [← RingHom.map_det]
      exact_mod_cast nonsingular
    rw [scaled, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) cast_nonsingular

/-- The source charts in the same order as the enclosure checks. -/
def rows : List SourceRow := [row2681, row2683, row2685, row2687]

/-- The chart entries have exactly the published identifiers and checked phase witnesses. -/
theorem same_entries : rows.map SourceRow.entry = Group04.records := rfl

run_cmd do
  for decl in #[``row2681, ``row2683, ``row2685, ``row2687, ``same_entries] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} uses {ax}"
end MUB6Joint.MixedFourier.ChartRows.Group04
