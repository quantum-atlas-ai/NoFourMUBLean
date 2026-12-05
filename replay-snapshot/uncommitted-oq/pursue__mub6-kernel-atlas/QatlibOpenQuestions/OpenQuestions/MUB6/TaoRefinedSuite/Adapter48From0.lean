module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level48From0
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 48, indices [0,384)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter48From0

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles48_0_384

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell0, cell0_ok⟩, ⟨cell1, cell1_ok⟩, ⟨cell2, cell2_ok⟩, ⟨cell3, cell3_ok⟩, ⟨cell4, cell4_ok⟩, ⟨cell5, cell5_ok⟩, ⟨cell6, cell6_ok⟩, ⟨cell7, cell7_ok⟩, ⟨cell8, cell8_ok⟩, ⟨cell9, cell9_ok⟩, ⟨cell10, cell10_ok⟩, ⟨cell11, cell11_ok⟩],
  #[⟨cell12, cell12_ok⟩, ⟨cell13, cell13_ok⟩, ⟨cell14, cell14_ok⟩, ⟨cell15, cell15_ok⟩, ⟨cell16, cell16_ok⟩, ⟨cell17, cell17_ok⟩, ⟨cell18, cell18_ok⟩, ⟨cell19, cell19_ok⟩, ⟨cell20, cell20_ok⟩, ⟨cell21, cell21_ok⟩, ⟨cell22, cell22_ok⟩, ⟨cell23, cell23_ok⟩],
  #[⟨cell24, cell24_ok⟩, ⟨cell25, cell25_ok⟩, ⟨cell26, cell26_ok⟩, ⟨cell27, cell27_ok⟩, ⟨cell28, cell28_ok⟩, ⟨cell29, cell29_ok⟩, ⟨cell30, cell30_ok⟩, ⟨cell31, cell31_ok⟩, ⟨cell32, cell32_ok⟩, ⟨cell33, cell33_ok⟩, ⟨cell34, cell34_ok⟩, ⟨cell35, cell35_ok⟩],
  #[⟨cell36, cell36_ok⟩, ⟨cell37, cell37_ok⟩, ⟨cell38, cell38_ok⟩, ⟨cell39, cell39_ok⟩, ⟨cell40, cell40_ok⟩, ⟨cell41, cell41_ok⟩, ⟨cell42, cell42_ok⟩, ⟨cell43, cell43_ok⟩, ⟨cell44, cell44_ok⟩, ⟨cell45, cell45_ok⟩, ⟨cell46, cell46_ok⟩, ⟨cell47, cell47_ok⟩],
  #[⟨cell48, cell48_ok⟩, ⟨cell49, cell49_ok⟩, ⟨cell50, cell50_ok⟩, ⟨cell51, cell51_ok⟩, ⟨cell52, cell52_ok⟩, ⟨cell53, cell53_ok⟩, ⟨cell54, cell54_ok⟩, ⟨cell55, cell55_ok⟩, ⟨cell56, cell56_ok⟩, ⟨cell57, cell57_ok⟩, ⟨cell58, cell58_ok⟩, ⟨cell59, cell59_ok⟩],
  #[⟨cell60, cell60_ok⟩, ⟨cell61, cell61_ok⟩, ⟨cell62, cell62_ok⟩, ⟨cell63, cell63_ok⟩, ⟨cell64, cell64_ok⟩, ⟨cell65, cell65_ok⟩, ⟨cell66, cell66_ok⟩, ⟨cell67, cell67_ok⟩, ⟨cell68, cell68_ok⟩, ⟨cell69, cell69_ok⟩, ⟨cell70, cell70_ok⟩, ⟨cell71, cell71_ok⟩],
  #[⟨cell72, cell72_ok⟩, ⟨cell73, cell73_ok⟩, ⟨cell74, cell74_ok⟩, ⟨cell75, cell75_ok⟩, ⟨cell76, cell76_ok⟩, ⟨cell77, cell77_ok⟩, ⟨cell78, cell78_ok⟩, ⟨cell79, cell79_ok⟩, ⟨cell80, cell80_ok⟩, ⟨cell81, cell81_ok⟩, ⟨cell82, cell82_ok⟩, ⟨cell83, cell83_ok⟩],
  #[⟨cell84, cell84_ok⟩, ⟨cell85, cell85_ok⟩, ⟨cell86, cell86_ok⟩, ⟨cell87, cell87_ok⟩, ⟨cell88, cell88_ok⟩, ⟨cell89, cell89_ok⟩, ⟨cell90, cell90_ok⟩, ⟨cell91, cell91_ok⟩, ⟨cell92, cell92_ok⟩, ⟨cell93, cell93_ok⟩, ⟨cell94, cell94_ok⟩, ⟨cell95, cell95_ok⟩],
  #[⟨cell96, cell96_ok⟩, ⟨cell97, cell97_ok⟩, ⟨cell98, cell98_ok⟩, ⟨cell99, cell99_ok⟩, ⟨cell100, cell100_ok⟩, ⟨cell101, cell101_ok⟩, ⟨cell102, cell102_ok⟩, ⟨cell103, cell103_ok⟩, ⟨cell104, cell104_ok⟩, ⟨cell105, cell105_ok⟩, ⟨cell106, cell106_ok⟩, ⟨cell107, cell107_ok⟩],
  #[⟨cell108, cell108_ok⟩, ⟨cell109, cell109_ok⟩, ⟨cell110, cell110_ok⟩, ⟨cell111, cell111_ok⟩, ⟨cell112, cell112_ok⟩, ⟨cell113, cell113_ok⟩, ⟨cell114, cell114_ok⟩, ⟨cell115, cell115_ok⟩, ⟨cell116, cell116_ok⟩, ⟨cell117, cell117_ok⟩, ⟨cell118, cell118_ok⟩, ⟨cell119, cell119_ok⟩],
  #[⟨cell120, cell120_ok⟩, ⟨cell121, cell121_ok⟩, ⟨cell122, cell122_ok⟩, ⟨cell123, cell123_ok⟩, ⟨cell124, cell124_ok⟩, ⟨cell125, cell125_ok⟩, ⟨cell126, cell126_ok⟩, ⟨cell127, cell127_ok⟩, ⟨cell128, cell128_ok⟩, ⟨cell129, cell129_ok⟩, ⟨cell130, cell130_ok⟩, ⟨cell131, cell131_ok⟩],
  #[⟨cell132, cell132_ok⟩, ⟨cell133, cell133_ok⟩, ⟨cell134, cell134_ok⟩, ⟨cell135, cell135_ok⟩, ⟨cell136, cell136_ok⟩, ⟨cell137, cell137_ok⟩, ⟨cell138, cell138_ok⟩, ⟨cell139, cell139_ok⟩, ⟨cell140, cell140_ok⟩, ⟨cell141, cell141_ok⟩, ⟨cell142, cell142_ok⟩, ⟨cell143, cell143_ok⟩],
  #[⟨cell144, cell144_ok⟩, ⟨cell145, cell145_ok⟩, ⟨cell146, cell146_ok⟩, ⟨cell147, cell147_ok⟩, ⟨cell148, cell148_ok⟩, ⟨cell149, cell149_ok⟩, ⟨cell150, cell150_ok⟩, ⟨cell151, cell151_ok⟩, ⟨cell152, cell152_ok⟩, ⟨cell153, cell153_ok⟩, ⟨cell154, cell154_ok⟩, ⟨cell155, cell155_ok⟩],
  #[⟨cell156, cell156_ok⟩, ⟨cell157, cell157_ok⟩, ⟨cell158, cell158_ok⟩, ⟨cell159, cell159_ok⟩, ⟨cell160, cell160_ok⟩, ⟨cell161, cell161_ok⟩, ⟨cell162, cell162_ok⟩, ⟨cell163, cell163_ok⟩, ⟨cell164, cell164_ok⟩, ⟨cell165, cell165_ok⟩, ⟨cell166, cell166_ok⟩, ⟨cell167, cell167_ok⟩],
  #[⟨cell168, cell168_ok⟩, ⟨cell169, cell169_ok⟩, ⟨cell170, cell170_ok⟩, ⟨cell171, cell171_ok⟩, ⟨cell172, cell172_ok⟩, ⟨cell173, cell173_ok⟩, ⟨cell174, cell174_ok⟩, ⟨cell175, cell175_ok⟩, ⟨cell176, cell176_ok⟩, ⟨cell177, cell177_ok⟩, ⟨cell178, cell178_ok⟩, ⟨cell179, cell179_ok⟩],
  #[⟨cell180, cell180_ok⟩, ⟨cell181, cell181_ok⟩, ⟨cell182, cell182_ok⟩, ⟨cell183, cell183_ok⟩, ⟨cell184, cell184_ok⟩, ⟨cell185, cell185_ok⟩, ⟨cell186, cell186_ok⟩, ⟨cell187, cell187_ok⟩, ⟨cell188, cell188_ok⟩, ⟨cell189, cell189_ok⟩, ⟨cell190, cell190_ok⟩, ⟨cell191, cell191_ok⟩],
  #[⟨cell192, cell192_ok⟩, ⟨cell193, cell193_ok⟩, ⟨cell194, cell194_ok⟩, ⟨cell195, cell195_ok⟩, ⟨cell196, cell196_ok⟩, ⟨cell197, cell197_ok⟩, ⟨cell198, cell198_ok⟩, ⟨cell199, cell199_ok⟩, ⟨cell200, cell200_ok⟩, ⟨cell201, cell201_ok⟩, ⟨cell202, cell202_ok⟩, ⟨cell203, cell203_ok⟩],
  #[⟨cell204, cell204_ok⟩, ⟨cell205, cell205_ok⟩, ⟨cell206, cell206_ok⟩, ⟨cell207, cell207_ok⟩, ⟨cell208, cell208_ok⟩, ⟨cell209, cell209_ok⟩, ⟨cell210, cell210_ok⟩, ⟨cell211, cell211_ok⟩, ⟨cell212, cell212_ok⟩, ⟨cell213, cell213_ok⟩, ⟨cell214, cell214_ok⟩, ⟨cell215, cell215_ok⟩],
  #[⟨cell216, cell216_ok⟩, ⟨cell217, cell217_ok⟩, ⟨cell218, cell218_ok⟩, ⟨cell219, cell219_ok⟩, ⟨cell220, cell220_ok⟩, ⟨cell221, cell221_ok⟩, ⟨cell222, cell222_ok⟩, ⟨cell223, cell223_ok⟩, ⟨cell224, cell224_ok⟩, ⟨cell225, cell225_ok⟩, ⟨cell226, cell226_ok⟩, ⟨cell227, cell227_ok⟩],
  #[⟨cell228, cell228_ok⟩, ⟨cell229, cell229_ok⟩, ⟨cell230, cell230_ok⟩, ⟨cell231, cell231_ok⟩, ⟨cell232, cell232_ok⟩, ⟨cell233, cell233_ok⟩, ⟨cell234, cell234_ok⟩, ⟨cell235, cell235_ok⟩, ⟨cell236, cell236_ok⟩, ⟨cell237, cell237_ok⟩, ⟨cell238, cell238_ok⟩, ⟨cell239, cell239_ok⟩],
  #[⟨cell240, cell240_ok⟩, ⟨cell241, cell241_ok⟩, ⟨cell242, cell242_ok⟩, ⟨cell243, cell243_ok⟩, ⟨cell244, cell244_ok⟩, ⟨cell245, cell245_ok⟩, ⟨cell246, cell246_ok⟩, ⟨cell247, cell247_ok⟩, ⟨cell248, cell248_ok⟩, ⟨cell249, cell249_ok⟩, ⟨cell250, cell250_ok⟩, ⟨cell251, cell251_ok⟩],
  #[⟨cell252, cell252_ok⟩, ⟨cell253, cell253_ok⟩, ⟨cell254, cell254_ok⟩, ⟨cell255, cell255_ok⟩, ⟨cell256, cell256_ok⟩, ⟨cell257, cell257_ok⟩, ⟨cell258, cell258_ok⟩, ⟨cell259, cell259_ok⟩, ⟨cell260, cell260_ok⟩, ⟨cell261, cell261_ok⟩, ⟨cell262, cell262_ok⟩, ⟨cell263, cell263_ok⟩],
  #[⟨cell264, cell264_ok⟩, ⟨cell265, cell265_ok⟩, ⟨cell266, cell266_ok⟩, ⟨cell267, cell267_ok⟩, ⟨cell268, cell268_ok⟩, ⟨cell269, cell269_ok⟩, ⟨cell270, cell270_ok⟩, ⟨cell271, cell271_ok⟩, ⟨cell272, cell272_ok⟩, ⟨cell273, cell273_ok⟩, ⟨cell274, cell274_ok⟩, ⟨cell275, cell275_ok⟩],
  #[⟨cell276, cell276_ok⟩, ⟨cell277, cell277_ok⟩, ⟨cell278, cell278_ok⟩, ⟨cell279, cell279_ok⟩, ⟨cell280, cell280_ok⟩, ⟨cell281, cell281_ok⟩, ⟨cell282, cell282_ok⟩, ⟨cell283, cell283_ok⟩, ⟨cell284, cell284_ok⟩, ⟨cell285, cell285_ok⟩, ⟨cell286, cell286_ok⟩, ⟨cell287, cell287_ok⟩],
  #[⟨cell288, cell288_ok⟩, ⟨cell289, cell289_ok⟩, ⟨cell290, cell290_ok⟩, ⟨cell291, cell291_ok⟩, ⟨cell292, cell292_ok⟩, ⟨cell293, cell293_ok⟩, ⟨cell294, cell294_ok⟩, ⟨cell295, cell295_ok⟩, ⟨cell296, cell296_ok⟩, ⟨cell297, cell297_ok⟩, ⟨cell298, cell298_ok⟩, ⟨cell299, cell299_ok⟩],
  #[⟨cell300, cell300_ok⟩, ⟨cell301, cell301_ok⟩, ⟨cell302, cell302_ok⟩, ⟨cell303, cell303_ok⟩, ⟨cell304, cell304_ok⟩, ⟨cell305, cell305_ok⟩, ⟨cell306, cell306_ok⟩, ⟨cell307, cell307_ok⟩, ⟨cell308, cell308_ok⟩, ⟨cell309, cell309_ok⟩, ⟨cell310, cell310_ok⟩, ⟨cell311, cell311_ok⟩],
  #[⟨cell312, cell312_ok⟩, ⟨cell313, cell313_ok⟩, ⟨cell314, cell314_ok⟩, ⟨cell315, cell315_ok⟩, ⟨cell316, cell316_ok⟩, ⟨cell317, cell317_ok⟩, ⟨cell318, cell318_ok⟩, ⟨cell319, cell319_ok⟩, ⟨cell320, cell320_ok⟩, ⟨cell321, cell321_ok⟩, ⟨cell322, cell322_ok⟩, ⟨cell323, cell323_ok⟩],
  #[⟨cell324, cell324_ok⟩, ⟨cell325, cell325_ok⟩, ⟨cell326, cell326_ok⟩, ⟨cell327, cell327_ok⟩, ⟨cell328, cell328_ok⟩, ⟨cell329, cell329_ok⟩, ⟨cell330, cell330_ok⟩, ⟨cell331, cell331_ok⟩, ⟨cell332, cell332_ok⟩, ⟨cell333, cell333_ok⟩, ⟨cell334, cell334_ok⟩, ⟨cell335, cell335_ok⟩],
  #[⟨cell336, cell336_ok⟩, ⟨cell337, cell337_ok⟩, ⟨cell338, cell338_ok⟩, ⟨cell339, cell339_ok⟩, ⟨cell340, cell340_ok⟩, ⟨cell341, cell341_ok⟩, ⟨cell342, cell342_ok⟩, ⟨cell343, cell343_ok⟩, ⟨cell344, cell344_ok⟩, ⟨cell345, cell345_ok⟩, ⟨cell346, cell346_ok⟩, ⟨cell347, cell347_ok⟩],
  #[⟨cell348, cell348_ok⟩, ⟨cell349, cell349_ok⟩, ⟨cell350, cell350_ok⟩, ⟨cell351, cell351_ok⟩, ⟨cell352, cell352_ok⟩, ⟨cell353, cell353_ok⟩, ⟨cell354, cell354_ok⟩, ⟨cell355, cell355_ok⟩, ⟨cell356, cell356_ok⟩, ⟨cell357, cell357_ok⟩, ⟨cell358, cell358_ok⟩, ⟨cell359, cell359_ok⟩],
  #[⟨cell360, cell360_ok⟩, ⟨cell361, cell361_ok⟩, ⟨cell362, cell362_ok⟩, ⟨cell363, cell363_ok⟩, ⟨cell364, cell364_ok⟩, ⟨cell365, cell365_ok⟩, ⟨cell366, cell366_ok⟩, ⟨cell367, cell367_ok⟩, ⟨cell368, cell368_ok⟩, ⟨cell369, cell369_ok⟩, ⟨cell370, cell370_ok⟩, ⟨cell371, cell371_ok⟩],
  #[⟨cell372, cell372_ok⟩, ⟨cell373, cell373_ok⟩, ⟨cell374, cell374_ok⟩, ⟨cell375, cell375_ok⟩, ⟨cell376, cell376_ok⟩, ⟨cell377, cell377_ok⟩, ⟨cell378, cell378_ok⟩, ⟨cell379, cell379_ok⟩, ⟨cell380, cell380_ok⟩, ⟨cell381, cell381_ok⟩, ⟨cell382, cell382_ok⟩, ⟨cell383, cell383_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-0
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell0, cell0_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 48) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level48 j i)

private theorem ok0 : checkRange 0 agrees 32 = true := by decide +kernel

private theorem ok32 : checkRange 32 agrees 32 = true := by decide +kernel

private theorem ok64 : checkRange 64 agrees 32 = true := by decide +kernel

private theorem ok96 : checkRange 96 agrees 32 = true := by decide +kernel

private theorem ok128 : checkRange 128 agrees 32 = true := by decide +kernel

private theorem ok160 : checkRange 160 agrees 32 = true := by decide +kernel

private theorem ok192 : checkRange 192 agrees 32 = true := by decide +kernel

private theorem ok224 : checkRange 224 agrees 32 = true := by decide +kernel

private theorem ok256 : checkRange 256 agrees 32 = true := by decide +kernel

private theorem ok288 : checkRange 288 agrees 32 = true := by decide +kernel

private theorem ok320 : checkRange 320 agrees 32 = true := by decide +kernel

private theorem ok352 : checkRange 352 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 0 agrees 384 = true :=
  (checked_append 0 agrees 192 192
    (checked_append 0 agrees 96 96
    (checked_append 0 agrees 32 64
    ok0 (checked_append 32 agrees 32 32
    ok32 ok64)) (checked_append 96 agrees 32 64
    ok96 (checked_append 128 agrees 32 32
    ok128 ok160))) (checked_append 192 agrees 96 96
    (checked_append 192 agrees 32 64
    ok192 (checked_append 224 agrees 32 32
    ok224 ok256)) (checked_append 288 agrees 32 64
    ok288 (checked_append 320 agrees 32 32
    ok320 ok352))))

theorem supply (j : Nat) (hlo : 0 ≤ j) (hhi : j < 384) :
    ∃ c : QuadraticCell, c.level = level48.m ∧ (∀ i, c.digits i = profileDigit level48 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 0 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 48 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level48 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter48From0
end QatlibOpenQuestions.MUB6.TaoRefined
