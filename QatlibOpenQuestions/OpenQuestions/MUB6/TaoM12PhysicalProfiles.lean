module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoM12Transport
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoM12CheckedTemplates
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoBoxProfiles
import Lean.Util.CollectAxioms

/-!
# Actual M=12 physical column certificates

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoM12

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover
open TaoPhaseGrid TaoPhaseGrid.Profiles12_0_747

/-- The certificate carries the actual local test along with its cell data. -/
abbrev CertifiedProfile := {c : QuadraticCell // c.linearCheck = true ∨ c.check = true}

/-- The 747 original producers and their proved certificates in source profile order. -/
def certificates : Array (Array CertifiedProfile) := #[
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
  #[⟨cell372, cell372_ok⟩, ⟨cell373, cell373_ok⟩, ⟨cell374, cell374_ok⟩, ⟨cell375, cell375_ok⟩, ⟨cell376, cell376_ok⟩, ⟨cell377, cell377_ok⟩, ⟨cell378, cell378_ok⟩, ⟨cell379, cell379_ok⟩, ⟨cell380, cell380_ok⟩, ⟨cell381, cell381_ok⟩, ⟨cell382, cell382_ok⟩, ⟨cell383, cell383_ok⟩],
  #[⟨cell384, cell384_ok⟩, ⟨cell385, cell385_ok⟩, ⟨cell386, cell386_ok⟩, ⟨cell387, cell387_ok⟩, ⟨cell388, cell388_ok⟩, ⟨cell389, cell389_ok⟩, ⟨cell390, cell390_ok⟩, ⟨cell391, cell391_ok⟩, ⟨cell392, cell392_ok⟩, ⟨cell393, cell393_ok⟩, ⟨cell394, cell394_ok⟩, ⟨cell395, cell395_ok⟩],
  #[⟨cell396, cell396_ok⟩, ⟨cell397, cell397_ok⟩, ⟨cell398, cell398_ok⟩, ⟨cell399, cell399_ok⟩, ⟨cell400, cell400_ok⟩, ⟨cell401, cell401_ok⟩, ⟨cell402, cell402_ok⟩, ⟨cell403, cell403_ok⟩, ⟨cell404, cell404_ok⟩, ⟨cell405, cell405_ok⟩, ⟨cell406, cell406_ok⟩, ⟨cell407, cell407_ok⟩],
  #[⟨cell408, cell408_ok⟩, ⟨cell409, cell409_ok⟩, ⟨cell410, cell410_ok⟩, ⟨cell411, cell411_ok⟩, ⟨cell412, cell412_ok⟩, ⟨cell413, cell413_ok⟩, ⟨cell414, cell414_ok⟩, ⟨cell415, cell415_ok⟩, ⟨cell416, cell416_ok⟩, ⟨cell417, cell417_ok⟩, ⟨cell418, cell418_ok⟩, ⟨cell419, cell419_ok⟩],
  #[⟨cell420, cell420_ok⟩, ⟨cell421, cell421_ok⟩, ⟨cell422, cell422_ok⟩, ⟨cell423, cell423_ok⟩, ⟨cell424, cell424_ok⟩, ⟨cell425, cell425_ok⟩, ⟨cell426, cell426_ok⟩, ⟨cell427, cell427_ok⟩, ⟨cell428, cell428_ok⟩, ⟨cell429, cell429_ok⟩, ⟨cell430, cell430_ok⟩, ⟨cell431, cell431_ok⟩],
  #[⟨cell432, cell432_ok⟩, ⟨cell433, cell433_ok⟩, ⟨cell434, cell434_ok⟩, ⟨cell435, cell435_ok⟩, ⟨cell436, cell436_ok⟩, ⟨cell437, cell437_ok⟩, ⟨cell438, cell438_ok⟩, ⟨cell439, cell439_ok⟩, ⟨cell440, cell440_ok⟩, ⟨cell441, cell441_ok⟩, ⟨cell442, cell442_ok⟩, ⟨cell443, cell443_ok⟩],
  #[⟨cell444, cell444_ok⟩, ⟨cell445, cell445_ok⟩, ⟨cell446, cell446_ok⟩, ⟨cell447, cell447_ok⟩, ⟨cell448, cell448_ok⟩, ⟨cell449, cell449_ok⟩, ⟨cell450, cell450_ok⟩, ⟨cell451, cell451_ok⟩, ⟨cell452, cell452_ok⟩, ⟨cell453, cell453_ok⟩, ⟨cell454, cell454_ok⟩, ⟨cell455, cell455_ok⟩],
  #[⟨cell456, cell456_ok⟩, ⟨cell457, cell457_ok⟩, ⟨cell458, cell458_ok⟩, ⟨cell459, cell459_ok⟩, ⟨cell460, cell460_ok⟩, ⟨cell461, cell461_ok⟩, ⟨cell462, cell462_ok⟩, ⟨cell463, cell463_ok⟩, ⟨cell464, cell464_ok⟩, ⟨cell465, cell465_ok⟩, ⟨cell466, cell466_ok⟩, ⟨cell467, cell467_ok⟩],
  #[⟨cell468, cell468_ok⟩, ⟨cell469, cell469_ok⟩, ⟨cell470, cell470_ok⟩, ⟨cell471, cell471_ok⟩, ⟨cell472, cell472_ok⟩, ⟨cell473, cell473_ok⟩, ⟨cell474, cell474_ok⟩, ⟨cell475, cell475_ok⟩, ⟨cell476, cell476_ok⟩, ⟨cell477, cell477_ok⟩, ⟨cell478, cell478_ok⟩, ⟨cell479, cell479_ok⟩],
  #[⟨cell480, cell480_ok⟩, ⟨cell481, cell481_ok⟩, ⟨cell482, cell482_ok⟩, ⟨cell483, cell483_ok⟩, ⟨cell484, cell484_ok⟩, ⟨cell485, cell485_ok⟩, ⟨cell486, cell486_ok⟩, ⟨cell487, cell487_ok⟩, ⟨cell488, cell488_ok⟩, ⟨cell489, cell489_ok⟩, ⟨cell490, cell490_ok⟩, ⟨cell491, cell491_ok⟩],
  #[⟨cell492, cell492_ok⟩, ⟨cell493, cell493_ok⟩, ⟨cell494, cell494_ok⟩, ⟨cell495, cell495_ok⟩, ⟨cell496, cell496_ok⟩, ⟨cell497, cell497_ok⟩, ⟨cell498, cell498_ok⟩, ⟨cell499, cell499_ok⟩, ⟨cell500, cell500_ok⟩, ⟨cell501, cell501_ok⟩, ⟨cell502, cell502_ok⟩, ⟨cell503, cell503_ok⟩],
  #[⟨cell504, cell504_ok⟩, ⟨cell505, cell505_ok⟩, ⟨cell506, cell506_ok⟩, ⟨cell507, cell507_ok⟩, ⟨cell508, cell508_ok⟩, ⟨cell509, cell509_ok⟩, ⟨cell510, cell510_ok⟩, ⟨cell511, cell511_ok⟩, ⟨cell512, cell512_ok⟩, ⟨cell513, cell513_ok⟩, ⟨cell514, cell514_ok⟩, ⟨cell515, cell515_ok⟩],
  #[⟨cell516, cell516_ok⟩, ⟨cell517, cell517_ok⟩, ⟨cell518, cell518_ok⟩, ⟨cell519, cell519_ok⟩, ⟨cell520, cell520_ok⟩, ⟨cell521, cell521_ok⟩, ⟨cell522, cell522_ok⟩, ⟨cell523, cell523_ok⟩, ⟨cell524, cell524_ok⟩, ⟨cell525, cell525_ok⟩, ⟨cell526, cell526_ok⟩, ⟨cell527, cell527_ok⟩],
  #[⟨cell528, cell528_ok⟩, ⟨cell529, cell529_ok⟩, ⟨cell530, cell530_ok⟩, ⟨cell531, cell531_ok⟩, ⟨cell532, cell532_ok⟩, ⟨cell533, cell533_ok⟩, ⟨cell534, cell534_ok⟩, ⟨cell535, cell535_ok⟩, ⟨cell536, cell536_ok⟩, ⟨cell537, cell537_ok⟩, ⟨cell538, cell538_ok⟩, ⟨cell539, cell539_ok⟩],
  #[⟨cell540, cell540_ok⟩, ⟨cell541, cell541_ok⟩, ⟨cell542, cell542_ok⟩, ⟨cell543, cell543_ok⟩, ⟨cell544, cell544_ok⟩, ⟨cell545, cell545_ok⟩, ⟨cell546, cell546_ok⟩, ⟨cell547, cell547_ok⟩, ⟨cell548, cell548_ok⟩, ⟨cell549, cell549_ok⟩, ⟨cell550, cell550_ok⟩, ⟨cell551, cell551_ok⟩],
  #[⟨cell552, cell552_ok⟩, ⟨cell553, cell553_ok⟩, ⟨cell554, cell554_ok⟩, ⟨cell555, cell555_ok⟩, ⟨cell556, cell556_ok⟩, ⟨cell557, cell557_ok⟩, ⟨cell558, cell558_ok⟩, ⟨cell559, cell559_ok⟩, ⟨cell560, cell560_ok⟩, ⟨cell561, cell561_ok⟩, ⟨cell562, cell562_ok⟩, ⟨cell563, cell563_ok⟩],
  #[⟨cell564, cell564_ok⟩, ⟨cell565, cell565_ok⟩, ⟨cell566, cell566_ok⟩, ⟨cell567, cell567_ok⟩, ⟨cell568, cell568_ok⟩, ⟨cell569, cell569_ok⟩, ⟨cell570, cell570_ok⟩, ⟨cell571, cell571_ok⟩, ⟨cell572, cell572_ok⟩, ⟨cell573, cell573_ok⟩, ⟨cell574, cell574_ok⟩, ⟨cell575, cell575_ok⟩],
  #[⟨cell576, cell576_ok⟩, ⟨cell577, cell577_ok⟩, ⟨cell578, cell578_ok⟩, ⟨cell579, cell579_ok⟩, ⟨cell580, cell580_ok⟩, ⟨cell581, cell581_ok⟩, ⟨cell582, cell582_ok⟩, ⟨cell583, cell583_ok⟩, ⟨cell584, cell584_ok⟩, ⟨cell585, cell585_ok⟩, ⟨cell586, cell586_ok⟩, ⟨cell587, cell587_ok⟩],
  #[⟨cell588, cell588_ok⟩, ⟨cell589, cell589_ok⟩, ⟨cell590, cell590_ok⟩, ⟨cell591, cell591_ok⟩, ⟨cell592, cell592_ok⟩, ⟨cell593, cell593_ok⟩, ⟨cell594, cell594_ok⟩, ⟨cell595, cell595_ok⟩, ⟨cell596, cell596_ok⟩, ⟨cell597, cell597_ok⟩, ⟨cell598, cell598_ok⟩, ⟨cell599, cell599_ok⟩],
  #[⟨cell600, cell600_ok⟩, ⟨cell601, cell601_ok⟩, ⟨cell602, cell602_ok⟩, ⟨cell603, cell603_ok⟩, ⟨cell604, cell604_ok⟩, ⟨cell605, cell605_ok⟩, ⟨cell606, cell606_ok⟩, ⟨cell607, cell607_ok⟩, ⟨cell608, cell608_ok⟩, ⟨cell609, cell609_ok⟩, ⟨cell610, cell610_ok⟩, ⟨cell611, cell611_ok⟩],
  #[⟨cell612, cell612_ok⟩, ⟨cell613, cell613_ok⟩, ⟨cell614, cell614_ok⟩, ⟨cell615, cell615_ok⟩, ⟨cell616, cell616_ok⟩, ⟨cell617, cell617_ok⟩, ⟨cell618, cell618_ok⟩, ⟨cell619, cell619_ok⟩, ⟨cell620, cell620_ok⟩, ⟨cell621, cell621_ok⟩, ⟨cell622, cell622_ok⟩, ⟨cell623, cell623_ok⟩],
  #[⟨cell624, cell624_ok⟩, ⟨cell625, cell625_ok⟩, ⟨cell626, cell626_ok⟩, ⟨cell627, cell627_ok⟩, ⟨cell628, cell628_ok⟩, ⟨cell629, cell629_ok⟩, ⟨cell630, cell630_ok⟩, ⟨cell631, cell631_ok⟩, ⟨cell632, cell632_ok⟩, ⟨cell633, cell633_ok⟩, ⟨cell634, cell634_ok⟩, ⟨cell635, cell635_ok⟩],
  #[⟨cell636, cell636_ok⟩, ⟨cell637, cell637_ok⟩, ⟨cell638, cell638_ok⟩, ⟨cell639, cell639_ok⟩, ⟨cell640, cell640_ok⟩, ⟨cell641, cell641_ok⟩, ⟨cell642, cell642_ok⟩, ⟨cell643, cell643_ok⟩, ⟨cell644, cell644_ok⟩, ⟨cell645, cell645_ok⟩, ⟨cell646, cell646_ok⟩, ⟨cell647, cell647_ok⟩],
  #[⟨cell648, cell648_ok⟩, ⟨cell649, cell649_ok⟩, ⟨cell650, cell650_ok⟩, ⟨cell651, cell651_ok⟩, ⟨cell652, cell652_ok⟩, ⟨cell653, cell653_ok⟩, ⟨cell654, cell654_ok⟩, ⟨cell655, cell655_ok⟩, ⟨cell656, cell656_ok⟩, ⟨cell657, cell657_ok⟩, ⟨cell658, cell658_ok⟩, ⟨cell659, cell659_ok⟩],
  #[⟨cell660, cell660_ok⟩, ⟨cell661, cell661_ok⟩, ⟨cell662, cell662_ok⟩, ⟨cell663, cell663_ok⟩, ⟨cell664, cell664_ok⟩, ⟨cell665, cell665_ok⟩, ⟨cell666, cell666_ok⟩, ⟨cell667, cell667_ok⟩, ⟨cell668, cell668_ok⟩, ⟨cell669, cell669_ok⟩, ⟨cell670, cell670_ok⟩, ⟨cell671, cell671_ok⟩],
  #[⟨cell672, cell672_ok⟩, ⟨cell673, cell673_ok⟩, ⟨cell674, cell674_ok⟩, ⟨cell675, cell675_ok⟩, ⟨cell676, cell676_ok⟩, ⟨cell677, cell677_ok⟩, ⟨cell678, cell678_ok⟩, ⟨cell679, cell679_ok⟩, ⟨cell680, cell680_ok⟩, ⟨cell681, cell681_ok⟩, ⟨cell682, cell682_ok⟩, ⟨cell683, cell683_ok⟩],
  #[⟨cell684, cell684_ok⟩, ⟨cell685, cell685_ok⟩, ⟨cell686, cell686_ok⟩, ⟨cell687, cell687_ok⟩, ⟨cell688, cell688_ok⟩, ⟨cell689, cell689_ok⟩, ⟨cell690, cell690_ok⟩, ⟨cell691, cell691_ok⟩, ⟨cell692, cell692_ok⟩, ⟨cell693, cell693_ok⟩, ⟨cell694, cell694_ok⟩, ⟨cell695, cell695_ok⟩],
  #[⟨cell696, cell696_ok⟩, ⟨cell697, cell697_ok⟩, ⟨cell698, cell698_ok⟩, ⟨cell699, cell699_ok⟩, ⟨cell700, cell700_ok⟩, ⟨cell701, cell701_ok⟩, ⟨cell702, cell702_ok⟩, ⟨cell703, cell703_ok⟩, ⟨cell704, cell704_ok⟩, ⟨cell705, cell705_ok⟩, ⟨cell706, cell706_ok⟩, ⟨cell707, cell707_ok⟩],
  #[⟨cell708, cell708_ok⟩, ⟨cell709, cell709_ok⟩, ⟨cell710, cell710_ok⟩, ⟨cell711, cell711_ok⟩, ⟨cell712, cell712_ok⟩, ⟨cell713, cell713_ok⟩, ⟨cell714, cell714_ok⟩, ⟨cell715, cell715_ok⟩, ⟨cell716, cell716_ok⟩, ⟨cell717, cell717_ok⟩, ⟨cell718, cell718_ok⟩, ⟨cell719, cell719_ok⟩],
  #[⟨cell720, cell720_ok⟩, ⟨cell721, cell721_ok⟩, ⟨cell722, cell722_ok⟩, ⟨cell723, cell723_ok⟩, ⟨cell724, cell724_ok⟩, ⟨cell725, cell725_ok⟩, ⟨cell726, cell726_ok⟩, ⟨cell727, cell727_ok⟩, ⟨cell728, cell728_ok⟩, ⟨cell729, cell729_ok⟩, ⟨cell730, cell730_ok⟩, ⟨cell731, cell731_ok⟩],
  #[⟨cell732, cell732_ok⟩, ⟨cell733, cell733_ok⟩, ⟨cell734, cell734_ok⟩, ⟨cell735, cell735_ok⟩, ⟨cell736, cell736_ok⟩, ⟨cell737, cell737_ok⟩, ⟨cell738, cell738_ok⟩, ⟨cell739, cell739_ok⟩, ⟨cell740, cell740_ok⟩, ⟨cell741, cell741_ok⟩, ⟨cell742, cell742_ok⟩, ⟨cell743, cell743_ok⟩],
  #[⟨cell744, cell744_ok⟩, ⟨cell745, cell745_ok⟩, ⟨cell746, cell746_ok⟩]]

/-- Read a certified cell by the public 747-element profile index. -/
def certifiedProfile (j : Fin 747) : CertifiedProfile :=
  (certificates.getD (j.val/12) #[]).getD (j.val%12) ⟨cell0, cell0_ok⟩

private def agrees (i : Nat) : Bool :=
  let j := Fin.ofNat 747 i
  let c := (certifiedProfile j).1
  (c.level == 12) && decide (∀ k : Fin 5, c.digits k = profileDigit j k)

private theorem agree0 : checkRange 0 agrees 48 = true := by decide +kernel

private theorem agree48 : checkRange 48 agrees 48 = true := by decide +kernel

private theorem agree96 : checkRange 96 agrees 48 = true := by decide +kernel

private theorem agree144 : checkRange 144 agrees 48 = true := by decide +kernel

private theorem agree192 : checkRange 192 agrees 48 = true := by decide +kernel

private theorem agree240 : checkRange 240 agrees 48 = true := by decide +kernel

private theorem agree288 : checkRange 288 agrees 48 = true := by decide +kernel

private theorem agree336 : checkRange 336 agrees 48 = true := by decide +kernel

private theorem agree384 : checkRange 384 agrees 48 = true := by decide +kernel

private theorem agree432 : checkRange 432 agrees 48 = true := by decide +kernel

private theorem agree480 : checkRange 480 agrees 48 = true := by decide +kernel

private theorem agree528 : checkRange 528 agrees 48 = true := by decide +kernel

private theorem agree576 : checkRange 576 agrees 48 = true := by decide +kernel

private theorem agree624 : checkRange 624 agrees 48 = true := by decide +kernel

private theorem agree672 : checkRange 672 agrees 48 = true := by decide +kernel

private theorem agree720 : checkRange 720 agrees 27 = true := by decide +kernel

private theorem allAgree : checkRange 0 agrees 747 = true :=
  (checked_append 0 agrees 384 363
    (checked_append 0 agrees 192 192
    (checked_append 0 agrees 96 96
    (checked_append 0 agrees 48 48
    agree0 agree48) (checked_append 96 agrees 48 48
    agree96 agree144)) (checked_append 192 agrees 96 96
    (checked_append 192 agrees 48 48
    agree192 agree240) (checked_append 288 agrees 48 48
    agree288 agree336))) (checked_append 384 agrees 192 171
    (checked_append 384 agrees 96 96
    (checked_append 384 agrees 48 48
    agree384 agree432) (checked_append 480 agrees 48 48
    agree480 agree528)) (checked_append 576 agrees 96 75
    (checked_append 576 agrees 48 48
    agree576 agree624) (checked_append 672 agrees 48 27
    agree672 agree720))))

/-- Every certificate has the right level and exactly the five digits used in the finite transport. -/
theorem profileAgrees (j : Fin 747) : (certifiedProfile j).1.level = 12 ∧
    ∀ i : Fin 5, (certifiedProfile j).1.digits i = profileDigit j i := by
  have h := checked_at 0 agrees (len := 747) allAgree j.val (Nat.zero_le _) (by omega)
  have hi : Fin.ofNat 747 j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  simpa [agrees, hi] using h

/-- On every angle of a genuinely matched original closed box, the selected column is excluded. -/
theorem original_physical {n : Nat} {j : Fin 747} {c : Fin 6} {p : Fin 5 ≃ Fin 5}
    {neg : Bool} {w : Fin 5 → ℤ} (h : OriginalMatch n c j p neg w) :
    TaoBoxes.Excluded (fun i => TaoBoxes.middle 12 (inputDigit n i) - (sourceExponent c i : ℝ)/3)
      (1/(2*(12 : ℝ))) := by
  obtain ⟨hl, hd⟩ := profileAgrees j
  have hmatch : TaoBoxes.Matches (certifiedProfile j).1.level (inputDigit n) (sourceExponent c)
      (certifiedProfile j).1.digits p neg w := by
    rw [hl, funext hd]
    exact h
  have physical := TaoBoxes.original_of_matches (certifiedProfile j).1 (by omega)
    (certifiedProfile j).2 (inputDigit n) (sourceExponent c) p neg w hmatch
  simpa only [hl, Nat.cast_ofNat] using physical

/-- Any checked original-index domain yields a physical cover using the same published retained array. -/
theorem physical_of_classification {n : Nat} (h : (∃ k : Fin 24240, retainedId k = n) ∨
    ∃ j : Fin 747, ∃ c : Fin 6, ∃ p : Fin 5 ≃ Fin 5, ∃ neg : Bool, ∃ w : Fin 5 → ℤ,
      OriginalMatch n c j p neg w) :
    (∃ k : Fin 24240, retainedId k = n) ∨ ∃ c : Fin 6,
      TaoBoxes.Excluded (fun i => TaoBoxes.middle 12 (inputDigit n i) - (sourceExponent c i : ℝ)/3)
        (1/(2*(12 : ℝ))) := by
  rcases h with hk | ⟨j, c, p, neg, w, hm⟩
  · exact Or.inl hk
  · exact Or.inr ⟨c, original_physical hm⟩

run_cmd do
  for ax in ← Lean.collectAxioms ``physical_of_classification do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom: {ax}"

end QatlibOpenQuestions.MUB6.TaoM12
