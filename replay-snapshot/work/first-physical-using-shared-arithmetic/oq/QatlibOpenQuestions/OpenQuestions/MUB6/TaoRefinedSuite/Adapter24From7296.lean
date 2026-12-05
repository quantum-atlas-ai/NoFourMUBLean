module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level24From7296
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 24, indices [7296,7680)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter24From7296

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles24_7296_7680

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell7296, cell7296_ok⟩, ⟨cell7297, cell7297_ok⟩, ⟨cell7298, cell7298_ok⟩, ⟨cell7299, cell7299_ok⟩, ⟨cell7300, cell7300_ok⟩, ⟨cell7301, cell7301_ok⟩, ⟨cell7302, cell7302_ok⟩, ⟨cell7303, cell7303_ok⟩, ⟨cell7304, cell7304_ok⟩, ⟨cell7305, cell7305_ok⟩, ⟨cell7306, cell7306_ok⟩, ⟨cell7307, cell7307_ok⟩],
  #[⟨cell7308, cell7308_ok⟩, ⟨cell7309, cell7309_ok⟩, ⟨cell7310, cell7310_ok⟩, ⟨cell7311, cell7311_ok⟩, ⟨cell7312, cell7312_ok⟩, ⟨cell7313, cell7313_ok⟩, ⟨cell7314, cell7314_ok⟩, ⟨cell7315, cell7315_ok⟩, ⟨cell7316, cell7316_ok⟩, ⟨cell7317, cell7317_ok⟩, ⟨cell7318, cell7318_ok⟩, ⟨cell7319, cell7319_ok⟩],
  #[⟨cell7320, cell7320_ok⟩, ⟨cell7321, cell7321_ok⟩, ⟨cell7322, cell7322_ok⟩, ⟨cell7323, cell7323_ok⟩, ⟨cell7324, cell7324_ok⟩, ⟨cell7325, cell7325_ok⟩, ⟨cell7326, cell7326_ok⟩, ⟨cell7327, cell7327_ok⟩, ⟨cell7328, cell7328_ok⟩, ⟨cell7329, cell7329_ok⟩, ⟨cell7330, cell7330_ok⟩, ⟨cell7331, cell7331_ok⟩],
  #[⟨cell7332, cell7332_ok⟩, ⟨cell7333, cell7333_ok⟩, ⟨cell7334, cell7334_ok⟩, ⟨cell7335, cell7335_ok⟩, ⟨cell7336, cell7336_ok⟩, ⟨cell7337, cell7337_ok⟩, ⟨cell7338, cell7338_ok⟩, ⟨cell7339, cell7339_ok⟩, ⟨cell7340, cell7340_ok⟩, ⟨cell7341, cell7341_ok⟩, ⟨cell7342, cell7342_ok⟩, ⟨cell7343, cell7343_ok⟩],
  #[⟨cell7344, cell7344_ok⟩, ⟨cell7345, cell7345_ok⟩, ⟨cell7346, cell7346_ok⟩, ⟨cell7347, cell7347_ok⟩, ⟨cell7348, cell7348_ok⟩, ⟨cell7349, cell7349_ok⟩, ⟨cell7350, cell7350_ok⟩, ⟨cell7351, cell7351_ok⟩, ⟨cell7352, cell7352_ok⟩, ⟨cell7353, cell7353_ok⟩, ⟨cell7354, cell7354_ok⟩, ⟨cell7355, cell7355_ok⟩],
  #[⟨cell7356, cell7356_ok⟩, ⟨cell7357, cell7357_ok⟩, ⟨cell7358, cell7358_ok⟩, ⟨cell7359, cell7359_ok⟩, ⟨cell7360, cell7360_ok⟩, ⟨cell7361, cell7361_ok⟩, ⟨cell7362, cell7362_ok⟩, ⟨cell7363, cell7363_ok⟩, ⟨cell7364, cell7364_ok⟩, ⟨cell7365, cell7365_ok⟩, ⟨cell7366, cell7366_ok⟩, ⟨cell7367, cell7367_ok⟩],
  #[⟨cell7368, cell7368_ok⟩, ⟨cell7369, cell7369_ok⟩, ⟨cell7370, cell7370_ok⟩, ⟨cell7371, cell7371_ok⟩, ⟨cell7372, cell7372_ok⟩, ⟨cell7373, cell7373_ok⟩, ⟨cell7374, cell7374_ok⟩, ⟨cell7375, cell7375_ok⟩, ⟨cell7376, cell7376_ok⟩, ⟨cell7377, cell7377_ok⟩, ⟨cell7378, cell7378_ok⟩, ⟨cell7379, cell7379_ok⟩],
  #[⟨cell7380, cell7380_ok⟩, ⟨cell7381, cell7381_ok⟩, ⟨cell7382, cell7382_ok⟩, ⟨cell7383, cell7383_ok⟩, ⟨cell7384, cell7384_ok⟩, ⟨cell7385, cell7385_ok⟩, ⟨cell7386, cell7386_ok⟩, ⟨cell7387, cell7387_ok⟩, ⟨cell7388, cell7388_ok⟩, ⟨cell7389, cell7389_ok⟩, ⟨cell7390, cell7390_ok⟩, ⟨cell7391, cell7391_ok⟩],
  #[⟨cell7392, cell7392_ok⟩, ⟨cell7393, cell7393_ok⟩, ⟨cell7394, cell7394_ok⟩, ⟨cell7395, cell7395_ok⟩, ⟨cell7396, cell7396_ok⟩, ⟨cell7397, cell7397_ok⟩, ⟨cell7398, cell7398_ok⟩, ⟨cell7399, cell7399_ok⟩, ⟨cell7400, cell7400_ok⟩, ⟨cell7401, cell7401_ok⟩, ⟨cell7402, cell7402_ok⟩, ⟨cell7403, cell7403_ok⟩],
  #[⟨cell7404, cell7404_ok⟩, ⟨cell7405, cell7405_ok⟩, ⟨cell7406, cell7406_ok⟩, ⟨cell7407, cell7407_ok⟩, ⟨cell7408, cell7408_ok⟩, ⟨cell7409, cell7409_ok⟩, ⟨cell7410, cell7410_ok⟩, ⟨cell7411, cell7411_ok⟩, ⟨cell7412, cell7412_ok⟩, ⟨cell7413, cell7413_ok⟩, ⟨cell7414, cell7414_ok⟩, ⟨cell7415, cell7415_ok⟩],
  #[⟨cell7416, cell7416_ok⟩, ⟨cell7417, cell7417_ok⟩, ⟨cell7418, cell7418_ok⟩, ⟨cell7419, cell7419_ok⟩, ⟨cell7420, cell7420_ok⟩, ⟨cell7421, cell7421_ok⟩, ⟨cell7422, cell7422_ok⟩, ⟨cell7423, cell7423_ok⟩, ⟨cell7424, cell7424_ok⟩, ⟨cell7425, cell7425_ok⟩, ⟨cell7426, cell7426_ok⟩, ⟨cell7427, cell7427_ok⟩],
  #[⟨cell7428, cell7428_ok⟩, ⟨cell7429, cell7429_ok⟩, ⟨cell7430, cell7430_ok⟩, ⟨cell7431, cell7431_ok⟩, ⟨cell7432, cell7432_ok⟩, ⟨cell7433, cell7433_ok⟩, ⟨cell7434, cell7434_ok⟩, ⟨cell7435, cell7435_ok⟩, ⟨cell7436, cell7436_ok⟩, ⟨cell7437, cell7437_ok⟩, ⟨cell7438, cell7438_ok⟩, ⟨cell7439, cell7439_ok⟩],
  #[⟨cell7440, cell7440_ok⟩, ⟨cell7441, cell7441_ok⟩, ⟨cell7442, cell7442_ok⟩, ⟨cell7443, cell7443_ok⟩, ⟨cell7444, cell7444_ok⟩, ⟨cell7445, cell7445_ok⟩, ⟨cell7446, cell7446_ok⟩, ⟨cell7447, cell7447_ok⟩, ⟨cell7448, cell7448_ok⟩, ⟨cell7449, cell7449_ok⟩, ⟨cell7450, cell7450_ok⟩, ⟨cell7451, cell7451_ok⟩],
  #[⟨cell7452, cell7452_ok⟩, ⟨cell7453, cell7453_ok⟩, ⟨cell7454, cell7454_ok⟩, ⟨cell7455, cell7455_ok⟩, ⟨cell7456, cell7456_ok⟩, ⟨cell7457, cell7457_ok⟩, ⟨cell7458, cell7458_ok⟩, ⟨cell7459, cell7459_ok⟩, ⟨cell7460, cell7460_ok⟩, ⟨cell7461, cell7461_ok⟩, ⟨cell7462, cell7462_ok⟩, ⟨cell7463, cell7463_ok⟩],
  #[⟨cell7464, cell7464_ok⟩, ⟨cell7465, cell7465_ok⟩, ⟨cell7466, cell7466_ok⟩, ⟨cell7467, cell7467_ok⟩, ⟨cell7468, cell7468_ok⟩, ⟨cell7469, cell7469_ok⟩, ⟨cell7470, cell7470_ok⟩, ⟨cell7471, cell7471_ok⟩, ⟨cell7472, cell7472_ok⟩, ⟨cell7473, cell7473_ok⟩, ⟨cell7474, cell7474_ok⟩, ⟨cell7475, cell7475_ok⟩],
  #[⟨cell7476, cell7476_ok⟩, ⟨cell7477, cell7477_ok⟩, ⟨cell7478, cell7478_ok⟩, ⟨cell7479, cell7479_ok⟩, ⟨cell7480, cell7480_ok⟩, ⟨cell7481, cell7481_ok⟩, ⟨cell7482, cell7482_ok⟩, ⟨cell7483, cell7483_ok⟩, ⟨cell7484, cell7484_ok⟩, ⟨cell7485, cell7485_ok⟩, ⟨cell7486, cell7486_ok⟩, ⟨cell7487, cell7487_ok⟩],
  #[⟨cell7488, cell7488_ok⟩, ⟨cell7489, cell7489_ok⟩, ⟨cell7490, cell7490_ok⟩, ⟨cell7491, cell7491_ok⟩, ⟨cell7492, cell7492_ok⟩, ⟨cell7493, cell7493_ok⟩, ⟨cell7494, cell7494_ok⟩, ⟨cell7495, cell7495_ok⟩, ⟨cell7496, cell7496_ok⟩, ⟨cell7497, cell7497_ok⟩, ⟨cell7498, cell7498_ok⟩, ⟨cell7499, cell7499_ok⟩],
  #[⟨cell7500, cell7500_ok⟩, ⟨cell7501, cell7501_ok⟩, ⟨cell7502, cell7502_ok⟩, ⟨cell7503, cell7503_ok⟩, ⟨cell7504, cell7504_ok⟩, ⟨cell7505, cell7505_ok⟩, ⟨cell7506, cell7506_ok⟩, ⟨cell7507, cell7507_ok⟩, ⟨cell7508, cell7508_ok⟩, ⟨cell7509, cell7509_ok⟩, ⟨cell7510, cell7510_ok⟩, ⟨cell7511, cell7511_ok⟩],
  #[⟨cell7512, cell7512_ok⟩, ⟨cell7513, cell7513_ok⟩, ⟨cell7514, cell7514_ok⟩, ⟨cell7515, cell7515_ok⟩, ⟨cell7516, cell7516_ok⟩, ⟨cell7517, cell7517_ok⟩, ⟨cell7518, cell7518_ok⟩, ⟨cell7519, cell7519_ok⟩, ⟨cell7520, cell7520_ok⟩, ⟨cell7521, cell7521_ok⟩, ⟨cell7522, cell7522_ok⟩, ⟨cell7523, cell7523_ok⟩],
  #[⟨cell7524, cell7524_ok⟩, ⟨cell7525, cell7525_ok⟩, ⟨cell7526, cell7526_ok⟩, ⟨cell7527, cell7527_ok⟩, ⟨cell7528, cell7528_ok⟩, ⟨cell7529, cell7529_ok⟩, ⟨cell7530, cell7530_ok⟩, ⟨cell7531, cell7531_ok⟩, ⟨cell7532, cell7532_ok⟩, ⟨cell7533, cell7533_ok⟩, ⟨cell7534, cell7534_ok⟩, ⟨cell7535, cell7535_ok⟩],
  #[⟨cell7536, cell7536_ok⟩, ⟨cell7537, cell7537_ok⟩, ⟨cell7538, cell7538_ok⟩, ⟨cell7539, cell7539_ok⟩, ⟨cell7540, cell7540_ok⟩, ⟨cell7541, cell7541_ok⟩, ⟨cell7542, cell7542_ok⟩, ⟨cell7543, cell7543_ok⟩, ⟨cell7544, cell7544_ok⟩, ⟨cell7545, cell7545_ok⟩, ⟨cell7546, cell7546_ok⟩, ⟨cell7547, cell7547_ok⟩],
  #[⟨cell7548, cell7548_ok⟩, ⟨cell7549, cell7549_ok⟩, ⟨cell7550, cell7550_ok⟩, ⟨cell7551, cell7551_ok⟩, ⟨cell7552, cell7552_ok⟩, ⟨cell7553, cell7553_ok⟩, ⟨cell7554, cell7554_ok⟩, ⟨cell7555, cell7555_ok⟩, ⟨cell7556, cell7556_ok⟩, ⟨cell7557, cell7557_ok⟩, ⟨cell7558, cell7558_ok⟩, ⟨cell7559, cell7559_ok⟩],
  #[⟨cell7560, cell7560_ok⟩, ⟨cell7561, cell7561_ok⟩, ⟨cell7562, cell7562_ok⟩, ⟨cell7563, cell7563_ok⟩, ⟨cell7564, cell7564_ok⟩, ⟨cell7565, cell7565_ok⟩, ⟨cell7566, cell7566_ok⟩, ⟨cell7567, cell7567_ok⟩, ⟨cell7568, cell7568_ok⟩, ⟨cell7569, cell7569_ok⟩, ⟨cell7570, cell7570_ok⟩, ⟨cell7571, cell7571_ok⟩],
  #[⟨cell7572, cell7572_ok⟩, ⟨cell7573, cell7573_ok⟩, ⟨cell7574, cell7574_ok⟩, ⟨cell7575, cell7575_ok⟩, ⟨cell7576, cell7576_ok⟩, ⟨cell7577, cell7577_ok⟩, ⟨cell7578, cell7578_ok⟩, ⟨cell7579, cell7579_ok⟩, ⟨cell7580, cell7580_ok⟩, ⟨cell7581, cell7581_ok⟩, ⟨cell7582, cell7582_ok⟩, ⟨cell7583, cell7583_ok⟩],
  #[⟨cell7584, cell7584_ok⟩, ⟨cell7585, cell7585_ok⟩, ⟨cell7586, cell7586_ok⟩, ⟨cell7587, cell7587_ok⟩, ⟨cell7588, cell7588_ok⟩, ⟨cell7589, cell7589_ok⟩, ⟨cell7590, cell7590_ok⟩, ⟨cell7591, cell7591_ok⟩, ⟨cell7592, cell7592_ok⟩, ⟨cell7593, cell7593_ok⟩, ⟨cell7594, cell7594_ok⟩, ⟨cell7595, cell7595_ok⟩],
  #[⟨cell7596, cell7596_ok⟩, ⟨cell7597, cell7597_ok⟩, ⟨cell7598, cell7598_ok⟩, ⟨cell7599, cell7599_ok⟩, ⟨cell7600, cell7600_ok⟩, ⟨cell7601, cell7601_ok⟩, ⟨cell7602, cell7602_ok⟩, ⟨cell7603, cell7603_ok⟩, ⟨cell7604, cell7604_ok⟩, ⟨cell7605, cell7605_ok⟩, ⟨cell7606, cell7606_ok⟩, ⟨cell7607, cell7607_ok⟩],
  #[⟨cell7608, cell7608_ok⟩, ⟨cell7609, cell7609_ok⟩, ⟨cell7610, cell7610_ok⟩, ⟨cell7611, cell7611_ok⟩, ⟨cell7612, cell7612_ok⟩, ⟨cell7613, cell7613_ok⟩, ⟨cell7614, cell7614_ok⟩, ⟨cell7615, cell7615_ok⟩, ⟨cell7616, cell7616_ok⟩, ⟨cell7617, cell7617_ok⟩, ⟨cell7618, cell7618_ok⟩, ⟨cell7619, cell7619_ok⟩],
  #[⟨cell7620, cell7620_ok⟩, ⟨cell7621, cell7621_ok⟩, ⟨cell7622, cell7622_ok⟩, ⟨cell7623, cell7623_ok⟩, ⟨cell7624, cell7624_ok⟩, ⟨cell7625, cell7625_ok⟩, ⟨cell7626, cell7626_ok⟩, ⟨cell7627, cell7627_ok⟩, ⟨cell7628, cell7628_ok⟩, ⟨cell7629, cell7629_ok⟩, ⟨cell7630, cell7630_ok⟩, ⟨cell7631, cell7631_ok⟩],
  #[⟨cell7632, cell7632_ok⟩, ⟨cell7633, cell7633_ok⟩, ⟨cell7634, cell7634_ok⟩, ⟨cell7635, cell7635_ok⟩, ⟨cell7636, cell7636_ok⟩, ⟨cell7637, cell7637_ok⟩, ⟨cell7638, cell7638_ok⟩, ⟨cell7639, cell7639_ok⟩, ⟨cell7640, cell7640_ok⟩, ⟨cell7641, cell7641_ok⟩, ⟨cell7642, cell7642_ok⟩, ⟨cell7643, cell7643_ok⟩],
  #[⟨cell7644, cell7644_ok⟩, ⟨cell7645, cell7645_ok⟩, ⟨cell7646, cell7646_ok⟩, ⟨cell7647, cell7647_ok⟩, ⟨cell7648, cell7648_ok⟩, ⟨cell7649, cell7649_ok⟩, ⟨cell7650, cell7650_ok⟩, ⟨cell7651, cell7651_ok⟩, ⟨cell7652, cell7652_ok⟩, ⟨cell7653, cell7653_ok⟩, ⟨cell7654, cell7654_ok⟩, ⟨cell7655, cell7655_ok⟩],
  #[⟨cell7656, cell7656_ok⟩, ⟨cell7657, cell7657_ok⟩, ⟨cell7658, cell7658_ok⟩, ⟨cell7659, cell7659_ok⟩, ⟨cell7660, cell7660_ok⟩, ⟨cell7661, cell7661_ok⟩, ⟨cell7662, cell7662_ok⟩, ⟨cell7663, cell7663_ok⟩, ⟨cell7664, cell7664_ok⟩, ⟨cell7665, cell7665_ok⟩, ⟨cell7666, cell7666_ok⟩, ⟨cell7667, cell7667_ok⟩],
  #[⟨cell7668, cell7668_ok⟩, ⟨cell7669, cell7669_ok⟩, ⟨cell7670, cell7670_ok⟩, ⟨cell7671, cell7671_ok⟩, ⟨cell7672, cell7672_ok⟩, ⟨cell7673, cell7673_ok⟩, ⟨cell7674, cell7674_ok⟩, ⟨cell7675, cell7675_ok⟩, ⟨cell7676, cell7676_ok⟩, ⟨cell7677, cell7677_ok⟩, ⟨cell7678, cell7678_ok⟩, ⟨cell7679, cell7679_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-7296
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell7296, cell7296_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 24) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level24 j i)

private theorem ok7296 : checkRange 7296 agrees 32 = true := by decide +kernel

private theorem ok7328 : checkRange 7328 agrees 32 = true := by decide +kernel

private theorem ok7360 : checkRange 7360 agrees 32 = true := by decide +kernel

private theorem ok7392 : checkRange 7392 agrees 32 = true := by decide +kernel

private theorem ok7424 : checkRange 7424 agrees 32 = true := by decide +kernel

private theorem ok7456 : checkRange 7456 agrees 32 = true := by decide +kernel

private theorem ok7488 : checkRange 7488 agrees 32 = true := by decide +kernel

private theorem ok7520 : checkRange 7520 agrees 32 = true := by decide +kernel

private theorem ok7552 : checkRange 7552 agrees 32 = true := by decide +kernel

private theorem ok7584 : checkRange 7584 agrees 32 = true := by decide +kernel

private theorem ok7616 : checkRange 7616 agrees 32 = true := by decide +kernel

private theorem ok7648 : checkRange 7648 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 7296 agrees 384 = true :=
  (checked_append 7296 agrees 192 192
    (checked_append 7296 agrees 96 96
    (checked_append 7296 agrees 32 64
    ok7296 (checked_append 7328 agrees 32 32
    ok7328 ok7360)) (checked_append 7392 agrees 32 64
    ok7392 (checked_append 7424 agrees 32 32
    ok7424 ok7456))) (checked_append 7488 agrees 96 96
    (checked_append 7488 agrees 32 64
    ok7488 (checked_append 7520 agrees 32 32
    ok7520 ok7552)) (checked_append 7584 agrees 32 64
    ok7584 (checked_append 7616 agrees 32 32
    ok7616 ok7648))))

theorem supply (j : Nat) (hlo : 7296 ≤ j) (hhi : j < 7680) :
    ∃ c : QuadraticCell, c.level = level24.m ∧ (∀ i, c.digits i = profileDigit level24 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 7296 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 24 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level24 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter24From7296
end QatlibOpenQuestions.MUB6.TaoRefined
