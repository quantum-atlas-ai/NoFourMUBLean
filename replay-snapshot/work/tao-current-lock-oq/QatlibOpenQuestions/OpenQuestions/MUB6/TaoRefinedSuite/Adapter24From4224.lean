module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level24From4224
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 24, indices [4224,4608)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter24From4224

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles24_4224_4608

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell4224, cell4224_ok⟩, ⟨cell4225, cell4225_ok⟩, ⟨cell4226, cell4226_ok⟩, ⟨cell4227, cell4227_ok⟩, ⟨cell4228, cell4228_ok⟩, ⟨cell4229, cell4229_ok⟩, ⟨cell4230, cell4230_ok⟩, ⟨cell4231, cell4231_ok⟩, ⟨cell4232, cell4232_ok⟩, ⟨cell4233, cell4233_ok⟩, ⟨cell4234, cell4234_ok⟩, ⟨cell4235, cell4235_ok⟩],
  #[⟨cell4236, cell4236_ok⟩, ⟨cell4237, cell4237_ok⟩, ⟨cell4238, cell4238_ok⟩, ⟨cell4239, cell4239_ok⟩, ⟨cell4240, cell4240_ok⟩, ⟨cell4241, cell4241_ok⟩, ⟨cell4242, cell4242_ok⟩, ⟨cell4243, cell4243_ok⟩, ⟨cell4244, cell4244_ok⟩, ⟨cell4245, cell4245_ok⟩, ⟨cell4246, cell4246_ok⟩, ⟨cell4247, cell4247_ok⟩],
  #[⟨cell4248, cell4248_ok⟩, ⟨cell4249, cell4249_ok⟩, ⟨cell4250, cell4250_ok⟩, ⟨cell4251, cell4251_ok⟩, ⟨cell4252, cell4252_ok⟩, ⟨cell4253, cell4253_ok⟩, ⟨cell4254, cell4254_ok⟩, ⟨cell4255, cell4255_ok⟩, ⟨cell4256, cell4256_ok⟩, ⟨cell4257, cell4257_ok⟩, ⟨cell4258, cell4258_ok⟩, ⟨cell4259, cell4259_ok⟩],
  #[⟨cell4260, cell4260_ok⟩, ⟨cell4261, cell4261_ok⟩, ⟨cell4262, cell4262_ok⟩, ⟨cell4263, cell4263_ok⟩, ⟨cell4264, cell4264_ok⟩, ⟨cell4265, cell4265_ok⟩, ⟨cell4266, cell4266_ok⟩, ⟨cell4267, cell4267_ok⟩, ⟨cell4268, cell4268_ok⟩, ⟨cell4269, cell4269_ok⟩, ⟨cell4270, cell4270_ok⟩, ⟨cell4271, cell4271_ok⟩],
  #[⟨cell4272, cell4272_ok⟩, ⟨cell4273, cell4273_ok⟩, ⟨cell4274, cell4274_ok⟩, ⟨cell4275, cell4275_ok⟩, ⟨cell4276, cell4276_ok⟩, ⟨cell4277, cell4277_ok⟩, ⟨cell4278, cell4278_ok⟩, ⟨cell4279, cell4279_ok⟩, ⟨cell4280, cell4280_ok⟩, ⟨cell4281, cell4281_ok⟩, ⟨cell4282, cell4282_ok⟩, ⟨cell4283, cell4283_ok⟩],
  #[⟨cell4284, cell4284_ok⟩, ⟨cell4285, cell4285_ok⟩, ⟨cell4286, cell4286_ok⟩, ⟨cell4287, cell4287_ok⟩, ⟨cell4288, cell4288_ok⟩, ⟨cell4289, cell4289_ok⟩, ⟨cell4290, cell4290_ok⟩, ⟨cell4291, cell4291_ok⟩, ⟨cell4292, cell4292_ok⟩, ⟨cell4293, cell4293_ok⟩, ⟨cell4294, cell4294_ok⟩, ⟨cell4295, cell4295_ok⟩],
  #[⟨cell4296, cell4296_ok⟩, ⟨cell4297, cell4297_ok⟩, ⟨cell4298, cell4298_ok⟩, ⟨cell4299, cell4299_ok⟩, ⟨cell4300, cell4300_ok⟩, ⟨cell4301, cell4301_ok⟩, ⟨cell4302, cell4302_ok⟩, ⟨cell4303, cell4303_ok⟩, ⟨cell4304, cell4304_ok⟩, ⟨cell4305, cell4305_ok⟩, ⟨cell4306, cell4306_ok⟩, ⟨cell4307, cell4307_ok⟩],
  #[⟨cell4308, cell4308_ok⟩, ⟨cell4309, cell4309_ok⟩, ⟨cell4310, cell4310_ok⟩, ⟨cell4311, cell4311_ok⟩, ⟨cell4312, cell4312_ok⟩, ⟨cell4313, cell4313_ok⟩, ⟨cell4314, cell4314_ok⟩, ⟨cell4315, cell4315_ok⟩, ⟨cell4316, cell4316_ok⟩, ⟨cell4317, cell4317_ok⟩, ⟨cell4318, cell4318_ok⟩, ⟨cell4319, cell4319_ok⟩],
  #[⟨cell4320, cell4320_ok⟩, ⟨cell4321, cell4321_ok⟩, ⟨cell4322, cell4322_ok⟩, ⟨cell4323, cell4323_ok⟩, ⟨cell4324, cell4324_ok⟩, ⟨cell4325, cell4325_ok⟩, ⟨cell4326, cell4326_ok⟩, ⟨cell4327, cell4327_ok⟩, ⟨cell4328, cell4328_ok⟩, ⟨cell4329, cell4329_ok⟩, ⟨cell4330, cell4330_ok⟩, ⟨cell4331, cell4331_ok⟩],
  #[⟨cell4332, cell4332_ok⟩, ⟨cell4333, cell4333_ok⟩, ⟨cell4334, cell4334_ok⟩, ⟨cell4335, cell4335_ok⟩, ⟨cell4336, cell4336_ok⟩, ⟨cell4337, cell4337_ok⟩, ⟨cell4338, cell4338_ok⟩, ⟨cell4339, cell4339_ok⟩, ⟨cell4340, cell4340_ok⟩, ⟨cell4341, cell4341_ok⟩, ⟨cell4342, cell4342_ok⟩, ⟨cell4343, cell4343_ok⟩],
  #[⟨cell4344, cell4344_ok⟩, ⟨cell4345, cell4345_ok⟩, ⟨cell4346, cell4346_ok⟩, ⟨cell4347, cell4347_ok⟩, ⟨cell4348, cell4348_ok⟩, ⟨cell4349, cell4349_ok⟩, ⟨cell4350, cell4350_ok⟩, ⟨cell4351, cell4351_ok⟩, ⟨cell4352, cell4352_ok⟩, ⟨cell4353, cell4353_ok⟩, ⟨cell4354, cell4354_ok⟩, ⟨cell4355, cell4355_ok⟩],
  #[⟨cell4356, cell4356_ok⟩, ⟨cell4357, cell4357_ok⟩, ⟨cell4358, cell4358_ok⟩, ⟨cell4359, cell4359_ok⟩, ⟨cell4360, cell4360_ok⟩, ⟨cell4361, cell4361_ok⟩, ⟨cell4362, cell4362_ok⟩, ⟨cell4363, cell4363_ok⟩, ⟨cell4364, cell4364_ok⟩, ⟨cell4365, cell4365_ok⟩, ⟨cell4366, cell4366_ok⟩, ⟨cell4367, cell4367_ok⟩],
  #[⟨cell4368, cell4368_ok⟩, ⟨cell4369, cell4369_ok⟩, ⟨cell4370, cell4370_ok⟩, ⟨cell4371, cell4371_ok⟩, ⟨cell4372, cell4372_ok⟩, ⟨cell4373, cell4373_ok⟩, ⟨cell4374, cell4374_ok⟩, ⟨cell4375, cell4375_ok⟩, ⟨cell4376, cell4376_ok⟩, ⟨cell4377, cell4377_ok⟩, ⟨cell4378, cell4378_ok⟩, ⟨cell4379, cell4379_ok⟩],
  #[⟨cell4380, cell4380_ok⟩, ⟨cell4381, cell4381_ok⟩, ⟨cell4382, cell4382_ok⟩, ⟨cell4383, cell4383_ok⟩, ⟨cell4384, cell4384_ok⟩, ⟨cell4385, cell4385_ok⟩, ⟨cell4386, cell4386_ok⟩, ⟨cell4387, cell4387_ok⟩, ⟨cell4388, cell4388_ok⟩, ⟨cell4389, cell4389_ok⟩, ⟨cell4390, cell4390_ok⟩, ⟨cell4391, cell4391_ok⟩],
  #[⟨cell4392, cell4392_ok⟩, ⟨cell4393, cell4393_ok⟩, ⟨cell4394, cell4394_ok⟩, ⟨cell4395, cell4395_ok⟩, ⟨cell4396, cell4396_ok⟩, ⟨cell4397, cell4397_ok⟩, ⟨cell4398, cell4398_ok⟩, ⟨cell4399, cell4399_ok⟩, ⟨cell4400, cell4400_ok⟩, ⟨cell4401, cell4401_ok⟩, ⟨cell4402, cell4402_ok⟩, ⟨cell4403, cell4403_ok⟩],
  #[⟨cell4404, cell4404_ok⟩, ⟨cell4405, cell4405_ok⟩, ⟨cell4406, cell4406_ok⟩, ⟨cell4407, cell4407_ok⟩, ⟨cell4408, cell4408_ok⟩, ⟨cell4409, cell4409_ok⟩, ⟨cell4410, cell4410_ok⟩, ⟨cell4411, cell4411_ok⟩, ⟨cell4412, cell4412_ok⟩, ⟨cell4413, cell4413_ok⟩, ⟨cell4414, cell4414_ok⟩, ⟨cell4415, cell4415_ok⟩],
  #[⟨cell4416, cell4416_ok⟩, ⟨cell4417, cell4417_ok⟩, ⟨cell4418, cell4418_ok⟩, ⟨cell4419, cell4419_ok⟩, ⟨cell4420, cell4420_ok⟩, ⟨cell4421, cell4421_ok⟩, ⟨cell4422, cell4422_ok⟩, ⟨cell4423, cell4423_ok⟩, ⟨cell4424, cell4424_ok⟩, ⟨cell4425, cell4425_ok⟩, ⟨cell4426, cell4426_ok⟩, ⟨cell4427, cell4427_ok⟩],
  #[⟨cell4428, cell4428_ok⟩, ⟨cell4429, cell4429_ok⟩, ⟨cell4430, cell4430_ok⟩, ⟨cell4431, cell4431_ok⟩, ⟨cell4432, cell4432_ok⟩, ⟨cell4433, cell4433_ok⟩, ⟨cell4434, cell4434_ok⟩, ⟨cell4435, cell4435_ok⟩, ⟨cell4436, cell4436_ok⟩, ⟨cell4437, cell4437_ok⟩, ⟨cell4438, cell4438_ok⟩, ⟨cell4439, cell4439_ok⟩],
  #[⟨cell4440, cell4440_ok⟩, ⟨cell4441, cell4441_ok⟩, ⟨cell4442, cell4442_ok⟩, ⟨cell4443, cell4443_ok⟩, ⟨cell4444, cell4444_ok⟩, ⟨cell4445, cell4445_ok⟩, ⟨cell4446, cell4446_ok⟩, ⟨cell4447, cell4447_ok⟩, ⟨cell4448, cell4448_ok⟩, ⟨cell4449, cell4449_ok⟩, ⟨cell4450, cell4450_ok⟩, ⟨cell4451, cell4451_ok⟩],
  #[⟨cell4452, cell4452_ok⟩, ⟨cell4453, cell4453_ok⟩, ⟨cell4454, cell4454_ok⟩, ⟨cell4455, cell4455_ok⟩, ⟨cell4456, cell4456_ok⟩, ⟨cell4457, cell4457_ok⟩, ⟨cell4458, cell4458_ok⟩, ⟨cell4459, cell4459_ok⟩, ⟨cell4460, cell4460_ok⟩, ⟨cell4461, cell4461_ok⟩, ⟨cell4462, cell4462_ok⟩, ⟨cell4463, cell4463_ok⟩],
  #[⟨cell4464, cell4464_ok⟩, ⟨cell4465, cell4465_ok⟩, ⟨cell4466, cell4466_ok⟩, ⟨cell4467, cell4467_ok⟩, ⟨cell4468, cell4468_ok⟩, ⟨cell4469, cell4469_ok⟩, ⟨cell4470, cell4470_ok⟩, ⟨cell4471, cell4471_ok⟩, ⟨cell4472, cell4472_ok⟩, ⟨cell4473, cell4473_ok⟩, ⟨cell4474, cell4474_ok⟩, ⟨cell4475, cell4475_ok⟩],
  #[⟨cell4476, cell4476_ok⟩, ⟨cell4477, cell4477_ok⟩, ⟨cell4478, cell4478_ok⟩, ⟨cell4479, cell4479_ok⟩, ⟨cell4480, cell4480_ok⟩, ⟨cell4481, cell4481_ok⟩, ⟨cell4482, cell4482_ok⟩, ⟨cell4483, cell4483_ok⟩, ⟨cell4484, cell4484_ok⟩, ⟨cell4485, cell4485_ok⟩, ⟨cell4486, cell4486_ok⟩, ⟨cell4487, cell4487_ok⟩],
  #[⟨cell4488, cell4488_ok⟩, ⟨cell4489, cell4489_ok⟩, ⟨cell4490, cell4490_ok⟩, ⟨cell4491, cell4491_ok⟩, ⟨cell4492, cell4492_ok⟩, ⟨cell4493, cell4493_ok⟩, ⟨cell4494, cell4494_ok⟩, ⟨cell4495, cell4495_ok⟩, ⟨cell4496, cell4496_ok⟩, ⟨cell4497, cell4497_ok⟩, ⟨cell4498, cell4498_ok⟩, ⟨cell4499, cell4499_ok⟩],
  #[⟨cell4500, cell4500_ok⟩, ⟨cell4501, cell4501_ok⟩, ⟨cell4502, cell4502_ok⟩, ⟨cell4503, cell4503_ok⟩, ⟨cell4504, cell4504_ok⟩, ⟨cell4505, cell4505_ok⟩, ⟨cell4506, cell4506_ok⟩, ⟨cell4507, cell4507_ok⟩, ⟨cell4508, cell4508_ok⟩, ⟨cell4509, cell4509_ok⟩, ⟨cell4510, cell4510_ok⟩, ⟨cell4511, cell4511_ok⟩],
  #[⟨cell4512, cell4512_ok⟩, ⟨cell4513, cell4513_ok⟩, ⟨cell4514, cell4514_ok⟩, ⟨cell4515, cell4515_ok⟩, ⟨cell4516, cell4516_ok⟩, ⟨cell4517, cell4517_ok⟩, ⟨cell4518, cell4518_ok⟩, ⟨cell4519, cell4519_ok⟩, ⟨cell4520, cell4520_ok⟩, ⟨cell4521, cell4521_ok⟩, ⟨cell4522, cell4522_ok⟩, ⟨cell4523, cell4523_ok⟩],
  #[⟨cell4524, cell4524_ok⟩, ⟨cell4525, cell4525_ok⟩, ⟨cell4526, cell4526_ok⟩, ⟨cell4527, cell4527_ok⟩, ⟨cell4528, cell4528_ok⟩, ⟨cell4529, cell4529_ok⟩, ⟨cell4530, cell4530_ok⟩, ⟨cell4531, cell4531_ok⟩, ⟨cell4532, cell4532_ok⟩, ⟨cell4533, cell4533_ok⟩, ⟨cell4534, cell4534_ok⟩, ⟨cell4535, cell4535_ok⟩],
  #[⟨cell4536, cell4536_ok⟩, ⟨cell4537, cell4537_ok⟩, ⟨cell4538, cell4538_ok⟩, ⟨cell4539, cell4539_ok⟩, ⟨cell4540, cell4540_ok⟩, ⟨cell4541, cell4541_ok⟩, ⟨cell4542, cell4542_ok⟩, ⟨cell4543, cell4543_ok⟩, ⟨cell4544, cell4544_ok⟩, ⟨cell4545, cell4545_ok⟩, ⟨cell4546, cell4546_ok⟩, ⟨cell4547, cell4547_ok⟩],
  #[⟨cell4548, cell4548_ok⟩, ⟨cell4549, cell4549_ok⟩, ⟨cell4550, cell4550_ok⟩, ⟨cell4551, cell4551_ok⟩, ⟨cell4552, cell4552_ok⟩, ⟨cell4553, cell4553_ok⟩, ⟨cell4554, cell4554_ok⟩, ⟨cell4555, cell4555_ok⟩, ⟨cell4556, cell4556_ok⟩, ⟨cell4557, cell4557_ok⟩, ⟨cell4558, cell4558_ok⟩, ⟨cell4559, cell4559_ok⟩],
  #[⟨cell4560, cell4560_ok⟩, ⟨cell4561, cell4561_ok⟩, ⟨cell4562, cell4562_ok⟩, ⟨cell4563, cell4563_ok⟩, ⟨cell4564, cell4564_ok⟩, ⟨cell4565, cell4565_ok⟩, ⟨cell4566, cell4566_ok⟩, ⟨cell4567, cell4567_ok⟩, ⟨cell4568, cell4568_ok⟩, ⟨cell4569, cell4569_ok⟩, ⟨cell4570, cell4570_ok⟩, ⟨cell4571, cell4571_ok⟩],
  #[⟨cell4572, cell4572_ok⟩, ⟨cell4573, cell4573_ok⟩, ⟨cell4574, cell4574_ok⟩, ⟨cell4575, cell4575_ok⟩, ⟨cell4576, cell4576_ok⟩, ⟨cell4577, cell4577_ok⟩, ⟨cell4578, cell4578_ok⟩, ⟨cell4579, cell4579_ok⟩, ⟨cell4580, cell4580_ok⟩, ⟨cell4581, cell4581_ok⟩, ⟨cell4582, cell4582_ok⟩, ⟨cell4583, cell4583_ok⟩],
  #[⟨cell4584, cell4584_ok⟩, ⟨cell4585, cell4585_ok⟩, ⟨cell4586, cell4586_ok⟩, ⟨cell4587, cell4587_ok⟩, ⟨cell4588, cell4588_ok⟩, ⟨cell4589, cell4589_ok⟩, ⟨cell4590, cell4590_ok⟩, ⟨cell4591, cell4591_ok⟩, ⟨cell4592, cell4592_ok⟩, ⟨cell4593, cell4593_ok⟩, ⟨cell4594, cell4594_ok⟩, ⟨cell4595, cell4595_ok⟩],
  #[⟨cell4596, cell4596_ok⟩, ⟨cell4597, cell4597_ok⟩, ⟨cell4598, cell4598_ok⟩, ⟨cell4599, cell4599_ok⟩, ⟨cell4600, cell4600_ok⟩, ⟨cell4601, cell4601_ok⟩, ⟨cell4602, cell4602_ok⟩, ⟨cell4603, cell4603_ok⟩, ⟨cell4604, cell4604_ok⟩, ⟨cell4605, cell4605_ok⟩, ⟨cell4606, cell4606_ok⟩, ⟨cell4607, cell4607_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-4224
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell4224, cell4224_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 24) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level24 j i)

private theorem ok4224 : checkRange 4224 agrees 32 = true := by decide +kernel

private theorem ok4256 : checkRange 4256 agrees 32 = true := by decide +kernel

private theorem ok4288 : checkRange 4288 agrees 32 = true := by decide +kernel

private theorem ok4320 : checkRange 4320 agrees 32 = true := by decide +kernel

private theorem ok4352 : checkRange 4352 agrees 32 = true := by decide +kernel

private theorem ok4384 : checkRange 4384 agrees 32 = true := by decide +kernel

private theorem ok4416 : checkRange 4416 agrees 32 = true := by decide +kernel

private theorem ok4448 : checkRange 4448 agrees 32 = true := by decide +kernel

private theorem ok4480 : checkRange 4480 agrees 32 = true := by decide +kernel

private theorem ok4512 : checkRange 4512 agrees 32 = true := by decide +kernel

private theorem ok4544 : checkRange 4544 agrees 32 = true := by decide +kernel

private theorem ok4576 : checkRange 4576 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 4224 agrees 384 = true :=
  (checked_append 4224 agrees 192 192
    (checked_append 4224 agrees 96 96
    (checked_append 4224 agrees 32 64
    ok4224 (checked_append 4256 agrees 32 32
    ok4256 ok4288)) (checked_append 4320 agrees 32 64
    ok4320 (checked_append 4352 agrees 32 32
    ok4352 ok4384))) (checked_append 4416 agrees 96 96
    (checked_append 4416 agrees 32 64
    ok4416 (checked_append 4448 agrees 32 32
    ok4448 ok4480)) (checked_append 4512 agrees 32 64
    ok4512 (checked_append 4544 agrees 32 32
    ok4544 ok4576))))

theorem supply (j : Nat) (hlo : 4224 ≤ j) (hhi : j < 4608) :
    ∃ c : QuadraticCell, c.level = level24.m ∧ (∀ i, c.digits i = profileDigit level24 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 4224 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 24 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level24 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter24From4224
end QatlibOpenQuestions.MUB6.TaoRefined
