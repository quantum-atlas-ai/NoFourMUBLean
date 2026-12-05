module

public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoRefinementPhysicalProfiles
public import QatlibOpenQuestions.OpenQuestions.MUB6.TaoProfiles.Level96From3456
import Lean.Util.CollectAxioms

/-!
# Physical Tao refinement profiles 96, indices [3456,3840)

oq_supports: mub6
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace QatlibOpenQuestions.MUB6.TaoRefined
namespace Adapter96From3456

open QatlibOpenQuestions.OpenQuestions.MUB6.StageCGraphColorCover

open TaoPhaseGrid TaoPhaseGrid.Profiles96_3456_3840

def certificates : Array (Array CertifiedCell) := #[
  #[⟨cell3456, cell3456_ok⟩, ⟨cell3457, cell3457_ok⟩, ⟨cell3458, cell3458_ok⟩, ⟨cell3459, cell3459_ok⟩, ⟨cell3460, cell3460_ok⟩, ⟨cell3461, cell3461_ok⟩, ⟨cell3462, cell3462_ok⟩, ⟨cell3463, cell3463_ok⟩, ⟨cell3464, cell3464_ok⟩, ⟨cell3465, cell3465_ok⟩, ⟨cell3466, cell3466_ok⟩, ⟨cell3467, cell3467_ok⟩],
  #[⟨cell3468, cell3468_ok⟩, ⟨cell3469, cell3469_ok⟩, ⟨cell3470, cell3470_ok⟩, ⟨cell3471, cell3471_ok⟩, ⟨cell3472, cell3472_ok⟩, ⟨cell3473, cell3473_ok⟩, ⟨cell3474, cell3474_ok⟩, ⟨cell3475, cell3475_ok⟩, ⟨cell3476, cell3476_ok⟩, ⟨cell3477, cell3477_ok⟩, ⟨cell3478, cell3478_ok⟩, ⟨cell3479, cell3479_ok⟩],
  #[⟨cell3480, cell3480_ok⟩, ⟨cell3481, cell3481_ok⟩, ⟨cell3482, cell3482_ok⟩, ⟨cell3483, cell3483_ok⟩, ⟨cell3484, cell3484_ok⟩, ⟨cell3485, cell3485_ok⟩, ⟨cell3486, cell3486_ok⟩, ⟨cell3487, cell3487_ok⟩, ⟨cell3488, cell3488_ok⟩, ⟨cell3489, cell3489_ok⟩, ⟨cell3490, cell3490_ok⟩, ⟨cell3491, cell3491_ok⟩],
  #[⟨cell3492, cell3492_ok⟩, ⟨cell3493, cell3493_ok⟩, ⟨cell3494, cell3494_ok⟩, ⟨cell3495, cell3495_ok⟩, ⟨cell3496, cell3496_ok⟩, ⟨cell3497, cell3497_ok⟩, ⟨cell3498, cell3498_ok⟩, ⟨cell3499, cell3499_ok⟩, ⟨cell3500, cell3500_ok⟩, ⟨cell3501, cell3501_ok⟩, ⟨cell3502, cell3502_ok⟩, ⟨cell3503, cell3503_ok⟩],
  #[⟨cell3504, cell3504_ok⟩, ⟨cell3505, cell3505_ok⟩, ⟨cell3506, cell3506_ok⟩, ⟨cell3507, cell3507_ok⟩, ⟨cell3508, cell3508_ok⟩, ⟨cell3509, cell3509_ok⟩, ⟨cell3510, cell3510_ok⟩, ⟨cell3511, cell3511_ok⟩, ⟨cell3512, cell3512_ok⟩, ⟨cell3513, cell3513_ok⟩, ⟨cell3514, cell3514_ok⟩, ⟨cell3515, cell3515_ok⟩],
  #[⟨cell3516, cell3516_ok⟩, ⟨cell3517, cell3517_ok⟩, ⟨cell3518, cell3518_ok⟩, ⟨cell3519, cell3519_ok⟩, ⟨cell3520, cell3520_ok⟩, ⟨cell3521, cell3521_ok⟩, ⟨cell3522, cell3522_ok⟩, ⟨cell3523, cell3523_ok⟩, ⟨cell3524, cell3524_ok⟩, ⟨cell3525, cell3525_ok⟩, ⟨cell3526, cell3526_ok⟩, ⟨cell3527, cell3527_ok⟩],
  #[⟨cell3528, cell3528_ok⟩, ⟨cell3529, cell3529_ok⟩, ⟨cell3530, cell3530_ok⟩, ⟨cell3531, cell3531_ok⟩, ⟨cell3532, cell3532_ok⟩, ⟨cell3533, cell3533_ok⟩, ⟨cell3534, cell3534_ok⟩, ⟨cell3535, cell3535_ok⟩, ⟨cell3536, cell3536_ok⟩, ⟨cell3537, cell3537_ok⟩, ⟨cell3538, cell3538_ok⟩, ⟨cell3539, cell3539_ok⟩],
  #[⟨cell3540, cell3540_ok⟩, ⟨cell3541, cell3541_ok⟩, ⟨cell3542, cell3542_ok⟩, ⟨cell3543, cell3543_ok⟩, ⟨cell3544, cell3544_ok⟩, ⟨cell3545, cell3545_ok⟩, ⟨cell3546, cell3546_ok⟩, ⟨cell3547, cell3547_ok⟩, ⟨cell3548, cell3548_ok⟩, ⟨cell3549, cell3549_ok⟩, ⟨cell3550, cell3550_ok⟩, ⟨cell3551, cell3551_ok⟩],
  #[⟨cell3552, cell3552_ok⟩, ⟨cell3553, cell3553_ok⟩, ⟨cell3554, cell3554_ok⟩, ⟨cell3555, cell3555_ok⟩, ⟨cell3556, cell3556_ok⟩, ⟨cell3557, cell3557_ok⟩, ⟨cell3558, cell3558_ok⟩, ⟨cell3559, cell3559_ok⟩, ⟨cell3560, cell3560_ok⟩, ⟨cell3561, cell3561_ok⟩, ⟨cell3562, cell3562_ok⟩, ⟨cell3563, cell3563_ok⟩],
  #[⟨cell3564, cell3564_ok⟩, ⟨cell3565, cell3565_ok⟩, ⟨cell3566, cell3566_ok⟩, ⟨cell3567, cell3567_ok⟩, ⟨cell3568, cell3568_ok⟩, ⟨cell3569, cell3569_ok⟩, ⟨cell3570, cell3570_ok⟩, ⟨cell3571, cell3571_ok⟩, ⟨cell3572, cell3572_ok⟩, ⟨cell3573, cell3573_ok⟩, ⟨cell3574, cell3574_ok⟩, ⟨cell3575, cell3575_ok⟩],
  #[⟨cell3576, cell3576_ok⟩, ⟨cell3577, cell3577_ok⟩, ⟨cell3578, cell3578_ok⟩, ⟨cell3579, cell3579_ok⟩, ⟨cell3580, cell3580_ok⟩, ⟨cell3581, cell3581_ok⟩, ⟨cell3582, cell3582_ok⟩, ⟨cell3583, cell3583_ok⟩, ⟨cell3584, cell3584_ok⟩, ⟨cell3585, cell3585_ok⟩, ⟨cell3586, cell3586_ok⟩, ⟨cell3587, cell3587_ok⟩],
  #[⟨cell3588, cell3588_ok⟩, ⟨cell3589, cell3589_ok⟩, ⟨cell3590, cell3590_ok⟩, ⟨cell3591, cell3591_ok⟩, ⟨cell3592, cell3592_ok⟩, ⟨cell3593, cell3593_ok⟩, ⟨cell3594, cell3594_ok⟩, ⟨cell3595, cell3595_ok⟩, ⟨cell3596, cell3596_ok⟩, ⟨cell3597, cell3597_ok⟩, ⟨cell3598, cell3598_ok⟩, ⟨cell3599, cell3599_ok⟩],
  #[⟨cell3600, cell3600_ok⟩, ⟨cell3601, cell3601_ok⟩, ⟨cell3602, cell3602_ok⟩, ⟨cell3603, cell3603_ok⟩, ⟨cell3604, cell3604_ok⟩, ⟨cell3605, cell3605_ok⟩, ⟨cell3606, cell3606_ok⟩, ⟨cell3607, cell3607_ok⟩, ⟨cell3608, cell3608_ok⟩, ⟨cell3609, cell3609_ok⟩, ⟨cell3610, cell3610_ok⟩, ⟨cell3611, cell3611_ok⟩],
  #[⟨cell3612, cell3612_ok⟩, ⟨cell3613, cell3613_ok⟩, ⟨cell3614, cell3614_ok⟩, ⟨cell3615, cell3615_ok⟩, ⟨cell3616, cell3616_ok⟩, ⟨cell3617, cell3617_ok⟩, ⟨cell3618, cell3618_ok⟩, ⟨cell3619, cell3619_ok⟩, ⟨cell3620, cell3620_ok⟩, ⟨cell3621, cell3621_ok⟩, ⟨cell3622, cell3622_ok⟩, ⟨cell3623, cell3623_ok⟩],
  #[⟨cell3624, cell3624_ok⟩, ⟨cell3625, cell3625_ok⟩, ⟨cell3626, cell3626_ok⟩, ⟨cell3627, cell3627_ok⟩, ⟨cell3628, cell3628_ok⟩, ⟨cell3629, cell3629_ok⟩, ⟨cell3630, cell3630_ok⟩, ⟨cell3631, cell3631_ok⟩, ⟨cell3632, cell3632_ok⟩, ⟨cell3633, cell3633_ok⟩, ⟨cell3634, cell3634_ok⟩, ⟨cell3635, cell3635_ok⟩],
  #[⟨cell3636, cell3636_ok⟩, ⟨cell3637, cell3637_ok⟩, ⟨cell3638, cell3638_ok⟩, ⟨cell3639, cell3639_ok⟩, ⟨cell3640, cell3640_ok⟩, ⟨cell3641, cell3641_ok⟩, ⟨cell3642, cell3642_ok⟩, ⟨cell3643, cell3643_ok⟩, ⟨cell3644, cell3644_ok⟩, ⟨cell3645, cell3645_ok⟩, ⟨cell3646, cell3646_ok⟩, ⟨cell3647, cell3647_ok⟩],
  #[⟨cell3648, cell3648_ok⟩, ⟨cell3649, cell3649_ok⟩, ⟨cell3650, cell3650_ok⟩, ⟨cell3651, cell3651_ok⟩, ⟨cell3652, cell3652_ok⟩, ⟨cell3653, cell3653_ok⟩, ⟨cell3654, cell3654_ok⟩, ⟨cell3655, cell3655_ok⟩, ⟨cell3656, cell3656_ok⟩, ⟨cell3657, cell3657_ok⟩, ⟨cell3658, cell3658_ok⟩, ⟨cell3659, cell3659_ok⟩],
  #[⟨cell3660, cell3660_ok⟩, ⟨cell3661, cell3661_ok⟩, ⟨cell3662, cell3662_ok⟩, ⟨cell3663, cell3663_ok⟩, ⟨cell3664, cell3664_ok⟩, ⟨cell3665, cell3665_ok⟩, ⟨cell3666, cell3666_ok⟩, ⟨cell3667, cell3667_ok⟩, ⟨cell3668, cell3668_ok⟩, ⟨cell3669, cell3669_ok⟩, ⟨cell3670, cell3670_ok⟩, ⟨cell3671, cell3671_ok⟩],
  #[⟨cell3672, cell3672_ok⟩, ⟨cell3673, cell3673_ok⟩, ⟨cell3674, cell3674_ok⟩, ⟨cell3675, cell3675_ok⟩, ⟨cell3676, cell3676_ok⟩, ⟨cell3677, cell3677_ok⟩, ⟨cell3678, cell3678_ok⟩, ⟨cell3679, cell3679_ok⟩, ⟨cell3680, cell3680_ok⟩, ⟨cell3681, cell3681_ok⟩, ⟨cell3682, cell3682_ok⟩, ⟨cell3683, cell3683_ok⟩],
  #[⟨cell3684, cell3684_ok⟩, ⟨cell3685, cell3685_ok⟩, ⟨cell3686, cell3686_ok⟩, ⟨cell3687, cell3687_ok⟩, ⟨cell3688, cell3688_ok⟩, ⟨cell3689, cell3689_ok⟩, ⟨cell3690, cell3690_ok⟩, ⟨cell3691, cell3691_ok⟩, ⟨cell3692, cell3692_ok⟩, ⟨cell3693, cell3693_ok⟩, ⟨cell3694, cell3694_ok⟩, ⟨cell3695, cell3695_ok⟩],
  #[⟨cell3696, cell3696_ok⟩, ⟨cell3697, cell3697_ok⟩, ⟨cell3698, cell3698_ok⟩, ⟨cell3699, cell3699_ok⟩, ⟨cell3700, cell3700_ok⟩, ⟨cell3701, cell3701_ok⟩, ⟨cell3702, cell3702_ok⟩, ⟨cell3703, cell3703_ok⟩, ⟨cell3704, cell3704_ok⟩, ⟨cell3705, cell3705_ok⟩, ⟨cell3706, cell3706_ok⟩, ⟨cell3707, cell3707_ok⟩],
  #[⟨cell3708, cell3708_ok⟩, ⟨cell3709, cell3709_ok⟩, ⟨cell3710, cell3710_ok⟩, ⟨cell3711, cell3711_ok⟩, ⟨cell3712, cell3712_ok⟩, ⟨cell3713, cell3713_ok⟩, ⟨cell3714, cell3714_ok⟩, ⟨cell3715, cell3715_ok⟩, ⟨cell3716, cell3716_ok⟩, ⟨cell3717, cell3717_ok⟩, ⟨cell3718, cell3718_ok⟩, ⟨cell3719, cell3719_ok⟩],
  #[⟨cell3720, cell3720_ok⟩, ⟨cell3721, cell3721_ok⟩, ⟨cell3722, cell3722_ok⟩, ⟨cell3723, cell3723_ok⟩, ⟨cell3724, cell3724_ok⟩, ⟨cell3725, cell3725_ok⟩, ⟨cell3726, cell3726_ok⟩, ⟨cell3727, cell3727_ok⟩, ⟨cell3728, cell3728_ok⟩, ⟨cell3729, cell3729_ok⟩, ⟨cell3730, cell3730_ok⟩, ⟨cell3731, cell3731_ok⟩],
  #[⟨cell3732, cell3732_ok⟩, ⟨cell3733, cell3733_ok⟩, ⟨cell3734, cell3734_ok⟩, ⟨cell3735, cell3735_ok⟩, ⟨cell3736, cell3736_ok⟩, ⟨cell3737, cell3737_ok⟩, ⟨cell3738, cell3738_ok⟩, ⟨cell3739, cell3739_ok⟩, ⟨cell3740, cell3740_ok⟩, ⟨cell3741, cell3741_ok⟩, ⟨cell3742, cell3742_ok⟩, ⟨cell3743, cell3743_ok⟩],
  #[⟨cell3744, cell3744_ok⟩, ⟨cell3745, cell3745_ok⟩, ⟨cell3746, cell3746_ok⟩, ⟨cell3747, cell3747_ok⟩, ⟨cell3748, cell3748_ok⟩, ⟨cell3749, cell3749_ok⟩, ⟨cell3750, cell3750_ok⟩, ⟨cell3751, cell3751_ok⟩, ⟨cell3752, cell3752_ok⟩, ⟨cell3753, cell3753_ok⟩, ⟨cell3754, cell3754_ok⟩, ⟨cell3755, cell3755_ok⟩],
  #[⟨cell3756, cell3756_ok⟩, ⟨cell3757, cell3757_ok⟩, ⟨cell3758, cell3758_ok⟩, ⟨cell3759, cell3759_ok⟩, ⟨cell3760, cell3760_ok⟩, ⟨cell3761, cell3761_ok⟩, ⟨cell3762, cell3762_ok⟩, ⟨cell3763, cell3763_ok⟩, ⟨cell3764, cell3764_ok⟩, ⟨cell3765, cell3765_ok⟩, ⟨cell3766, cell3766_ok⟩, ⟨cell3767, cell3767_ok⟩],
  #[⟨cell3768, cell3768_ok⟩, ⟨cell3769, cell3769_ok⟩, ⟨cell3770, cell3770_ok⟩, ⟨cell3771, cell3771_ok⟩, ⟨cell3772, cell3772_ok⟩, ⟨cell3773, cell3773_ok⟩, ⟨cell3774, cell3774_ok⟩, ⟨cell3775, cell3775_ok⟩, ⟨cell3776, cell3776_ok⟩, ⟨cell3777, cell3777_ok⟩, ⟨cell3778, cell3778_ok⟩, ⟨cell3779, cell3779_ok⟩],
  #[⟨cell3780, cell3780_ok⟩, ⟨cell3781, cell3781_ok⟩, ⟨cell3782, cell3782_ok⟩, ⟨cell3783, cell3783_ok⟩, ⟨cell3784, cell3784_ok⟩, ⟨cell3785, cell3785_ok⟩, ⟨cell3786, cell3786_ok⟩, ⟨cell3787, cell3787_ok⟩, ⟨cell3788, cell3788_ok⟩, ⟨cell3789, cell3789_ok⟩, ⟨cell3790, cell3790_ok⟩, ⟨cell3791, cell3791_ok⟩],
  #[⟨cell3792, cell3792_ok⟩, ⟨cell3793, cell3793_ok⟩, ⟨cell3794, cell3794_ok⟩, ⟨cell3795, cell3795_ok⟩, ⟨cell3796, cell3796_ok⟩, ⟨cell3797, cell3797_ok⟩, ⟨cell3798, cell3798_ok⟩, ⟨cell3799, cell3799_ok⟩, ⟨cell3800, cell3800_ok⟩, ⟨cell3801, cell3801_ok⟩, ⟨cell3802, cell3802_ok⟩, ⟨cell3803, cell3803_ok⟩],
  #[⟨cell3804, cell3804_ok⟩, ⟨cell3805, cell3805_ok⟩, ⟨cell3806, cell3806_ok⟩, ⟨cell3807, cell3807_ok⟩, ⟨cell3808, cell3808_ok⟩, ⟨cell3809, cell3809_ok⟩, ⟨cell3810, cell3810_ok⟩, ⟨cell3811, cell3811_ok⟩, ⟨cell3812, cell3812_ok⟩, ⟨cell3813, cell3813_ok⟩, ⟨cell3814, cell3814_ok⟩, ⟨cell3815, cell3815_ok⟩],
  #[⟨cell3816, cell3816_ok⟩, ⟨cell3817, cell3817_ok⟩, ⟨cell3818, cell3818_ok⟩, ⟨cell3819, cell3819_ok⟩, ⟨cell3820, cell3820_ok⟩, ⟨cell3821, cell3821_ok⟩, ⟨cell3822, cell3822_ok⟩, ⟨cell3823, cell3823_ok⟩, ⟨cell3824, cell3824_ok⟩, ⟨cell3825, cell3825_ok⟩, ⟨cell3826, cell3826_ok⟩, ⟨cell3827, cell3827_ok⟩],
  #[⟨cell3828, cell3828_ok⟩, ⟨cell3829, cell3829_ok⟩, ⟨cell3830, cell3830_ok⟩, ⟨cell3831, cell3831_ok⟩, ⟨cell3832, cell3832_ok⟩, ⟨cell3833, cell3833_ok⟩, ⟨cell3834, cell3834_ok⟩, ⟨cell3835, cell3835_ok⟩, ⟨cell3836, cell3836_ok⟩, ⟨cell3837, cell3837_ok⟩, ⟨cell3838, cell3838_ok⟩, ⟨cell3839, cell3839_ok⟩]]

def cell (j : Nat) : CertifiedCell :=
  let k := j-3456
  (certificates.getD (k/12) #[]).getD (k%12) ⟨cell3456, cell3456_ok⟩

private def agrees (j : Nat) : Bool :=
  ((cell j).1.level == 96) && decide (∀ i : Fin 5, (cell j).1.digits i = profileDigit level96 j i)

private theorem ok3456 : checkRange 3456 agrees 32 = true := by decide +kernel

private theorem ok3488 : checkRange 3488 agrees 32 = true := by decide +kernel

private theorem ok3520 : checkRange 3520 agrees 32 = true := by decide +kernel

private theorem ok3552 : checkRange 3552 agrees 32 = true := by decide +kernel

private theorem ok3584 : checkRange 3584 agrees 32 = true := by decide +kernel

private theorem ok3616 : checkRange 3616 agrees 32 = true := by decide +kernel

private theorem ok3648 : checkRange 3648 agrees 32 = true := by decide +kernel

private theorem ok3680 : checkRange 3680 agrees 32 = true := by decide +kernel

private theorem ok3712 : checkRange 3712 agrees 32 = true := by decide +kernel

private theorem ok3744 : checkRange 3744 agrees 32 = true := by decide +kernel

private theorem ok3776 : checkRange 3776 agrees 32 = true := by decide +kernel

private theorem ok3808 : checkRange 3808 agrees 32 = true := by decide +kernel

private theorem allOk : checkRange 3456 agrees 384 = true :=
  (checked_append 3456 agrees 192 192
    (checked_append 3456 agrees 96 96
    (checked_append 3456 agrees 32 64
    ok3456 (checked_append 3488 agrees 32 32
    ok3488 ok3520)) (checked_append 3552 agrees 32 64
    ok3552 (checked_append 3584 agrees 32 32
    ok3584 ok3616))) (checked_append 3648 agrees 96 96
    (checked_append 3648 agrees 32 64
    ok3648 (checked_append 3680 agrees 32 32
    ok3680 ok3712)) (checked_append 3744 agrees 32 64
    ok3744 (checked_append 3776 agrees 32 32
    ok3776 ok3808))))

theorem supply (j : Nat) (hlo : 3456 ≤ j) (hhi : j < 3840) :
    ∃ c : QuadraticCell, c.level = level96.m ∧ (∀ i, c.digits i = profileDigit level96 j i) ∧
      (c.linearCheck = true ∨ c.check = true) := by
  have h := checked_at 3456 agrees allOk j hlo hhi
  have hg : (cell j).1.level = 96 ∧ ∀ i : Fin 5, (cell j).1.digits i = profileDigit level96 j i := by
    simpa [agrees] using h
  exact ⟨(cell j).1, hg.1, hg.2, (cell j).2⟩

run_cmd do
  for a in ← Lean.collectAxioms ``supply do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom: {a}"

end Adapter96From3456
end QatlibOpenQuestions.MUB6.TaoRefined
