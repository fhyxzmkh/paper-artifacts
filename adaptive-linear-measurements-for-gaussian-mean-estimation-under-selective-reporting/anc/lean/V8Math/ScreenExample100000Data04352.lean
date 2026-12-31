import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows04352_04384 : List CellEndpoint := [
  ⟨3709828,3979393⟩,
  ⟨3709712,3979284⟩,
  ⟨3709596,3979174⟩,
  ⟨3709479,3979065⟩,
  ⟨3709363,3978956⟩,
  ⟨3709247,3978847⟩,
  ⟨3709131,3978738⟩,
  ⟨3709014,3978629⟩,
  ⟨3708898,3978520⟩,
  ⟨3708782,3978411⟩,
  ⟨3708666,3978301⟩,
  ⟨3708550,3978192⟩,
  ⟨3708434,3978083⟩,
  ⟨3708318,3977974⟩,
  ⟨3708201,3977865⟩,
  ⟨3708085,3977757⟩,
  ⟨3707969,3977648⟩,
  ⟨3707853,3977539⟩,
  ⟨3707737,3977430⟩,
  ⟨3707621,3977321⟩,
  ⟨3707506,3977212⟩,
  ⟨3707390,3977103⟩,
  ⟨3707274,3976995⟩,
  ⟨3707158,3976886⟩,
  ⟨3707042,3976777⟩,
  ⟨3706926,3976668⟩,
  ⟨3706810,3976560⟩,
  ⟨3706695,3976451⟩,
  ⟨3706579,3976342⟩,
  ⟨3706463,3976234⟩,
  ⟨3706348,3976125⟩,
  ⟨3706232,3976017⟩
]

theorem screenExample100000Block04352_04384 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04352 screenExample100000Boundary04384 screenExample100000Rows04352_04384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4352 screenExample100000Rows04352_04384 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04384_04416 : List CellEndpoint := [
  ⟨3706116,3975908⟩,
  ⟨3706001,3975799⟩,
  ⟨3705885,3975691⟩,
  ⟨3705769,3975582⟩,
  ⟨3705654,3975474⟩,
  ⟨3705538,3975365⟩,
  ⟨3705423,3975257⟩,
  ⟨3705307,3975149⟩,
  ⟨3705192,3975040⟩,
  ⟨3705076,3974932⟩,
  ⟨3704961,3974824⟩,
  ⟨3704846,3974715⟩,
  ⟨3704730,3974607⟩,
  ⟨3704615,3974499⟩,
  ⟨3704500,3974390⟩,
  ⟨3704384,3974282⟩,
  ⟨3704269,3974174⟩,
  ⟨3704154,3974066⟩,
  ⟨3704039,3973958⟩,
  ⟨3703923,3973849⟩,
  ⟨3703808,3973741⟩,
  ⟨3703693,3973633⟩,
  ⟨3703578,3973525⟩,
  ⟨3703463,3973417⟩,
  ⟨3703348,3973309⟩,
  ⟨3703233,3973201⟩,
  ⟨3703118,3973093⟩,
  ⟨3703002,3972985⟩,
  ⟨3702887,3972877⟩,
  ⟨3702773,3972769⟩,
  ⟨3702658,3972661⟩,
  ⟨3702543,3972553⟩
]

theorem screenExample100000Block04384_04416 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04384 screenExample100000Boundary04416 screenExample100000Rows04384_04416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4384 screenExample100000Rows04384_04416 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04416_04448 : List CellEndpoint := [
  ⟨3702428,3972446⟩,
  ⟨3702313,3972338⟩,
  ⟨3702198,3972230⟩,
  ⟨3702083,3972122⟩,
  ⟨3701968,3972014⟩,
  ⟨3701853,3971907⟩,
  ⟨3701739,3971799⟩,
  ⟨3701624,3971691⟩,
  ⟨3701509,3971583⟩,
  ⟨3701395,3971476⟩,
  ⟨3701280,3971368⟩,
  ⟨3701165,3971261⟩,
  ⟨3701051,3971153⟩,
  ⟨3700936,3971045⟩,
  ⟨3700821,3970938⟩,
  ⟨3700707,3970830⟩,
  ⟨3700592,3970723⟩,
  ⟨3700478,3970615⟩,
  ⟨3700363,3970508⟩,
  ⟨3700249,3970400⟩,
  ⟨3700134,3970293⟩,
  ⟨3700020,3970185⟩,
  ⟨3699905,3970078⟩,
  ⟨3699791,3969971⟩,
  ⟨3699677,3969863⟩,
  ⟨3699562,3969756⟩,
  ⟨3699448,3969649⟩,
  ⟨3699334,3969542⟩,
  ⟨3699219,3969434⟩,
  ⟨3699105,3969327⟩,
  ⟨3698991,3969220⟩,
  ⟨3698877,3969113⟩
]

theorem screenExample100000Block04416_04448 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04416 screenExample100000Boundary04448 screenExample100000Rows04416_04448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4416 screenExample100000Rows04416_04448 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04448_04480 : List CellEndpoint := [
  ⟨3698762,3969005⟩,
  ⟨3698648,3968898⟩,
  ⟨3698534,3968791⟩,
  ⟨3698420,3968684⟩,
  ⟨3698306,3968577⟩,
  ⟨3698192,3968470⟩,
  ⟨3698078,3968363⟩,
  ⟨3697964,3968256⟩,
  ⟨3697850,3968149⟩,
  ⟨3697736,3968042⟩,
  ⟨3697622,3967935⟩,
  ⟨3697508,3967828⟩,
  ⟨3697394,3967721⟩,
  ⟨3697280,3967614⟩,
  ⟨3697166,3967507⟩,
  ⟨3697052,3967401⟩,
  ⟨3696938,3967294⟩,
  ⟨3696825,3967187⟩,
  ⟨3696711,3967080⟩,
  ⟨3696597,3966973⟩,
  ⟨3696483,3966867⟩,
  ⟨3696370,3966760⟩,
  ⟨3696256,3966653⟩,
  ⟨3696142,3966546⟩,
  ⟨3696029,3966440⟩,
  ⟨3695915,3966333⟩,
  ⟨3695801,3966227⟩,
  ⟨3695688,3966120⟩,
  ⟨3695574,3966013⟩,
  ⟨3695461,3965907⟩,
  ⟨3695347,3965800⟩,
  ⟨3695234,3965694⟩
]

theorem screenExample100000Block04448_04480 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04448 screenExample100000Boundary04480 screenExample100000Rows04448_04480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4448 screenExample100000Rows04448_04480 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04480_04512 : List CellEndpoint := [
  ⟨3695120,3965587⟩,
  ⟨3695007,3965481⟩,
  ⟨3694893,3965374⟩,
  ⟨3694780,3965268⟩,
  ⟨3694666,3965162⟩,
  ⟨3694553,3965055⟩,
  ⟨3694440,3964949⟩,
  ⟨3694326,3964843⟩,
  ⟨3694213,3964736⟩,
  ⟨3694100,3964630⟩,
  ⟨3693987,3964524⟩,
  ⟨3693873,3964417⟩,
  ⟨3693760,3964311⟩,
  ⟨3693647,3964205⟩,
  ⟨3693534,3964099⟩,
  ⟨3693421,3963993⟩,
  ⟨3693307,3963886⟩,
  ⟨3693194,3963780⟩,
  ⟨3693081,3963674⟩,
  ⟨3692968,3963568⟩,
  ⟨3692855,3963462⟩,
  ⟨3692742,3963356⟩,
  ⟨3692629,3963250⟩,
  ⟨3692516,3963144⟩,
  ⟨3692403,3963038⟩,
  ⟨3692290,3962932⟩,
  ⟨3692177,3962826⟩,
  ⟨3692065,3962720⟩,
  ⟨3691952,3962614⟩,
  ⟨3691839,3962508⟩,
  ⟨3691726,3962403⟩,
  ⟨3691613,3962297⟩
]

theorem screenExample100000Block04480_04512 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04480 screenExample100000Boundary04512 screenExample100000Rows04480_04512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4480 screenExample100000Rows04480_04512 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04512_04544 : List CellEndpoint := [
  ⟨3691500,3962191⟩,
  ⟨3691388,3962085⟩,
  ⟨3691275,3961979⟩,
  ⟨3691162,3961874⟩,
  ⟨3691050,3961768⟩,
  ⟨3690937,3961662⟩,
  ⟨3690824,3961557⟩,
  ⟨3690712,3961451⟩,
  ⟨3690599,3961345⟩,
  ⟨3690486,3961240⟩,
  ⟨3690374,3961134⟩,
  ⟨3690261,3961028⟩,
  ⟨3690149,3960923⟩,
  ⟨3690036,3960817⟩,
  ⟨3689924,3960712⟩,
  ⟨3689811,3960606⟩,
  ⟨3689699,3960501⟩,
  ⟨3689587,3960395⟩,
  ⟨3689474,3960290⟩,
  ⟨3689362,3960185⟩,
  ⟨3689250,3960079⟩,
  ⟨3689137,3959974⟩,
  ⟨3689025,3959868⟩,
  ⟨3688913,3959763⟩,
  ⟨3688800,3959658⟩,
  ⟨3688688,3959552⟩,
  ⟨3688576,3959447⟩,
  ⟨3688464,3959342⟩,
  ⟨3688352,3959237⟩,
  ⟨3688239,3959131⟩,
  ⟨3688127,3959026⟩,
  ⟨3688015,3958921⟩
]

theorem screenExample100000Block04512_04544 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04512 screenExample100000Boundary04544 screenExample100000Rows04512_04544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4512 screenExample100000Rows04512_04544 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04544_04576 : List CellEndpoint := [
  ⟨3687903,3958816⟩,
  ⟨3687791,3958711⟩,
  ⟨3687679,3958606⟩,
  ⟨3687567,3958501⟩,
  ⟨3687455,3958396⟩,
  ⟨3687343,3958291⟩,
  ⟨3687231,3958186⟩,
  ⟨3687119,3958081⟩,
  ⟨3687007,3957976⟩,
  ⟨3686895,3957871⟩,
  ⟨3686783,3957766⟩,
  ⟨3686672,3957661⟩,
  ⟨3686560,3957556⟩,
  ⟨3686448,3957451⟩,
  ⟨3686336,3957346⟩,
  ⟨3686224,3957241⟩,
  ⟨3686113,3957136⟩,
  ⟨3686001,3957032⟩,
  ⟨3685889,3956927⟩,
  ⟨3685778,3956822⟩,
  ⟨3685666,3956717⟩,
  ⟨3685554,3956613⟩,
  ⟨3685443,3956508⟩,
  ⟨3685331,3956403⟩,
  ⟨3685220,3956299⟩,
  ⟨3685108,3956194⟩,
  ⟨3684997,3956089⟩,
  ⟨3684885,3955985⟩,
  ⟨3684774,3955880⟩,
  ⟨3684662,3955776⟩,
  ⟨3684551,3955671⟩,
  ⟨3684439,3955567⟩
]

theorem screenExample100000Block04544_04576 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04544 screenExample100000Boundary04576 screenExample100000Rows04544_04576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4544 screenExample100000Rows04544_04576 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04576_04608 : List CellEndpoint := [
  ⟨3684328,3955462⟩,
  ⟨3684216,3955358⟩,
  ⟨3684105,3955253⟩,
  ⟨3683994,3955149⟩,
  ⟨3683882,3955044⟩,
  ⟨3683771,3954940⟩,
  ⟨3683660,3954836⟩,
  ⟨3683549,3954731⟩,
  ⟨3683437,3954627⟩,
  ⟨3683326,3954523⟩,
  ⟨3683215,3954418⟩,
  ⟨3683104,3954314⟩,
  ⟨3682993,3954210⟩,
  ⟨3682882,3954106⟩,
  ⟨3682771,3954001⟩,
  ⟨3682659,3953897⟩,
  ⟨3682548,3953793⟩,
  ⟨3682437,3953689⟩,
  ⟨3682326,3953585⟩,
  ⟨3682215,3953481⟩,
  ⟨3682104,3953377⟩,
  ⟨3681993,3953272⟩,
  ⟨3681883,3953168⟩,
  ⟨3681772,3953064⟩,
  ⟨3681661,3952960⟩,
  ⟨3681550,3952856⟩,
  ⟨3681439,3952752⟩,
  ⟨3681328,3952649⟩,
  ⟨3681217,3952545⟩,
  ⟨3681107,3952441⟩,
  ⟨3680996,3952337⟩,
  ⟨3680885,3952233⟩
]

theorem screenExample100000Block04576_04608 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04576 screenExample100000Boundary04608 screenExample100000Rows04576_04608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 4576 screenExample100000Rows04576_04608 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows04352_04416 : List CellEndpoint := screenExample100000Rows04352_04384++screenExample100000Rows04384_04416
theorem screenExample100000Block04352_04416 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04352 screenExample100000Boundary04416 screenExample100000Rows04352_04416 :=
  screenExample100000Block04352_04384.append screenExample100000Block04384_04416

def screenExample100000Rows04416_04480 : List CellEndpoint := screenExample100000Rows04416_04448++screenExample100000Rows04448_04480
theorem screenExample100000Block04416_04480 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04416 screenExample100000Boundary04480 screenExample100000Rows04416_04480 :=
  screenExample100000Block04416_04448.append screenExample100000Block04448_04480

def screenExample100000Rows04352_04480 : List CellEndpoint := screenExample100000Rows04352_04416++screenExample100000Rows04416_04480
theorem screenExample100000Block04352_04480 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04352 screenExample100000Boundary04480 screenExample100000Rows04352_04480 :=
  screenExample100000Block04352_04416.append screenExample100000Block04416_04480

def screenExample100000Rows04480_04544 : List CellEndpoint := screenExample100000Rows04480_04512++screenExample100000Rows04512_04544
theorem screenExample100000Block04480_04544 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04480 screenExample100000Boundary04544 screenExample100000Rows04480_04544 :=
  screenExample100000Block04480_04512.append screenExample100000Block04512_04544

def screenExample100000Rows04544_04608 : List CellEndpoint := screenExample100000Rows04544_04576++screenExample100000Rows04576_04608
theorem screenExample100000Block04544_04608 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04544 screenExample100000Boundary04608 screenExample100000Rows04544_04608 :=
  screenExample100000Block04544_04576.append screenExample100000Block04576_04608

def screenExample100000Rows04480_04608 : List CellEndpoint := screenExample100000Rows04480_04544++screenExample100000Rows04544_04608
theorem screenExample100000Block04480_04608 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04480 screenExample100000Boundary04608 screenExample100000Rows04480_04608 :=
  screenExample100000Block04480_04544.append screenExample100000Block04544_04608

def screenExample100000Rows04352_04608 : List CellEndpoint := screenExample100000Rows04352_04480++screenExample100000Rows04480_04608
theorem screenExample100000Block04352_04608 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary04352 screenExample100000Boundary04608 screenExample100000Rows04352_04608 :=
  screenExample100000Block04352_04480.append screenExample100000Block04480_04608

end V8.RealModel.ScreenGrid
