import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows02560_02592 : List CellEndpoint := [
  ⟨3985862,4239579⟩,
  ⟨3985676,4239403⟩,
  ⟨3985491,4239228⟩,
  ⟨3985306,4239053⟩,
  ⟨3985121,4238878⟩,
  ⟨3984936,4238703⟩,
  ⟨3984751,4238528⟩,
  ⟨3984566,4238353⟩,
  ⟨3984381,4238178⟩,
  ⟨3984196,4238003⟩,
  ⟨3984011,4237828⟩,
  ⟨3983826,4237653⟩,
  ⟨3983642,4237479⟩,
  ⟨3983457,4237304⟩,
  ⟨3983272,4237129⟩,
  ⟨3983088,4236955⟩,
  ⟨3982904,4236780⟩,
  ⟨3982719,4236606⟩,
  ⟨3982535,4236432⟩,
  ⟨3982351,4236258⟩,
  ⟨3982167,4236083⟩,
  ⟨3981983,4235909⟩,
  ⟨3981798,4235735⟩,
  ⟨3981615,4235561⟩,
  ⟨3981431,4235387⟩,
  ⟨3981247,4235213⟩,
  ⟨3981063,4235040⟩,
  ⟨3980879,4234866⟩,
  ⟨3980696,4234692⟩,
  ⟨3980512,4234518⟩,
  ⟨3980329,4234345⟩,
  ⟨3980145,4234171⟩
]

theorem screenA106600Block02560_02592 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02560 screenA106600Boundary02592 screenA106600Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2560 screenA106600Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02592_02624 : List CellEndpoint := [
  ⟨3979962,4233998⟩,
  ⟨3979778,4233824⟩,
  ⟨3979595,4233651⟩,
  ⟨3979412,4233478⟩,
  ⟨3979229,4233305⟩,
  ⟨3979046,4233131⟩,
  ⟨3978863,4232958⟩,
  ⟨3978680,4232785⟩,
  ⟨3978497,4232612⟩,
  ⟨3978314,4232439⟩,
  ⟨3978131,4232267⟩,
  ⟨3977949,4232094⟩,
  ⟨3977766,4231921⟩,
  ⟨3977583,4231748⟩,
  ⟨3977401,4231576⟩,
  ⟨3977218,4231403⟩,
  ⟨3977036,4231231⟩,
  ⟨3976854,4231058⟩,
  ⟨3976671,4230886⟩,
  ⟨3976489,4230714⟩,
  ⟨3976307,4230541⟩,
  ⟨3976125,4230369⟩,
  ⟨3975943,4230197⟩,
  ⟨3975761,4230025⟩,
  ⟨3975579,4229853⟩,
  ⟨3975397,4229681⟩,
  ⟨3975216,4229509⟩,
  ⟨3975034,4229337⟩,
  ⟨3974852,4229165⟩,
  ⟨3974671,4228994⟩,
  ⟨3974489,4228822⟩,
  ⟨3974308,4228650⟩
]

theorem screenA106600Block02592_02624 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02592 screenA106600Boundary02624 screenA106600Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2592 screenA106600Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02624_02656 : List CellEndpoint := [
  ⟨3974126,4228479⟩,
  ⟨3973945,4228307⟩,
  ⟨3973764,4228136⟩,
  ⟨3973582,4227965⟩,
  ⟨3973401,4227793⟩,
  ⟨3973220,4227622⟩,
  ⟨3973039,4227451⟩,
  ⟨3972858,4227280⟩,
  ⟨3972677,4227109⟩,
  ⟨3972496,4226938⟩,
  ⟨3972316,4226767⟩,
  ⟨3972135,4226596⟩,
  ⟨3971954,4226425⟩,
  ⟨3971774,4226254⟩,
  ⟨3971593,4226083⟩,
  ⟨3971413,4225913⟩,
  ⟨3971232,4225742⟩,
  ⟨3971052,4225572⟩,
  ⟨3970872,4225401⟩,
  ⟨3970691,4225231⟩,
  ⟨3970511,4225060⟩,
  ⟨3970331,4224890⟩,
  ⟨3970151,4224720⟩,
  ⟨3969971,4224550⟩,
  ⟨3969791,4224379⟩,
  ⟨3969611,4224209⟩,
  ⟨3969431,4224039⟩,
  ⟨3969252,4223869⟩,
  ⟨3969072,4223699⟩,
  ⟨3968892,4223530⟩,
  ⟨3968713,4223360⟩,
  ⟨3968533,4223190⟩
]

theorem screenA106600Block02624_02656 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02624 screenA106600Boundary02656 screenA106600Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2624 screenA106600Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02656_02688 : List CellEndpoint := [
  ⟨3968354,4223020⟩,
  ⟨3968174,4222851⟩,
  ⟨3967995,4222681⟩,
  ⟨3967816,4222512⟩,
  ⟨3967637,4222342⟩,
  ⟨3967457,4222173⟩,
  ⟨3967278,4222004⟩,
  ⟨3967099,4221834⟩,
  ⟨3966920,4221665⟩,
  ⟨3966741,4221496⟩,
  ⟨3966563,4221327⟩,
  ⟨3966384,4221158⟩,
  ⟨3966205,4220989⟩,
  ⟨3966026,4220820⟩,
  ⟨3965848,4220651⟩,
  ⟨3965669,4220482⟩,
  ⟨3965491,4220313⟩,
  ⟨3965312,4220145⟩,
  ⟨3965134,4219976⟩,
  ⟨3964956,4219807⟩,
  ⟨3964777,4219639⟩,
  ⟨3964599,4219470⟩,
  ⟨3964421,4219302⟩,
  ⟨3964243,4219134⟩,
  ⟨3964065,4218965⟩,
  ⟨3963887,4218797⟩,
  ⟨3963709,4218629⟩,
  ⟨3963531,4218461⟩,
  ⟨3963354,4218293⟩,
  ⟨3963176,4218125⟩,
  ⟨3962998,4217957⟩,
  ⟨3962821,4217789⟩
]

theorem screenA106600Block02656_02688 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02656 screenA106600Boundary02688 screenA106600Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2656 screenA106600Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02688_02720 : List CellEndpoint := [
  ⟨3962643,4217621⟩,
  ⟨3962466,4217453⟩,
  ⟨3962288,4217285⟩,
  ⟨3962111,4217118⟩,
  ⟨3961933,4216950⟩,
  ⟨3961756,4216782⟩,
  ⟨3961579,4216615⟩,
  ⟨3961402,4216447⟩,
  ⟨3961225,4216280⟩,
  ⟨3961048,4216113⟩,
  ⟨3960871,4215945⟩,
  ⟨3960694,4215778⟩,
  ⟨3960517,4215611⟩,
  ⟨3960340,4215444⟩,
  ⟨3960164,4215277⟩,
  ⟨3959987,4215110⟩,
  ⟨3959810,4214943⟩,
  ⟨3959634,4214776⟩,
  ⟨3959457,4214609⟩,
  ⟨3959281,4214442⟩,
  ⟨3959105,4214276⟩,
  ⟨3958928,4214109⟩,
  ⟨3958752,4213942⟩,
  ⟨3958576,4213776⟩,
  ⟨3958400,4213609⟩,
  ⟨3958224,4213443⟩,
  ⟨3958047,4213276⟩,
  ⟨3957872,4213110⟩,
  ⟨3957696,4212944⟩,
  ⟨3957520,4212778⟩,
  ⟨3957344,4212611⟩,
  ⟨3957168,4212445⟩
]

theorem screenA106600Block02688_02720 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02688 screenA106600Boundary02720 screenA106600Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2688 screenA106600Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02720_02752 : List CellEndpoint := [
  ⟨3956993,4212279⟩,
  ⟨3956817,4212113⟩,
  ⟨3956641,4211947⟩,
  ⟨3956466,4211781⟩,
  ⟨3956290,4211615⟩,
  ⟨3956115,4211450⟩,
  ⟨3955940,4211284⟩,
  ⟨3955764,4211118⟩,
  ⟨3955589,4210953⟩,
  ⟨3955414,4210787⟩,
  ⟨3955239,4210621⟩,
  ⟨3955064,4210456⟩,
  ⟨3954889,4210291⟩,
  ⟨3954714,4210125⟩,
  ⟨3954539,4209960⟩,
  ⟨3954364,4209795⟩,
  ⟨3954189,4209629⟩,
  ⟨3954015,4209464⟩,
  ⟨3953840,4209299⟩,
  ⟨3953666,4209134⟩,
  ⟨3953491,4208969⟩,
  ⟨3953317,4208804⟩,
  ⟨3953142,4208639⟩,
  ⟨3952968,4208475⟩,
  ⟨3952793,4208310⟩,
  ⟨3952619,4208145⟩,
  ⟨3952445,4207981⟩,
  ⟨3952271,4207816⟩,
  ⟨3952097,4207651⟩,
  ⟨3951923,4207487⟩,
  ⟨3951749,4207322⟩,
  ⟨3951575,4207158⟩
]

theorem screenA106600Block02720_02752 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02720 screenA106600Boundary02752 screenA106600Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2720 screenA106600Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02752_02784 : List CellEndpoint := [
  ⟨3951401,4206994⟩,
  ⟨3951227,4206830⟩,
  ⟨3951053,4206665⟩,
  ⟨3950880,4206501⟩,
  ⟨3950706,4206337⟩,
  ⟨3950533,4206173⟩,
  ⟨3950359,4206009⟩,
  ⟨3950186,4205845⟩,
  ⟨3950012,4205681⟩,
  ⟨3949839,4205517⟩,
  ⟨3949665,4205353⟩,
  ⟨3949492,4205190⟩,
  ⟨3949319,4205026⟩,
  ⟨3949146,4204862⟩,
  ⟨3948973,4204699⟩,
  ⟨3948800,4204535⟩,
  ⟨3948627,4204372⟩,
  ⟨3948454,4204208⟩,
  ⟨3948281,4204045⟩,
  ⟨3948108,4203882⟩,
  ⟨3947936,4203719⟩,
  ⟨3947763,4203555⟩,
  ⟨3947590,4203392⟩,
  ⟨3947418,4203229⟩,
  ⟨3947245,4203066⟩,
  ⟨3947073,4202903⟩,
  ⟨3946900,4202740⟩,
  ⟨3946728,4202577⟩,
  ⟨3946556,4202414⟩,
  ⟨3946383,4202252⟩,
  ⟨3946211,4202089⟩,
  ⟨3946039,4201926⟩
]

theorem screenA106600Block02752_02784 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02752 screenA106600Boundary02784 screenA106600Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2752 screenA106600Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02784_02816 : List CellEndpoint := [
  ⟨3945867,4201764⟩,
  ⟨3945695,4201601⟩,
  ⟨3945523,4201439⟩,
  ⟨3945351,4201276⟩,
  ⟨3945179,4201114⟩,
  ⟨3945007,4200951⟩,
  ⟨3944836,4200789⟩,
  ⟨3944664,4200627⟩,
  ⟨3944492,4200465⟩,
  ⟨3944321,4200302⟩,
  ⟨3944149,4200140⟩,
  ⟨3943978,4199978⟩,
  ⟨3943806,4199816⟩,
  ⟨3943635,4199654⟩,
  ⟨3943464,4199492⟩,
  ⟨3943292,4199331⟩,
  ⟨3943121,4199169⟩,
  ⟨3942950,4199007⟩,
  ⟨3942779,4198845⟩,
  ⟨3942608,4198684⟩,
  ⟨3942437,4198522⟩,
  ⟨3942266,4198361⟩,
  ⟨3942095,4198199⟩,
  ⟨3941924,4198038⟩,
  ⟨3941754,4197876⟩,
  ⟨3941583,4197715⟩,
  ⟨3941412,4197554⟩,
  ⟨3941242,4197393⟩,
  ⟨3941071,4197231⟩,
  ⟨3940901,4197070⟩,
  ⟨3940730,4196909⟩,
  ⟨3940560,4196748⟩
]

theorem screenA106600Block02784_02816 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02784 screenA106600Boundary02816 screenA106600Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2784 screenA106600Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02816_02848 : List CellEndpoint := [
  ⟨3940389,4196587⟩,
  ⟨3940219,4196426⟩,
  ⟨3940049,4196266⟩,
  ⟨3939879,4196105⟩,
  ⟨3939709,4195944⟩,
  ⟨3939539,4195783⟩,
  ⟨3939368,4195623⟩,
  ⟨3939199,4195462⟩,
  ⟨3939029,4195302⟩,
  ⟨3938859,4195141⟩,
  ⟨3938689,4194981⟩,
  ⟨3938519,4194820⟩,
  ⟨3938350,4194660⟩,
  ⟨3938180,4194500⟩,
  ⟨3938010,4194339⟩,
  ⟨3937841,4194179⟩,
  ⟨3937671,4194019⟩,
  ⟨3937502,4193859⟩,
  ⟨3937333,4193699⟩,
  ⟨3937163,4193539⟩,
  ⟨3936994,4193379⟩,
  ⟨3936825,4193219⟩,
  ⟨3936656,4193059⟩,
  ⟨3936486,4192900⟩,
  ⟨3936317,4192740⟩,
  ⟨3936148,4192580⟩,
  ⟨3935979,4192421⟩,
  ⟨3935811,4192261⟩,
  ⟨3935642,4192101⟩,
  ⟨3935473,4191942⟩,
  ⟨3935304,4191783⟩,
  ⟨3935135,4191623⟩
]

theorem screenA106600Block02816_02848 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02816 screenA106600Boundary02848 screenA106600Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2816 screenA106600Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02848_02880 : List CellEndpoint := [
  ⟨3934967,4191464⟩,
  ⟨3934798,4191305⟩,
  ⟨3934630,4191145⟩,
  ⟨3934461,4190986⟩,
  ⟨3934293,4190827⟩,
  ⟨3934124,4190668⟩,
  ⟨3933956,4190509⟩,
  ⟨3933788,4190350⟩,
  ⟨3933620,4190191⟩,
  ⟨3933452,4190032⟩,
  ⟨3933283,4189873⟩,
  ⟨3933115,4189715⟩,
  ⟨3932947,4189556⟩,
  ⟨3932779,4189397⟩,
  ⟨3932612,4189239⟩,
  ⟨3932444,4189080⟩,
  ⟨3932276,4188922⟩,
  ⟨3932108,4188763⟩,
  ⟨3931940,4188605⟩,
  ⟨3931773,4188446⟩,
  ⟨3931605,4188288⟩,
  ⟨3931438,4188130⟩,
  ⟨3931270,4187972⟩,
  ⟨3931103,4187813⟩,
  ⟨3930935,4187655⟩,
  ⟨3930768,4187497⟩,
  ⟨3930601,4187339⟩,
  ⟨3930434,4187181⟩,
  ⟨3930266,4187023⟩,
  ⟨3930099,4186865⟩,
  ⟨3929932,4186708⟩,
  ⟨3929765,4186550⟩
]

theorem screenA106600Block02848_02880 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02848 screenA106600Boundary02880 screenA106600Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2848 screenA106600Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02880_02912 : List CellEndpoint := [
  ⟨3929598,4186392⟩,
  ⟨3929431,4186234⟩,
  ⟨3929265,4186077⟩,
  ⟨3929098,4185919⟩,
  ⟨3928931,4185762⟩,
  ⟨3928764,4185604⟩,
  ⟨3928598,4185447⟩,
  ⟨3928431,4185289⟩,
  ⟨3928264,4185132⟩,
  ⟨3928098,4184975⟩,
  ⟨3927931,4184818⟩,
  ⟨3927765,4184660⟩,
  ⟨3927599,4184503⟩,
  ⟨3927432,4184346⟩,
  ⟨3927266,4184189⟩,
  ⟨3927100,4184032⟩,
  ⟨3926934,4183875⟩,
  ⟨3926768,4183718⟩,
  ⟨3926602,4183561⟩,
  ⟨3926436,4183405⟩,
  ⟨3926270,4183248⟩,
  ⟨3926104,4183091⟩,
  ⟨3925938,4182935⟩,
  ⟨3925772,4182778⟩,
  ⟨3925607,4182621⟩,
  ⟨3925441,4182465⟩,
  ⟨3925275,4182308⟩,
  ⟨3925110,4182152⟩,
  ⟨3924944,4181996⟩,
  ⟨3924779,4181839⟩,
  ⟨3924613,4181683⟩,
  ⟨3924448,4181527⟩
]

theorem screenA106600Block02880_02912 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02880 screenA106600Boundary02912 screenA106600Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2880 screenA106600Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02912_02944 : List CellEndpoint := [
  ⟨3924283,4181371⟩,
  ⟨3924117,4181215⟩,
  ⟨3923952,4181059⟩,
  ⟨3923787,4180903⟩,
  ⟨3923622,4180747⟩,
  ⟨3923457,4180591⟩,
  ⟨3923292,4180435⟩,
  ⟨3923127,4180279⟩,
  ⟨3922962,4180123⟩,
  ⟨3922797,4179967⟩,
  ⟨3922632,4179812⟩,
  ⟨3922467,4179656⟩,
  ⟨3922302,4179501⟩,
  ⟨3922138,4179345⟩,
  ⟨3921973,4179190⟩,
  ⟨3921809,4179034⟩,
  ⟨3921644,4178879⟩,
  ⟨3921480,4178723⟩,
  ⟨3921315,4178568⟩,
  ⟨3921151,4178413⟩,
  ⟨3920986,4178258⟩,
  ⟨3920822,4178103⟩,
  ⟨3920658,4177947⟩,
  ⟨3920494,4177792⟩,
  ⟨3920330,4177637⟩,
  ⟨3920166,4177482⟩,
  ⟨3920002,4177327⟩,
  ⟨3919838,4177173⟩,
  ⟨3919674,4177018⟩,
  ⟨3919510,4176863⟩,
  ⟨3919346,4176708⟩,
  ⟨3919182,4176554⟩
]

theorem screenA106600Block02912_02944 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02912 screenA106600Boundary02944 screenA106600Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2912 screenA106600Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02944_02976 : List CellEndpoint := [
  ⟨3919018,4176399⟩,
  ⟨3918855,4176244⟩,
  ⟨3918691,4176090⟩,
  ⟨3918528,4175935⟩,
  ⟨3918364,4175781⟩,
  ⟨3918201,4175627⟩,
  ⟨3918037,4175472⟩,
  ⟨3917874,4175318⟩,
  ⟨3917710,4175164⟩,
  ⟨3917547,4175009⟩,
  ⟨3917384,4174855⟩,
  ⟨3917221,4174701⟩,
  ⟨3917058,4174547⟩,
  ⟨3916894,4174393⟩,
  ⟨3916731,4174239⟩,
  ⟨3916568,4174085⟩,
  ⟨3916405,4173931⟩,
  ⟨3916243,4173777⟩,
  ⟨3916080,4173624⟩,
  ⟨3915917,4173470⟩,
  ⟨3915754,4173316⟩,
  ⟨3915591,4173163⟩,
  ⟨3915429,4173009⟩,
  ⟨3915266,4172855⟩,
  ⟨3915104,4172702⟩,
  ⟨3914941,4172549⟩,
  ⟨3914779,4172395⟩,
  ⟨3914616,4172242⟩,
  ⟨3914454,4172088⟩,
  ⟨3914292,4171935⟩,
  ⟨3914129,4171782⟩,
  ⟨3913967,4171629⟩
]

theorem screenA106600Block02944_02976 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02944 screenA106600Boundary02976 screenA106600Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2944 screenA106600Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02976_03008 : List CellEndpoint := [
  ⟨3913805,4171476⟩,
  ⟨3913643,4171323⟩,
  ⟨3913481,4171169⟩,
  ⟨3913319,4171016⟩,
  ⟨3913157,4170864⟩,
  ⟨3912995,4170711⟩,
  ⟨3912833,4170558⟩,
  ⟨3912671,4170405⟩,
  ⟨3912509,4170252⟩,
  ⟨3912348,4170100⟩,
  ⟨3912186,4169947⟩,
  ⟨3912024,4169794⟩,
  ⟨3911863,4169642⟩,
  ⟨3911701,4169489⟩,
  ⟨3911540,4169337⟩,
  ⟨3911378,4169184⟩,
  ⟨3911217,4169032⟩,
  ⟨3911056,4168879⟩,
  ⟨3910894,4168727⟩,
  ⟨3910733,4168575⟩,
  ⟨3910572,4168423⟩,
  ⟨3910411,4168271⟩,
  ⟨3910250,4168118⟩,
  ⟨3910088,4167966⟩,
  ⟨3909927,4167814⟩,
  ⟨3909767,4167662⟩,
  ⟨3909606,4167510⟩,
  ⟨3909445,4167358⟩,
  ⟨3909284,4167207⟩,
  ⟨3909123,4167055⟩,
  ⟨3908962,4166903⟩,
  ⟨3908802,4166751⟩
]

theorem screenA106600Block02976_03008 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02976 screenA106600Boundary03008 screenA106600Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 2976 screenA106600Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03008_03040 : List CellEndpoint := [
  ⟨3908641,4166600⟩,
  ⟨3908481,4166448⟩,
  ⟨3908320,4166297⟩,
  ⟨3908159,4166145⟩,
  ⟨3907999,4165994⟩,
  ⟨3907839,4165842⟩,
  ⟨3907678,4165691⟩,
  ⟨3907518,4165539⟩,
  ⟨3907358,4165388⟩,
  ⟨3907198,4165237⟩,
  ⟨3907037,4165086⟩,
  ⟨3906877,4164934⟩,
  ⟨3906717,4164783⟩,
  ⟨3906557,4164632⟩,
  ⟨3906397,4164481⟩,
  ⟨3906237,4164330⟩,
  ⟨3906077,4164179⟩,
  ⟨3905918,4164028⟩,
  ⟨3905758,4163878⟩,
  ⟨3905598,4163727⟩,
  ⟨3905438,4163576⟩,
  ⟨3905279,4163425⟩,
  ⟨3905119,4163275⟩,
  ⟨3904960,4163124⟩,
  ⟨3904800,4162973⟩,
  ⟨3904641,4162823⟩,
  ⟨3904481,4162672⟩,
  ⟨3904322,4162522⟩,
  ⟨3904163,4162371⟩,
  ⟨3904003,4162221⟩,
  ⟨3903844,4162071⟩,
  ⟨3903685,4161921⟩
]

theorem screenA106600Block03008_03040 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03008 screenA106600Boundary03040 screenA106600Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3008 screenA106600Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows03040_03072 : List CellEndpoint := [
  ⟨3903526,4161770⟩,
  ⟨3903367,4161620⟩,
  ⟨3903208,4161470⟩,
  ⟨3903049,4161320⟩,
  ⟨3902890,4161170⟩,
  ⟨3902731,4161020⟩,
  ⟨3902572,4160870⟩,
  ⟨3902413,4160720⟩,
  ⟨3902254,4160570⟩,
  ⟨3902096,4160420⟩,
  ⟨3901937,4160270⟩,
  ⟨3901778,4160121⟩,
  ⟨3901620,4159971⟩,
  ⟨3901461,4159821⟩,
  ⟨3901303,4159672⟩,
  ⟨3901144,4159522⟩,
  ⟨3900986,4159373⟩,
  ⟨3900828,4159223⟩,
  ⟨3900669,4159074⟩,
  ⟨3900511,4158924⟩,
  ⟨3900353,4158775⟩,
  ⟨3900195,4158626⟩,
  ⟨3900037,4158477⟩,
  ⟨3899879,4158327⟩,
  ⟨3899721,4158178⟩,
  ⟨3899563,4158029⟩,
  ⟨3899405,4157880⟩,
  ⟨3899247,4157731⟩,
  ⟨3899089,4157582⟩,
  ⟨3898931,4157433⟩,
  ⟨3898773,4157284⟩,
  ⟨3898616,4157135⟩
]

theorem screenA106600Block03040_03072 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03040 screenA106600Boundary03072 screenA106600Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 3040 screenA106600Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows02560_02624 : List CellEndpoint := screenA106600Rows02560_02592++screenA106600Rows02592_02624
theorem screenA106600Block02560_02624 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02560 screenA106600Boundary02624 screenA106600Rows02560_02624 :=
  screenA106600Block02560_02592.append screenA106600Block02592_02624

def screenA106600Rows02624_02688 : List CellEndpoint := screenA106600Rows02624_02656++screenA106600Rows02656_02688
theorem screenA106600Block02624_02688 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02624 screenA106600Boundary02688 screenA106600Rows02624_02688 :=
  screenA106600Block02624_02656.append screenA106600Block02656_02688

def screenA106600Rows02560_02688 : List CellEndpoint := screenA106600Rows02560_02624++screenA106600Rows02624_02688
theorem screenA106600Block02560_02688 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02560 screenA106600Boundary02688 screenA106600Rows02560_02688 :=
  screenA106600Block02560_02624.append screenA106600Block02624_02688

def screenA106600Rows02688_02752 : List CellEndpoint := screenA106600Rows02688_02720++screenA106600Rows02720_02752
theorem screenA106600Block02688_02752 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02688 screenA106600Boundary02752 screenA106600Rows02688_02752 :=
  screenA106600Block02688_02720.append screenA106600Block02720_02752

def screenA106600Rows02752_02816 : List CellEndpoint := screenA106600Rows02752_02784++screenA106600Rows02784_02816
theorem screenA106600Block02752_02816 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02752 screenA106600Boundary02816 screenA106600Rows02752_02816 :=
  screenA106600Block02752_02784.append screenA106600Block02784_02816

def screenA106600Rows02688_02816 : List CellEndpoint := screenA106600Rows02688_02752++screenA106600Rows02752_02816
theorem screenA106600Block02688_02816 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02688 screenA106600Boundary02816 screenA106600Rows02688_02816 :=
  screenA106600Block02688_02752.append screenA106600Block02752_02816

def screenA106600Rows02560_02816 : List CellEndpoint := screenA106600Rows02560_02688++screenA106600Rows02688_02816
theorem screenA106600Block02560_02816 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02560 screenA106600Boundary02816 screenA106600Rows02560_02816 :=
  screenA106600Block02560_02688.append screenA106600Block02688_02816

def screenA106600Rows02816_02880 : List CellEndpoint := screenA106600Rows02816_02848++screenA106600Rows02848_02880
theorem screenA106600Block02816_02880 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02816 screenA106600Boundary02880 screenA106600Rows02816_02880 :=
  screenA106600Block02816_02848.append screenA106600Block02848_02880

def screenA106600Rows02880_02944 : List CellEndpoint := screenA106600Rows02880_02912++screenA106600Rows02912_02944
theorem screenA106600Block02880_02944 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02880 screenA106600Boundary02944 screenA106600Rows02880_02944 :=
  screenA106600Block02880_02912.append screenA106600Block02912_02944

def screenA106600Rows02816_02944 : List CellEndpoint := screenA106600Rows02816_02880++screenA106600Rows02880_02944
theorem screenA106600Block02816_02944 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02816 screenA106600Boundary02944 screenA106600Rows02816_02944 :=
  screenA106600Block02816_02880.append screenA106600Block02880_02944

def screenA106600Rows02944_03008 : List CellEndpoint := screenA106600Rows02944_02976++screenA106600Rows02976_03008
theorem screenA106600Block02944_03008 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02944 screenA106600Boundary03008 screenA106600Rows02944_03008 :=
  screenA106600Block02944_02976.append screenA106600Block02976_03008

def screenA106600Rows03008_03072 : List CellEndpoint := screenA106600Rows03008_03040++screenA106600Rows03040_03072
theorem screenA106600Block03008_03072 : GridCertificateBlock screenA106600Parameters screenA106600Boundary03008 screenA106600Boundary03072 screenA106600Rows03008_03072 :=
  screenA106600Block03008_03040.append screenA106600Block03040_03072

def screenA106600Rows02944_03072 : List CellEndpoint := screenA106600Rows02944_03008++screenA106600Rows03008_03072
theorem screenA106600Block02944_03072 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02944 screenA106600Boundary03072 screenA106600Rows02944_03072 :=
  screenA106600Block02944_03008.append screenA106600Block03008_03072

def screenA106600Rows02816_03072 : List CellEndpoint := screenA106600Rows02816_02944++screenA106600Rows02944_03072
theorem screenA106600Block02816_03072 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02816 screenA106600Boundary03072 screenA106600Rows02816_03072 :=
  screenA106600Block02816_02944.append screenA106600Block02944_03072

def screenA106600Rows02560_03072 : List CellEndpoint := screenA106600Rows02560_02816++screenA106600Rows02816_03072
theorem screenA106600Block02560_03072 : GridCertificateBlock screenA106600Parameters screenA106600Boundary02560 screenA106600Boundary03072 screenA106600Rows02560_03072 :=
  screenA106600Block02560_02816.append screenA106600Block02816_03072

end V8.RealModel.ScreenGrid
