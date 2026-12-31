import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows04608_04640 : List CellEndpoint := [
  ⟨3898844,4157308⟩,
  ⟨3898739,4157208⟩,
  ⟨3898634,4157109⟩,
  ⟨3898529,4157010⟩,
  ⟨3898424,4156911⟩,
  ⟨3898319,4156812⟩,
  ⟨3898214,4156713⟩,
  ⟨3898109,4156614⟩,
  ⟨3898004,4156515⟩,
  ⟨3897899,4156416⟩,
  ⟨3897794,4156317⟩,
  ⟨3897689,4156218⟩,
  ⟨3897585,4156119⟩,
  ⟨3897480,4156020⟩,
  ⟨3897375,4155921⟩,
  ⟨3897270,4155822⟩,
  ⟨3897165,4155723⟩,
  ⟨3897061,4155624⟩,
  ⟨3896956,4155525⟩,
  ⟨3896851,4155427⟩,
  ⟨3896746,4155328⟩,
  ⟨3896642,4155229⟩,
  ⟨3896537,4155130⟩,
  ⟨3896432,4155031⟩,
  ⟨3896328,4154933⟩,
  ⟨3896223,4154834⟩,
  ⟨3896119,4154735⟩,
  ⟨3896014,4154637⟩,
  ⟨3895909,4154538⟩,
  ⟨3895805,4154439⟩,
  ⟨3895700,4154341⟩,
  ⟨3895596,4154242⟩
]

theorem screenA230300Block04608_04640 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04608 screenA230300Boundary04640 screenA230300Rows04608_04640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4608 screenA230300Rows04608_04640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04640_04672 : List CellEndpoint := [
  ⟨3895491,4154143⟩,
  ⟨3895387,4154045⟩,
  ⟨3895283,4153946⟩,
  ⟨3895178,4153848⟩,
  ⟨3895074,4153749⟩,
  ⟨3894969,4153651⟩,
  ⟨3894865,4153552⟩,
  ⟨3894761,4153454⟩,
  ⟨3894656,4153356⟩,
  ⟨3894552,4153257⟩,
  ⟨3894448,4153159⟩,
  ⟨3894344,4153060⟩,
  ⟨3894239,4152962⟩,
  ⟨3894135,4152864⟩,
  ⟨3894031,4152765⟩,
  ⟨3893927,4152667⟩,
  ⟨3893823,4152569⟩,
  ⟨3893718,4152471⟩,
  ⟨3893614,4152372⟩,
  ⟨3893510,4152274⟩,
  ⟨3893406,4152176⟩,
  ⟨3893302,4152078⟩,
  ⟨3893198,4151980⟩,
  ⟨3893094,4151881⟩,
  ⟨3892990,4151783⟩,
  ⟨3892886,4151685⟩,
  ⟨3892782,4151587⟩,
  ⟨3892678,4151489⟩,
  ⟨3892574,4151391⟩,
  ⟨3892470,4151293⟩,
  ⟨3892367,4151195⟩,
  ⟨3892263,4151097⟩
]

theorem screenA230300Block04640_04672 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04640 screenA230300Boundary04672 screenA230300Rows04640_04672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4640 screenA230300Rows04640_04672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04672_04704 : List CellEndpoint := [
  ⟨3892159,4150999⟩,
  ⟨3892055,4150901⟩,
  ⟨3891951,4150803⟩,
  ⟨3891848,4150705⟩,
  ⟨3891744,4150607⟩,
  ⟨3891640,4150509⟩,
  ⟨3891536,4150411⟩,
  ⟨3891433,4150314⟩,
  ⟨3891329,4150216⟩,
  ⟨3891225,4150118⟩,
  ⟨3891122,4150020⟩,
  ⟨3891018,4149922⟩,
  ⟨3890914,4149825⟩,
  ⟨3890811,4149727⟩,
  ⟨3890707,4149629⟩,
  ⟨3890604,4149532⟩,
  ⟨3890500,4149434⟩,
  ⟨3890397,4149336⟩,
  ⟨3890293,4149239⟩,
  ⟨3890190,4149141⟩,
  ⟨3890086,4149043⟩,
  ⟨3889983,4148946⟩,
  ⟨3889879,4148848⟩,
  ⟨3889776,4148751⟩,
  ⟨3889673,4148653⟩,
  ⟨3889569,4148556⟩,
  ⟨3889466,4148458⟩,
  ⟨3889363,4148361⟩,
  ⟨3889259,4148263⟩,
  ⟨3889156,4148166⟩,
  ⟨3889053,4148068⟩,
  ⟨3888950,4147971⟩
]

theorem screenA230300Block04672_04704 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04672 screenA230300Boundary04704 screenA230300Rows04672_04704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4672 screenA230300Rows04672_04704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04704_04736 : List CellEndpoint := [
  ⟨3888847,4147874⟩,
  ⟨3888743,4147776⟩,
  ⟨3888640,4147679⟩,
  ⟨3888537,4147582⟩,
  ⟨3888434,4147484⟩,
  ⟨3888331,4147387⟩,
  ⟨3888228,4147290⟩,
  ⟨3888125,4147193⟩,
  ⟨3888022,4147095⟩,
  ⟨3887919,4146998⟩,
  ⟨3887816,4146901⟩,
  ⟨3887713,4146804⟩,
  ⟨3887610,4146707⟩,
  ⟨3887507,4146609⟩,
  ⟨3887404,4146512⟩,
  ⟨3887301,4146415⟩,
  ⟨3887198,4146318⟩,
  ⟨3887095,4146221⟩,
  ⟨3886992,4146124⟩,
  ⟨3886889,4146027⟩,
  ⟨3886786,4145930⟩,
  ⟨3886684,4145833⟩,
  ⟨3886581,4145736⟩,
  ⟨3886478,4145639⟩,
  ⟨3886375,4145542⟩,
  ⟨3886273,4145445⟩,
  ⟨3886170,4145348⟩,
  ⟨3886067,4145252⟩,
  ⟨3885965,4145155⟩,
  ⟨3885862,4145058⟩,
  ⟨3885759,4144961⟩,
  ⟨3885657,4144864⟩
]

theorem screenA230300Block04704_04736 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04704 screenA230300Boundary04736 screenA230300Rows04704_04736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4704 screenA230300Rows04704_04736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04736_04768 : List CellEndpoint := [
  ⟨3885554,4144767⟩,
  ⟨3885452,4144671⟩,
  ⟨3885349,4144574⟩,
  ⟨3885246,4144477⟩,
  ⟨3885144,4144381⟩,
  ⟨3885041,4144284⟩,
  ⟨3884939,4144187⟩,
  ⟨3884837,4144091⟩,
  ⟨3884734,4143994⟩,
  ⟨3884632,4143897⟩,
  ⟨3884529,4143801⟩,
  ⟨3884427,4143704⟩,
  ⟨3884325,4143608⟩,
  ⟨3884222,4143511⟩,
  ⟨3884120,4143414⟩,
  ⟨3884018,4143318⟩,
  ⟨3883915,4143221⟩,
  ⟨3883813,4143125⟩,
  ⟨3883711,4143029⟩,
  ⟨3883609,4142932⟩,
  ⟨3883506,4142836⟩,
  ⟨3883404,4142739⟩,
  ⟨3883302,4142643⟩,
  ⟨3883200,4142547⟩,
  ⟨3883098,4142450⟩,
  ⟨3882996,4142354⟩,
  ⟨3882893,4142258⟩,
  ⟨3882791,4142161⟩,
  ⟨3882689,4142065⟩,
  ⟨3882587,4141969⟩,
  ⟨3882485,4141873⟩,
  ⟨3882383,4141776⟩
]

theorem screenA230300Block04736_04768 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04736 screenA230300Boundary04768 screenA230300Rows04736_04768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4736 screenA230300Rows04736_04768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04768_04800 : List CellEndpoint := [
  ⟨3882281,4141680⟩,
  ⟨3882179,4141584⟩,
  ⟨3882077,4141488⟩,
  ⟨3881975,4141392⟩,
  ⟨3881874,4141296⟩,
  ⟨3881772,4141199⟩,
  ⟨3881670,4141103⟩,
  ⟨3881568,4141007⟩,
  ⟨3881466,4140911⟩,
  ⟨3881364,4140815⟩,
  ⟨3881263,4140719⟩,
  ⟨3881161,4140623⟩,
  ⟨3881059,4140527⟩,
  ⟨3880957,4140431⟩,
  ⟨3880856,4140335⟩,
  ⟨3880754,4140239⟩,
  ⟨3880652,4140143⟩,
  ⟨3880551,4140048⟩,
  ⟨3880449,4139952⟩,
  ⟨3880347,4139856⟩,
  ⟨3880246,4139760⟩,
  ⟨3880144,4139664⟩,
  ⟨3880043,4139568⟩,
  ⟨3879941,4139473⟩,
  ⟨3879839,4139377⟩,
  ⟨3879738,4139281⟩,
  ⟨3879636,4139185⟩,
  ⟨3879535,4139090⟩,
  ⟨3879434,4138994⟩,
  ⟨3879332,4138898⟩,
  ⟨3879231,4138803⟩,
  ⟨3879129,4138707⟩
]

theorem screenA230300Block04768_04800 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04768 screenA230300Boundary04800 screenA230300Rows04768_04800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4768 screenA230300Rows04768_04800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04800_04832 : List CellEndpoint := [
  ⟨3879028,4138611⟩,
  ⟨3878927,4138516⟩,
  ⟨3878825,4138420⟩,
  ⟨3878724,4138325⟩,
  ⟨3878623,4138229⟩,
  ⟨3878521,4138134⟩,
  ⟨3878420,4138038⟩,
  ⟨3878319,4137942⟩,
  ⟨3878218,4137847⟩,
  ⟨3878116,4137752⟩,
  ⟨3878015,4137656⟩,
  ⟨3877914,4137561⟩,
  ⟨3877813,4137465⟩,
  ⟨3877712,4137370⟩,
  ⟨3877611,4137275⟩,
  ⟨3877510,4137179⟩,
  ⟨3877408,4137084⟩,
  ⟨3877307,4136989⟩,
  ⟨3877206,4136893⟩,
  ⟨3877105,4136798⟩,
  ⟨3877004,4136703⟩,
  ⟨3876903,4136607⟩,
  ⟨3876802,4136512⟩,
  ⟨3876701,4136417⟩,
  ⟨3876600,4136322⟩,
  ⟨3876500,4136227⟩,
  ⟨3876399,4136131⟩,
  ⟨3876298,4136036⟩,
  ⟨3876197,4135941⟩,
  ⟨3876096,4135846⟩,
  ⟨3875995,4135751⟩,
  ⟨3875894,4135656⟩
]

theorem screenA230300Block04800_04832 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04800 screenA230300Boundary04832 screenA230300Rows04800_04832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4800 screenA230300Rows04800_04832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04832_04864 : List CellEndpoint := [
  ⟨3875794,4135561⟩,
  ⟨3875693,4135466⟩,
  ⟨3875592,4135371⟩,
  ⟨3875491,4135276⟩,
  ⟨3875391,4135181⟩,
  ⟨3875290,4135086⟩,
  ⟨3875189,4134991⟩,
  ⟨3875089,4134896⟩,
  ⟨3874988,4134801⟩,
  ⟨3874887,4134706⟩,
  ⟨3874787,4134611⟩,
  ⟨3874686,4134517⟩,
  ⟨3874586,4134422⟩,
  ⟨3874485,4134327⟩,
  ⟨3874385,4134232⟩,
  ⟨3874284,4134137⟩,
  ⟨3874184,4134042⟩,
  ⟨3874083,4133948⟩,
  ⟨3873983,4133853⟩,
  ⟨3873882,4133758⟩,
  ⟨3873782,4133664⟩,
  ⟨3873682,4133569⟩,
  ⟨3873581,4133474⟩,
  ⟨3873481,4133380⟩,
  ⟨3873380,4133285⟩,
  ⟨3873280,4133190⟩,
  ⟨3873180,4133096⟩,
  ⟨3873080,4133001⟩,
  ⟨3872979,4132907⟩,
  ⟨3872879,4132812⟩,
  ⟨3872779,4132718⟩,
  ⟨3872679,4132623⟩
]

theorem screenA230300Block04832_04864 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04832 screenA230300Boundary04864 screenA230300Rows04832_04864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4832 screenA230300Rows04832_04864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04864_04896 : List CellEndpoint := [
  ⟨3872578,4132529⟩,
  ⟨3872478,4132434⟩,
  ⟨3872378,4132340⟩,
  ⟨3872278,4132245⟩,
  ⟨3872178,4132151⟩,
  ⟨3872078,4132056⟩,
  ⟨3871978,4131962⟩,
  ⟨3871878,4131868⟩,
  ⟨3871777,4131773⟩,
  ⟨3871677,4131679⟩,
  ⟨3871577,4131585⟩,
  ⟨3871477,4131490⟩,
  ⟨3871377,4131396⟩,
  ⟨3871277,4131302⟩,
  ⟨3871178,4131208⟩,
  ⟨3871078,4131113⟩,
  ⟨3870978,4131019⟩,
  ⟨3870878,4130925⟩,
  ⟨3870778,4130831⟩,
  ⟨3870678,4130737⟩,
  ⟨3870578,4130642⟩,
  ⟨3870478,4130548⟩,
  ⟨3870379,4130454⟩,
  ⟨3870279,4130360⟩,
  ⟨3870179,4130266⟩,
  ⟨3870079,4130172⟩,
  ⟨3869980,4130078⟩,
  ⟨3869880,4129984⟩,
  ⟨3869780,4129890⟩,
  ⟨3869681,4129796⟩,
  ⟨3869581,4129702⟩,
  ⟨3869481,4129608⟩
]

theorem screenA230300Block04864_04896 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04864 screenA230300Boundary04896 screenA230300Rows04864_04896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4864 screenA230300Rows04864_04896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04896_04928 : List CellEndpoint := [
  ⟨3869382,4129514⟩,
  ⟨3869282,4129420⟩,
  ⟨3869183,4129326⟩,
  ⟨3869083,4129232⟩,
  ⟨3868983,4129139⟩,
  ⟨3868884,4129045⟩,
  ⟨3868784,4128951⟩,
  ⟨3868685,4128857⟩,
  ⟨3868585,4128763⟩,
  ⟨3868486,4128670⟩,
  ⟨3868387,4128576⟩,
  ⟨3868287,4128482⟩,
  ⟨3868188,4128388⟩,
  ⟨3868088,4128295⟩,
  ⟨3867989,4128201⟩,
  ⟨3867890,4128107⟩,
  ⟨3867790,4128014⟩,
  ⟨3867691,4127920⟩,
  ⟨3867592,4127826⟩,
  ⟨3867492,4127733⟩,
  ⟨3867393,4127639⟩,
  ⟨3867294,4127546⟩,
  ⟨3867195,4127452⟩,
  ⟨3867095,4127358⟩,
  ⟨3866996,4127265⟩,
  ⟨3866897,4127171⟩,
  ⟨3866798,4127078⟩,
  ⟨3866699,4126984⟩,
  ⟨3866600,4126891⟩,
  ⟨3866501,4126798⟩,
  ⟨3866402,4126704⟩,
  ⟨3866303,4126611⟩
]

theorem screenA230300Block04896_04928 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04896 screenA230300Boundary04928 screenA230300Rows04896_04928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4896 screenA230300Rows04896_04928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04928_04960 : List CellEndpoint := [
  ⟨3866203,4126517⟩,
  ⟨3866104,4126424⟩,
  ⟨3866005,4126331⟩,
  ⟨3865906,4126237⟩,
  ⟨3865807,4126144⟩,
  ⟨3865709,4126051⟩,
  ⟨3865610,4125957⟩,
  ⟨3865511,4125864⟩,
  ⟨3865412,4125771⟩,
  ⟨3865313,4125678⟩,
  ⟨3865214,4125584⟩,
  ⟨3865115,4125491⟩,
  ⟨3865016,4125398⟩,
  ⟨3864918,4125305⟩,
  ⟨3864819,4125212⟩,
  ⟨3864720,4125119⟩,
  ⟨3864621,4125026⟩,
  ⟨3864522,4124932⟩,
  ⟨3864424,4124839⟩,
  ⟨3864325,4124746⟩,
  ⟨3864226,4124653⟩,
  ⟨3864128,4124560⟩,
  ⟨3864029,4124467⟩,
  ⟨3863930,4124374⟩,
  ⟨3863832,4124281⟩,
  ⟨3863733,4124188⟩,
  ⟨3863635,4124095⟩,
  ⟨3863536,4124002⟩,
  ⟨3863437,4123909⟩,
  ⟨3863339,4123817⟩,
  ⟨3863240,4123724⟩,
  ⟨3863142,4123631⟩
]

theorem screenA230300Block04928_04960 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04928 screenA230300Boundary04960 screenA230300Rows04928_04960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4928 screenA230300Rows04928_04960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04960_04992 : List CellEndpoint := [
  ⟨3863043,4123538⟩,
  ⟨3862945,4123445⟩,
  ⟨3862847,4123352⟩,
  ⟨3862748,4123260⟩,
  ⟨3862650,4123167⟩,
  ⟨3862551,4123074⟩,
  ⟨3862453,4122981⟩,
  ⟨3862355,4122889⟩,
  ⟨3862256,4122796⟩,
  ⟨3862158,4122703⟩,
  ⟨3862060,4122611⟩,
  ⟨3861961,4122518⟩,
  ⟨3861863,4122425⟩,
  ⟨3861765,4122333⟩,
  ⟨3861667,4122240⟩,
  ⟨3861568,4122147⟩,
  ⟨3861470,4122055⟩,
  ⟨3861372,4121962⟩,
  ⟨3861274,4121870⟩,
  ⟨3861176,4121777⟩,
  ⟨3861078,4121685⟩,
  ⟨3860980,4121592⟩,
  ⟨3860881,4121500⟩,
  ⟨3860783,4121407⟩,
  ⟨3860685,4121315⟩,
  ⟨3860587,4121222⟩,
  ⟨3860489,4121130⟩,
  ⟨3860391,4121038⟩,
  ⟨3860293,4120945⟩,
  ⟨3860195,4120853⟩,
  ⟨3860097,4120761⟩,
  ⟨3859999,4120668⟩
]

theorem screenA230300Block04960_04992 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04960 screenA230300Boundary04992 screenA230300Rows04960_04992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4960 screenA230300Rows04960_04992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04992_05024 : List CellEndpoint := [
  ⟨3859901,4120576⟩,
  ⟨3859804,4120484⟩,
  ⟨3859706,4120391⟩,
  ⟨3859608,4120299⟩,
  ⟨3859510,4120207⟩,
  ⟨3859412,4120115⟩,
  ⟨3859314,4120022⟩,
  ⟨3859216,4119930⟩,
  ⟨3859119,4119838⟩,
  ⟨3859021,4119746⟩,
  ⟨3858923,4119654⟩,
  ⟨3858825,4119562⟩,
  ⟨3858728,4119470⟩,
  ⟨3858630,4119377⟩,
  ⟨3858532,4119285⟩,
  ⟨3858435,4119193⟩,
  ⟨3858337,4119101⟩,
  ⟨3858239,4119009⟩,
  ⟨3858142,4118917⟩,
  ⟨3858044,4118825⟩,
  ⟨3857947,4118733⟩,
  ⟨3857849,4118641⟩,
  ⟨3857752,4118549⟩,
  ⟨3857654,4118457⟩,
  ⟨3857557,4118366⟩,
  ⟨3857459,4118274⟩,
  ⟨3857362,4118182⟩,
  ⟨3857264,4118090⟩,
  ⟨3857167,4117998⟩,
  ⟨3857069,4117906⟩,
  ⟨3856972,4117814⟩,
  ⟨3856874,4117723⟩
]

theorem screenA230300Block04992_05024 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04992 screenA230300Boundary05024 screenA230300Rows04992_05024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 4992 screenA230300Rows04992_05024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05024_05056 : List CellEndpoint := [
  ⟨3856777,4117631⟩,
  ⟨3856680,4117539⟩,
  ⟨3856582,4117447⟩,
  ⟨3856485,4117356⟩,
  ⟨3856388,4117264⟩,
  ⟨3856291,4117172⟩,
  ⟨3856193,4117080⟩,
  ⟨3856096,4116989⟩,
  ⟨3855999,4116897⟩,
  ⟨3855902,4116806⟩,
  ⟨3855804,4116714⟩,
  ⟨3855707,4116622⟩,
  ⟨3855610,4116531⟩,
  ⟨3855513,4116439⟩,
  ⟨3855416,4116348⟩,
  ⟨3855319,4116256⟩,
  ⟨3855222,4116165⟩,
  ⟨3855124,4116073⟩,
  ⟨3855027,4115982⟩,
  ⟨3854930,4115890⟩,
  ⟨3854833,4115799⟩,
  ⟨3854736,4115707⟩,
  ⟨3854639,4115616⟩,
  ⟨3854542,4115524⟩,
  ⟨3854445,4115433⟩,
  ⟨3854349,4115342⟩,
  ⟨3854252,4115250⟩,
  ⟨3854155,4115159⟩,
  ⟨3854058,4115068⟩,
  ⟨3853961,4114976⟩,
  ⟨3853864,4114885⟩,
  ⟨3853767,4114794⟩
]

theorem screenA230300Block05024_05056 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05024 screenA230300Boundary05056 screenA230300Rows05024_05056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5024 screenA230300Rows05024_05056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05056_05088 : List CellEndpoint := [
  ⟨3853670,4114703⟩,
  ⟨3853574,4114611⟩,
  ⟨3853477,4114520⟩,
  ⟨3853380,4114429⟩,
  ⟨3853283,4114338⟩,
  ⟨3853187,4114246⟩,
  ⟨3853090,4114155⟩,
  ⟨3852993,4114064⟩,
  ⟨3852896,4113973⟩,
  ⟨3852800,4113882⟩,
  ⟨3852703,4113791⟩,
  ⟨3852606,4113700⟩,
  ⟨3852510,4113609⟩,
  ⟨3852413,4113518⟩,
  ⟨3852317,4113427⟩,
  ⟨3852220,4113336⟩,
  ⟨3852124,4113245⟩,
  ⟨3852027,4113154⟩,
  ⟨3851930,4113063⟩,
  ⟨3851834,4112972⟩,
  ⟨3851738,4112881⟩,
  ⟨3851641,4112790⟩,
  ⟨3851545,4112699⟩,
  ⟨3851448,4112608⟩,
  ⟨3851352,4112517⟩,
  ⟨3851255,4112426⟩,
  ⟨3851159,4112336⟩,
  ⟨3851063,4112245⟩,
  ⟨3850966,4112154⟩,
  ⟨3850870,4112063⟩,
  ⟨3850774,4111972⟩,
  ⟨3850677,4111882⟩
]

theorem screenA230300Block05056_05088 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05056 screenA230300Boundary05088 screenA230300Rows05056_05088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5056 screenA230300Rows05056_05088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows05088_05120 : List CellEndpoint := [
  ⟨3850581,4111791⟩,
  ⟨3850485,4111700⟩,
  ⟨3850388,4111609⟩,
  ⟨3850292,4111519⟩,
  ⟨3850196,4111428⟩,
  ⟨3850100,4111337⟩,
  ⟨3850004,4111247⟩,
  ⟨3849907,4111156⟩,
  ⟨3849811,4111065⟩,
  ⟨3849715,4110975⟩,
  ⟨3849619,4110884⟩,
  ⟨3849523,4110794⟩,
  ⟨3849427,4110703⟩,
  ⟨3849331,4110613⟩,
  ⟨3849235,4110522⟩,
  ⟨3849139,4110432⟩,
  ⟨3849043,4110341⟩,
  ⟨3848947,4110251⟩,
  ⟨3848851,4110160⟩,
  ⟨3848755,4110070⟩,
  ⟨3848659,4109979⟩,
  ⟨3848563,4109889⟩,
  ⟨3848467,4109799⟩,
  ⟨3848371,4109708⟩,
  ⟨3848275,4109618⟩,
  ⟨3848179,4109527⟩,
  ⟨3848083,4109437⟩,
  ⟨3847988,4109347⟩,
  ⟨3847892,4109257⟩,
  ⟨3847796,4109166⟩,
  ⟨3847700,4109076⟩,
  ⟨3847604,4108986⟩
]

theorem screenA230300Block05088_05120 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05088 screenA230300Boundary05120 screenA230300Rows05088_05120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 5088 screenA230300Rows05088_05120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows04608_04672 : List CellEndpoint := screenA230300Rows04608_04640++screenA230300Rows04640_04672
theorem screenA230300Block04608_04672 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04608 screenA230300Boundary04672 screenA230300Rows04608_04672 :=
  screenA230300Block04608_04640.append screenA230300Block04640_04672

def screenA230300Rows04672_04736 : List CellEndpoint := screenA230300Rows04672_04704++screenA230300Rows04704_04736
theorem screenA230300Block04672_04736 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04672 screenA230300Boundary04736 screenA230300Rows04672_04736 :=
  screenA230300Block04672_04704.append screenA230300Block04704_04736

def screenA230300Rows04608_04736 : List CellEndpoint := screenA230300Rows04608_04672++screenA230300Rows04672_04736
theorem screenA230300Block04608_04736 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04608 screenA230300Boundary04736 screenA230300Rows04608_04736 :=
  screenA230300Block04608_04672.append screenA230300Block04672_04736

def screenA230300Rows04736_04800 : List CellEndpoint := screenA230300Rows04736_04768++screenA230300Rows04768_04800
theorem screenA230300Block04736_04800 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04736 screenA230300Boundary04800 screenA230300Rows04736_04800 :=
  screenA230300Block04736_04768.append screenA230300Block04768_04800

def screenA230300Rows04800_04864 : List CellEndpoint := screenA230300Rows04800_04832++screenA230300Rows04832_04864
theorem screenA230300Block04800_04864 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04800 screenA230300Boundary04864 screenA230300Rows04800_04864 :=
  screenA230300Block04800_04832.append screenA230300Block04832_04864

def screenA230300Rows04736_04864 : List CellEndpoint := screenA230300Rows04736_04800++screenA230300Rows04800_04864
theorem screenA230300Block04736_04864 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04736 screenA230300Boundary04864 screenA230300Rows04736_04864 :=
  screenA230300Block04736_04800.append screenA230300Block04800_04864

def screenA230300Rows04608_04864 : List CellEndpoint := screenA230300Rows04608_04736++screenA230300Rows04736_04864
theorem screenA230300Block04608_04864 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04608 screenA230300Boundary04864 screenA230300Rows04608_04864 :=
  screenA230300Block04608_04736.append screenA230300Block04736_04864

def screenA230300Rows04864_04928 : List CellEndpoint := screenA230300Rows04864_04896++screenA230300Rows04896_04928
theorem screenA230300Block04864_04928 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04864 screenA230300Boundary04928 screenA230300Rows04864_04928 :=
  screenA230300Block04864_04896.append screenA230300Block04896_04928

def screenA230300Rows04928_04992 : List CellEndpoint := screenA230300Rows04928_04960++screenA230300Rows04960_04992
theorem screenA230300Block04928_04992 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04928 screenA230300Boundary04992 screenA230300Rows04928_04992 :=
  screenA230300Block04928_04960.append screenA230300Block04960_04992

def screenA230300Rows04864_04992 : List CellEndpoint := screenA230300Rows04864_04928++screenA230300Rows04928_04992
theorem screenA230300Block04864_04992 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04864 screenA230300Boundary04992 screenA230300Rows04864_04992 :=
  screenA230300Block04864_04928.append screenA230300Block04928_04992

def screenA230300Rows04992_05056 : List CellEndpoint := screenA230300Rows04992_05024++screenA230300Rows05024_05056
theorem screenA230300Block04992_05056 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04992 screenA230300Boundary05056 screenA230300Rows04992_05056 :=
  screenA230300Block04992_05024.append screenA230300Block05024_05056

def screenA230300Rows05056_05120 : List CellEndpoint := screenA230300Rows05056_05088++screenA230300Rows05088_05120
theorem screenA230300Block05056_05120 : GridCertificateBlock screenA230300Parameters screenA230300Boundary05056 screenA230300Boundary05120 screenA230300Rows05056_05120 :=
  screenA230300Block05056_05088.append screenA230300Block05088_05120

def screenA230300Rows04992_05120 : List CellEndpoint := screenA230300Rows04992_05056++screenA230300Rows05056_05120
theorem screenA230300Block04992_05120 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04992 screenA230300Boundary05120 screenA230300Rows04992_05120 :=
  screenA230300Block04992_05056.append screenA230300Block05056_05120

def screenA230300Rows04864_05120 : List CellEndpoint := screenA230300Rows04864_04992++screenA230300Rows04992_05120
theorem screenA230300Block04864_05120 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04864 screenA230300Boundary05120 screenA230300Rows04864_05120 :=
  screenA230300Block04864_04992.append screenA230300Block04992_05120

def screenA230300Rows04608_05120 : List CellEndpoint := screenA230300Rows04608_04864++screenA230300Rows04864_05120
theorem screenA230300Block04608_05120 : GridCertificateBlock screenA230300Parameters screenA230300Boundary04608 screenA230300Boundary05120 screenA230300Rows04608_05120 :=
  screenA230300Block04608_04864.append screenA230300Block04864_05120

end V8.RealModel.ScreenGrid
