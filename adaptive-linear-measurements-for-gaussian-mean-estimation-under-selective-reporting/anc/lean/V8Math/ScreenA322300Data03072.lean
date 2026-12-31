import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows03072_03104 : List CellEndpoint := [
  ⟨4173534,4417382⟩,
  ⟨4173386,4417242⟩,
  ⟨4173238,4417101⟩,
  ⟨4173090,4416960⟩,
  ⟨4172942,4416820⟩,
  ⟨4172794,4416679⟩,
  ⟨4172646,4416539⟩,
  ⟨4172498,4416398⟩,
  ⟨4172350,4416258⟩,
  ⟨4172202,4416117⟩,
  ⟨4172054,4415977⟩,
  ⟨4171906,4415836⟩,
  ⟨4171759,4415696⟩,
  ⟨4171611,4415556⟩,
  ⟨4171463,4415416⟩,
  ⟨4171316,4415276⟩,
  ⟨4171168,4415135⟩,
  ⟨4171021,4414995⟩,
  ⟨4170873,4414855⟩,
  ⟨4170726,4414715⟩,
  ⟨4170579,4414575⟩,
  ⟨4170431,4414435⟩,
  ⟨4170284,4414296⟩,
  ⟨4170137,4414156⟩,
  ⟨4169989,4414016⟩,
  ⟨4169842,4413876⟩,
  ⟨4169695,4413736⟩,
  ⟨4169548,4413597⟩,
  ⟨4169401,4413457⟩,
  ⟨4169254,4413318⟩,
  ⟨4169107,4413178⟩,
  ⟨4168960,4413039⟩
]

theorem screenA322300Block03072_03104 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03072 screenA322300Boundary03104 screenA322300Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3072 screenA322300Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03104_03136 : List CellEndpoint := [
  ⟨4168813,4412899⟩,
  ⟨4168667,4412760⟩,
  ⟨4168520,4412620⟩,
  ⟨4168373,4412481⟩,
  ⟨4168226,4412342⟩,
  ⟨4168080,4412202⟩,
  ⟨4167933,4412063⟩,
  ⟨4167787,4411924⟩,
  ⟨4167640,4411785⟩,
  ⟨4167494,4411646⟩,
  ⟨4167347,4411507⟩,
  ⟨4167201,4411368⟩,
  ⟨4167055,4411229⟩,
  ⟨4166908,4411090⟩,
  ⟨4166762,4410951⟩,
  ⟨4166616,4410812⟩,
  ⟨4166470,4410673⟩,
  ⟨4166323,4410534⟩,
  ⟨4166177,4410396⟩,
  ⟨4166031,4410257⟩,
  ⟨4165885,4410118⟩,
  ⟨4165739,4409980⟩,
  ⟨4165593,4409841⟩,
  ⟨4165448,4409703⟩,
  ⟨4165302,4409564⟩,
  ⟨4165156,4409426⟩,
  ⟨4165010,4409287⟩,
  ⟨4164864,4409149⟩,
  ⟨4164719,4409011⟩,
  ⟨4164573,4408872⟩,
  ⟨4164428,4408734⟩,
  ⟨4164282,4408596⟩
]

theorem screenA322300Block03104_03136 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03104 screenA322300Boundary03136 screenA322300Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3104 screenA322300Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03136_03168 : List CellEndpoint := [
  ⟨4164136,4408458⟩,
  ⟨4163991,4408319⟩,
  ⟨4163846,4408181⟩,
  ⟨4163700,4408043⟩,
  ⟨4163555,4407905⟩,
  ⟨4163410,4407767⟩,
  ⟨4163264,4407629⟩,
  ⟨4163119,4407492⟩,
  ⟨4162974,4407354⟩,
  ⟨4162829,4407216⟩,
  ⟨4162684,4407078⟩,
  ⟨4162539,4406940⟩,
  ⟨4162394,4406803⟩,
  ⟨4162249,4406665⟩,
  ⟨4162104,4406527⟩,
  ⟨4161959,4406390⟩,
  ⟨4161814,4406252⟩,
  ⟨4161669,4406115⟩,
  ⟨4161525,4405977⟩,
  ⟨4161380,4405840⟩,
  ⟨4161235,4405703⟩,
  ⟨4161091,4405565⟩,
  ⟨4160946,4405428⟩,
  ⟨4160801,4405291⟩,
  ⟨4160657,4405153⟩,
  ⟨4160512,4405016⟩,
  ⟨4160368,4404879⟩,
  ⟨4160224,4404742⟩,
  ⟨4160079,4404605⟩,
  ⟨4159935,4404468⟩,
  ⟨4159791,4404331⟩,
  ⟨4159646,4404194⟩
]

theorem screenA322300Block03136_03168 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03136 screenA322300Boundary03168 screenA322300Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3136 screenA322300Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03168_03200 : List CellEndpoint := [
  ⟨4159502,4404057⟩,
  ⟨4159358,4403920⟩,
  ⟨4159214,4403783⟩,
  ⟨4159070,4403647⟩,
  ⟨4158926,4403510⟩,
  ⟨4158782,4403373⟩,
  ⟨4158638,4403237⟩,
  ⟨4158494,4403100⟩,
  ⟨4158350,4402963⟩,
  ⟨4158206,4402827⟩,
  ⟨4158063,4402690⟩,
  ⟨4157919,4402554⟩,
  ⟨4157775,4402417⟩,
  ⟨4157632,4402281⟩,
  ⟨4157488,4402145⟩,
  ⟨4157344,4402008⟩,
  ⟨4157201,4401872⟩,
  ⟨4157057,4401736⟩,
  ⟨4156914,4401600⟩,
  ⟨4156771,4401464⟩,
  ⟨4156627,4401327⟩,
  ⟨4156484,4401191⟩,
  ⟨4156341,4401055⟩,
  ⟨4156197,4400919⟩,
  ⟨4156054,4400783⟩,
  ⟨4155911,4400647⟩,
  ⟨4155768,4400512⟩,
  ⟨4155625,4400376⟩,
  ⟨4155482,4400240⟩,
  ⟨4155339,4400104⟩,
  ⟨4155196,4399968⟩,
  ⟨4155053,4399833⟩
]

theorem screenA322300Block03168_03200 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03168 screenA322300Boundary03200 screenA322300Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3168 screenA322300Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03200_03232 : List CellEndpoint := [
  ⟨4154910,4399697⟩,
  ⟨4154767,4399561⟩,
  ⟨4154624,4399426⟩,
  ⟨4154482,4399290⟩,
  ⟨4154339,4399155⟩,
  ⟨4154196,4399019⟩,
  ⟨4154054,4398884⟩,
  ⟨4153911,4398749⟩,
  ⟨4153768,4398613⟩,
  ⟨4153626,4398478⟩,
  ⟨4153483,4398343⟩,
  ⟨4153341,4398207⟩,
  ⟨4153199,4398072⟩,
  ⟨4153056,4397937⟩,
  ⟨4152914,4397802⟩,
  ⟨4152772,4397667⟩,
  ⟨4152629,4397532⟩,
  ⟨4152487,4397397⟩,
  ⟨4152345,4397262⟩,
  ⟨4152203,4397127⟩,
  ⟨4152061,4396992⟩,
  ⟨4151919,4396857⟩,
  ⟨4151777,4396722⟩,
  ⟨4151635,4396588⟩,
  ⟨4151493,4396453⟩,
  ⟨4151351,4396318⟩,
  ⟨4151209,4396183⟩,
  ⟨4151067,4396049⟩,
  ⟨4150926,4395914⟩,
  ⟨4150784,4395780⟩,
  ⟨4150642,4395645⟩,
  ⟨4150500,4395511⟩
]

theorem screenA322300Block03200_03232 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03200 screenA322300Boundary03232 screenA322300Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3200 screenA322300Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03232_03264 : List CellEndpoint := [
  ⟨4150359,4395376⟩,
  ⟨4150217,4395242⟩,
  ⟨4150076,4395108⟩,
  ⟨4149934,4394973⟩,
  ⟨4149793,4394839⟩,
  ⟨4149651,4394705⟩,
  ⟨4149510,4394571⟩,
  ⟨4149369,4394436⟩,
  ⟨4149227,4394302⟩,
  ⟨4149086,4394168⟩,
  ⟨4148945,4394034⟩,
  ⟨4148804,4393900⟩,
  ⟨4148663,4393766⟩,
  ⟨4148522,4393632⟩,
  ⟨4148380,4393498⟩,
  ⟨4148239,4393364⟩,
  ⟨4148098,4393231⟩,
  ⟨4147958,4393097⟩,
  ⟨4147817,4392963⟩,
  ⟨4147676,4392829⟩,
  ⟨4147535,4392696⟩,
  ⟨4147394,4392562⟩,
  ⟨4147253,4392428⟩,
  ⟨4147113,4392295⟩,
  ⟨4146972,4392161⟩,
  ⟨4146831,4392028⟩,
  ⟨4146691,4391894⟩,
  ⟨4146550,4391761⟩,
  ⟨4146410,4391628⟩,
  ⟨4146269,4391494⟩,
  ⟨4146129,4391361⟩,
  ⟨4145988,4391228⟩
]

theorem screenA322300Block03232_03264 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03232 screenA322300Boundary03264 screenA322300Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3232 screenA322300Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03264_03296 : List CellEndpoint := [
  ⟨4145848,4391094⟩,
  ⟨4145708,4390961⟩,
  ⟨4145567,4390828⟩,
  ⟨4145427,4390695⟩,
  ⟨4145287,4390562⟩,
  ⟨4145147,4390429⟩,
  ⟨4145007,4390296⟩,
  ⟨4144867,4390163⟩,
  ⟨4144727,4390030⟩,
  ⟨4144587,4389897⟩,
  ⟨4144447,4389764⟩,
  ⟨4144307,4389631⟩,
  ⟨4144167,4389498⟩,
  ⟨4144027,4389366⟩,
  ⟨4143887,4389233⟩,
  ⟨4143747,4389100⟩,
  ⟨4143608,4388968⟩,
  ⟨4143468,4388835⟩,
  ⟨4143328,4388703⟩,
  ⟨4143189,4388570⟩,
  ⟨4143049,4388437⟩,
  ⟨4142909,4388305⟩,
  ⟨4142770,4388173⟩,
  ⟨4142630,4388040⟩,
  ⟨4142491,4387908⟩,
  ⟨4142352,4387776⟩,
  ⟨4142212,4387643⟩,
  ⟨4142073,4387511⟩,
  ⟨4141934,4387379⟩,
  ⟨4141794,4387247⟩,
  ⟨4141655,4387115⟩,
  ⟨4141516,4386982⟩
]

theorem screenA322300Block03264_03296 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03264 screenA322300Boundary03296 screenA322300Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3264 screenA322300Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03296_03328 : List CellEndpoint := [
  ⟨4141377,4386850⟩,
  ⟨4141238,4386718⟩,
  ⟨4141099,4386586⟩,
  ⟨4140960,4386454⟩,
  ⟨4140821,4386323⟩,
  ⟨4140682,4386191⟩,
  ⟨4140543,4386059⟩,
  ⟨4140404,4385927⟩,
  ⟨4140265,4385795⟩,
  ⟨4140126,4385664⟩,
  ⟨4139988,4385532⟩,
  ⟨4139849,4385400⟩,
  ⟨4139710,4385269⟩,
  ⟨4139572,4385137⟩,
  ⟨4139433,4385005⟩,
  ⟨4139294,4384874⟩,
  ⟨4139156,4384742⟩,
  ⟨4139017,4384611⟩,
  ⟨4138879,4384480⟩,
  ⟨4138741,4384348⟩,
  ⟨4138602,4384217⟩,
  ⟨4138464,4384086⟩,
  ⟨4138325,4383954⟩,
  ⟨4138187,4383823⟩,
  ⟨4138049,4383692⟩,
  ⟨4137911,4383561⟩,
  ⟨4137773,4383430⟩,
  ⟨4137635,4383299⟩,
  ⟨4137496,4383168⟩,
  ⟨4137358,4383037⟩,
  ⟨4137220,4382906⟩,
  ⟨4137082,4382775⟩
]

theorem screenA322300Block03296_03328 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03296 screenA322300Boundary03328 screenA322300Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3296 screenA322300Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03328_03360 : List CellEndpoint := [
  ⟨4136945,4382644⟩,
  ⟨4136807,4382513⟩,
  ⟨4136669,4382382⟩,
  ⟨4136531,4382251⟩,
  ⟨4136393,4382121⟩,
  ⟨4136255,4381990⟩,
  ⟨4136118,4381859⟩,
  ⟨4135980,4381728⟩,
  ⟨4135842,4381598⟩,
  ⟨4135705,4381467⟩,
  ⟨4135567,4381337⟩,
  ⟨4135430,4381206⟩,
  ⟨4135292,4381076⟩,
  ⟨4135155,4380945⟩,
  ⟨4135017,4380815⟩,
  ⟨4134880,4380685⟩,
  ⟨4134743,4380554⟩,
  ⟨4134605,4380424⟩,
  ⟨4134468,4380294⟩,
  ⟨4134331,4380163⟩,
  ⟨4134194,4380033⟩,
  ⟨4134057,4379903⟩,
  ⟨4133919,4379773⟩,
  ⟨4133782,4379643⟩,
  ⟨4133645,4379513⟩,
  ⟨4133508,4379383⟩,
  ⟨4133371,4379253⟩,
  ⟨4133234,4379123⟩,
  ⟨4133098,4378993⟩,
  ⟨4132961,4378863⟩,
  ⟨4132824,4378733⟩,
  ⟨4132687,4378603⟩
]

theorem screenA322300Block03328_03360 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03328 screenA322300Boundary03360 screenA322300Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3328 screenA322300Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03360_03392 : List CellEndpoint := [
  ⟨4132550,4378474⟩,
  ⟨4132414,4378344⟩,
  ⟨4132277,4378214⟩,
  ⟨4132140,4378085⟩,
  ⟨4132004,4377955⟩,
  ⟨4131867,4377825⟩,
  ⟨4131731,4377696⟩,
  ⟨4131594,4377566⟩,
  ⟨4131458,4377437⟩,
  ⟨4131321,4377307⟩,
  ⟨4131185,4377178⟩,
  ⟨4131049,4377049⟩,
  ⟨4130912,4376919⟩,
  ⟨4130776,4376790⟩,
  ⟨4130640,4376661⟩,
  ⟨4130504,4376531⟩,
  ⟨4130367,4376402⟩,
  ⟨4130231,4376273⟩,
  ⟨4130095,4376144⟩,
  ⟨4129959,4376015⟩,
  ⟨4129823,4375886⟩,
  ⟨4129687,4375757⟩,
  ⟨4129551,4375628⟩,
  ⟨4129415,4375499⟩,
  ⟨4129279,4375370⟩,
  ⟨4129143,4375241⟩,
  ⟨4129008,4375112⟩,
  ⟨4128872,4374983⟩,
  ⟨4128736,4374854⟩,
  ⟨4128600,4374726⟩,
  ⟨4128465,4374597⟩,
  ⟨4128329,4374468⟩
]

theorem screenA322300Block03360_03392 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03360 screenA322300Boundary03392 screenA322300Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3360 screenA322300Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03392_03424 : List CellEndpoint := [
  ⟨4128194,4374340⟩,
  ⟨4128058,4374211⟩,
  ⟨4127923,4374082⟩,
  ⟨4127787,4373954⟩,
  ⟨4127652,4373825⟩,
  ⟨4127516,4373697⟩,
  ⟨4127381,4373568⟩,
  ⟨4127246,4373440⟩,
  ⟨4127110,4373312⟩,
  ⟨4126975,4373183⟩,
  ⟨4126840,4373055⟩,
  ⟨4126705,4372927⟩,
  ⟨4126569,4372798⟩,
  ⟨4126434,4372670⟩,
  ⟨4126299,4372542⟩,
  ⟨4126164,4372414⟩,
  ⟨4126029,4372286⟩,
  ⟨4125894,4372158⟩,
  ⟨4125759,4372030⟩,
  ⟨4125624,4371902⟩,
  ⟨4125489,4371774⟩,
  ⟨4125355,4371646⟩,
  ⟨4125220,4371518⟩,
  ⟨4125085,4371390⟩,
  ⟨4124950,4371262⟩,
  ⟨4124816,4371134⟩,
  ⟨4124681,4371007⟩,
  ⟨4124546,4370879⟩,
  ⟨4124412,4370751⟩,
  ⟨4124277,4370624⟩,
  ⟨4124143,4370496⟩,
  ⟨4124008,4370368⟩
]

theorem screenA322300Block03392_03424 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03392 screenA322300Boundary03424 screenA322300Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3392 screenA322300Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03424_03456 : List CellEndpoint := [
  ⟨4123874,4370241⟩,
  ⟨4123739,4370113⟩,
  ⟨4123605,4369986⟩,
  ⟨4123471,4369858⟩,
  ⟨4123336,4369731⟩,
  ⟨4123202,4369603⟩,
  ⟨4123068,4369476⟩,
  ⟨4122934,4369349⟩,
  ⟨4122799,4369222⟩,
  ⟨4122665,4369094⟩,
  ⟨4122531,4368967⟩,
  ⟨4122397,4368840⟩,
  ⟨4122263,4368713⟩,
  ⟨4122129,4368586⟩,
  ⟨4121995,4368458⟩,
  ⟨4121861,4368331⟩,
  ⟨4121727,4368204⟩,
  ⟨4121593,4368077⟩,
  ⟨4121460,4367950⟩,
  ⟨4121326,4367824⟩,
  ⟨4121192,4367697⟩,
  ⟨4121058,4367570⟩,
  ⟨4120925,4367443⟩,
  ⟨4120791,4367316⟩,
  ⟨4120657,4367189⟩,
  ⟨4120524,4367063⟩,
  ⟨4120390,4366936⟩,
  ⟨4120257,4366809⟩,
  ⟨4120123,4366683⟩,
  ⟨4119990,4366556⟩,
  ⟨4119857,4366430⟩,
  ⟨4119723,4366303⟩
]

theorem screenA322300Block03424_03456 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03424 screenA322300Boundary03456 screenA322300Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3424 screenA322300Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03456_03488 : List CellEndpoint := [
  ⟨4119590,4366177⟩,
  ⟨4119457,4366050⟩,
  ⟨4119323,4365924⟩,
  ⟨4119190,4365797⟩,
  ⟨4119057,4365671⟩,
  ⟨4118924,4365545⟩,
  ⟨4118791,4365418⟩,
  ⟨4118657,4365292⟩,
  ⟨4118524,4365166⟩,
  ⟨4118391,4365040⟩,
  ⟨4118258,4364914⟩,
  ⟨4118125,4364787⟩,
  ⟨4117993,4364661⟩,
  ⟨4117860,4364535⟩,
  ⟨4117727,4364409⟩,
  ⟨4117594,4364283⟩,
  ⟨4117461,4364157⟩,
  ⟨4117329,4364031⟩,
  ⟨4117196,4363906⟩,
  ⟨4117063,4363780⟩,
  ⟨4116930,4363654⟩,
  ⟨4116798,4363528⟩,
  ⟨4116665,4363402⟩,
  ⟨4116533,4363277⟩,
  ⟨4116400,4363151⟩,
  ⟨4116268,4363025⟩,
  ⟨4116135,4362900⟩,
  ⟨4116003,4362774⟩,
  ⟨4115871,4362648⟩,
  ⟨4115738,4362523⟩,
  ⟨4115606,4362397⟩,
  ⟨4115474,4362272⟩
]

theorem screenA322300Block03456_03488 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03456 screenA322300Boundary03488 screenA322300Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3456 screenA322300Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03488_03520 : List CellEndpoint := [
  ⟨4115341,4362147⟩,
  ⟨4115209,4362021⟩,
  ⟨4115077,4361896⟩,
  ⟨4114945,4361770⟩,
  ⟨4114813,4361645⟩,
  ⟨4114681,4361520⟩,
  ⟨4114549,4361395⟩,
  ⟨4114417,4361269⟩,
  ⟨4114285,4361144⟩,
  ⟨4114153,4361019⟩,
  ⟨4114021,4360894⟩,
  ⟨4113889,4360769⟩,
  ⟨4113757,4360644⟩,
  ⟨4113626,4360519⟩,
  ⟨4113494,4360394⟩,
  ⟨4113362,4360269⟩,
  ⟨4113230,4360144⟩,
  ⟨4113099,4360019⟩,
  ⟨4112967,4359894⟩,
  ⟨4112836,4359769⟩,
  ⟨4112704,4359645⟩,
  ⟨4112572,4359520⟩,
  ⟨4112441,4359395⟩,
  ⟨4112310,4359271⟩,
  ⟨4112178,4359146⟩,
  ⟨4112047,4359021⟩,
  ⟨4111915,4358897⟩,
  ⟨4111784,4358772⟩,
  ⟨4111653,4358648⟩,
  ⟨4111522,4358523⟩,
  ⟨4111390,4358399⟩,
  ⟨4111259,4358274⟩
]

theorem screenA322300Block03488_03520 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03488 screenA322300Boundary03520 screenA322300Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3488 screenA322300Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03520_03552 : List CellEndpoint := [
  ⟨4111128,4358150⟩,
  ⟨4110997,4358025⟩,
  ⟨4110866,4357901⟩,
  ⟨4110735,4357777⟩,
  ⟨4110604,4357653⟩,
  ⟨4110473,4357528⟩,
  ⟨4110342,4357404⟩,
  ⟨4110211,4357280⟩,
  ⟨4110080,4357156⟩,
  ⟨4109949,4357032⟩,
  ⟨4109818,4356908⟩,
  ⟨4109688,4356784⟩,
  ⟨4109557,4356660⟩,
  ⟨4109426,4356536⟩,
  ⟨4109295,4356412⟩,
  ⟨4109165,4356288⟩,
  ⟨4109034,4356164⟩,
  ⟨4108904,4356040⟩,
  ⟨4108773,4355916⟩,
  ⟨4108642,4355792⟩,
  ⟨4108512,4355669⟩,
  ⟨4108382,4355545⟩,
  ⟨4108251,4355421⟩,
  ⟨4108121,4355298⟩,
  ⟨4107990,4355174⟩,
  ⟨4107860,4355050⟩,
  ⟨4107730,4354927⟩,
  ⟨4107600,4354803⟩,
  ⟨4107469,4354680⟩,
  ⟨4107339,4354556⟩,
  ⟨4107209,4354433⟩,
  ⟨4107079,4354309⟩
]

theorem screenA322300Block03520_03552 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03520 screenA322300Boundary03552 screenA322300Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3520 screenA322300Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03552_03584 : List CellEndpoint := [
  ⟨4106949,4354186⟩,
  ⟨4106819,4354063⟩,
  ⟨4106689,4353939⟩,
  ⟨4106559,4353816⟩,
  ⟨4106429,4353693⟩,
  ⟨4106299,4353570⟩,
  ⟨4106169,4353446⟩,
  ⟨4106039,4353323⟩,
  ⟨4105909,4353200⟩,
  ⟨4105779,4353077⟩,
  ⟨4105650,4352954⟩,
  ⟨4105520,4352831⟩,
  ⟨4105390,4352708⟩,
  ⟨4105261,4352585⟩,
  ⟨4105131,4352462⟩,
  ⟨4105001,4352339⟩,
  ⟨4104872,4352216⟩,
  ⟨4104742,4352093⟩,
  ⟨4104613,4351971⟩,
  ⟨4104483,4351848⟩,
  ⟨4104354,4351725⟩,
  ⟨4104224,4351602⟩,
  ⟨4104095,4351480⟩,
  ⟨4103966,4351357⟩,
  ⟨4103836,4351234⟩,
  ⟨4103707,4351112⟩,
  ⟨4103578,4350989⟩,
  ⟨4103449,4350867⟩,
  ⟨4103320,4350744⟩,
  ⟨4103190,4350622⟩,
  ⟨4103061,4350499⟩,
  ⟨4102932,4350377⟩
]

theorem screenA322300Block03552_03584 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03552 screenA322300Boundary03584 screenA322300Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 3552 screenA322300Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows03072_03136 : List CellEndpoint := screenA322300Rows03072_03104++screenA322300Rows03104_03136
theorem screenA322300Block03072_03136 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03072 screenA322300Boundary03136 screenA322300Rows03072_03136 :=
  screenA322300Block03072_03104.append screenA322300Block03104_03136

def screenA322300Rows03136_03200 : List CellEndpoint := screenA322300Rows03136_03168++screenA322300Rows03168_03200
theorem screenA322300Block03136_03200 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03136 screenA322300Boundary03200 screenA322300Rows03136_03200 :=
  screenA322300Block03136_03168.append screenA322300Block03168_03200

def screenA322300Rows03072_03200 : List CellEndpoint := screenA322300Rows03072_03136++screenA322300Rows03136_03200
theorem screenA322300Block03072_03200 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03072 screenA322300Boundary03200 screenA322300Rows03072_03200 :=
  screenA322300Block03072_03136.append screenA322300Block03136_03200

def screenA322300Rows03200_03264 : List CellEndpoint := screenA322300Rows03200_03232++screenA322300Rows03232_03264
theorem screenA322300Block03200_03264 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03200 screenA322300Boundary03264 screenA322300Rows03200_03264 :=
  screenA322300Block03200_03232.append screenA322300Block03232_03264

def screenA322300Rows03264_03328 : List CellEndpoint := screenA322300Rows03264_03296++screenA322300Rows03296_03328
theorem screenA322300Block03264_03328 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03264 screenA322300Boundary03328 screenA322300Rows03264_03328 :=
  screenA322300Block03264_03296.append screenA322300Block03296_03328

def screenA322300Rows03200_03328 : List CellEndpoint := screenA322300Rows03200_03264++screenA322300Rows03264_03328
theorem screenA322300Block03200_03328 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03200 screenA322300Boundary03328 screenA322300Rows03200_03328 :=
  screenA322300Block03200_03264.append screenA322300Block03264_03328

def screenA322300Rows03072_03328 : List CellEndpoint := screenA322300Rows03072_03200++screenA322300Rows03200_03328
theorem screenA322300Block03072_03328 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03072 screenA322300Boundary03328 screenA322300Rows03072_03328 :=
  screenA322300Block03072_03200.append screenA322300Block03200_03328

def screenA322300Rows03328_03392 : List CellEndpoint := screenA322300Rows03328_03360++screenA322300Rows03360_03392
theorem screenA322300Block03328_03392 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03328 screenA322300Boundary03392 screenA322300Rows03328_03392 :=
  screenA322300Block03328_03360.append screenA322300Block03360_03392

def screenA322300Rows03392_03456 : List CellEndpoint := screenA322300Rows03392_03424++screenA322300Rows03424_03456
theorem screenA322300Block03392_03456 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03392 screenA322300Boundary03456 screenA322300Rows03392_03456 :=
  screenA322300Block03392_03424.append screenA322300Block03424_03456

def screenA322300Rows03328_03456 : List CellEndpoint := screenA322300Rows03328_03392++screenA322300Rows03392_03456
theorem screenA322300Block03328_03456 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03328 screenA322300Boundary03456 screenA322300Rows03328_03456 :=
  screenA322300Block03328_03392.append screenA322300Block03392_03456

def screenA322300Rows03456_03520 : List CellEndpoint := screenA322300Rows03456_03488++screenA322300Rows03488_03520
theorem screenA322300Block03456_03520 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03456 screenA322300Boundary03520 screenA322300Rows03456_03520 :=
  screenA322300Block03456_03488.append screenA322300Block03488_03520

def screenA322300Rows03520_03584 : List CellEndpoint := screenA322300Rows03520_03552++screenA322300Rows03552_03584
theorem screenA322300Block03520_03584 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03520 screenA322300Boundary03584 screenA322300Rows03520_03584 :=
  screenA322300Block03520_03552.append screenA322300Block03552_03584

def screenA322300Rows03456_03584 : List CellEndpoint := screenA322300Rows03456_03520++screenA322300Rows03520_03584
theorem screenA322300Block03456_03584 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03456 screenA322300Boundary03584 screenA322300Rows03456_03584 :=
  screenA322300Block03456_03520.append screenA322300Block03520_03584

def screenA322300Rows03328_03584 : List CellEndpoint := screenA322300Rows03328_03456++screenA322300Rows03456_03584
theorem screenA322300Block03328_03584 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03328 screenA322300Boundary03584 screenA322300Rows03328_03584 :=
  screenA322300Block03328_03456.append screenA322300Block03456_03584

def screenA322300Rows03072_03584 : List CellEndpoint := screenA322300Rows03072_03328++screenA322300Rows03328_03584
theorem screenA322300Block03072_03584 : GridCertificateBlock screenA322300Parameters screenA322300Boundary03072 screenA322300Boundary03584 screenA322300Rows03072_03584 :=
  screenA322300Block03072_03328.append screenA322300Block03328_03584

end V8.RealModel.ScreenGrid
