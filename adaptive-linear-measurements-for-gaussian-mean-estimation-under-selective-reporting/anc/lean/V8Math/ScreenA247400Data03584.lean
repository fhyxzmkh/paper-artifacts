import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows03584_03616 : List CellEndpoint := [
  ⟨4037909,4288774⟩,
  ⟨4037778,4288650⟩,
  ⟨4037647,4288526⟩,
  ⟨4037516,4288402⟩,
  ⟨4037385,4288278⟩,
  ⟨4037255,4288154⟩,
  ⟨4037124,4288031⟩,
  ⟨4036993,4287907⟩,
  ⟨4036863,4287783⟩,
  ⟨4036732,4287659⟩,
  ⟨4036601,4287536⟩,
  ⟨4036471,4287412⟩,
  ⟨4036340,4287288⟩,
  ⟨4036210,4287165⟩,
  ⟨4036079,4287041⟩,
  ⟨4035949,4286918⟩,
  ⟨4035818,4286794⟩,
  ⟨4035688,4286671⟩,
  ⟨4035558,4286548⟩,
  ⟨4035427,4286424⟩,
  ⟨4035297,4286301⟩,
  ⟨4035167,4286177⟩,
  ⟨4035037,4286054⟩,
  ⟨4034907,4285931⟩,
  ⟨4034776,4285808⟩,
  ⟨4034646,4285684⟩,
  ⟨4034516,4285561⟩,
  ⟨4034386,4285438⟩,
  ⟨4034256,4285315⟩,
  ⟨4034126,4285192⟩,
  ⟨4033996,4285069⟩,
  ⟨4033866,4284946⟩
]

theorem screenA247400Block03584_03616 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03584 screenA247400Boundary03616 screenA247400Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3584 screenA247400Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03616_03648 : List CellEndpoint := [
  ⟨4033736,4284823⟩,
  ⟨4033607,4284700⟩,
  ⟨4033477,4284577⟩,
  ⟨4033347,4284454⟩,
  ⟨4033217,4284331⟩,
  ⟨4033088,4284208⟩,
  ⟨4032958,4284086⟩,
  ⟨4032828,4283963⟩,
  ⟨4032699,4283840⟩,
  ⟨4032569,4283717⟩,
  ⟨4032439,4283595⟩,
  ⟨4032310,4283472⟩,
  ⟨4032180,4283349⟩,
  ⟨4032051,4283227⟩,
  ⟨4031921,4283104⟩,
  ⟨4031792,4282982⟩,
  ⟨4031663,4282859⟩,
  ⟨4031533,4282737⟩,
  ⟨4031404,4282614⟩,
  ⟨4031275,4282492⟩,
  ⟨4031145,4282370⟩,
  ⟨4031016,4282247⟩,
  ⟨4030887,4282125⟩,
  ⟨4030758,4282003⟩,
  ⟨4030629,4281880⟩,
  ⟨4030500,4281758⟩,
  ⟨4030371,4281636⟩,
  ⟨4030242,4281514⟩,
  ⟨4030113,4281392⟩,
  ⟨4029984,4281270⟩,
  ⟨4029855,4281148⟩,
  ⟨4029726,4281026⟩
]

theorem screenA247400Block03616_03648 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03616 screenA247400Boundary03648 screenA247400Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3616 screenA247400Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03648_03680 : List CellEndpoint := [
  ⟨4029597,4280904⟩,
  ⟨4029468,4280782⟩,
  ⟨4029339,4280660⟩,
  ⟨4029211,4280538⟩,
  ⟨4029082,4280416⟩,
  ⟨4028953,4280294⟩,
  ⟨4028824,4280172⟩,
  ⟨4028696,4280050⟩,
  ⟨4028567,4279929⟩,
  ⟨4028439,4279807⟩,
  ⟨4028310,4279685⟩,
  ⟨4028182,4279563⟩,
  ⟨4028053,4279442⟩,
  ⟨4027925,4279320⟩,
  ⟨4027796,4279199⟩,
  ⟨4027668,4279077⟩,
  ⟨4027539,4278956⟩,
  ⟨4027411,4278834⟩,
  ⟨4027283,4278713⟩,
  ⟨4027155,4278591⟩,
  ⟨4027026,4278470⟩,
  ⟨4026898,4278348⟩,
  ⟨4026770,4278227⟩,
  ⟨4026642,4278106⟩,
  ⟨4026514,4277984⟩,
  ⟨4026386,4277863⟩,
  ⟨4026258,4277742⟩,
  ⟨4026130,4277621⟩,
  ⟨4026002,4277500⟩,
  ⟨4025874,4277378⟩,
  ⟨4025746,4277257⟩,
  ⟨4025618,4277136⟩
]

theorem screenA247400Block03648_03680 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03648 screenA247400Boundary03680 screenA247400Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3648 screenA247400Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03680_03712 : List CellEndpoint := [
  ⟨4025490,4277015⟩,
  ⟨4025362,4276894⟩,
  ⟨4025234,4276773⟩,
  ⟨4025107,4276652⟩,
  ⟨4024979,4276531⟩,
  ⟨4024851,4276410⟩,
  ⟨4024723,4276290⟩,
  ⟨4024596,4276169⟩,
  ⟨4024468,4276048⟩,
  ⟨4024341,4275927⟩,
  ⟨4024213,4275806⟩,
  ⟨4024085,4275686⟩,
  ⟨4023958,4275565⟩,
  ⟨4023831,4275444⟩,
  ⟨4023703,4275324⟩,
  ⟨4023576,4275203⟩,
  ⟨4023448,4275082⟩,
  ⟨4023321,4274962⟩,
  ⟨4023194,4274841⟩,
  ⟨4023066,4274721⟩,
  ⟨4022939,4274600⟩,
  ⟨4022812,4274480⟩,
  ⟨4022685,4274360⟩,
  ⟨4022558,4274239⟩,
  ⟨4022430,4274119⟩,
  ⟨4022303,4273999⟩,
  ⟨4022176,4273878⟩,
  ⟨4022049,4273758⟩,
  ⟨4021922,4273638⟩,
  ⟨4021795,4273518⟩,
  ⟨4021668,4273398⟩,
  ⟨4021541,4273277⟩
]

theorem screenA247400Block03680_03712 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03680 screenA247400Boundary03712 screenA247400Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3680 screenA247400Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03712_03744 : List CellEndpoint := [
  ⟨4021415,4273157⟩,
  ⟨4021288,4273037⟩,
  ⟨4021161,4272917⟩,
  ⟨4021034,4272797⟩,
  ⟨4020907,4272677⟩,
  ⟨4020781,4272557⟩,
  ⟨4020654,4272437⟩,
  ⟨4020527,4272317⟩,
  ⟨4020401,4272198⟩,
  ⟨4020274,4272078⟩,
  ⟨4020148,4271958⟩,
  ⟨4020021,4271838⟩,
  ⟨4019894,4271718⟩,
  ⟨4019768,4271599⟩,
  ⟨4019642,4271479⟩,
  ⟨4019515,4271359⟩,
  ⟨4019389,4271240⟩,
  ⟨4019262,4271120⟩,
  ⟨4019136,4271000⟩,
  ⟨4019010,4270881⟩,
  ⟨4018883,4270761⟩,
  ⟨4018757,4270642⟩,
  ⟨4018631,4270522⟩,
  ⟨4018505,4270403⟩,
  ⟨4018379,4270284⟩,
  ⟨4018253,4270164⟩,
  ⟨4018126,4270045⟩,
  ⟨4018000,4269926⟩,
  ⟨4017874,4269806⟩,
  ⟨4017748,4269687⟩,
  ⟨4017622,4269568⟩,
  ⟨4017497,4269449⟩
]

theorem screenA247400Block03712_03744 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03712 screenA247400Boundary03744 screenA247400Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3712 screenA247400Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03744_03776 : List CellEndpoint := [
  ⟨4017371,4269329⟩,
  ⟨4017245,4269210⟩,
  ⟨4017119,4269091⟩,
  ⟨4016993,4268972⟩,
  ⟨4016867,4268853⟩,
  ⟨4016742,4268734⟩,
  ⟨4016616,4268615⟩,
  ⟨4016490,4268496⟩,
  ⟨4016364,4268377⟩,
  ⟨4016239,4268258⟩,
  ⟨4016113,4268139⟩,
  ⟨4015988,4268020⟩,
  ⟨4015862,4267902⟩,
  ⟨4015737,4267783⟩,
  ⟨4015611,4267664⟩,
  ⟨4015486,4267545⟩,
  ⟨4015360,4267426⟩,
  ⟨4015235,4267308⟩,
  ⟨4015109,4267189⟩,
  ⟨4014984,4267071⟩,
  ⟨4014859,4266952⟩,
  ⟨4014733,4266833⟩,
  ⟨4014608,4266715⟩,
  ⟨4014483,4266596⟩,
  ⟨4014358,4266478⟩,
  ⟨4014233,4266359⟩,
  ⟨4014108,4266241⟩,
  ⟨4013982,4266123⟩,
  ⟨4013857,4266004⟩,
  ⟨4013732,4265886⟩,
  ⟨4013607,4265767⟩,
  ⟨4013482,4265649⟩
]

theorem screenA247400Block03744_03776 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03744 screenA247400Boundary03776 screenA247400Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3744 screenA247400Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03776_03808 : List CellEndpoint := [
  ⟨4013357,4265531⟩,
  ⟨4013232,4265413⟩,
  ⟨4013108,4265295⟩,
  ⟨4012983,4265176⟩,
  ⟨4012858,4265058⟩,
  ⟨4012733,4264940⟩,
  ⟨4012608,4264822⟩,
  ⟨4012484,4264704⟩,
  ⟨4012359,4264586⟩,
  ⟨4012234,4264468⟩,
  ⟨4012109,4264350⟩,
  ⟨4011985,4264232⟩,
  ⟨4011860,4264114⟩,
  ⟨4011736,4263996⟩,
  ⟨4011611,4263878⟩,
  ⟨4011487,4263760⟩,
  ⟨4011362,4263643⟩,
  ⟨4011238,4263525⟩,
  ⟨4011113,4263407⟩,
  ⟨4010989,4263289⟩,
  ⟨4010864,4263172⟩,
  ⟨4010740,4263054⟩,
  ⟨4010616,4262936⟩,
  ⟨4010492,4262819⟩,
  ⟨4010367,4262701⟩,
  ⟨4010243,4262584⟩,
  ⟨4010119,4262466⟩,
  ⟨4009995,4262349⟩,
  ⟨4009871,4262231⟩,
  ⟨4009747,4262114⟩,
  ⟨4009622,4261996⟩,
  ⟨4009498,4261879⟩
]

theorem screenA247400Block03776_03808 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03776 screenA247400Boundary03808 screenA247400Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3776 screenA247400Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03808_03840 : List CellEndpoint := [
  ⟨4009374,4261762⟩,
  ⟨4009250,4261644⟩,
  ⟨4009126,4261527⟩,
  ⟨4009003,4261410⟩,
  ⟨4008879,4261292⟩,
  ⟨4008755,4261175⟩,
  ⟨4008631,4261058⟩,
  ⟨4008507,4260941⟩,
  ⟨4008383,4260824⟩,
  ⟨4008260,4260707⟩,
  ⟨4008136,4260589⟩,
  ⟨4008012,4260472⟩,
  ⟨4007888,4260355⟩,
  ⟨4007765,4260238⟩,
  ⟨4007641,4260121⟩,
  ⟨4007518,4260004⟩,
  ⟨4007394,4259888⟩,
  ⟨4007271,4259771⟩,
  ⟨4007147,4259654⟩,
  ⟨4007024,4259537⟩,
  ⟨4006900,4259420⟩,
  ⟨4006777,4259303⟩,
  ⟨4006653,4259187⟩,
  ⟨4006530,4259070⟩,
  ⟨4006407,4258953⟩,
  ⟨4006283,4258837⟩,
  ⟨4006160,4258720⟩,
  ⟨4006037,4258603⟩,
  ⟨4005914,4258487⟩,
  ⟨4005791,4258370⟩,
  ⟨4005667,4258254⟩,
  ⟨4005544,4258137⟩
]

theorem screenA247400Block03808_03840 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03808 screenA247400Boundary03840 screenA247400Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3808 screenA247400Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03840_03872 : List CellEndpoint := [
  ⟨4005421,4258021⟩,
  ⟨4005298,4257904⟩,
  ⟨4005175,4257788⟩,
  ⟨4005052,4257671⟩,
  ⟨4004929,4257555⟩,
  ⟨4004806,4257439⟩,
  ⟨4004683,4257322⟩,
  ⟨4004560,4257206⟩,
  ⟨4004437,4257090⟩,
  ⟨4004315,4256974⟩,
  ⟨4004192,4256857⟩,
  ⟨4004069,4256741⟩,
  ⟨4003946,4256625⟩,
  ⟨4003824,4256509⟩,
  ⟨4003701,4256393⟩,
  ⟨4003578,4256277⟩,
  ⟨4003456,4256161⟩,
  ⟨4003333,4256045⟩,
  ⟨4003210,4255929⟩,
  ⟨4003088,4255813⟩,
  ⟨4002965,4255697⟩,
  ⟨4002843,4255581⟩,
  ⟨4002720,4255465⟩,
  ⟨4002598,4255349⟩,
  ⟨4002476,4255233⟩,
  ⟨4002353,4255118⟩,
  ⟨4002231,4255002⟩,
  ⟨4002108,4254886⟩,
  ⟨4001986,4254770⟩,
  ⟨4001864,4254655⟩,
  ⟨4001742,4254539⟩,
  ⟨4001619,4254423⟩
]

theorem screenA247400Block03840_03872 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03840 screenA247400Boundary03872 screenA247400Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3840 screenA247400Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03872_03904 : List CellEndpoint := [
  ⟨4001497,4254308⟩,
  ⟨4001375,4254192⟩,
  ⟨4001253,4254077⟩,
  ⟨4001131,4253961⟩,
  ⟨4001009,4253846⟩,
  ⟨4000887,4253730⟩,
  ⟨4000765,4253615⟩,
  ⟨4000643,4253499⟩,
  ⟨4000521,4253384⟩,
  ⟨4000399,4253269⟩,
  ⟨4000277,4253153⟩,
  ⟨4000155,4253038⟩,
  ⟨4000033,4252923⟩,
  ⟨3999911,4252807⟩,
  ⟨3999790,4252692⟩,
  ⟨3999668,4252577⟩,
  ⟨3999546,4252462⟩,
  ⟨3999425,4252347⟩,
  ⟨3999303,4252232⟩,
  ⟨3999181,4252116⟩,
  ⟨3999060,4252001⟩,
  ⟨3998938,4251886⟩,
  ⟨3998816,4251771⟩,
  ⟨3998695,4251656⟩,
  ⟨3998573,4251541⟩,
  ⟨3998452,4251426⟩,
  ⟨3998330,4251312⟩,
  ⟨3998209,4251197⟩,
  ⟨3998088,4251082⟩,
  ⟨3997966,4250967⟩,
  ⟨3997845,4250852⟩,
  ⟨3997724,4250737⟩
]

theorem screenA247400Block03872_03904 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03872 screenA247400Boundary03904 screenA247400Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3872 screenA247400Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03904_03936 : List CellEndpoint := [
  ⟨3997602,4250623⟩,
  ⟨3997481,4250508⟩,
  ⟨3997360,4250393⟩,
  ⟨3997239,4250279⟩,
  ⟨3997117,4250164⟩,
  ⟨3996996,4250049⟩,
  ⟨3996875,4249935⟩,
  ⟨3996754,4249820⟩,
  ⟨3996633,4249706⟩,
  ⟨3996512,4249591⟩,
  ⟨3996391,4249477⟩,
  ⟨3996270,4249362⟩,
  ⟨3996149,4249248⟩,
  ⟨3996028,4249133⟩,
  ⟨3995907,4249019⟩,
  ⟨3995786,4248905⟩,
  ⟨3995665,4248790⟩,
  ⟨3995545,4248676⟩,
  ⟨3995424,4248562⟩,
  ⟨3995303,4248448⟩,
  ⟨3995182,4248333⟩,
  ⟨3995062,4248219⟩,
  ⟨3994941,4248105⟩,
  ⟨3994820,4247991⟩,
  ⟨3994700,4247877⟩,
  ⟨3994579,4247763⟩,
  ⟨3994458,4247649⟩,
  ⟨3994338,4247534⟩,
  ⟨3994217,4247420⟩,
  ⟨3994097,4247307⟩,
  ⟨3993976,4247193⟩,
  ⟨3993856,4247079⟩
]

theorem screenA247400Block03904_03936 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03904 screenA247400Boundary03936 screenA247400Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3904 screenA247400Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03936_03968 : List CellEndpoint := [
  ⟨3993736,4246965⟩,
  ⟨3993615,4246851⟩,
  ⟨3993495,4246737⟩,
  ⟨3993375,4246623⟩,
  ⟨3993254,4246509⟩,
  ⟨3993134,4246396⟩,
  ⟨3993014,4246282⟩,
  ⟨3992894,4246168⟩,
  ⟨3992773,4246054⟩,
  ⟨3992653,4245941⟩,
  ⟨3992533,4245827⟩,
  ⟨3992413,4245713⟩,
  ⟨3992293,4245600⟩,
  ⟨3992173,4245486⟩,
  ⟨3992053,4245373⟩,
  ⟨3991933,4245259⟩,
  ⟨3991813,4245146⟩,
  ⟨3991693,4245032⟩,
  ⟨3991573,4244919⟩,
  ⟨3991453,4244805⟩,
  ⟨3991333,4244692⟩,
  ⟨3991213,4244579⟩,
  ⟨3991094,4244465⟩,
  ⟨3990974,4244352⟩,
  ⟨3990854,4244239⟩,
  ⟨3990734,4244126⟩,
  ⟨3990615,4244012⟩,
  ⟨3990495,4243899⟩,
  ⟨3990375,4243786⟩,
  ⟨3990256,4243673⟩,
  ⟨3990136,4243560⟩,
  ⟨3990016,4243447⟩
]

theorem screenA247400Block03936_03968 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03936 screenA247400Boundary03968 screenA247400Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3936 screenA247400Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03968_04000 : List CellEndpoint := [
  ⟨3989897,4243334⟩,
  ⟨3989777,4243220⟩,
  ⟨3989658,4243107⟩,
  ⟨3989538,4242994⟩,
  ⟨3989419,4242881⟩,
  ⟨3989300,4242769⟩,
  ⟨3989180,4242656⟩,
  ⟨3989061,4242543⟩,
  ⟨3988942,4242430⟩,
  ⟨3988822,4242317⟩,
  ⟨3988703,4242204⟩,
  ⟨3988584,4242091⟩,
  ⟨3988465,4241979⟩,
  ⟨3988345,4241866⟩,
  ⟨3988226,4241753⟩,
  ⟨3988107,4241641⟩,
  ⟨3987988,4241528⟩,
  ⟨3987869,4241415⟩,
  ⟨3987750,4241303⟩,
  ⟨3987631,4241190⟩,
  ⟨3987512,4241077⟩,
  ⟨3987393,4240965⟩,
  ⟨3987274,4240852⟩,
  ⟨3987155,4240740⟩,
  ⟨3987036,4240627⟩,
  ⟨3986917,4240515⟩,
  ⟨3986798,4240403⟩,
  ⟨3986679,4240290⟩,
  ⟨3986561,4240178⟩,
  ⟨3986442,4240066⟩,
  ⟨3986323,4239953⟩,
  ⟨3986204,4239841⟩
]

theorem screenA247400Block03968_04000 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03968 screenA247400Boundary04000 screenA247400Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 3968 screenA247400Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04000_04032 : List CellEndpoint := [
  ⟨3986086,4239729⟩,
  ⟨3985967,4239616⟩,
  ⟨3985848,4239504⟩,
  ⟨3985730,4239392⟩,
  ⟨3985611,4239280⟩,
  ⟨3985493,4239168⟩,
  ⟨3985374,4239056⟩,
  ⟨3985256,4238944⟩,
  ⟨3985137,4238832⟩,
  ⟨3985019,4238720⟩,
  ⟨3984900,4238608⟩,
  ⟨3984782,4238496⟩,
  ⟨3984664,4238384⟩,
  ⟨3984545,4238272⟩,
  ⟨3984427,4238160⟩,
  ⟨3984309,4238048⟩,
  ⟨3984190,4237936⟩,
  ⟨3984072,4237824⟩,
  ⟨3983954,4237712⟩,
  ⟨3983836,4237601⟩,
  ⟨3983718,4237489⟩,
  ⟨3983599,4237377⟩,
  ⟨3983481,4237266⟩,
  ⟨3983363,4237154⟩,
  ⟨3983245,4237042⟩,
  ⟨3983127,4236931⟩,
  ⟨3983009,4236819⟩,
  ⟨3982891,4236707⟩,
  ⟨3982773,4236596⟩,
  ⟨3982655,4236484⟩,
  ⟨3982537,4236373⟩,
  ⟨3982420,4236261⟩
]

theorem screenA247400Block04000_04032 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04000 screenA247400Boundary04032 screenA247400Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4000 screenA247400Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04032_04064 : List CellEndpoint := [
  ⟨3982302,4236150⟩,
  ⟨3982184,4236038⟩,
  ⟨3982066,4235927⟩,
  ⟨3981948,4235816⟩,
  ⟨3981831,4235704⟩,
  ⟨3981713,4235593⟩,
  ⟨3981595,4235482⟩,
  ⟨3981477,4235370⟩,
  ⟨3981360,4235259⟩,
  ⟨3981242,4235148⟩,
  ⟨3981125,4235037⟩,
  ⟨3981007,4234926⟩,
  ⟨3980890,4234814⟩,
  ⟨3980772,4234703⟩,
  ⟨3980655,4234592⟩,
  ⟨3980537,4234481⟩,
  ⟨3980420,4234370⟩,
  ⟨3980302,4234259⟩,
  ⟨3980185,4234148⟩,
  ⟨3980068,4234037⟩,
  ⟨3979950,4233926⟩,
  ⟨3979833,4233815⟩,
  ⟨3979716,4233704⟩,
  ⟨3979598,4233593⟩,
  ⟨3979481,4233483⟩,
  ⟨3979364,4233372⟩,
  ⟨3979247,4233261⟩,
  ⟨3979130,4233150⟩,
  ⟨3979013,4233039⟩,
  ⟨3978895,4232929⟩,
  ⟨3978778,4232818⟩,
  ⟨3978661,4232707⟩
]

theorem screenA247400Block04032_04064 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04032 screenA247400Boundary04064 screenA247400Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4032 screenA247400Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows04064_04096 : List CellEndpoint := [
  ⟨3978544,4232597⟩,
  ⟨3978427,4232486⟩,
  ⟨3978310,4232375⟩,
  ⟨3978193,4232265⟩,
  ⟨3978076,4232154⟩,
  ⟨3977960,4232044⟩,
  ⟨3977843,4231933⟩,
  ⟨3977726,4231823⟩,
  ⟨3977609,4231712⟩,
  ⟨3977492,4231602⟩,
  ⟨3977376,4231491⟩,
  ⟨3977259,4231381⟩,
  ⟨3977142,4231271⟩,
  ⟨3977025,4231160⟩,
  ⟨3976909,4231050⟩,
  ⟨3976792,4230940⟩,
  ⟨3976675,4230829⟩,
  ⟨3976559,4230719⟩,
  ⟨3976442,4230609⟩,
  ⟨3976326,4230499⟩,
  ⟨3976209,4230389⟩,
  ⟨3976093,4230278⟩,
  ⟨3975976,4230168⟩,
  ⟨3975860,4230058⟩,
  ⟨3975744,4229948⟩,
  ⟨3975627,4229838⟩,
  ⟨3975511,4229728⟩,
  ⟨3975394,4229618⟩,
  ⟨3975278,4229508⟩,
  ⟨3975162,4229398⟩,
  ⟨3975046,4229288⟩,
  ⟨3974929,4229178⟩
]

theorem screenA247400Block04064_04096 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04064 screenA247400Boundary04096 screenA247400Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 4064 screenA247400Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows03584_03648 : List CellEndpoint := screenA247400Rows03584_03616++screenA247400Rows03616_03648
theorem screenA247400Block03584_03648 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03584 screenA247400Boundary03648 screenA247400Rows03584_03648 :=
  screenA247400Block03584_03616.append screenA247400Block03616_03648

def screenA247400Rows03648_03712 : List CellEndpoint := screenA247400Rows03648_03680++screenA247400Rows03680_03712
theorem screenA247400Block03648_03712 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03648 screenA247400Boundary03712 screenA247400Rows03648_03712 :=
  screenA247400Block03648_03680.append screenA247400Block03680_03712

def screenA247400Rows03584_03712 : List CellEndpoint := screenA247400Rows03584_03648++screenA247400Rows03648_03712
theorem screenA247400Block03584_03712 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03584 screenA247400Boundary03712 screenA247400Rows03584_03712 :=
  screenA247400Block03584_03648.append screenA247400Block03648_03712

def screenA247400Rows03712_03776 : List CellEndpoint := screenA247400Rows03712_03744++screenA247400Rows03744_03776
theorem screenA247400Block03712_03776 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03712 screenA247400Boundary03776 screenA247400Rows03712_03776 :=
  screenA247400Block03712_03744.append screenA247400Block03744_03776

def screenA247400Rows03776_03840 : List CellEndpoint := screenA247400Rows03776_03808++screenA247400Rows03808_03840
theorem screenA247400Block03776_03840 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03776 screenA247400Boundary03840 screenA247400Rows03776_03840 :=
  screenA247400Block03776_03808.append screenA247400Block03808_03840

def screenA247400Rows03712_03840 : List CellEndpoint := screenA247400Rows03712_03776++screenA247400Rows03776_03840
theorem screenA247400Block03712_03840 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03712 screenA247400Boundary03840 screenA247400Rows03712_03840 :=
  screenA247400Block03712_03776.append screenA247400Block03776_03840

def screenA247400Rows03584_03840 : List CellEndpoint := screenA247400Rows03584_03712++screenA247400Rows03712_03840
theorem screenA247400Block03584_03840 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03584 screenA247400Boundary03840 screenA247400Rows03584_03840 :=
  screenA247400Block03584_03712.append screenA247400Block03712_03840

def screenA247400Rows03840_03904 : List CellEndpoint := screenA247400Rows03840_03872++screenA247400Rows03872_03904
theorem screenA247400Block03840_03904 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03840 screenA247400Boundary03904 screenA247400Rows03840_03904 :=
  screenA247400Block03840_03872.append screenA247400Block03872_03904

def screenA247400Rows03904_03968 : List CellEndpoint := screenA247400Rows03904_03936++screenA247400Rows03936_03968
theorem screenA247400Block03904_03968 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03904 screenA247400Boundary03968 screenA247400Rows03904_03968 :=
  screenA247400Block03904_03936.append screenA247400Block03936_03968

def screenA247400Rows03840_03968 : List CellEndpoint := screenA247400Rows03840_03904++screenA247400Rows03904_03968
theorem screenA247400Block03840_03968 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03840 screenA247400Boundary03968 screenA247400Rows03840_03968 :=
  screenA247400Block03840_03904.append screenA247400Block03904_03968

def screenA247400Rows03968_04032 : List CellEndpoint := screenA247400Rows03968_04000++screenA247400Rows04000_04032
theorem screenA247400Block03968_04032 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03968 screenA247400Boundary04032 screenA247400Rows03968_04032 :=
  screenA247400Block03968_04000.append screenA247400Block04000_04032

def screenA247400Rows04032_04096 : List CellEndpoint := screenA247400Rows04032_04064++screenA247400Rows04064_04096
theorem screenA247400Block04032_04096 : GridCertificateBlock screenA247400Parameters screenA247400Boundary04032 screenA247400Boundary04096 screenA247400Rows04032_04096 :=
  screenA247400Block04032_04064.append screenA247400Block04064_04096

def screenA247400Rows03968_04096 : List CellEndpoint := screenA247400Rows03968_04032++screenA247400Rows04032_04096
theorem screenA247400Block03968_04096 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03968 screenA247400Boundary04096 screenA247400Rows03968_04096 :=
  screenA247400Block03968_04032.append screenA247400Block04032_04096

def screenA247400Rows03840_04096 : List CellEndpoint := screenA247400Rows03840_03968++screenA247400Rows03968_04096
theorem screenA247400Block03840_04096 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03840 screenA247400Boundary04096 screenA247400Rows03840_04096 :=
  screenA247400Block03840_03968.append screenA247400Block03968_04096

def screenA247400Rows03584_04096 : List CellEndpoint := screenA247400Rows03584_03840++screenA247400Rows03840_04096
theorem screenA247400Block03584_04096 : GridCertificateBlock screenA247400Parameters screenA247400Boundary03584 screenA247400Boundary04096 screenA247400Rows03584_04096 :=
  screenA247400Block03584_03840.append screenA247400Block03840_04096

end V8.RealModel.ScreenGrid
