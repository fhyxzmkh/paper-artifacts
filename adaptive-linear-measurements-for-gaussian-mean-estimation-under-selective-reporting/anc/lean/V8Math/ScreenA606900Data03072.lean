import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows03072_03104 : List CellEndpoint := [
  ⟨4323063,4559571⟩,
  ⟨4322919,4559434⟩,
  ⟨4322776,4559297⟩,
  ⟨4322633,4559161⟩,
  ⟨4322489,4559024⟩,
  ⟨4322346,4558888⟩,
  ⟨4322203,4558751⟩,
  ⟨4322059,4558615⟩,
  ⟨4321916,4558478⟩,
  ⟨4321773,4558342⟩,
  ⟨4321630,4558206⟩,
  ⟨4321487,4558069⟩,
  ⟨4321344,4557933⟩,
  ⟨4321201,4557797⟩,
  ⟨4321058,4557661⟩,
  ⟨4320915,4557524⟩,
  ⟨4320772,4557388⟩,
  ⟨4320629,4557252⟩,
  ⟨4320486,4557116⟩,
  ⟨4320344,4556980⟩,
  ⟨4320201,4556844⟩,
  ⟨4320058,4556708⟩,
  ⟨4319916,4556573⟩,
  ⟨4319773,4556437⟩,
  ⟨4319630,4556301⟩,
  ⟨4319488,4556165⟩,
  ⟨4319345,4556030⟩,
  ⟨4319203,4555894⟩,
  ⟨4319061,4555758⟩,
  ⟨4318918,4555623⟩,
  ⟨4318776,4555487⟩,
  ⟨4318634,4555352⟩
]

theorem screenA606900Block03072_03104 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03072 screenA606900Boundary03104 screenA606900Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3072 screenA606900Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03104_03136 : List CellEndpoint := [
  ⟨4318492,4555216⟩,
  ⟨4318349,4555081⟩,
  ⟨4318207,4554945⟩,
  ⟨4318065,4554810⟩,
  ⟨4317923,4554675⟩,
  ⟨4317781,4554540⟩,
  ⟨4317639,4554404⟩,
  ⟨4317497,4554269⟩,
  ⟨4317355,4554134⟩,
  ⟨4317214,4553999⟩,
  ⟨4317072,4553864⟩,
  ⟨4316930,4553729⟩,
  ⟨4316788,4553594⟩,
  ⟨4316647,4553459⟩,
  ⟨4316505,4553324⟩,
  ⟨4316363,4553189⟩,
  ⟨4316222,4553054⟩,
  ⟨4316080,4552920⟩,
  ⟨4315939,4552785⟩,
  ⟨4315797,4552650⟩,
  ⟨4315656,4552515⟩,
  ⟨4315515,4552381⟩,
  ⟨4315373,4552246⟩,
  ⟨4315232,4552112⟩,
  ⟨4315091,4551977⟩,
  ⟨4314950,4551843⟩,
  ⟨4314809,4551708⟩,
  ⟨4314668,4551574⟩,
  ⟨4314526,4551440⟩,
  ⟨4314385,4551305⟩,
  ⟨4314245,4551171⟩,
  ⟨4314104,4551037⟩
]

theorem screenA606900Block03104_03136 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03104 screenA606900Boundary03136 screenA606900Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3104 screenA606900Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03136_03168 : List CellEndpoint := [
  ⟨4313963,4550903⟩,
  ⟨4313822,4550768⟩,
  ⟨4313681,4550634⟩,
  ⟨4313540,4550500⟩,
  ⟨4313400,4550366⟩,
  ⟨4313259,4550232⟩,
  ⟨4313118,4550098⟩,
  ⟨4312978,4549964⟩,
  ⟨4312837,4549830⟩,
  ⟨4312696,4549697⟩,
  ⟨4312556,4549563⟩,
  ⟨4312416,4549429⟩,
  ⟨4312275,4549295⟩,
  ⟨4312135,4549162⟩,
  ⟨4311994,4549028⟩,
  ⟨4311854,4548894⟩,
  ⟨4311714,4548761⟩,
  ⟨4311574,4548627⟩,
  ⟨4311434,4548494⟩,
  ⟨4311293,4548360⟩,
  ⟨4311153,4548227⟩,
  ⟨4311013,4548094⟩,
  ⟨4310873,4547960⟩,
  ⟨4310733,4547827⟩,
  ⟨4310593,4547694⟩,
  ⟨4310454,4547560⟩,
  ⟨4310314,4547427⟩,
  ⟨4310174,4547294⟩,
  ⟨4310034,4547161⟩,
  ⟨4309894,4547028⟩,
  ⟨4309755,4546895⟩,
  ⟨4309615,4546762⟩
]

theorem screenA606900Block03136_03168 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03136 screenA606900Boundary03168 screenA606900Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3136 screenA606900Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03168_03200 : List CellEndpoint := [
  ⟨4309475,4546629⟩,
  ⟨4309336,4546496⟩,
  ⟨4309196,4546363⟩,
  ⟨4309057,4546230⟩,
  ⟨4308917,4546098⟩,
  ⟨4308778,4545965⟩,
  ⟨4308639,4545832⟩,
  ⟨4308499,4545699⟩,
  ⟨4308360,4545567⟩,
  ⟨4308221,4545434⟩,
  ⟨4308082,4545302⟩,
  ⟨4307942,4545169⟩,
  ⟨4307803,4545037⟩,
  ⟨4307664,4544904⟩,
  ⟨4307525,4544772⟩,
  ⟨4307386,4544639⟩,
  ⟨4307247,4544507⟩,
  ⟨4307108,4544375⟩,
  ⟨4306969,4544242⟩,
  ⟨4306831,4544110⟩,
  ⟨4306692,4543978⟩,
  ⟨4306553,4543846⟩,
  ⟨4306414,4543714⟩,
  ⟨4306276,4543582⟩,
  ⟨4306137,4543450⟩,
  ⟨4305998,4543318⟩,
  ⟨4305860,4543186⟩,
  ⟨4305721,4543054⟩,
  ⟨4305583,4542922⟩,
  ⟨4305444,4542790⟩,
  ⟨4305306,4542658⟩,
  ⟨4305167,4542526⟩
]

theorem screenA606900Block03168_03200 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03168 screenA606900Boundary03200 screenA606900Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3168 screenA606900Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03200_03232 : List CellEndpoint := [
  ⟨4305029,4542395⟩,
  ⟨4304891,4542263⟩,
  ⟨4304753,4542131⟩,
  ⟨4304614,4542000⟩,
  ⟨4304476,4541868⟩,
  ⟨4304338,4541737⟩,
  ⟨4304200,4541605⟩,
  ⟨4304062,4541474⟩,
  ⟨4303924,4541342⟩,
  ⟨4303786,4541211⟩,
  ⟨4303648,4541079⟩,
  ⟨4303510,4540948⟩,
  ⟨4303372,4540817⟩,
  ⟨4303234,4540686⟩,
  ⟨4303097,4540554⟩,
  ⟨4302959,4540423⟩,
  ⟨4302821,4540292⟩,
  ⟨4302683,4540161⟩,
  ⟨4302546,4540030⟩,
  ⟨4302408,4539899⟩,
  ⟨4302271,4539768⟩,
  ⟨4302133,4539637⟩,
  ⟨4301996,4539506⟩,
  ⟨4301858,4539375⟩,
  ⟨4301721,4539244⟩,
  ⟨4301583,4539113⟩,
  ⟨4301446,4538983⟩,
  ⟨4301309,4538852⟩,
  ⟨4301172,4538721⟩,
  ⟨4301034,4538591⟩,
  ⟨4300897,4538460⟩,
  ⟨4300760,4538329⟩
]

theorem screenA606900Block03200_03232 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03200 screenA606900Boundary03232 screenA606900Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3200 screenA606900Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03232_03264 : List CellEndpoint := [
  ⟨4300623,4538199⟩,
  ⟨4300486,4538068⟩,
  ⟨4300349,4537938⟩,
  ⟨4300212,4537808⟩,
  ⟨4300075,4537677⟩,
  ⟨4299938,4537547⟩,
  ⟨4299801,4537416⟩,
  ⟨4299664,4537286⟩,
  ⟨4299528,4537156⟩,
  ⟨4299391,4537026⟩,
  ⟨4299254,4536896⟩,
  ⟨4299117,4536765⟩,
  ⟨4298981,4536635⟩,
  ⟨4298844,4536505⟩,
  ⟨4298708,4536375⟩,
  ⟨4298571,4536245⟩,
  ⟨4298435,4536115⟩,
  ⟨4298298,4535985⟩,
  ⟨4298162,4535855⟩,
  ⟨4298025,4535726⟩,
  ⟨4297889,4535596⟩,
  ⟨4297753,4535466⟩,
  ⟨4297617,4535336⟩,
  ⟨4297480,4535207⟩,
  ⟨4297344,4535077⟩,
  ⟨4297208,4534947⟩,
  ⟨4297072,4534818⟩,
  ⟨4296936,4534688⟩,
  ⟨4296800,4534559⟩,
  ⟨4296664,4534429⟩,
  ⟨4296528,4534300⟩,
  ⟨4296392,4534170⟩
]

theorem screenA606900Block03232_03264 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03232 screenA606900Boundary03264 screenA606900Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3232 screenA606900Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03264_03296 : List CellEndpoint := [
  ⟨4296256,4534041⟩,
  ⟨4296120,4533912⟩,
  ⟨4295984,4533782⟩,
  ⟨4295849,4533653⟩,
  ⟨4295713,4533524⟩,
  ⟨4295577,4533395⟩,
  ⟨4295442,4533266⟩,
  ⟨4295306,4533136⟩,
  ⟨4295170,4533007⟩,
  ⟨4295035,4532878⟩,
  ⟨4294899,4532749⟩,
  ⟨4294764,4532620⟩,
  ⟨4294628,4532491⟩,
  ⟨4294493,4532362⟩,
  ⟨4294358,4532234⟩,
  ⟨4294222,4532105⟩,
  ⟨4294087,4531976⟩,
  ⟨4293952,4531847⟩,
  ⟨4293817,4531719⟩,
  ⟨4293681,4531590⟩,
  ⟨4293546,4531461⟩,
  ⟨4293411,4531333⟩,
  ⟨4293276,4531204⟩,
  ⟨4293141,4531075⟩,
  ⟨4293006,4530947⟩,
  ⟨4292871,4530818⟩,
  ⟨4292736,4530690⟩,
  ⟨4292602,4530562⟩,
  ⟨4292467,4530433⟩,
  ⟨4292332,4530305⟩,
  ⟨4292197,4530177⟩,
  ⟨4292062,4530048⟩
]

theorem screenA606900Block03264_03296 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03264 screenA606900Boundary03296 screenA606900Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3264 screenA606900Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03296_03328 : List CellEndpoint := [
  ⟨4291928,4529920⟩,
  ⟨4291793,4529792⟩,
  ⟨4291658,4529664⟩,
  ⟨4291524,4529536⟩,
  ⟨4291389,4529408⟩,
  ⟨4291255,4529280⟩,
  ⟨4291120,4529152⟩,
  ⟨4290986,4529024⟩,
  ⟨4290852,4528896⟩,
  ⟨4290717,4528768⟩,
  ⟨4290583,4528640⟩,
  ⟨4290449,4528512⟩,
  ⟨4290314,4528384⟩,
  ⟨4290180,4528257⟩,
  ⟨4290046,4528129⟩,
  ⟨4289912,4528001⟩,
  ⟨4289778,4527873⟩,
  ⟨4289644,4527746⟩,
  ⟨4289510,4527618⟩,
  ⟨4289376,4527491⟩,
  ⟨4289242,4527363⟩,
  ⟨4289108,4527236⟩,
  ⟨4288974,4527108⟩,
  ⟨4288840,4526981⟩,
  ⟨4288706,4526854⟩,
  ⟨4288573,4526726⟩,
  ⟨4288439,4526599⟩,
  ⟨4288305,4526472⟩,
  ⟨4288172,4526344⟩,
  ⟨4288038,4526217⟩,
  ⟨4287904,4526090⟩,
  ⟨4287771,4525963⟩
]

theorem screenA606900Block03296_03328 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03296 screenA606900Boundary03328 screenA606900Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3296 screenA606900Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03328_03360 : List CellEndpoint := [
  ⟨4287637,4525836⟩,
  ⟨4287504,4525709⟩,
  ⟨4287370,4525582⟩,
  ⟨4287237,4525455⟩,
  ⟨4287104,4525328⟩,
  ⟨4286970,4525201⟩,
  ⟨4286837,4525074⟩,
  ⟨4286704,4524947⟩,
  ⟨4286571,4524820⟩,
  ⟨4286437,4524694⟩,
  ⟨4286304,4524567⟩,
  ⟨4286171,4524440⟩,
  ⟨4286038,4524313⟩,
  ⟨4285905,4524187⟩,
  ⟨4285772,4524060⟩,
  ⟨4285639,4523934⟩,
  ⟨4285506,4523807⟩,
  ⟨4285373,4523681⟩,
  ⟨4285240,4523554⟩,
  ⟨4285107,4523428⟩,
  ⟨4284975,4523301⟩,
  ⟨4284842,4523175⟩,
  ⟨4284709,4523049⟩,
  ⟨4284577,4522922⟩,
  ⟨4284444,4522796⟩,
  ⟨4284311,4522670⟩,
  ⟨4284179,4522544⟩,
  ⟨4284046,4522417⟩,
  ⟨4283914,4522291⟩,
  ⟨4283781,4522165⟩,
  ⟨4283649,4522039⟩,
  ⟨4283516,4521913⟩
]

theorem screenA606900Block03328_03360 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03328 screenA606900Boundary03360 screenA606900Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3328 screenA606900Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03360_03392 : List CellEndpoint := [
  ⟨4283384,4521787⟩,
  ⟨4283252,4521661⟩,
  ⟨4283119,4521535⟩,
  ⟨4282987,4521409⟩,
  ⟨4282855,4521284⟩,
  ⟨4282723,4521158⟩,
  ⟨4282591,4521032⟩,
  ⟨4282459,4520906⟩,
  ⟨4282326,4520780⟩,
  ⟨4282194,4520655⟩,
  ⟨4282062,4520529⟩,
  ⟨4281930,4520404⟩,
  ⟨4281799,4520278⟩,
  ⟨4281667,4520152⟩,
  ⟨4281535,4520027⟩,
  ⟨4281403,4519901⟩,
  ⟨4281271,4519776⟩,
  ⟨4281139,4519651⟩,
  ⟨4281008,4519525⟩,
  ⟨4280876,4519400⟩,
  ⟨4280744,4519275⟩,
  ⟨4280613,4519149⟩,
  ⟨4280481,4519024⟩,
  ⟨4280350,4518899⟩,
  ⟨4280218,4518774⟩,
  ⟨4280087,4518649⟩,
  ⟨4279955,4518523⟩,
  ⟨4279824,4518398⟩,
  ⟨4279692,4518273⟩,
  ⟨4279561,4518148⟩,
  ⟨4279430,4518023⟩,
  ⟨4279299,4517898⟩
]

theorem screenA606900Block03360_03392 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03360 screenA606900Boundary03392 screenA606900Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3360 screenA606900Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03392_03424 : List CellEndpoint := [
  ⟨4279167,4517774⟩,
  ⟨4279036,4517649⟩,
  ⟨4278905,4517524⟩,
  ⟨4278774,4517399⟩,
  ⟨4278643,4517274⟩,
  ⟨4278512,4517150⟩,
  ⟨4278381,4517025⟩,
  ⟨4278250,4516900⟩,
  ⟨4278119,4516776⟩,
  ⟨4277988,4516651⟩,
  ⟨4277857,4516526⟩,
  ⟨4277726,4516402⟩,
  ⟨4277595,4516277⟩,
  ⟨4277465,4516153⟩,
  ⟨4277334,4516028⟩,
  ⟨4277203,4515904⟩,
  ⟨4277072,4515780⟩,
  ⟨4276942,4515655⟩,
  ⟨4276811,4515531⟩,
  ⟨4276681,4515407⟩,
  ⟨4276550,4515283⟩,
  ⟨4276420,4515158⟩,
  ⟨4276289,4515034⟩,
  ⟨4276159,4514910⟩,
  ⟨4276028,4514786⟩,
  ⟨4275898,4514662⟩,
  ⟨4275768,4514538⟩,
  ⟨4275637,4514414⟩,
  ⟨4275507,4514290⟩,
  ⟨4275377,4514166⟩,
  ⟨4275247,4514042⟩,
  ⟨4275117,4513918⟩
]

theorem screenA606900Block03392_03424 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03392 screenA606900Boundary03424 screenA606900Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3392 screenA606900Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03424_03456 : List CellEndpoint := [
  ⟨4274986,4513794⟩,
  ⟨4274856,4513671⟩,
  ⟨4274726,4513547⟩,
  ⟨4274596,4513423⟩,
  ⟨4274466,4513299⟩,
  ⟨4274336,4513176⟩,
  ⟨4274206,4513052⟩,
  ⟨4274077,4512928⟩,
  ⟨4273947,4512805⟩,
  ⟨4273817,4512681⟩,
  ⟨4273687,4512558⟩,
  ⟨4273557,4512434⟩,
  ⟨4273428,4512311⟩,
  ⟨4273298,4512188⟩,
  ⟨4273168,4512064⟩,
  ⟨4273039,4511941⟩,
  ⟨4272909,4511818⟩,
  ⟨4272780,4511694⟩,
  ⟨4272650,4511571⟩,
  ⟨4272521,4511448⟩,
  ⟨4272391,4511325⟩,
  ⟨4272262,4511202⟩,
  ⟨4272132,4511078⟩,
  ⟨4272003,4510955⟩,
  ⟨4271874,4510832⟩,
  ⟨4271745,4510709⟩,
  ⟨4271615,4510586⟩,
  ⟨4271486,4510463⟩,
  ⟨4271357,4510340⟩,
  ⟨4271228,4510218⟩,
  ⟨4271099,4510095⟩,
  ⟨4270970,4509972⟩
]

theorem screenA606900Block03424_03456 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03424 screenA606900Boundary03456 screenA606900Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3424 screenA606900Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03456_03488 : List CellEndpoint := [
  ⟨4270841,4509849⟩,
  ⟨4270712,4509726⟩,
  ⟨4270583,4509604⟩,
  ⟨4270454,4509481⟩,
  ⟨4270325,4509358⟩,
  ⟨4270196,4509236⟩,
  ⟨4270067,4509113⟩,
  ⟨4269938,4508991⟩,
  ⟨4269810,4508868⟩,
  ⟨4269681,4508745⟩,
  ⟨4269552,4508623⟩,
  ⟨4269424,4508501⟩,
  ⟨4269295,4508378⟩,
  ⟨4269166,4508256⟩,
  ⟨4269038,4508134⟩,
  ⟨4268909,4508011⟩,
  ⟨4268781,4507889⟩,
  ⟨4268652,4507767⟩,
  ⟨4268524,4507645⟩,
  ⟨4268396,4507522⟩,
  ⟨4268267,4507400⟩,
  ⟨4268139,4507278⟩,
  ⟨4268011,4507156⟩,
  ⟨4267882,4507034⟩,
  ⟨4267754,4506912⟩,
  ⟨4267626,4506790⟩,
  ⟨4267498,4506668⟩,
  ⟨4267370,4506546⟩,
  ⟨4267242,4506424⟩,
  ⟨4267114,4506302⟩,
  ⟨4266985,4506181⟩,
  ⟨4266857,4506059⟩
]

theorem screenA606900Block03456_03488 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03456 screenA606900Boundary03488 screenA606900Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3456 screenA606900Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03488_03520 : List CellEndpoint := [
  ⟨4266730,4505937⟩,
  ⟨4266602,4505815⟩,
  ⟨4266474,4505694⟩,
  ⟨4266346,4505572⟩,
  ⟨4266218,4505450⟩,
  ⟨4266090,4505329⟩,
  ⟨4265962,4505207⟩,
  ⟨4265835,4505086⟩,
  ⟨4265707,4504964⟩,
  ⟨4265579,4504843⟩,
  ⟨4265452,4504721⟩,
  ⟨4265324,4504600⟩,
  ⟨4265197,4504478⟩,
  ⟨4265069,4504357⟩,
  ⟨4264942,4504236⟩,
  ⟨4264814,4504115⟩,
  ⟨4264687,4503993⟩,
  ⟨4264559,4503872⟩,
  ⟨4264432,4503751⟩,
  ⟨4264305,4503630⟩,
  ⟨4264177,4503509⟩,
  ⟨4264050,4503388⟩,
  ⟨4263923,4503266⟩,
  ⟨4263796,4503145⟩,
  ⟨4263669,4503024⟩,
  ⟨4263541,4502903⟩,
  ⟨4263414,4502783⟩,
  ⟨4263287,4502662⟩,
  ⟨4263160,4502541⟩,
  ⟨4263033,4502420⟩,
  ⟨4262906,4502299⟩,
  ⟨4262779,4502178⟩
]

theorem screenA606900Block03488_03520 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03488 screenA606900Boundary03520 screenA606900Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3488 screenA606900Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03520_03552 : List CellEndpoint := [
  ⟨4262652,4502058⟩,
  ⟨4262525,4501937⟩,
  ⟨4262399,4501816⟩,
  ⟨4262272,4501696⟩,
  ⟨4262145,4501575⟩,
  ⟨4262018,4501454⟩,
  ⟨4261892,4501334⟩,
  ⟨4261765,4501213⟩,
  ⟨4261638,4501093⟩,
  ⟨4261512,4500972⟩,
  ⟨4261385,4500852⟩,
  ⟨4261259,4500731⟩,
  ⟨4261132,4500611⟩,
  ⟨4261006,4500491⟩,
  ⟨4260879,4500370⟩,
  ⟨4260753,4500250⟩,
  ⟨4260626,4500130⟩,
  ⟨4260500,4500010⟩,
  ⟨4260374,4499890⟩,
  ⟨4260247,4499769⟩,
  ⟨4260121,4499649⟩,
  ⟨4259995,4499529⟩,
  ⟨4259869,4499409⟩,
  ⟨4259743,4499289⟩,
  ⟨4259616,4499169⟩,
  ⟨4259490,4499049⟩,
  ⟨4259364,4498929⟩,
  ⟨4259238,4498809⟩,
  ⟨4259112,4498689⟩,
  ⟨4258986,4498570⟩,
  ⟨4258860,4498450⟩,
  ⟨4258734,4498330⟩
]

theorem screenA606900Block03520_03552 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03520 screenA606900Boundary03552 screenA606900Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3520 screenA606900Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03552_03584 : List CellEndpoint := [
  ⟨4258609,4498210⟩,
  ⟨4258483,4498091⟩,
  ⟨4258357,4497971⟩,
  ⟨4258231,4497851⟩,
  ⟨4258105,4497732⟩,
  ⟨4257980,4497612⟩,
  ⟨4257854,4497492⟩,
  ⟨4257728,4497373⟩,
  ⟨4257603,4497253⟩,
  ⟨4257477,4497134⟩,
  ⟨4257352,4497014⟩,
  ⟨4257226,4496895⟩,
  ⟨4257101,4496776⟩,
  ⟨4256975,4496656⟩,
  ⟨4256850,4496537⟩,
  ⟨4256724,4496418⟩,
  ⟨4256599,4496298⟩,
  ⟨4256474,4496179⟩,
  ⟨4256348,4496060⟩,
  ⟨4256223,4495941⟩,
  ⟨4256098,4495822⟩,
  ⟨4255973,4495703⟩,
  ⟨4255848,4495584⟩,
  ⟨4255722,4495464⟩,
  ⟨4255597,4495345⟩,
  ⟨4255472,4495226⟩,
  ⟨4255347,4495108⟩,
  ⟨4255222,4494989⟩,
  ⟨4255097,4494870⟩,
  ⟨4254972,4494751⟩,
  ⟨4254847,4494632⟩,
  ⟨4254722,4494513⟩
]

theorem screenA606900Block03552_03584 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03552 screenA606900Boundary03584 screenA606900Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 3552 screenA606900Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows03072_03136 : List CellEndpoint := screenA606900Rows03072_03104++screenA606900Rows03104_03136
theorem screenA606900Block03072_03136 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03072 screenA606900Boundary03136 screenA606900Rows03072_03136 :=
  screenA606900Block03072_03104.append screenA606900Block03104_03136

def screenA606900Rows03136_03200 : List CellEndpoint := screenA606900Rows03136_03168++screenA606900Rows03168_03200
theorem screenA606900Block03136_03200 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03136 screenA606900Boundary03200 screenA606900Rows03136_03200 :=
  screenA606900Block03136_03168.append screenA606900Block03168_03200

def screenA606900Rows03072_03200 : List CellEndpoint := screenA606900Rows03072_03136++screenA606900Rows03136_03200
theorem screenA606900Block03072_03200 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03072 screenA606900Boundary03200 screenA606900Rows03072_03200 :=
  screenA606900Block03072_03136.append screenA606900Block03136_03200

def screenA606900Rows03200_03264 : List CellEndpoint := screenA606900Rows03200_03232++screenA606900Rows03232_03264
theorem screenA606900Block03200_03264 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03200 screenA606900Boundary03264 screenA606900Rows03200_03264 :=
  screenA606900Block03200_03232.append screenA606900Block03232_03264

def screenA606900Rows03264_03328 : List CellEndpoint := screenA606900Rows03264_03296++screenA606900Rows03296_03328
theorem screenA606900Block03264_03328 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03264 screenA606900Boundary03328 screenA606900Rows03264_03328 :=
  screenA606900Block03264_03296.append screenA606900Block03296_03328

def screenA606900Rows03200_03328 : List CellEndpoint := screenA606900Rows03200_03264++screenA606900Rows03264_03328
theorem screenA606900Block03200_03328 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03200 screenA606900Boundary03328 screenA606900Rows03200_03328 :=
  screenA606900Block03200_03264.append screenA606900Block03264_03328

def screenA606900Rows03072_03328 : List CellEndpoint := screenA606900Rows03072_03200++screenA606900Rows03200_03328
theorem screenA606900Block03072_03328 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03072 screenA606900Boundary03328 screenA606900Rows03072_03328 :=
  screenA606900Block03072_03200.append screenA606900Block03200_03328

def screenA606900Rows03328_03392 : List CellEndpoint := screenA606900Rows03328_03360++screenA606900Rows03360_03392
theorem screenA606900Block03328_03392 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03328 screenA606900Boundary03392 screenA606900Rows03328_03392 :=
  screenA606900Block03328_03360.append screenA606900Block03360_03392

def screenA606900Rows03392_03456 : List CellEndpoint := screenA606900Rows03392_03424++screenA606900Rows03424_03456
theorem screenA606900Block03392_03456 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03392 screenA606900Boundary03456 screenA606900Rows03392_03456 :=
  screenA606900Block03392_03424.append screenA606900Block03424_03456

def screenA606900Rows03328_03456 : List CellEndpoint := screenA606900Rows03328_03392++screenA606900Rows03392_03456
theorem screenA606900Block03328_03456 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03328 screenA606900Boundary03456 screenA606900Rows03328_03456 :=
  screenA606900Block03328_03392.append screenA606900Block03392_03456

def screenA606900Rows03456_03520 : List CellEndpoint := screenA606900Rows03456_03488++screenA606900Rows03488_03520
theorem screenA606900Block03456_03520 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03456 screenA606900Boundary03520 screenA606900Rows03456_03520 :=
  screenA606900Block03456_03488.append screenA606900Block03488_03520

def screenA606900Rows03520_03584 : List CellEndpoint := screenA606900Rows03520_03552++screenA606900Rows03552_03584
theorem screenA606900Block03520_03584 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03520 screenA606900Boundary03584 screenA606900Rows03520_03584 :=
  screenA606900Block03520_03552.append screenA606900Block03552_03584

def screenA606900Rows03456_03584 : List CellEndpoint := screenA606900Rows03456_03520++screenA606900Rows03520_03584
theorem screenA606900Block03456_03584 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03456 screenA606900Boundary03584 screenA606900Rows03456_03584 :=
  screenA606900Block03456_03520.append screenA606900Block03520_03584

def screenA606900Rows03328_03584 : List CellEndpoint := screenA606900Rows03328_03456++screenA606900Rows03456_03584
theorem screenA606900Block03328_03584 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03328 screenA606900Boundary03584 screenA606900Rows03328_03584 :=
  screenA606900Block03328_03456.append screenA606900Block03456_03584

def screenA606900Rows03072_03584 : List CellEndpoint := screenA606900Rows03072_03328++screenA606900Rows03328_03584
theorem screenA606900Block03072_03584 : GridCertificateBlock screenA606900Parameters screenA606900Boundary03072 screenA606900Boundary03584 screenA606900Rows03072_03584 :=
  screenA606900Block03072_03328.append screenA606900Block03328_03584

end V8.RealModel.ScreenGrid
