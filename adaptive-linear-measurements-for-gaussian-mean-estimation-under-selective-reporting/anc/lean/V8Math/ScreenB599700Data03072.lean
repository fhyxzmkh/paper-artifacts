import V8Math.ScreenB599700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB599700Rows03072_03104 : List CellEndpoint := [
  ⟨4320384,4557019⟩,
  ⟨4320240,4556883⟩,
  ⟨4320096,4556746⟩,
  ⟨4319953,4556609⟩,
  ⟨4319810,4556472⟩,
  ⟨4319666,4556336⟩,
  ⟨4319523,4556199⟩,
  ⟨4319379,4556063⟩,
  ⟨4319236,4555926⟩,
  ⟨4319093,4555790⟩,
  ⟨4318950,4555653⟩,
  ⟨4318806,4555517⟩,
  ⟨4318663,4555381⟩,
  ⟨4318520,4555244⟩,
  ⟨4318377,4555108⟩,
  ⟨4318234,4554972⟩,
  ⟨4318091,4554836⟩,
  ⟨4317948,4554700⟩,
  ⟨4317805,4554564⟩,
  ⟨4317663,4554428⟩,
  ⟨4317520,4554292⟩,
  ⟨4317377,4554156⟩,
  ⟨4317234,4554020⟩,
  ⟨4317092,4553884⟩,
  ⟨4316949,4553748⟩,
  ⟨4316807,4553612⟩,
  ⟨4316664,4553476⟩,
  ⟨4316522,4553341⟩,
  ⟨4316379,4553205⟩,
  ⟨4316237,4553069⟩,
  ⟨4316094,4552934⟩,
  ⟨4315952,4552798⟩
]

theorem screenB599700Block03072_03104 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03072 screenB599700Boundary03104 screenB599700Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3072 screenB599700Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03104_03136 : List CellEndpoint := [
  ⟨4315810,4552663⟩,
  ⟨4315667,4552527⟩,
  ⟨4315525,4552392⟩,
  ⟨4315383,4552256⟩,
  ⟨4315241,4552121⟩,
  ⟨4315099,4551985⟩,
  ⟨4314957,4551850⟩,
  ⟨4314815,4551715⟩,
  ⟨4314673,4551580⟩,
  ⟨4314531,4551445⟩,
  ⟨4314389,4551309⟩,
  ⟨4314247,4551174⟩,
  ⟨4314105,4551039⟩,
  ⟨4313964,4550904⟩,
  ⟨4313822,4550769⟩,
  ⟨4313680,4550634⟩,
  ⟨4313539,4550500⟩,
  ⟨4313397,4550365⟩,
  ⟨4313256,4550230⟩,
  ⟨4313114,4550095⟩,
  ⟨4312973,4549960⟩,
  ⟨4312831,4549826⟩,
  ⟨4312690,4549691⟩,
  ⟨4312548,4549556⟩,
  ⟨4312407,4549422⟩,
  ⟨4312266,4549287⟩,
  ⟨4312125,4549153⟩,
  ⟨4311983,4549018⟩,
  ⟨4311842,4548884⟩,
  ⟨4311701,4548750⟩,
  ⟨4311560,4548615⟩,
  ⟨4311419,4548481⟩
]

theorem screenB599700Block03104_03136 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03104 screenB599700Boundary03136 screenB599700Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3104 screenB599700Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03136_03168 : List CellEndpoint := [
  ⟨4311278,4548347⟩,
  ⟨4311137,4548212⟩,
  ⟨4310996,4548078⟩,
  ⟨4310856,4547944⟩,
  ⟨4310715,4547810⟩,
  ⟨4310574,4547676⟩,
  ⟨4310433,4547542⟩,
  ⟨4310293,4547408⟩,
  ⟨4310152,4547274⟩,
  ⟨4310011,4547140⟩,
  ⟨4309871,4547006⟩,
  ⟨4309730,4546872⟩,
  ⟨4309590,4546739⟩,
  ⟨4309449,4546605⟩,
  ⟨4309309,4546471⟩,
  ⟨4309168,4546337⟩,
  ⟨4309028,4546204⟩,
  ⟨4308888,4546070⟩,
  ⟨4308748,4545937⟩,
  ⟨4308607,4545803⟩,
  ⟨4308467,4545670⟩,
  ⟨4308327,4545536⟩,
  ⟨4308187,4545403⟩,
  ⟨4308047,4545269⟩,
  ⟨4307907,4545136⟩,
  ⟨4307767,4545003⟩,
  ⟨4307627,4544870⟩,
  ⟨4307487,4544736⟩,
  ⟨4307347,4544603⟩,
  ⟨4307208,4544470⟩,
  ⟨4307068,4544337⟩,
  ⟨4306928,4544204⟩
]

theorem screenB599700Block03136_03168 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03136 screenB599700Boundary03168 screenB599700Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3136 screenB599700Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03168_03200 : List CellEndpoint := [
  ⟨4306788,4544071⟩,
  ⟨4306649,4543938⟩,
  ⟨4306509,4543805⟩,
  ⟨4306370,4543672⟩,
  ⟨4306230,4543539⟩,
  ⟨4306091,4543406⟩,
  ⟨4305951,4543274⟩,
  ⟨4305812,4543141⟩,
  ⟨4305672,4543008⟩,
  ⟨4305533,4542875⟩,
  ⟨4305394,4542743⟩,
  ⟨4305255,4542610⟩,
  ⟨4305115,4542478⟩,
  ⟨4304976,4542345⟩,
  ⟨4304837,4542213⟩,
  ⟨4304698,4542080⟩,
  ⟨4304559,4541948⟩,
  ⟨4304420,4541815⟩,
  ⟨4304281,4541683⟩,
  ⟨4304142,4541551⟩,
  ⟨4304003,4541418⟩,
  ⟨4303864,4541286⟩,
  ⟨4303725,4541154⟩,
  ⟨4303587,4541022⟩,
  ⟨4303448,4540890⟩,
  ⟨4303309,4540758⟩,
  ⟨4303171,4540626⟩,
  ⟨4303032,4540494⟩,
  ⟨4302893,4540362⟩,
  ⟨4302755,4540230⟩,
  ⟨4302616,4540098⟩,
  ⟨4302478,4539966⟩
]

theorem screenB599700Block03168_03200 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03168 screenB599700Boundary03200 screenB599700Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3168 screenB599700Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03200_03232 : List CellEndpoint := [
  ⟨4302340,4539834⟩,
  ⟨4302201,4539703⟩,
  ⟨4302063,4539571⟩,
  ⟨4301925,4539439⟩,
  ⟨4301786,4539307⟩,
  ⟨4301648,4539176⟩,
  ⟨4301510,4539044⟩,
  ⟨4301372,4538913⟩,
  ⟨4301234,4538781⟩,
  ⟨4301096,4538650⟩,
  ⟨4300958,4538518⟩,
  ⟨4300820,4538387⟩,
  ⟨4300682,4538256⟩,
  ⟨4300544,4538124⟩,
  ⟨4300406,4537993⟩,
  ⟨4300268,4537862⟩,
  ⟨4300130,4537731⟩,
  ⟨4299992,4537599⟩,
  ⟨4299855,4537468⟩,
  ⟨4299717,4537337⟩,
  ⟨4299579,4537206⟩,
  ⟨4299442,4537075⟩,
  ⟨4299304,4536944⟩,
  ⟨4299167,4536813⟩,
  ⟨4299029,4536682⟩,
  ⟨4298892,4536551⟩,
  ⟨4298754,4536421⟩,
  ⟨4298617,4536290⟩,
  ⟨4298480,4536159⟩,
  ⟨4298342,4536028⟩,
  ⟨4298205,4535898⟩,
  ⟨4298068,4535767⟩
]

theorem screenB599700Block03200_03232 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03200 screenB599700Boundary03232 screenB599700Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3200 screenB599700Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03232_03264 : List CellEndpoint := [
  ⟨4297931,4535636⟩,
  ⟨4297794,4535506⟩,
  ⟨4297657,4535375⟩,
  ⟨4297520,4535245⟩,
  ⟨4297383,4535114⟩,
  ⟨4297246,4534984⟩,
  ⟨4297109,4534854⟩,
  ⟨4296972,4534723⟩,
  ⟨4296835,4534593⟩,
  ⟨4296698,4534463⟩,
  ⟨4296561,4534332⟩,
  ⟨4296424,4534202⟩,
  ⟨4296288,4534072⟩,
  ⟨4296151,4533942⟩,
  ⟨4296014,4533812⟩,
  ⟨4295878,4533682⟩,
  ⟨4295741,4533552⟩,
  ⟨4295605,4533422⟩,
  ⟨4295468,4533292⟩,
  ⟨4295332,4533162⟩,
  ⟨4295195,4533032⟩,
  ⟨4295059,4532902⟩,
  ⟨4294923,4532772⟩,
  ⟨4294786,4532643⟩,
  ⟨4294650,4532513⟩,
  ⟨4294514,4532383⟩,
  ⟨4294378,4532253⟩,
  ⟨4294242,4532124⟩,
  ⟨4294105,4531994⟩,
  ⟨4293969,4531865⟩,
  ⟨4293833,4531735⟩,
  ⟨4293697,4531606⟩
]

theorem screenB599700Block03232_03264 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03232 screenB599700Boundary03264 screenB599700Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3232 screenB599700Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03264_03296 : List CellEndpoint := [
  ⟨4293561,4531476⟩,
  ⟨4293426,4531347⟩,
  ⟨4293290,4531218⟩,
  ⟨4293154,4531088⟩,
  ⟨4293018,4530959⟩,
  ⟨4292882,4530830⟩,
  ⟨4292746,4530700⟩,
  ⟨4292611,4530571⟩,
  ⟨4292475,4530442⟩,
  ⟨4292340,4530313⟩,
  ⟨4292204,4530184⟩,
  ⟨4292068,4530055⟩,
  ⟨4291933,4529926⟩,
  ⟨4291797,4529797⟩,
  ⟨4291662,4529668⟩,
  ⟨4291527,4529539⟩,
  ⟨4291391,4529410⟩,
  ⟨4291256,4529281⟩,
  ⟨4291121,4529153⟩,
  ⟨4290985,4529024⟩,
  ⟨4290850,4528895⟩,
  ⟨4290715,4528766⟩,
  ⟨4290580,4528638⟩,
  ⟨4290445,4528509⟩,
  ⟨4290310,4528381⟩,
  ⟨4290175,4528252⟩,
  ⟨4290040,4528124⟩,
  ⟨4289905,4527995⟩,
  ⟨4289770,4527867⟩,
  ⟨4289635,4527738⟩,
  ⟨4289500,4527610⟩,
  ⟨4289365,4527482⟩
]

theorem screenB599700Block03264_03296 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03264 screenB599700Boundary03296 screenB599700Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3264 screenB599700Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03296_03328 : List CellEndpoint := [
  ⟨4289231,4527353⟩,
  ⟨4289096,4527225⟩,
  ⟨4288961,4527097⟩,
  ⟨4288827,4526969⟩,
  ⟨4288692,4526841⟩,
  ⟨4288557,4526712⟩,
  ⟨4288423,4526584⟩,
  ⟨4288288,4526456⟩,
  ⟨4288154,4526328⟩,
  ⟨4288019,4526200⟩,
  ⟨4287885,4526072⟩,
  ⟨4287751,4525945⟩,
  ⟨4287616,4525817⟩,
  ⟨4287482,4525689⟩,
  ⟨4287348,4525561⟩,
  ⟨4287214,4525433⟩,
  ⟨4287079,4525306⟩,
  ⟨4286945,4525178⟩,
  ⟨4286811,4525050⟩,
  ⟨4286677,4524923⟩,
  ⟨4286543,4524795⟩,
  ⟨4286409,4524667⟩,
  ⟨4286275,4524540⟩,
  ⟨4286141,4524413⟩,
  ⟨4286007,4524285⟩,
  ⟨4285874,4524158⟩,
  ⟨4285740,4524030⟩,
  ⟨4285606,4523903⟩,
  ⟨4285472,4523776⟩,
  ⟨4285339,4523648⟩,
  ⟨4285205,4523521⟩,
  ⟨4285071,4523394⟩
]

theorem screenB599700Block03296_03328 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03296 screenB599700Boundary03328 screenB599700Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3296 screenB599700Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03328_03360 : List CellEndpoint := [
  ⟨4284938,4523267⟩,
  ⟨4284804,4523140⟩,
  ⟨4284671,4523013⟩,
  ⟨4284537,4522886⟩,
  ⟨4284404,4522759⟩,
  ⟨4284270,4522632⟩,
  ⟨4284137,4522505⟩,
  ⟨4284004,4522378⟩,
  ⟨4283870,4522251⟩,
  ⟨4283737,4522124⟩,
  ⟨4283604,4521997⟩,
  ⟨4283471,4521870⟩,
  ⟨4283338,4521744⟩,
  ⟨4283204,4521617⟩,
  ⟨4283071,4521490⟩,
  ⟨4282938,4521364⟩,
  ⟨4282805,4521237⟩,
  ⟨4282672,4521110⟩,
  ⟨4282539,4520984⟩,
  ⟨4282406,4520857⟩,
  ⟨4282274,4520731⟩,
  ⟨4282141,4520604⟩,
  ⟨4282008,4520478⟩,
  ⟨4281875,4520352⟩,
  ⟨4281743,4520225⟩,
  ⟨4281610,4520099⟩,
  ⟨4281477,4519973⟩,
  ⟨4281345,4519847⟩,
  ⟨4281212,4519720⟩,
  ⟨4281079,4519594⟩,
  ⟨4280947,4519468⟩,
  ⟨4280814,4519342⟩
]

theorem screenB599700Block03328_03360 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03328 screenB599700Boundary03360 screenB599700Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3328 screenB599700Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03360_03392 : List CellEndpoint := [
  ⟨4280682,4519216⟩,
  ⟨4280550,4519090⟩,
  ⟨4280417,4518964⟩,
  ⟨4280285,4518838⟩,
  ⟨4280153,4518712⟩,
  ⟨4280020,4518586⟩,
  ⟨4279888,4518460⟩,
  ⟨4279756,4518335⟩,
  ⟨4279624,4518209⟩,
  ⟨4279492,4518083⟩,
  ⟨4279360,4517957⟩,
  ⟨4279228,4517832⟩,
  ⟨4279096,4517706⟩,
  ⟨4278964,4517580⟩,
  ⟨4278832,4517455⟩,
  ⟨4278700,4517329⟩,
  ⟨4278568,4517204⟩,
  ⟨4278436,4517078⟩,
  ⟨4278304,4516953⟩,
  ⟨4278173,4516828⟩,
  ⟨4278041,4516702⟩,
  ⟨4277909,4516577⟩,
  ⟨4277777,4516452⟩,
  ⟨4277646,4516326⟩,
  ⟨4277514,4516201⟩,
  ⟨4277383,4516076⟩,
  ⟨4277251,4515951⟩,
  ⟨4277120,4515826⟩,
  ⟨4276988,4515700⟩,
  ⟨4276857,4515575⟩,
  ⟨4276726,4515450⟩,
  ⟨4276594,4515325⟩
]

theorem screenB599700Block03360_03392 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03360 screenB599700Boundary03392 screenB599700Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3360 screenB599700Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03392_03424 : List CellEndpoint := [
  ⟨4276463,4515200⟩,
  ⟨4276332,4515075⟩,
  ⟨4276200,4514951⟩,
  ⟨4276069,4514826⟩,
  ⟨4275938,4514701⟩,
  ⟨4275807,4514576⟩,
  ⟨4275676,4514451⟩,
  ⟨4275545,4514327⟩,
  ⟨4275414,4514202⟩,
  ⟨4275283,4514077⟩,
  ⟨4275152,4513953⟩,
  ⟨4275021,4513828⟩,
  ⟨4274890,4513703⟩,
  ⟨4274759,4513579⟩,
  ⟨4274628,4513454⟩,
  ⟨4274498,4513330⟩,
  ⟨4274367,4513205⟩,
  ⟨4274236,4513081⟩,
  ⟨4274105,4512957⟩,
  ⟨4273975,4512832⟩,
  ⟨4273844,4512708⟩,
  ⟨4273714,4512584⟩,
  ⟨4273583,4512460⟩,
  ⟨4273453,4512335⟩,
  ⟨4273322,4512211⟩,
  ⟨4273192,4512087⟩,
  ⟨4273061,4511963⟩,
  ⟨4272931,4511839⟩,
  ⟨4272801,4511715⟩,
  ⟨4272670,4511591⟩,
  ⟨4272540,4511467⟩,
  ⟨4272410,4511343⟩
]

theorem screenB599700Block03392_03424 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03392 screenB599700Boundary03424 screenB599700Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3392 screenB599700Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03424_03456 : List CellEndpoint := [
  ⟨4272280,4511219⟩,
  ⟨4272149,4511095⟩,
  ⟨4272019,4510971⟩,
  ⟨4271889,4510848⟩,
  ⟨4271759,4510724⟩,
  ⟨4271629,4510600⟩,
  ⟨4271499,4510476⟩,
  ⟨4271369,4510353⟩,
  ⟨4271239,4510229⟩,
  ⟨4271109,4510106⟩,
  ⟨4270980,4509982⟩,
  ⟨4270850,4509858⟩,
  ⟨4270720,4509735⟩,
  ⟨4270590,4509611⟩,
  ⟨4270460,4509488⟩,
  ⟨4270331,4509365⟩,
  ⟨4270201,4509241⟩,
  ⟨4270072,4509118⟩,
  ⟨4269942,4508995⟩,
  ⟨4269812,4508871⟩,
  ⟨4269683,4508748⟩,
  ⟨4269553,4508625⟩,
  ⟨4269424,4508502⟩,
  ⟨4269295,4508379⟩,
  ⟨4269165,4508255⟩,
  ⟨4269036,4508132⟩,
  ⟨4268907,4508009⟩,
  ⟨4268777,4507886⟩,
  ⟨4268648,4507763⟩,
  ⟨4268519,4507640⟩,
  ⟨4268390,4507517⟩,
  ⟨4268261,4507395⟩
]

theorem screenB599700Block03424_03456 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03424 screenB599700Boundary03456 screenB599700Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3424 screenB599700Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03456_03488 : List CellEndpoint := [
  ⟨4268131,4507272⟩,
  ⟨4268002,4507149⟩,
  ⟨4267873,4507026⟩,
  ⟨4267744,4506903⟩,
  ⟨4267615,4506781⟩,
  ⟨4267486,4506658⟩,
  ⟨4267358,4506535⟩,
  ⟨4267229,4506413⟩,
  ⟨4267100,4506290⟩,
  ⟨4266971,4506168⟩,
  ⟨4266842,4506045⟩,
  ⟨4266714,4505923⟩,
  ⟨4266585,4505800⟩,
  ⟨4266456,4505678⟩,
  ⟨4266328,4505555⟩,
  ⟨4266199,4505433⟩,
  ⟨4266070,4505311⟩,
  ⟨4265942,4505188⟩,
  ⟨4265813,4505066⟩,
  ⟨4265685,4504944⟩,
  ⟨4265556,4504822⟩,
  ⟨4265428,4504699⟩,
  ⟨4265300,4504577⟩,
  ⟨4265171,4504455⟩,
  ⟨4265043,4504333⟩,
  ⟨4264915,4504211⟩,
  ⟨4264787,4504089⟩,
  ⟨4264658,4503967⟩,
  ⟨4264530,4503845⟩,
  ⟨4264402,4503723⟩,
  ⟨4264274,4503601⟩,
  ⟨4264146,4503479⟩
]

theorem screenB599700Block03456_03488 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03456 screenB599700Boundary03488 screenB599700Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3456 screenB599700Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03488_03520 : List CellEndpoint := [
  ⟨4264018,4503358⟩,
  ⟨4263890,4503236⟩,
  ⟨4263762,4503114⟩,
  ⟨4263634,4502992⟩,
  ⟨4263506,4502871⟩,
  ⟨4263378,4502749⟩,
  ⟨4263250,4502627⟩,
  ⟨4263123,4502506⟩,
  ⟨4262995,4502384⟩,
  ⟨4262867,4502263⟩,
  ⟨4262739,4502141⟩,
  ⟨4262612,4502020⟩,
  ⟨4262484,4501898⟩,
  ⟨4262357,4501777⟩,
  ⟨4262229,4501655⟩,
  ⟨4262101,4501534⟩,
  ⟨4261974,4501413⟩,
  ⟨4261846,4501292⟩,
  ⟨4261719,4501170⟩,
  ⟨4261592,4501049⟩,
  ⟨4261464,4500928⟩,
  ⟨4261337,4500807⟩,
  ⟨4261210,4500686⟩,
  ⟨4261082,4500565⟩,
  ⟨4260955,4500443⟩,
  ⟨4260828,4500322⟩,
  ⟨4260701,4500201⟩,
  ⟨4260574,4500080⟩,
  ⟨4260446,4499960⟩,
  ⟨4260319,4499839⟩,
  ⟨4260192,4499718⟩,
  ⟨4260065,4499597⟩
]

theorem screenB599700Block03488_03520 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03488 screenB599700Boundary03520 screenB599700Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3488 screenB599700Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03520_03552 : List CellEndpoint := [
  ⟨4259938,4499476⟩,
  ⟨4259811,4499355⟩,
  ⟨4259685,4499235⟩,
  ⟨4259558,4499114⟩,
  ⟨4259431,4498993⟩,
  ⟨4259304,4498873⟩,
  ⟨4259177,4498752⟩,
  ⟨4259050,4498631⟩,
  ⟨4258924,4498511⟩,
  ⟨4258797,4498390⟩,
  ⟨4258670,4498270⟩,
  ⟨4258544,4498149⟩,
  ⟨4258417,4498029⟩,
  ⟨4258291,4497908⟩,
  ⟨4258164,4497788⟩,
  ⟨4258038,4497668⟩,
  ⟨4257911,4497547⟩,
  ⟨4257785,4497427⟩,
  ⟨4257658,4497307⟩,
  ⟨4257532,4497187⟩,
  ⟨4257406,4497067⟩,
  ⟨4257279,4496946⟩,
  ⟨4257153,4496826⟩,
  ⟨4257027,4496706⟩,
  ⟨4256901,4496586⟩,
  ⟨4256775,4496466⟩,
  ⟨4256648,4496346⟩,
  ⟨4256522,4496226⟩,
  ⟨4256396,4496106⟩,
  ⟨4256270,4495986⟩,
  ⟨4256144,4495866⟩,
  ⟨4256018,4495747⟩
]

theorem screenB599700Block03520_03552 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03520 screenB599700Boundary03552 screenB599700Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3520 screenB599700Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03552_03584 : List CellEndpoint := [
  ⟨4255892,4495627⟩,
  ⟨4255766,4495507⟩,
  ⟨4255640,4495387⟩,
  ⟨4255515,4495268⟩,
  ⟨4255389,4495148⟩,
  ⟨4255263,4495028⟩,
  ⟨4255137,4494909⟩,
  ⟨4255012,4494789⟩,
  ⟨4254886,4494669⟩,
  ⟨4254760,4494550⟩,
  ⟨4254635,4494430⟩,
  ⟨4254509,4494311⟩,
  ⟨4254383,4494191⟩,
  ⟨4254258,4494072⟩,
  ⟨4254132,4493953⟩,
  ⟨4254007,4493833⟩,
  ⟨4253882,4493714⟩,
  ⟨4253756,4493595⟩,
  ⟨4253631,4493475⟩,
  ⟨4253505,4493356⟩,
  ⟨4253380,4493237⟩,
  ⟨4253255,4493118⟩,
  ⟨4253130,4492999⟩,
  ⟨4253004,4492880⟩,
  ⟨4252879,4492760⟩,
  ⟨4252754,4492641⟩,
  ⟨4252629,4492522⟩,
  ⟨4252504,4492403⟩,
  ⟨4252379,4492284⟩,
  ⟨4252254,4492166⟩,
  ⟨4252129,4492047⟩,
  ⟨4252004,4491928⟩
]

theorem screenB599700Block03552_03584 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03552 screenB599700Boundary03584 screenB599700Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3552 screenB599700Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03584_03616 : List CellEndpoint := [
  ⟨4251879,4491809⟩,
  ⟨4251754,4491690⟩,
  ⟨4251629,4491571⟩,
  ⟨4251504,4491453⟩,
  ⟨4251380,4491334⟩,
  ⟨4251255,4491215⟩,
  ⟨4251130,4491097⟩,
  ⟨4251005,4490978⟩,
  ⟨4250881,4490859⟩,
  ⟨4250756,4490741⟩,
  ⟨4250631,4490622⟩,
  ⟨4250507,4490504⟩,
  ⟨4250382,4490385⟩,
  ⟨4250258,4490267⟩,
  ⟨4250133,4490148⟩,
  ⟨4250009,4490030⟩,
  ⟨4249884,4489912⟩,
  ⟨4249760,4489793⟩,
  ⟨4249636,4489675⟩,
  ⟨4249511,4489557⟩,
  ⟨4249387,4489439⟩,
  ⟨4249263,4489320⟩,
  ⟨4249138,4489202⟩,
  ⟨4249014,4489084⟩,
  ⟨4248890,4488966⟩,
  ⟨4248766,4488848⟩,
  ⟨4248642,4488730⟩,
  ⟨4248518,4488612⟩,
  ⟨4248394,4488494⟩,
  ⟨4248270,4488376⟩,
  ⟨4248146,4488258⟩,
  ⟨4248022,4488140⟩
]

theorem screenB599700Block03584_03616 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03584 screenB599700Boundary03616 screenB599700Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3584 screenB599700Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03616_03648 : List CellEndpoint := [
  ⟨4247898,4488022⟩,
  ⟨4247774,4487904⟩,
  ⟨4247650,4487786⟩,
  ⟨4247526,4487669⟩,
  ⟨4247402,4487551⟩,
  ⟨4247279,4487433⟩,
  ⟨4247155,4487315⟩,
  ⟨4247031,4487198⟩,
  ⟨4246908,4487080⟩,
  ⟨4246784,4486963⟩,
  ⟨4246660,4486845⟩,
  ⟨4246537,4486727⟩,
  ⟨4246413,4486610⟩,
  ⟨4246290,4486492⟩,
  ⟨4246166,4486375⟩,
  ⟨4246043,4486257⟩,
  ⟨4245919,4486140⟩,
  ⟨4245796,4486023⟩,
  ⟨4245672,4485905⟩,
  ⟨4245549,4485788⟩,
  ⟨4245426,4485671⟩,
  ⟨4245303,4485554⟩,
  ⟨4245179,4485436⟩,
  ⟨4245056,4485319⟩,
  ⟨4244933,4485202⟩,
  ⟨4244810,4485085⟩,
  ⟨4244687,4484968⟩,
  ⟨4244563,4484851⟩,
  ⟨4244440,4484734⟩,
  ⟨4244317,4484617⟩,
  ⟨4244194,4484500⟩,
  ⟨4244071,4484383⟩
]

theorem screenB599700Block03616_03648 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03616 screenB599700Boundary03648 screenB599700Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3616 screenB599700Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03648_03680 : List CellEndpoint := [
  ⟨4243948,4484266⟩,
  ⟨4243826,4484149⟩,
  ⟨4243703,4484032⟩,
  ⟨4243580,4483915⟩,
  ⟨4243457,4483798⟩,
  ⟨4243334,4483681⟩,
  ⟨4243211,4483565⟩,
  ⟨4243089,4483448⟩,
  ⟨4242966,4483331⟩,
  ⟨4242843,4483215⟩,
  ⟨4242721,4483098⟩,
  ⟨4242598,4482981⟩,
  ⟨4242476,4482865⟩,
  ⟨4242353,4482748⟩,
  ⟨4242230,4482632⟩,
  ⟨4242108,4482515⟩,
  ⟨4241985,4482399⟩,
  ⟨4241863,4482282⟩,
  ⟨4241741,4482166⟩,
  ⟨4241618,4482049⟩,
  ⟨4241496,4481933⟩,
  ⟨4241374,4481817⟩,
  ⟨4241251,4481701⟩,
  ⟨4241129,4481584⟩,
  ⟨4241007,4481468⟩,
  ⟨4240885,4481352⟩,
  ⟨4240763,4481236⟩,
  ⟨4240640,4481120⟩,
  ⟨4240518,4481003⟩,
  ⟨4240396,4480887⟩,
  ⟨4240274,4480771⟩,
  ⟨4240152,4480655⟩
]

theorem screenB599700Block03648_03680 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03648 screenB599700Boundary03680 screenB599700Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3648 screenB599700Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03680_03712 : List CellEndpoint := [
  ⟨4240030,4480539⟩,
  ⟨4239908,4480423⟩,
  ⟨4239786,4480307⟩,
  ⟨4239665,4480191⟩,
  ⟨4239543,4480075⟩,
  ⟨4239421,4479960⟩,
  ⟨4239299,4479844⟩,
  ⟨4239177,4479728⟩,
  ⟨4239056,4479612⟩,
  ⟨4238934,4479496⟩,
  ⟨4238812,4479381⟩,
  ⟨4238690,4479265⟩,
  ⟨4238569,4479149⟩,
  ⟨4238447,4479034⟩,
  ⟨4238326,4478918⟩,
  ⟨4238204,4478803⟩,
  ⟨4238083,4478687⟩,
  ⟨4237961,4478572⟩,
  ⟨4237840,4478456⟩,
  ⟨4237718,4478341⟩,
  ⟨4237597,4478225⟩,
  ⟨4237476,4478110⟩,
  ⟨4237354,4477994⟩,
  ⟨4237233,4477879⟩,
  ⟨4237112,4477764⟩,
  ⟨4236991,4477648⟩,
  ⟨4236869,4477533⟩,
  ⟨4236748,4477418⟩,
  ⟨4236627,4477303⟩,
  ⟨4236506,4477188⟩,
  ⟨4236385,4477072⟩,
  ⟨4236264,4476957⟩
]

theorem screenB599700Block03680_03712 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03680 screenB599700Boundary03712 screenB599700Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3680 screenB599700Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03712_03744 : List CellEndpoint := [
  ⟨4236143,4476842⟩,
  ⟨4236022,4476727⟩,
  ⟨4235901,4476612⟩,
  ⟨4235780,4476497⟩,
  ⟨4235659,4476382⟩,
  ⟨4235538,4476267⟩,
  ⟨4235417,4476152⟩,
  ⟨4235296,4476037⟩,
  ⟨4235176,4475923⟩,
  ⟨4235055,4475808⟩,
  ⟨4234934,4475693⟩,
  ⟨4234813,4475578⟩,
  ⟨4234693,4475463⟩,
  ⟨4234572,4475349⟩,
  ⟨4234451,4475234⟩,
  ⟨4234331,4475119⟩,
  ⟨4234210,4475005⟩,
  ⟨4234090,4474890⟩,
  ⟨4233969,4474775⟩,
  ⟨4233849,4474661⟩,
  ⟨4233728,4474546⟩,
  ⟨4233608,4474432⟩,
  ⟨4233488,4474317⟩,
  ⟨4233367,4474203⟩,
  ⟨4233247,4474088⟩,
  ⟨4233127,4473974⟩,
  ⟨4233006,4473860⟩,
  ⟨4232886,4473745⟩,
  ⟨4232766,4473631⟩,
  ⟨4232646,4473517⟩,
  ⟨4232526,4473403⟩,
  ⟨4232405,4473288⟩
]

theorem screenB599700Block03712_03744 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03712 screenB599700Boundary03744 screenB599700Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3712 screenB599700Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03744_03776 : List CellEndpoint := [
  ⟨4232285,4473174⟩,
  ⟨4232165,4473060⟩,
  ⟨4232045,4472946⟩,
  ⟨4231925,4472832⟩,
  ⟨4231805,4472718⟩,
  ⟨4231685,4472604⟩,
  ⟨4231565,4472490⟩,
  ⟨4231445,4472376⟩,
  ⟨4231326,4472262⟩,
  ⟨4231206,4472148⟩,
  ⟨4231086,4472034⟩,
  ⟨4230966,4471920⟩,
  ⟨4230846,4471806⟩,
  ⟨4230727,4471692⟩,
  ⟨4230607,4471578⟩,
  ⟨4230487,4471465⟩,
  ⟨4230368,4471351⟩,
  ⟨4230248,4471237⟩,
  ⟨4230129,4471123⟩,
  ⟨4230009,4471010⟩,
  ⟨4229890,4470896⟩,
  ⟨4229770,4470783⟩,
  ⟨4229651,4470669⟩,
  ⟨4229531,4470555⟩,
  ⟨4229412,4470442⟩,
  ⟨4229292,4470328⟩,
  ⟨4229173,4470215⟩,
  ⟨4229054,4470101⟩,
  ⟨4228934,4469988⟩,
  ⟨4228815,4469875⟩,
  ⟨4228696,4469761⟩,
  ⟨4228577,4469648⟩
]

theorem screenB599700Block03744_03776 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03744 screenB599700Boundary03776 screenB599700Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3744 screenB599700Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03776_03808 : List CellEndpoint := [
  ⟨4228458,4469535⟩,
  ⟨4228338,4469421⟩,
  ⟨4228219,4469308⟩,
  ⟨4228100,4469195⟩,
  ⟨4227981,4469082⟩,
  ⟨4227862,4468969⟩,
  ⟨4227743,4468855⟩,
  ⟨4227624,4468742⟩,
  ⟨4227505,4468629⟩,
  ⟨4227386,4468516⟩,
  ⟨4227267,4468403⟩,
  ⟨4227149,4468290⟩,
  ⟨4227030,4468177⟩,
  ⟨4226911,4468064⟩,
  ⟨4226792,4467951⟩,
  ⟨4226673,4467838⟩,
  ⟨4226555,4467725⟩,
  ⟨4226436,4467613⟩,
  ⟨4226317,4467500⟩,
  ⟨4226199,4467387⟩,
  ⟨4226080,4467274⟩,
  ⟨4225962,4467161⟩,
  ⟨4225843,4467049⟩,
  ⟨4225724,4466936⟩,
  ⟨4225606,4466823⟩,
  ⟨4225488,4466711⟩,
  ⟨4225369,4466598⟩,
  ⟨4225251,4466486⟩,
  ⟨4225132,4466373⟩,
  ⟨4225014,4466261⟩,
  ⟨4224896,4466148⟩,
  ⟨4224777,4466036⟩
]

theorem screenB599700Block03776_03808 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03776 screenB599700Boundary03808 screenB599700Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3776 screenB599700Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03808_03840 : List CellEndpoint := [
  ⟨4224659,4465923⟩,
  ⟨4224541,4465811⟩,
  ⟨4224423,4465698⟩,
  ⟨4224304,4465586⟩,
  ⟨4224186,4465474⟩,
  ⟨4224068,4465361⟩,
  ⟨4223950,4465249⟩,
  ⟨4223832,4465137⟩,
  ⟨4223714,4465025⟩,
  ⟨4223596,4464912⟩,
  ⟨4223478,4464800⟩,
  ⟨4223360,4464688⟩,
  ⟨4223242,4464576⟩,
  ⟨4223124,4464464⟩,
  ⟨4223006,4464352⟩,
  ⟨4222888,4464240⟩,
  ⟨4222771,4464128⟩,
  ⟨4222653,4464016⟩,
  ⟨4222535,4463904⟩,
  ⟨4222417,4463792⟩,
  ⟨4222300,4463680⟩,
  ⟨4222182,4463568⟩,
  ⟨4222064,4463456⟩,
  ⟨4221947,4463344⟩,
  ⟨4221829,4463233⟩,
  ⟨4221711,4463121⟩,
  ⟨4221594,4463009⟩,
  ⟨4221476,4462897⟩,
  ⟨4221359,4462786⟩,
  ⟨4221241,4462674⟩,
  ⟨4221124,4462562⟩,
  ⟨4221007,4462451⟩
]

theorem screenB599700Block03808_03840 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03808 screenB599700Boundary03840 screenB599700Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3808 screenB599700Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03840_03872 : List CellEndpoint := [
  ⟨4220889,4462339⟩,
  ⟨4220772,4462228⟩,
  ⟨4220655,4462116⟩,
  ⟨4220537,4462005⟩,
  ⟨4220420,4461893⟩,
  ⟨4220303,4461782⟩,
  ⟨4220185,4461670⟩,
  ⟨4220068,4461559⟩,
  ⟨4219951,4461447⟩,
  ⟨4219834,4461336⟩,
  ⟨4219717,4461225⟩,
  ⟨4219600,4461113⟩,
  ⟨4219483,4461002⟩,
  ⟨4219366,4460891⟩,
  ⟨4219249,4460780⟩,
  ⟨4219132,4460669⟩,
  ⟨4219015,4460557⟩,
  ⟨4218898,4460446⟩,
  ⟨4218781,4460335⟩,
  ⟨4218664,4460224⟩,
  ⟨4218547,4460113⟩,
  ⟨4218431,4460002⟩,
  ⟨4218314,4459891⟩,
  ⟨4218197,4459780⟩,
  ⟨4218080,4459669⟩,
  ⟨4217964,4459558⟩,
  ⟨4217847,4459447⟩,
  ⟨4217730,4459336⟩,
  ⟨4217614,4459225⟩,
  ⟨4217497,4459115⟩,
  ⟨4217381,4459004⟩,
  ⟨4217264,4458893⟩
]

theorem screenB599700Block03840_03872 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03840 screenB599700Boundary03872 screenB599700Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3840 screenB599700Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03872_03904 : List CellEndpoint := [
  ⟨4217148,4458782⟩,
  ⟨4217031,4458672⟩,
  ⟨4216915,4458561⟩,
  ⟨4216798,4458450⟩,
  ⟨4216682,4458340⟩,
  ⟨4216565,4458229⟩,
  ⟨4216449,4458118⟩,
  ⟨4216333,4458008⟩,
  ⟨4216217,4457897⟩,
  ⟨4216100,4457787⟩,
  ⟨4215984,4457676⟩,
  ⟨4215868,4457566⟩,
  ⟨4215752,4457455⟩,
  ⟨4215636,4457345⟩,
  ⟨4215519,4457235⟩,
  ⟨4215403,4457124⟩,
  ⟨4215287,4457014⟩,
  ⟨4215171,4456904⟩,
  ⟨4215055,4456793⟩,
  ⟨4214939,4456683⟩,
  ⟨4214823,4456573⟩,
  ⟨4214707,4456463⟩,
  ⟨4214591,4456353⟩,
  ⟨4214475,4456242⟩,
  ⟨4214360,4456132⟩,
  ⟨4214244,4456022⟩,
  ⟨4214128,4455912⟩,
  ⟨4214012,4455802⟩,
  ⟨4213896,4455692⟩,
  ⟨4213781,4455582⟩,
  ⟨4213665,4455472⟩,
  ⟨4213549,4455362⟩
]

theorem screenB599700Block03872_03904 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03872 screenB599700Boundary03904 screenB599700Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3872 screenB599700Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03904_03936 : List CellEndpoint := [
  ⟨4213434,4455252⟩,
  ⟨4213318,4455142⟩,
  ⟨4213203,4455032⟩,
  ⟨4213087,4454923⟩,
  ⟨4212971,4454813⟩,
  ⟨4212856,4454703⟩,
  ⟨4212740,4454593⟩,
  ⟨4212625,4454484⟩,
  ⟨4212510,4454374⟩,
  ⟨4212394,4454264⟩,
  ⟨4212279,4454154⟩,
  ⟨4212163,4454045⟩,
  ⟨4212048,4453935⟩,
  ⟨4211933,4453826⟩,
  ⟨4211818,4453716⟩,
  ⟨4211702,4453607⟩,
  ⟨4211587,4453497⟩,
  ⟨4211472,4453388⟩,
  ⟨4211357,4453278⟩,
  ⟨4211242,4453169⟩,
  ⟨4211127,4453059⟩,
  ⟨4211011,4452950⟩,
  ⟨4210896,4452841⟩,
  ⟨4210781,4452731⟩,
  ⟨4210666,4452622⟩,
  ⟨4210551,4452513⟩,
  ⟨4210436,4452403⟩,
  ⟨4210322,4452294⟩,
  ⟨4210207,4452185⟩,
  ⟨4210092,4452076⟩,
  ⟨4209977,4451967⟩,
  ⟨4209862,4451857⟩
]

theorem screenB599700Block03904_03936 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03904 screenB599700Boundary03936 screenB599700Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3904 screenB599700Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03936_03968 : List CellEndpoint := [
  ⟨4209747,4451748⟩,
  ⟨4209633,4451639⟩,
  ⟨4209518,4451530⟩,
  ⟨4209403,4451421⟩,
  ⟨4209288,4451312⟩,
  ⟨4209174,4451203⟩,
  ⟨4209059,4451094⟩,
  ⟨4208944,4450985⟩,
  ⟨4208830,4450876⟩,
  ⟨4208715,4450768⟩,
  ⟨4208601,4450659⟩,
  ⟨4208486,4450550⟩,
  ⟨4208372,4450441⟩,
  ⟨4208257,4450332⟩,
  ⟨4208143,4450224⟩,
  ⟨4208029,4450115⟩,
  ⟨4207914,4450006⟩,
  ⟨4207800,4449898⟩,
  ⟨4207686,4449789⟩,
  ⟨4207571,4449680⟩,
  ⟨4207457,4449572⟩,
  ⟨4207343,4449463⟩,
  ⟨4207229,4449355⟩,
  ⟨4207114,4449246⟩,
  ⟨4207000,4449138⟩,
  ⟨4206886,4449029⟩,
  ⟨4206772,4448921⟩,
  ⟨4206658,4448812⟩,
  ⟨4206544,4448704⟩,
  ⟨4206430,4448595⟩,
  ⟨4206316,4448487⟩,
  ⟨4206202,4448379⟩
]

theorem screenB599700Block03936_03968 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03936 screenB599700Boundary03968 screenB599700Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3936 screenB599700Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03968_04000 : List CellEndpoint := [
  ⟨4206088,4448270⟩,
  ⟨4205974,4448162⟩,
  ⟨4205860,4448054⟩,
  ⟨4205746,4447946⟩,
  ⟨4205632,4447837⟩,
  ⟨4205518,4447729⟩,
  ⟨4205405,4447621⟩,
  ⟨4205291,4447513⟩,
  ⟨4205177,4447405⟩,
  ⟨4205063,4447297⟩,
  ⟨4204950,4447189⟩,
  ⟨4204836,4447081⟩,
  ⟨4204722,4446973⟩,
  ⟨4204609,4446865⟩,
  ⟨4204495,4446757⟩,
  ⟨4204382,4446649⟩,
  ⟨4204268,4446541⟩,
  ⟨4204154,4446433⟩,
  ⟨4204041,4446325⟩,
  ⟨4203928,4446217⟩,
  ⟨4203814,4446110⟩,
  ⟨4203701,4446002⟩,
  ⟨4203587,4445894⟩,
  ⟨4203474,4445786⟩,
  ⟨4203361,4445679⟩,
  ⟨4203247,4445571⟩,
  ⟨4203134,4445463⟩,
  ⟨4203021,4445356⟩,
  ⟨4202907,4445248⟩,
  ⟨4202794,4445141⟩,
  ⟨4202681,4445033⟩,
  ⟨4202568,4444925⟩
]

theorem screenB599700Block03968_04000 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03968 screenB599700Boundary04000 screenB599700Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 3968 screenB599700Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04000_04032 : List CellEndpoint := [
  ⟨4202455,4444818⟩,
  ⟨4202342,4444710⟩,
  ⟨4202229,4444603⟩,
  ⟨4202116,4444496⟩,
  ⟨4202003,4444388⟩,
  ⟨4201890,4444281⟩,
  ⟨4201777,4444173⟩,
  ⟨4201664,4444066⟩,
  ⟨4201551,4443959⟩,
  ⟨4201438,4443851⟩,
  ⟨4201325,4443744⟩,
  ⟨4201212,4443637⟩,
  ⟨4201099,4443530⟩,
  ⟨4200986,4443423⟩,
  ⟨4200874,4443315⟩,
  ⟨4200761,4443208⟩,
  ⟨4200648,4443101⟩,
  ⟨4200535,4442994⟩,
  ⟨4200423,4442887⟩,
  ⟨4200310,4442780⟩,
  ⟨4200197,4442673⟩,
  ⟨4200085,4442566⟩,
  ⟨4199972,4442459⟩,
  ⟨4199860,4442352⟩,
  ⟨4199747,4442245⟩,
  ⟨4199635,4442138⟩,
  ⟨4199522,4442031⟩,
  ⟨4199410,4441924⟩,
  ⟨4199297,4441818⟩,
  ⟨4199185,4441711⟩,
  ⟨4199073,4441604⟩,
  ⟨4198960,4441497⟩
]

theorem screenB599700Block04000_04032 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04000 screenB599700Boundary04032 screenB599700Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4000 screenB599700Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04032_04064 : List CellEndpoint := [
  ⟨4198848,4441391⟩,
  ⟨4198736,4441284⟩,
  ⟨4198623,4441177⟩,
  ⟨4198511,4441070⟩,
  ⟨4198399,4440964⟩,
  ⟨4198287,4440857⟩,
  ⟨4198174,4440751⟩,
  ⟨4198062,4440644⟩,
  ⟨4197950,4440538⟩,
  ⟨4197838,4440431⟩,
  ⟨4197726,4440325⟩,
  ⟨4197614,4440218⟩,
  ⟨4197502,4440112⟩,
  ⟨4197390,4440005⟩,
  ⟨4197278,4439899⟩,
  ⟨4197166,4439792⟩,
  ⟨4197054,4439686⟩,
  ⟨4196942,4439580⟩,
  ⟨4196830,4439473⟩,
  ⟨4196719,4439367⟩,
  ⟨4196607,4439261⟩,
  ⟨4196495,4439155⟩,
  ⟨4196383,4439048⟩,
  ⟨4196271,4438942⟩,
  ⟨4196160,4438836⟩,
  ⟨4196048,4438730⟩,
  ⟨4195936,4438624⟩,
  ⟨4195825,4438518⟩,
  ⟨4195713,4438412⟩,
  ⟨4195601,4438306⟩,
  ⟨4195490,4438200⟩,
  ⟨4195378,4438094⟩
]

theorem screenB599700Block04032_04064 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04032 screenB599700Boundary04064 screenB599700Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4032 screenB599700Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows04064_04096 : List CellEndpoint := [
  ⟨4195267,4437988⟩,
  ⟨4195155,4437882⟩,
  ⟨4195044,4437776⟩,
  ⟨4194932,4437670⟩,
  ⟨4194821,4437564⟩,
  ⟨4194709,4437458⟩,
  ⟨4194598,4437352⟩,
  ⟨4194487,4437247⟩,
  ⟨4194375,4437141⟩,
  ⟨4194264,4437035⟩,
  ⟨4194153,4436929⟩,
  ⟨4194042,4436824⟩,
  ⟨4193930,4436718⟩,
  ⟨4193819,4436612⟩,
  ⟨4193708,4436507⟩,
  ⟨4193597,4436401⟩,
  ⟨4193486,4436296⟩,
  ⟨4193375,4436190⟩,
  ⟨4193263,4436084⟩,
  ⟨4193152,4435979⟩,
  ⟨4193041,4435873⟩,
  ⟨4192930,4435768⟩,
  ⟨4192819,4435663⟩,
  ⟨4192708,4435557⟩,
  ⟨4192598,4435452⟩,
  ⟨4192487,4435346⟩,
  ⟨4192376,4435241⟩,
  ⟨4192265,4435136⟩,
  ⟨4192154,4435030⟩,
  ⟨4192043,4434925⟩,
  ⟨4191932,4434820⟩,
  ⟨4191822,4434715⟩
]

theorem screenB599700Block04064_04096 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04064 screenB599700Boundary04096 screenB599700Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 491000 200 184 2200000 4064 screenB599700Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB599700Rows03072_03136 : List CellEndpoint := screenB599700Rows03072_03104++screenB599700Rows03104_03136
theorem screenB599700Block03072_03136 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03072 screenB599700Boundary03136 screenB599700Rows03072_03136 :=
  screenB599700Block03072_03104.append screenB599700Block03104_03136

def screenB599700Rows03136_03200 : List CellEndpoint := screenB599700Rows03136_03168++screenB599700Rows03168_03200
theorem screenB599700Block03136_03200 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03136 screenB599700Boundary03200 screenB599700Rows03136_03200 :=
  screenB599700Block03136_03168.append screenB599700Block03168_03200

def screenB599700Rows03072_03200 : List CellEndpoint := screenB599700Rows03072_03136++screenB599700Rows03136_03200
theorem screenB599700Block03072_03200 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03072 screenB599700Boundary03200 screenB599700Rows03072_03200 :=
  screenB599700Block03072_03136.append screenB599700Block03136_03200

def screenB599700Rows03200_03264 : List CellEndpoint := screenB599700Rows03200_03232++screenB599700Rows03232_03264
theorem screenB599700Block03200_03264 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03200 screenB599700Boundary03264 screenB599700Rows03200_03264 :=
  screenB599700Block03200_03232.append screenB599700Block03232_03264

def screenB599700Rows03264_03328 : List CellEndpoint := screenB599700Rows03264_03296++screenB599700Rows03296_03328
theorem screenB599700Block03264_03328 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03264 screenB599700Boundary03328 screenB599700Rows03264_03328 :=
  screenB599700Block03264_03296.append screenB599700Block03296_03328

def screenB599700Rows03200_03328 : List CellEndpoint := screenB599700Rows03200_03264++screenB599700Rows03264_03328
theorem screenB599700Block03200_03328 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03200 screenB599700Boundary03328 screenB599700Rows03200_03328 :=
  screenB599700Block03200_03264.append screenB599700Block03264_03328

def screenB599700Rows03072_03328 : List CellEndpoint := screenB599700Rows03072_03200++screenB599700Rows03200_03328
theorem screenB599700Block03072_03328 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03072 screenB599700Boundary03328 screenB599700Rows03072_03328 :=
  screenB599700Block03072_03200.append screenB599700Block03200_03328

def screenB599700Rows03328_03392 : List CellEndpoint := screenB599700Rows03328_03360++screenB599700Rows03360_03392
theorem screenB599700Block03328_03392 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03328 screenB599700Boundary03392 screenB599700Rows03328_03392 :=
  screenB599700Block03328_03360.append screenB599700Block03360_03392

def screenB599700Rows03392_03456 : List CellEndpoint := screenB599700Rows03392_03424++screenB599700Rows03424_03456
theorem screenB599700Block03392_03456 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03392 screenB599700Boundary03456 screenB599700Rows03392_03456 :=
  screenB599700Block03392_03424.append screenB599700Block03424_03456

def screenB599700Rows03328_03456 : List CellEndpoint := screenB599700Rows03328_03392++screenB599700Rows03392_03456
theorem screenB599700Block03328_03456 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03328 screenB599700Boundary03456 screenB599700Rows03328_03456 :=
  screenB599700Block03328_03392.append screenB599700Block03392_03456

def screenB599700Rows03456_03520 : List CellEndpoint := screenB599700Rows03456_03488++screenB599700Rows03488_03520
theorem screenB599700Block03456_03520 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03456 screenB599700Boundary03520 screenB599700Rows03456_03520 :=
  screenB599700Block03456_03488.append screenB599700Block03488_03520

def screenB599700Rows03520_03584 : List CellEndpoint := screenB599700Rows03520_03552++screenB599700Rows03552_03584
theorem screenB599700Block03520_03584 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03520 screenB599700Boundary03584 screenB599700Rows03520_03584 :=
  screenB599700Block03520_03552.append screenB599700Block03552_03584

def screenB599700Rows03456_03584 : List CellEndpoint := screenB599700Rows03456_03520++screenB599700Rows03520_03584
theorem screenB599700Block03456_03584 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03456 screenB599700Boundary03584 screenB599700Rows03456_03584 :=
  screenB599700Block03456_03520.append screenB599700Block03520_03584

def screenB599700Rows03328_03584 : List CellEndpoint := screenB599700Rows03328_03456++screenB599700Rows03456_03584
theorem screenB599700Block03328_03584 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03328 screenB599700Boundary03584 screenB599700Rows03328_03584 :=
  screenB599700Block03328_03456.append screenB599700Block03456_03584

def screenB599700Rows03072_03584 : List CellEndpoint := screenB599700Rows03072_03328++screenB599700Rows03328_03584
theorem screenB599700Block03072_03584 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03072 screenB599700Boundary03584 screenB599700Rows03072_03584 :=
  screenB599700Block03072_03328.append screenB599700Block03328_03584

def screenB599700Rows03584_03648 : List CellEndpoint := screenB599700Rows03584_03616++screenB599700Rows03616_03648
theorem screenB599700Block03584_03648 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03584 screenB599700Boundary03648 screenB599700Rows03584_03648 :=
  screenB599700Block03584_03616.append screenB599700Block03616_03648

def screenB599700Rows03648_03712 : List CellEndpoint := screenB599700Rows03648_03680++screenB599700Rows03680_03712
theorem screenB599700Block03648_03712 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03648 screenB599700Boundary03712 screenB599700Rows03648_03712 :=
  screenB599700Block03648_03680.append screenB599700Block03680_03712

def screenB599700Rows03584_03712 : List CellEndpoint := screenB599700Rows03584_03648++screenB599700Rows03648_03712
theorem screenB599700Block03584_03712 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03584 screenB599700Boundary03712 screenB599700Rows03584_03712 :=
  screenB599700Block03584_03648.append screenB599700Block03648_03712

def screenB599700Rows03712_03776 : List CellEndpoint := screenB599700Rows03712_03744++screenB599700Rows03744_03776
theorem screenB599700Block03712_03776 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03712 screenB599700Boundary03776 screenB599700Rows03712_03776 :=
  screenB599700Block03712_03744.append screenB599700Block03744_03776

def screenB599700Rows03776_03840 : List CellEndpoint := screenB599700Rows03776_03808++screenB599700Rows03808_03840
theorem screenB599700Block03776_03840 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03776 screenB599700Boundary03840 screenB599700Rows03776_03840 :=
  screenB599700Block03776_03808.append screenB599700Block03808_03840

def screenB599700Rows03712_03840 : List CellEndpoint := screenB599700Rows03712_03776++screenB599700Rows03776_03840
theorem screenB599700Block03712_03840 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03712 screenB599700Boundary03840 screenB599700Rows03712_03840 :=
  screenB599700Block03712_03776.append screenB599700Block03776_03840

def screenB599700Rows03584_03840 : List CellEndpoint := screenB599700Rows03584_03712++screenB599700Rows03712_03840
theorem screenB599700Block03584_03840 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03584 screenB599700Boundary03840 screenB599700Rows03584_03840 :=
  screenB599700Block03584_03712.append screenB599700Block03712_03840

def screenB599700Rows03840_03904 : List CellEndpoint := screenB599700Rows03840_03872++screenB599700Rows03872_03904
theorem screenB599700Block03840_03904 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03840 screenB599700Boundary03904 screenB599700Rows03840_03904 :=
  screenB599700Block03840_03872.append screenB599700Block03872_03904

def screenB599700Rows03904_03968 : List CellEndpoint := screenB599700Rows03904_03936++screenB599700Rows03936_03968
theorem screenB599700Block03904_03968 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03904 screenB599700Boundary03968 screenB599700Rows03904_03968 :=
  screenB599700Block03904_03936.append screenB599700Block03936_03968

def screenB599700Rows03840_03968 : List CellEndpoint := screenB599700Rows03840_03904++screenB599700Rows03904_03968
theorem screenB599700Block03840_03968 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03840 screenB599700Boundary03968 screenB599700Rows03840_03968 :=
  screenB599700Block03840_03904.append screenB599700Block03904_03968

def screenB599700Rows03968_04032 : List CellEndpoint := screenB599700Rows03968_04000++screenB599700Rows04000_04032
theorem screenB599700Block03968_04032 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03968 screenB599700Boundary04032 screenB599700Rows03968_04032 :=
  screenB599700Block03968_04000.append screenB599700Block04000_04032

def screenB599700Rows04032_04096 : List CellEndpoint := screenB599700Rows04032_04064++screenB599700Rows04064_04096
theorem screenB599700Block04032_04096 : GridCertificateBlock screenB599700Parameters screenB599700Boundary04032 screenB599700Boundary04096 screenB599700Rows04032_04096 :=
  screenB599700Block04032_04064.append screenB599700Block04064_04096

def screenB599700Rows03968_04096 : List CellEndpoint := screenB599700Rows03968_04032++screenB599700Rows04032_04096
theorem screenB599700Block03968_04096 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03968 screenB599700Boundary04096 screenB599700Rows03968_04096 :=
  screenB599700Block03968_04032.append screenB599700Block04032_04096

def screenB599700Rows03840_04096 : List CellEndpoint := screenB599700Rows03840_03968++screenB599700Rows03968_04096
theorem screenB599700Block03840_04096 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03840 screenB599700Boundary04096 screenB599700Rows03840_04096 :=
  screenB599700Block03840_03968.append screenB599700Block03968_04096

def screenB599700Rows03584_04096 : List CellEndpoint := screenB599700Rows03584_03840++screenB599700Rows03840_04096
theorem screenB599700Block03584_04096 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03584 screenB599700Boundary04096 screenB599700Rows03584_04096 :=
  screenB599700Block03584_03840.append screenB599700Block03840_04096

def screenB599700Rows03072_04096 : List CellEndpoint := screenB599700Rows03072_03584++screenB599700Rows03584_04096
theorem screenB599700Block03072_04096 : GridCertificateBlock screenB599700Parameters screenB599700Boundary03072 screenB599700Boundary04096 screenB599700Rows03072_04096 :=
  screenB599700Block03072_03584.append screenB599700Block03584_04096

end V8.RealModel.ScreenGrid
