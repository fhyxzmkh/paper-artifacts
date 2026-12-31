import V8Math.ScreenB552400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB552400Rows03072_03104 : List CellEndpoint := [
  ⟨4302086,4539599⟩,
  ⟨4301942,4539461⟩,
  ⟨4301798,4539324⟩,
  ⟨4301654,4539187⟩,
  ⟨4301510,4539050⟩,
  ⟨4301366,4538913⟩,
  ⟨4301222,4538776⟩,
  ⟨4301078,4538639⟩,
  ⟨4300934,4538502⟩,
  ⟨4300790,4538365⟩,
  ⟨4300647,4538228⟩,
  ⟨4300503,4538091⟩,
  ⟨4300359,4537954⟩,
  ⟨4300216,4537817⟩,
  ⟨4300072,4537681⟩,
  ⟨4299928,4537544⟩,
  ⟨4299785,4537407⟩,
  ⟨4299641,4537271⟩,
  ⟨4299498,4537134⟩,
  ⟨4299355,4536998⟩,
  ⟨4299211,4536861⟩,
  ⟨4299068,4536725⟩,
  ⟨4298925,4536588⟩,
  ⟨4298781,4536452⟩,
  ⟨4298638,4536316⟩,
  ⟨4298495,4536179⟩,
  ⟨4298352,4536043⟩,
  ⟨4298209,4535907⟩,
  ⟨4298066,4535771⟩,
  ⟨4297923,4535635⟩,
  ⟨4297780,4535498⟩,
  ⟨4297637,4535362⟩
]

theorem screenB552400Block03072_03104 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03072 screenB552400Boundary03104 screenB552400Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3072 screenB552400Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03104_03136 : List CellEndpoint := [
  ⟨4297494,4535226⟩,
  ⟨4297352,4535090⟩,
  ⟨4297209,4534954⟩,
  ⟨4297066,4534819⟩,
  ⟨4296923,4534683⟩,
  ⟨4296781,4534547⟩,
  ⟨4296638,4534411⟩,
  ⟨4296496,4534275⟩,
  ⟨4296353,4534140⟩,
  ⟨4296211,4534004⟩,
  ⟨4296068,4533869⟩,
  ⟨4295926,4533733⟩,
  ⟨4295784,4533597⟩,
  ⟨4295641,4533462⟩,
  ⟨4295499,4533326⟩,
  ⟨4295357,4533191⟩,
  ⟨4295215,4533056⟩,
  ⟨4295072,4532920⟩,
  ⟨4294930,4532785⟩,
  ⟨4294788,4532650⟩,
  ⟨4294646,4532515⟩,
  ⟨4294504,4532379⟩,
  ⟨4294362,4532244⟩,
  ⟨4294220,4532109⟩,
  ⟨4294079,4531974⟩,
  ⟨4293937,4531839⟩,
  ⟨4293795,4531704⟩,
  ⟨4293653,4531569⟩,
  ⟨4293512,4531434⟩,
  ⟨4293370,4531300⟩,
  ⟨4293228,4531165⟩,
  ⟨4293087,4531030⟩
]

theorem screenB552400Block03104_03136 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03104 screenB552400Boundary03136 screenB552400Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3104 screenB552400Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03136_03168 : List CellEndpoint := [
  ⟨4292945,4530895⟩,
  ⟨4292804,4530760⟩,
  ⟨4292662,4530626⟩,
  ⟨4292521,4530491⟩,
  ⟨4292380,4530357⟩,
  ⟨4292238,4530222⟩,
  ⟨4292097,4530088⟩,
  ⟨4291956,4529953⟩,
  ⟨4291815,4529819⟩,
  ⟨4291673,4529684⟩,
  ⟨4291532,4529550⟩,
  ⟨4291391,4529416⟩,
  ⟨4291250,4529281⟩,
  ⟨4291109,4529147⟩,
  ⟨4290968,4529013⟩,
  ⟨4290827,4528879⟩,
  ⟨4290686,4528745⟩,
  ⟨4290546,4528611⟩,
  ⟨4290405,4528477⟩,
  ⟨4290264,4528343⟩,
  ⟨4290123,4528209⟩,
  ⟨4289983,4528075⟩,
  ⟨4289842,4527941⟩,
  ⟨4289701,4527807⟩,
  ⟨4289561,4527673⟩,
  ⟨4289420,4527539⟩,
  ⟨4289280,4527406⟩,
  ⟨4289140,4527272⟩,
  ⟨4288999,4527138⟩,
  ⟨4288859,4527005⟩,
  ⟨4288718,4526871⟩,
  ⟨4288578,4526738⟩
]

theorem screenB552400Block03136_03168 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03136 screenB552400Boundary03168 screenB552400Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3136 screenB552400Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03168_03200 : List CellEndpoint := [
  ⟨4288438,4526604⟩,
  ⟨4288298,4526471⟩,
  ⟨4288158,4526337⟩,
  ⟨4288018,4526204⟩,
  ⟨4287877,4526071⟩,
  ⟨4287737,4525937⟩,
  ⟨4287597,4525804⟩,
  ⟨4287458,4525671⟩,
  ⟨4287318,4525538⟩,
  ⟨4287178,4525404⟩,
  ⟨4287038,4525271⟩,
  ⟨4286898,4525138⟩,
  ⟨4286758,4525005⟩,
  ⟨4286619,4524872⟩,
  ⟨4286479,4524739⟩,
  ⟨4286339,4524606⟩,
  ⟨4286200,4524474⟩,
  ⟨4286060,4524341⟩,
  ⟨4285921,4524208⟩,
  ⟨4285781,4524075⟩,
  ⟨4285642,4523942⟩,
  ⟨4285502,4523810⟩,
  ⟨4285363,4523677⟩,
  ⟨4285224,4523544⟩,
  ⟨4285085,4523412⟩,
  ⟨4284945,4523279⟩,
  ⟨4284806,4523147⟩,
  ⟨4284667,4523014⟩,
  ⟨4284528,4522882⟩,
  ⟨4284389,4522750⟩,
  ⟨4284250,4522617⟩,
  ⟨4284111,4522485⟩
]

theorem screenB552400Block03168_03200 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03168 screenB552400Boundary03200 screenB552400Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3168 screenB552400Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03200_03232 : List CellEndpoint := [
  ⟨4283972,4522353⟩,
  ⟨4283833,4522220⟩,
  ⟨4283694,4522088⟩,
  ⟨4283555,4521956⟩,
  ⟨4283416,4521824⟩,
  ⟨4283278,4521692⟩,
  ⟨4283139,4521560⟩,
  ⟨4283000,4521428⟩,
  ⟨4282861,4521296⟩,
  ⟨4282723,4521164⟩,
  ⟨4282584,4521032⟩,
  ⟨4282446,4520900⟩,
  ⟨4282307,4520768⟩,
  ⟨4282169,4520637⟩,
  ⟨4282030,4520505⟩,
  ⟨4281892,4520373⟩,
  ⟨4281754,4520241⟩,
  ⟨4281615,4520110⟩,
  ⟨4281477,4519978⟩,
  ⟨4281339,4519847⟩,
  ⟨4281201,4519715⟩,
  ⟨4281063,4519584⟩,
  ⟨4280925,4519452⟩,
  ⟨4280787,4519321⟩,
  ⟨4280648,4519189⟩,
  ⟨4280511,4519058⟩,
  ⟨4280373,4518927⟩,
  ⟨4280235,4518796⟩,
  ⟨4280097,4518664⟩,
  ⟨4279959,4518533⟩,
  ⟨4279821,4518402⟩,
  ⟨4279683,4518271⟩
]

theorem screenB552400Block03200_03232 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03200 screenB552400Boundary03232 screenB552400Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3200 screenB552400Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03232_03264 : List CellEndpoint := [
  ⟨4279546,4518140⟩,
  ⟨4279408,4518009⟩,
  ⟨4279270,4517878⟩,
  ⟨4279133,4517747⟩,
  ⟨4278995,4517616⟩,
  ⟨4278858,4517485⟩,
  ⟨4278720,4517354⟩,
  ⟨4278583,4517223⟩,
  ⟨4278445,4517093⟩,
  ⟨4278308,4516962⟩,
  ⟨4278171,4516831⟩,
  ⟨4278033,4516700⟩,
  ⟨4277896,4516570⟩,
  ⟨4277759,4516439⟩,
  ⟨4277622,4516309⟩,
  ⟨4277485,4516178⟩,
  ⟨4277348,4516048⟩,
  ⟨4277211,4515917⟩,
  ⟨4277073,4515787⟩,
  ⟨4276936,4515656⟩,
  ⟨4276800,4515526⟩,
  ⟨4276663,4515396⟩,
  ⟨4276526,4515265⟩,
  ⟨4276389,4515135⟩,
  ⟨4276252,4515005⟩,
  ⟨4276115,4514875⟩,
  ⟨4275979,4514745⟩,
  ⟨4275842,4514615⟩,
  ⟨4275705,4514485⟩,
  ⟨4275569,4514355⟩,
  ⟨4275432,4514225⟩,
  ⟨4275296,4514095⟩
]

theorem screenB552400Block03232_03264 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03232 screenB552400Boundary03264 screenB552400Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3232 screenB552400Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03264_03296 : List CellEndpoint := [
  ⟨4275159,4513965⟩,
  ⟨4275023,4513835⟩,
  ⟨4274886,4513705⟩,
  ⟨4274750,4513575⟩,
  ⟨4274614,4513446⟩,
  ⟨4274477,4513316⟩,
  ⟨4274341,4513186⟩,
  ⟨4274205,4513057⟩,
  ⟨4274069,4512927⟩,
  ⟨4273932,4512797⟩,
  ⟨4273796,4512668⟩,
  ⟨4273660,4512538⟩,
  ⟨4273524,4512409⟩,
  ⟨4273388,4512279⟩,
  ⟨4273252,4512150⟩,
  ⟨4273116,4512021⟩,
  ⟨4272980,4511891⟩,
  ⟨4272845,4511762⟩,
  ⟨4272709,4511633⟩,
  ⟨4272573,4511504⟩,
  ⟨4272437,4511374⟩,
  ⟨4272302,4511245⟩,
  ⟨4272166,4511116⟩,
  ⟨4272030,4510987⟩,
  ⟨4271895,4510858⟩,
  ⟨4271759,4510729⟩,
  ⟨4271624,4510600⟩,
  ⟨4271488,4510471⟩,
  ⟨4271353,4510342⟩,
  ⟨4271217,4510214⟩,
  ⟨4271082,4510085⟩,
  ⟨4270947,4509956⟩
]

theorem screenB552400Block03264_03296 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03264 screenB552400Boundary03296 screenB552400Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3264 screenB552400Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03296_03328 : List CellEndpoint := [
  ⟨4270811,4509827⟩,
  ⟨4270676,4509698⟩,
  ⟨4270541,4509570⟩,
  ⟨4270406,4509441⟩,
  ⟨4270271,4509313⟩,
  ⟨4270135,4509184⟩,
  ⟨4270000,4509055⟩,
  ⟨4269865,4508927⟩,
  ⟨4269730,4508798⟩,
  ⟨4269595,4508670⟩,
  ⟨4269460,4508542⟩,
  ⟨4269326,4508413⟩,
  ⟨4269191,4508285⟩,
  ⟨4269056,4508157⟩,
  ⟨4268921,4508028⟩,
  ⟨4268786,4507900⟩,
  ⟨4268652,4507772⟩,
  ⟨4268517,4507644⟩,
  ⟨4268382,4507516⟩,
  ⟨4268248,4507388⟩,
  ⟨4268113,4507260⟩,
  ⟨4267979,4507132⟩,
  ⟨4267844,4507004⟩,
  ⟨4267710,4506876⟩,
  ⟨4267575,4506748⟩,
  ⟨4267441,4506620⟩,
  ⟨4267307,4506492⟩,
  ⟨4267172,4506364⟩,
  ⟨4267038,4506237⟩,
  ⟨4266904,4506109⟩,
  ⟨4266770,4505981⟩,
  ⟨4266636,4505854⟩
]

theorem screenB552400Block03296_03328 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03296 screenB552400Boundary03328 screenB552400Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3296 screenB552400Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03328_03360 : List CellEndpoint := [
  ⟨4266502,4505726⟩,
  ⟨4266367,4505598⟩,
  ⟨4266233,4505471⟩,
  ⟨4266099,4505343⟩,
  ⟨4265965,4505216⟩,
  ⟨4265832,4505088⟩,
  ⟨4265698,4504961⟩,
  ⟨4265564,4504834⟩,
  ⟨4265430,4504706⟩,
  ⟨4265296,4504579⟩,
  ⟨4265162,4504452⟩,
  ⟨4265029,4504325⟩,
  ⟨4264895,4504197⟩,
  ⟨4264761,4504070⟩,
  ⟨4264628,4503943⟩,
  ⟨4264494,4503816⟩,
  ⟨4264361,4503689⟩,
  ⟨4264227,4503562⟩,
  ⟨4264094,4503435⟩,
  ⟨4263960,4503308⟩,
  ⟨4263827,4503181⟩,
  ⟨4263694,4503054⟩,
  ⟨4263560,4502927⟩,
  ⟨4263427,4502800⟩,
  ⟨4263294,4502674⟩,
  ⟨4263161,4502547⟩,
  ⟨4263027,4502420⟩,
  ⟨4262894,4502294⟩,
  ⟨4262761,4502167⟩,
  ⟨4262628,4502040⟩,
  ⟨4262495,4501914⟩,
  ⟨4262362,4501787⟩
]

theorem screenB552400Block03328_03360 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03328 screenB552400Boundary03360 screenB552400Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3328 screenB552400Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03360_03392 : List CellEndpoint := [
  ⟨4262229,4501661⟩,
  ⟨4262096,4501534⟩,
  ⟨4261963,4501408⟩,
  ⟨4261830,4501281⟩,
  ⟨4261698,4501155⟩,
  ⟨4261565,4501029⟩,
  ⟨4261432,4500902⟩,
  ⟨4261299,4500776⟩,
  ⟨4261167,4500650⟩,
  ⟨4261034,4500524⟩,
  ⟨4260901,4500398⟩,
  ⟨4260769,4500271⟩,
  ⟨4260636,4500145⟩,
  ⟨4260504,4500019⟩,
  ⟨4260371,4499893⟩,
  ⟨4260239,4499767⟩,
  ⟨4260107,4499641⟩,
  ⟨4259974,4499515⟩,
  ⟨4259842,4499389⟩,
  ⟨4259710,4499264⟩,
  ⟨4259577,4499138⟩,
  ⟨4259445,4499012⟩,
  ⟨4259313,4498886⟩,
  ⟨4259181,4498761⟩,
  ⟨4259049,4498635⟩,
  ⟨4258917,4498509⟩,
  ⟨4258785,4498384⟩,
  ⟨4258653,4498258⟩,
  ⟨4258521,4498132⟩,
  ⟨4258389,4498007⟩,
  ⟨4258257,4497881⟩,
  ⟨4258125,4497756⟩
]

theorem screenB552400Block03360_03392 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03360 screenB552400Boundary03392 screenB552400Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3360 screenB552400Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03392_03424 : List CellEndpoint := [
  ⟨4257993,4497631⟩,
  ⟨4257861,4497505⟩,
  ⟨4257730,4497380⟩,
  ⟨4257598,4497255⟩,
  ⟨4257466,4497129⟩,
  ⟨4257335,4497004⟩,
  ⟨4257203,4496879⟩,
  ⟨4257071,4496754⟩,
  ⟨4256940,4496629⟩,
  ⟨4256808,4496503⟩,
  ⟨4256677,4496378⟩,
  ⟨4256545,4496253⟩,
  ⟨4256414,4496128⟩,
  ⟨4256283,4496003⟩,
  ⟨4256151,4495878⟩,
  ⟨4256020,4495753⟩,
  ⟨4255889,4495629⟩,
  ⟨4255758,4495504⟩,
  ⟨4255626,4495379⟩,
  ⟨4255495,4495254⟩,
  ⟨4255364,4495129⟩,
  ⟨4255233,4495005⟩,
  ⟨4255102,4494880⟩,
  ⟨4254971,4494755⟩,
  ⟨4254840,4494631⟩,
  ⟨4254709,4494506⟩,
  ⟨4254578,4494382⟩,
  ⟨4254447,4494257⟩,
  ⟨4254316,4494133⟩,
  ⟨4254186,4494008⟩,
  ⟨4254055,4493884⟩,
  ⟨4253924,4493759⟩
]

theorem screenB552400Block03392_03424 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03392 screenB552400Boundary03424 screenB552400Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3392 screenB552400Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03424_03456 : List CellEndpoint := [
  ⟨4253793,4493635⟩,
  ⟨4253663,4493511⟩,
  ⟨4253532,4493386⟩,
  ⟨4253401,4493262⟩,
  ⟨4253271,4493138⟩,
  ⟨4253140,4493014⟩,
  ⟨4253010,4492890⟩,
  ⟨4252879,4492766⟩,
  ⟨4252749,4492642⟩,
  ⟨4252618,4492517⟩,
  ⟨4252488,4492393⟩,
  ⟨4252358,4492269⟩,
  ⟨4252228,4492146⟩,
  ⟨4252097,4492022⟩,
  ⟨4251967,4491898⟩,
  ⟨4251837,4491774⟩,
  ⟨4251707,4491650⟩,
  ⟨4251577,4491526⟩,
  ⟨4251446,4491403⟩,
  ⟨4251316,4491279⟩,
  ⟨4251186,4491155⟩,
  ⟨4251056,4491031⟩,
  ⟨4250926,4490908⟩,
  ⟨4250797,4490784⟩,
  ⟨4250667,4490661⟩,
  ⟨4250537,4490537⟩,
  ⟨4250407,4490414⟩,
  ⟨4250277,4490290⟩,
  ⟨4250147,4490167⟩,
  ⟨4250018,4490043⟩,
  ⟨4249888,4489920⟩,
  ⟨4249758,4489797⟩
]

theorem screenB552400Block03424_03456 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03424 screenB552400Boundary03456 screenB552400Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3424 screenB552400Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03456_03488 : List CellEndpoint := [
  ⟨4249629,4489673⟩,
  ⟨4249499,4489550⟩,
  ⟨4249370,4489427⟩,
  ⟨4249240,4489304⟩,
  ⟨4249111,4489181⟩,
  ⟨4248981,4489058⟩,
  ⟨4248852,4488934⟩,
  ⟨4248722,4488811⟩,
  ⟨4248593,4488688⟩,
  ⟨4248464,4488565⟩,
  ⟨4248334,4488442⟩,
  ⟨4248205,4488319⟩,
  ⟨4248076,4488197⟩,
  ⟨4247947,4488074⟩,
  ⟨4247818,4487951⟩,
  ⟨4247689,4487828⟩,
  ⟨4247560,4487705⟩,
  ⟨4247430,4487582⟩,
  ⟨4247301,4487460⟩,
  ⟨4247173,4487337⟩,
  ⟨4247044,4487214⟩,
  ⟨4246915,4487092⟩,
  ⟨4246786,4486969⟩,
  ⟨4246657,4486847⟩,
  ⟨4246528,4486724⟩,
  ⟨4246399,4486602⟩,
  ⟨4246271,4486479⟩,
  ⟨4246142,4486357⟩,
  ⟨4246013,4486234⟩,
  ⟨4245885,4486112⟩,
  ⟨4245756,4485990⟩,
  ⟨4245627,4485868⟩
]

theorem screenB552400Block03456_03488 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03456 screenB552400Boundary03488 screenB552400Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3456 screenB552400Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03488_03520 : List CellEndpoint := [
  ⟨4245499,4485745⟩,
  ⟨4245370,4485623⟩,
  ⟨4245242,4485501⟩,
  ⟨4245113,4485379⟩,
  ⟨4244985,4485257⟩,
  ⟨4244857,4485134⟩,
  ⟨4244728,4485012⟩,
  ⟨4244600,4484890⟩,
  ⟨4244472,4484768⟩,
  ⟨4244344,4484646⟩,
  ⟨4244215,4484524⟩,
  ⟨4244087,4484403⟩,
  ⟨4243959,4484281⟩,
  ⟨4243831,4484159⟩,
  ⟨4243703,4484037⟩,
  ⟨4243575,4483915⟩,
  ⟨4243447,4483793⟩,
  ⟨4243319,4483672⟩,
  ⟨4243191,4483550⟩,
  ⟨4243063,4483428⟩,
  ⟨4242935,4483307⟩,
  ⟨4242807,4483185⟩,
  ⟨4242679,4483064⟩,
  ⟨4242552,4482942⟩,
  ⟨4242424,4482821⟩,
  ⟨4242296,4482699⟩,
  ⟨4242169,4482578⟩,
  ⟨4242041,4482456⟩,
  ⟨4241913,4482335⟩,
  ⟨4241786,4482214⟩,
  ⟨4241658,4482092⟩,
  ⟨4241531,4481971⟩
]

theorem screenB552400Block03488_03520 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03488 screenB552400Boundary03520 screenB552400Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3488 screenB552400Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03520_03552 : List CellEndpoint := [
  ⟨4241403,4481850⟩,
  ⟨4241276,4481729⟩,
  ⟨4241148,4481607⟩,
  ⟨4241021,4481486⟩,
  ⟨4240894,4481365⟩,
  ⟨4240766,4481244⟩,
  ⟨4240639,4481123⟩,
  ⟨4240512,4481002⟩,
  ⟨4240384,4480881⟩,
  ⟨4240257,4480760⟩,
  ⟨4240130,4480639⟩,
  ⟨4240003,4480518⟩,
  ⟨4239876,4480397⟩,
  ⟨4239749,4480276⟩,
  ⟨4239622,4480156⟩,
  ⟨4239495,4480035⟩,
  ⟨4239368,4479914⟩,
  ⟨4239241,4479793⟩,
  ⟨4239114,4479673⟩,
  ⟨4238987,4479552⟩,
  ⟨4238860,4479431⟩,
  ⟨4238734,4479311⟩,
  ⟨4238607,4479190⟩,
  ⟨4238480,4479070⟩,
  ⟨4238353,4478949⟩,
  ⟨4238227,4478829⟩,
  ⟨4238100,4478708⟩,
  ⟨4237973,4478588⟩,
  ⟨4237847,4478468⟩,
  ⟨4237720,4478347⟩,
  ⟨4237594,4478227⟩,
  ⟨4237467,4478107⟩
]

theorem screenB552400Block03520_03552 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03520 screenB552400Boundary03552 screenB552400Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3520 screenB552400Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03552_03584 : List CellEndpoint := [
  ⟨4237341,4477986⟩,
  ⟨4237214,4477866⟩,
  ⟨4237088,4477746⟩,
  ⟨4236962,4477626⟩,
  ⟨4236835,4477506⟩,
  ⟨4236709,4477386⟩,
  ⟨4236583,4477266⟩,
  ⟨4236457,4477146⟩,
  ⟨4236330,4477026⟩,
  ⟨4236204,4476906⟩,
  ⟨4236078,4476786⟩,
  ⟨4235952,4476666⟩,
  ⟨4235826,4476546⟩,
  ⟨4235700,4476426⟩,
  ⟨4235574,4476306⟩,
  ⟨4235448,4476186⟩,
  ⟨4235322,4476067⟩,
  ⟨4235196,4475947⟩,
  ⟨4235070,4475827⟩,
  ⟨4234944,4475708⟩,
  ⟨4234819,4475588⟩,
  ⟨4234693,4475468⟩,
  ⟨4234567,4475349⟩,
  ⟨4234441,4475229⟩,
  ⟨4234316,4475110⟩,
  ⟨4234190,4474990⟩,
  ⟨4234065,4474871⟩,
  ⟨4233939,4474751⟩,
  ⟨4233813,4474632⟩,
  ⟨4233688,4474513⟩,
  ⟨4233562,4474393⟩,
  ⟨4233437,4474274⟩
]

theorem screenB552400Block03552_03584 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03552 screenB552400Boundary03584 screenB552400Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3552 screenB552400Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03584_03616 : List CellEndpoint := [
  ⟨4233311,4474155⟩,
  ⟨4233186,4474036⟩,
  ⟨4233061,4473916⟩,
  ⟨4232935,4473797⟩,
  ⟨4232810,4473678⟩,
  ⟨4232685,4473559⟩,
  ⟨4232560,4473440⟩,
  ⟨4232434,4473321⟩,
  ⟨4232309,4473202⟩,
  ⟨4232184,4473083⟩,
  ⟨4232059,4472964⟩,
  ⟨4231934,4472845⟩,
  ⟨4231809,4472726⟩,
  ⟨4231684,4472607⟩,
  ⟨4231559,4472488⟩,
  ⟨4231434,4472369⟩,
  ⟨4231309,4472251⟩,
  ⟨4231184,4472132⟩,
  ⟨4231059,4472013⟩,
  ⟨4230934,4471894⟩,
  ⟨4230810,4471776⟩,
  ⟨4230685,4471657⟩,
  ⟨4230560,4471539⟩,
  ⟨4230435,4471420⟩,
  ⟨4230311,4471301⟩,
  ⟨4230186,4471183⟩,
  ⟨4230061,4471064⟩,
  ⟨4229937,4470946⟩,
  ⟨4229812,4470828⟩,
  ⟨4229688,4470709⟩,
  ⟨4229563,4470591⟩,
  ⟨4229439,4470472⟩
]

theorem screenB552400Block03584_03616 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03584 screenB552400Boundary03616 screenB552400Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3584 screenB552400Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03616_03648 : List CellEndpoint := [
  ⟨4229314,4470354⟩,
  ⟨4229190,4470236⟩,
  ⟨4229066,4470118⟩,
  ⟨4228941,4469999⟩,
  ⟨4228817,4469881⟩,
  ⟨4228693,4469763⟩,
  ⟨4228569,4469645⟩,
  ⟨4228444,4469527⟩,
  ⟨4228320,4469409⟩,
  ⟨4228196,4469291⟩,
  ⟨4228072,4469173⟩,
  ⟨4227948,4469055⟩,
  ⟨4227824,4468937⟩,
  ⟨4227700,4468819⟩,
  ⟨4227576,4468701⟩,
  ⟨4227452,4468583⟩,
  ⟨4227328,4468465⟩,
  ⟨4227204,4468348⟩,
  ⟨4227080,4468230⟩,
  ⟨4226956,4468112⟩,
  ⟨4226833,4467994⟩,
  ⟨4226709,4467877⟩,
  ⟨4226585,4467759⟩,
  ⟨4226461,4467641⟩,
  ⟨4226338,4467524⟩,
  ⟨4226214,4467406⟩,
  ⟨4226090,4467289⟩,
  ⟨4225967,4467171⟩,
  ⟨4225843,4467054⟩,
  ⟨4225720,4466936⟩,
  ⟨4225596,4466819⟩,
  ⟨4225473,4466701⟩
]

theorem screenB552400Block03616_03648 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03616 screenB552400Boundary03648 screenB552400Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3616 screenB552400Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03648_03680 : List CellEndpoint := [
  ⟨4225349,4466584⟩,
  ⟨4225226,4466467⟩,
  ⟨4225103,4466349⟩,
  ⟨4224979,4466232⟩,
  ⟨4224856,4466115⟩,
  ⟨4224733,4465998⟩,
  ⟨4224609,4465881⟩,
  ⟨4224486,4465763⟩,
  ⟨4224363,4465646⟩,
  ⟨4224240,4465529⟩,
  ⟨4224117,4465412⟩,
  ⟨4223994,4465295⟩,
  ⟨4223870,4465178⟩,
  ⟨4223747,4465061⟩,
  ⟨4223624,4464944⟩,
  ⟨4223501,4464827⟩,
  ⟨4223378,4464710⟩,
  ⟨4223256,4464594⟩,
  ⟨4223133,4464477⟩,
  ⟨4223010,4464360⟩,
  ⟨4222887,4464243⟩,
  ⟨4222764,4464126⟩,
  ⟨4222641,4464010⟩,
  ⟨4222519,4463893⟩,
  ⟨4222396,4463776⟩,
  ⟨4222273,4463660⟩,
  ⟨4222151,4463543⟩,
  ⟨4222028,4463427⟩,
  ⟨4221905,4463310⟩,
  ⟨4221783,4463193⟩,
  ⟨4221660,4463077⟩,
  ⟨4221538,4462961⟩
]

theorem screenB552400Block03648_03680 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03648 screenB552400Boundary03680 screenB552400Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3648 screenB552400Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03680_03712 : List CellEndpoint := [
  ⟨4221415,4462844⟩,
  ⟨4221293,4462728⟩,
  ⟨4221171,4462611⟩,
  ⟨4221048,4462495⟩,
  ⟨4220926,4462379⟩,
  ⟨4220803,4462262⟩,
  ⟨4220681,4462146⟩,
  ⟨4220559,4462030⟩,
  ⟨4220437,4461914⟩,
  ⟨4220315,4461798⟩,
  ⟨4220192,4461681⟩,
  ⟨4220070,4461565⟩,
  ⟨4219948,4461449⟩,
  ⟨4219826,4461333⟩,
  ⟨4219704,4461217⟩,
  ⟨4219582,4461101⟩,
  ⟨4219460,4460985⟩,
  ⟨4219338,4460869⟩,
  ⟨4219216,4460753⟩,
  ⟨4219094,4460637⟩,
  ⟨4218972,4460522⟩,
  ⟨4218850,4460406⟩,
  ⟨4218729,4460290⟩,
  ⟨4218607,4460174⟩,
  ⟨4218485,4460059⟩,
  ⟨4218363,4459943⟩,
  ⟨4218242,4459827⟩,
  ⟨4218120,4459711⟩,
  ⟨4217998,4459596⟩,
  ⟨4217877,4459480⟩,
  ⟨4217755,4459365⟩,
  ⟨4217634,4459249⟩
]

theorem screenB552400Block03680_03712 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03680 screenB552400Boundary03712 screenB552400Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3680 screenB552400Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03712_03744 : List CellEndpoint := [
  ⟨4217512,4459134⟩,
  ⟨4217391,4459018⟩,
  ⟨4217269,4458903⟩,
  ⟨4217148,4458787⟩,
  ⟨4217026,4458672⟩,
  ⟨4216905,4458557⟩,
  ⟨4216784,4458441⟩,
  ⟨4216662,4458326⟩,
  ⟨4216541,4458211⟩,
  ⟨4216420,4458095⟩,
  ⟨4216299,4457980⟩,
  ⟨4216177,4457865⟩,
  ⟨4216056,4457750⟩,
  ⟨4215935,4457635⟩,
  ⟨4215814,4457519⟩,
  ⟨4215693,4457404⟩,
  ⟨4215572,4457289⟩,
  ⟨4215451,4457174⟩,
  ⟨4215330,4457059⟩,
  ⟨4215209,4456944⟩,
  ⟨4215088,4456829⟩,
  ⟨4214967,4456714⟩,
  ⟨4214846,4456600⟩,
  ⟨4214726,4456485⟩,
  ⟨4214605,4456370⟩,
  ⟨4214484,4456255⟩,
  ⟨4214363,4456140⟩,
  ⟨4214242,4456026⟩,
  ⟨4214122,4455911⟩,
  ⟨4214001,4455796⟩,
  ⟨4213880,4455681⟩,
  ⟨4213760,4455567⟩
]

theorem screenB552400Block03712_03744 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03712 screenB552400Boundary03744 screenB552400Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3712 screenB552400Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03744_03776 : List CellEndpoint := [
  ⟨4213639,4455452⟩,
  ⟨4213519,4455338⟩,
  ⟨4213398,4455223⟩,
  ⟨4213278,4455109⟩,
  ⟨4213157,4454994⟩,
  ⟨4213037,4454880⟩,
  ⟨4212916,4454765⟩,
  ⟨4212796,4454651⟩,
  ⟨4212676,4454536⟩,
  ⟨4212555,4454422⟩,
  ⟨4212435,4454308⟩,
  ⟨4212315,4454193⟩,
  ⟨4212195,4454079⟩,
  ⟨4212074,4453965⟩,
  ⟨4211954,4453851⟩,
  ⟨4211834,4453736⟩,
  ⟨4211714,4453622⟩,
  ⟨4211594,4453508⟩,
  ⟨4211474,4453394⟩,
  ⟨4211354,4453280⟩,
  ⟨4211234,4453166⟩,
  ⟨4211114,4453052⟩,
  ⟨4210994,4452938⟩,
  ⟨4210874,4452824⟩,
  ⟨4210754,4452710⟩,
  ⟨4210634,4452596⟩,
  ⟨4210514,4452482⟩,
  ⟨4210395,4452368⟩,
  ⟨4210275,4452254⟩,
  ⟨4210155,4452141⟩,
  ⟨4210035,4452027⟩,
  ⟨4209916,4451913⟩
]

theorem screenB552400Block03744_03776 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03744 screenB552400Boundary03776 screenB552400Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3744 screenB552400Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03776_03808 : List CellEndpoint := [
  ⟨4209796,4451799⟩,
  ⟨4209676,4451686⟩,
  ⟨4209557,4451572⟩,
  ⟨4209437,4451458⟩,
  ⟨4209318,4451345⟩,
  ⟨4209198,4451231⟩,
  ⟨4209079,4451118⟩,
  ⟨4208959,4451004⟩,
  ⟨4208840,4450891⟩,
  ⟨4208720,4450777⟩,
  ⟨4208601,4450664⟩,
  ⟨4208482,4450550⟩,
  ⟨4208362,4450437⟩,
  ⟨4208243,4450323⟩,
  ⟨4208124,4450210⟩,
  ⟨4208005,4450097⟩,
  ⟨4207886,4449984⟩,
  ⟨4207766,4449870⟩,
  ⟨4207647,4449757⟩,
  ⟨4207528,4449644⟩,
  ⟨4207409,4449531⟩,
  ⟨4207290,4449418⟩,
  ⟨4207171,4449304⟩,
  ⟨4207052,4449191⟩,
  ⟨4206933,4449078⟩,
  ⟨4206814,4448965⟩,
  ⟨4206695,4448852⟩,
  ⟨4206576,4448739⟩,
  ⟨4206457,4448626⟩,
  ⟨4206339,4448513⟩,
  ⟨4206220,4448400⟩,
  ⟨4206101,4448288⟩
]

theorem screenB552400Block03776_03808 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03776 screenB552400Boundary03808 screenB552400Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3776 screenB552400Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03808_03840 : List CellEndpoint := [
  ⟨4205982,4448175⟩,
  ⟨4205863,4448062⟩,
  ⟨4205745,4447949⟩,
  ⟨4205626,4447836⟩,
  ⟨4205507,4447724⟩,
  ⟨4205389,4447611⟩,
  ⟨4205270,4447498⟩,
  ⟨4205152,4447385⟩,
  ⟨4205033,4447273⟩,
  ⟨4204915,4447160⟩,
  ⟨4204796,4447048⟩,
  ⟨4204678,4446935⟩,
  ⟨4204559,4446823⟩,
  ⟨4204441,4446710⟩,
  ⟨4204323,4446598⟩,
  ⟨4204204,4446485⟩,
  ⟨4204086,4446373⟩,
  ⟨4203968,4446260⟩,
  ⟨4203850,4446148⟩,
  ⟨4203731,4446036⟩,
  ⟨4203613,4445923⟩,
  ⟨4203495,4445811⟩,
  ⟨4203377,4445699⟩,
  ⟨4203259,4445586⟩,
  ⟨4203141,4445474⟩,
  ⟨4203023,4445362⟩,
  ⟨4202905,4445250⟩,
  ⟨4202787,4445138⟩,
  ⟨4202669,4445026⟩,
  ⟨4202551,4444914⟩,
  ⟨4202433,4444802⟩,
  ⟨4202315,4444690⟩
]

theorem screenB552400Block03808_03840 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03808 screenB552400Boundary03840 screenB552400Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3808 screenB552400Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03840_03872 : List CellEndpoint := [
  ⟨4202197,4444578⟩,
  ⟨4202079,4444466⟩,
  ⟨4201961,4444354⟩,
  ⟨4201844,4444242⟩,
  ⟨4201726,4444130⟩,
  ⟨4201608,4444018⟩,
  ⟨4201491,4443906⟩,
  ⟨4201373,4443794⟩,
  ⟨4201255,4443683⟩,
  ⟨4201138,4443571⟩,
  ⟨4201020,4443459⟩,
  ⟨4200903,4443347⟩,
  ⟨4200785,4443236⟩,
  ⟨4200667,4443124⟩,
  ⟨4200550,4443012⟩,
  ⟨4200433,4442901⟩,
  ⟨4200315,4442789⟩,
  ⟨4200198,4442678⟩,
  ⟨4200080,4442566⟩,
  ⟨4199963,4442455⟩,
  ⟨4199846,4442343⟩,
  ⟨4199729,4442232⟩,
  ⟨4199611,4442120⟩,
  ⟨4199494,4442009⟩,
  ⟨4199377,4441898⟩,
  ⟨4199260,4441786⟩,
  ⟨4199143,4441675⟩,
  ⟨4199025,4441564⟩,
  ⟨4198908,4441452⟩,
  ⟨4198791,4441341⟩,
  ⟨4198674,4441230⟩,
  ⟨4198557,4441119⟩
]

theorem screenB552400Block03840_03872 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03840 screenB552400Boundary03872 screenB552400Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3840 screenB552400Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03872_03904 : List CellEndpoint := [
  ⟨4198440,4441008⟩,
  ⟨4198323,4440897⟩,
  ⟨4198206,4440785⟩,
  ⟨4198090,4440674⟩,
  ⟨4197973,4440563⟩,
  ⟨4197856,4440452⟩,
  ⟨4197739,4440341⟩,
  ⟨4197622,4440230⟩,
  ⟨4197505,4440119⟩,
  ⟨4197389,4440009⟩,
  ⟨4197272,4439898⟩,
  ⟨4197155,4439787⟩,
  ⟨4197039,4439676⟩,
  ⟨4196922,4439565⟩,
  ⟨4196805,4439454⟩,
  ⟨4196689,4439344⟩,
  ⟨4196572,4439233⟩,
  ⟨4196456,4439122⟩,
  ⟨4196339,4439011⟩,
  ⟨4196223,4438901⟩,
  ⟨4196106,4438790⟩,
  ⟨4195990,4438680⟩,
  ⟨4195874,4438569⟩,
  ⟨4195757,4438458⟩,
  ⟨4195641,4438348⟩,
  ⟨4195525,4438237⟩,
  ⟨4195408,4438127⟩,
  ⟨4195292,4438016⟩,
  ⟨4195176,4437906⟩,
  ⟨4195060,4437796⟩,
  ⟨4194944,4437685⟩,
  ⟨4194828,4437575⟩
]

theorem screenB552400Block03872_03904 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03872 screenB552400Boundary03904 screenB552400Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3872 screenB552400Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03904_03936 : List CellEndpoint := [
  ⟨4194711,4437465⟩,
  ⟨4194595,4437354⟩,
  ⟨4194479,4437244⟩,
  ⟨4194363,4437134⟩,
  ⟨4194247,4437024⟩,
  ⟨4194131,4436913⟩,
  ⟨4194015,4436803⟩,
  ⟨4193899,4436693⟩,
  ⟨4193783,4436583⟩,
  ⟨4193668,4436473⟩,
  ⟨4193552,4436363⟩,
  ⟨4193436,4436253⟩,
  ⟨4193320,4436143⟩,
  ⟨4193204,4436033⟩,
  ⟨4193089,4435923⟩,
  ⟨4192973,4435813⟩,
  ⟨4192857,4435703⟩,
  ⟨4192742,4435593⟩,
  ⟨4192626,4435483⟩,
  ⟨4192510,4435373⟩,
  ⟨4192395,4435264⟩,
  ⟨4192279,4435154⟩,
  ⟨4192164,4435044⟩,
  ⟨4192048,4434934⟩,
  ⟨4191933,4434825⟩,
  ⟨4191817,4434715⟩,
  ⟨4191702,4434605⟩,
  ⟨4191587,4434496⟩,
  ⟨4191471,4434386⟩,
  ⟨4191356,4434276⟩,
  ⟨4191241,4434167⟩,
  ⟨4191125,4434057⟩
]

theorem screenB552400Block03904_03936 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03904 screenB552400Boundary03936 screenB552400Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3904 screenB552400Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03936_03968 : List CellEndpoint := [
  ⟨4191010,4433948⟩,
  ⟨4190895,4433838⟩,
  ⟨4190780,4433729⟩,
  ⟨4190664,4433620⟩,
  ⟨4190549,4433510⟩,
  ⟨4190434,4433401⟩,
  ⟨4190319,4433291⟩,
  ⟨4190204,4433182⟩,
  ⟨4190089,4433073⟩,
  ⟨4189974,4432963⟩,
  ⟨4189859,4432854⟩,
  ⟨4189744,4432745⟩,
  ⟨4189629,4432636⟩,
  ⟨4189514,4432527⟩,
  ⟨4189399,4432417⟩,
  ⟨4189284,4432308⟩,
  ⟨4189169,4432199⟩,
  ⟨4189055,4432090⟩,
  ⟨4188940,4431981⟩,
  ⟨4188825,4431872⟩,
  ⟨4188710,4431763⟩,
  ⟨4188596,4431654⟩,
  ⟨4188481,4431545⟩,
  ⟨4188366,4431436⟩,
  ⟨4188252,4431327⟩,
  ⟨4188137,4431218⟩,
  ⟨4188022,4431110⟩,
  ⟨4187908,4431001⟩,
  ⟨4187793,4430892⟩,
  ⟨4187679,4430783⟩,
  ⟨4187564,4430674⟩,
  ⟨4187450,4430566⟩
]

theorem screenB552400Block03936_03968 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03936 screenB552400Boundary03968 screenB552400Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3936 screenB552400Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03968_04000 : List CellEndpoint := [
  ⟨4187336,4430457⟩,
  ⟨4187221,4430348⟩,
  ⟨4187107,4430240⟩,
  ⟨4186992,4430131⟩,
  ⟨4186878,4430023⟩,
  ⟨4186764,4429914⟩,
  ⟨4186650,4429805⟩,
  ⟨4186535,4429697⟩,
  ⟨4186421,4429588⟩,
  ⟨4186307,4429480⟩,
  ⟨4186193,4429371⟩,
  ⟨4186079,4429263⟩,
  ⟨4185965,4429155⟩,
  ⟨4185850,4429046⟩,
  ⟨4185736,4428938⟩,
  ⟨4185622,4428830⟩,
  ⟨4185508,4428721⟩,
  ⟨4185394,4428613⟩,
  ⟨4185280,4428505⟩,
  ⟨4185166,4428397⟩,
  ⟨4185053,4428288⟩,
  ⟨4184939,4428180⟩,
  ⟨4184825,4428072⟩,
  ⟨4184711,4427964⟩,
  ⟨4184597,4427856⟩,
  ⟨4184483,4427748⟩,
  ⟨4184370,4427640⟩,
  ⟨4184256,4427532⟩,
  ⟨4184142,4427424⟩,
  ⟨4184029,4427316⟩,
  ⟨4183915,4427208⟩,
  ⟨4183801,4427100⟩
]

theorem screenB552400Block03968_04000 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03968 screenB552400Boundary04000 screenB552400Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 3968 screenB552400Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04000_04032 : List CellEndpoint := [
  ⟨4183688,4426992⟩,
  ⟨4183574,4426884⟩,
  ⟨4183461,4426776⟩,
  ⟨4183347,4426668⟩,
  ⟨4183234,4426560⟩,
  ⟨4183120,4426453⟩,
  ⟨4183007,4426345⟩,
  ⟨4182893,4426237⟩,
  ⟨4182780,4426129⟩,
  ⟨4182667,4426022⟩,
  ⟨4182553,4425914⟩,
  ⟨4182440,4425806⟩,
  ⟨4182327,4425699⟩,
  ⟨4182213,4425591⟩,
  ⟨4182100,4425484⟩,
  ⟨4181987,4425376⟩,
  ⟨4181874,4425269⟩,
  ⟨4181760,4425161⟩,
  ⟨4181647,4425054⟩,
  ⟨4181534,4424946⟩,
  ⟨4181421,4424839⟩,
  ⟨4181308,4424731⟩,
  ⟨4181195,4424624⟩,
  ⟨4181082,4424517⟩,
  ⟨4180969,4424409⟩,
  ⟨4180856,4424302⟩,
  ⟨4180743,4424195⟩,
  ⟨4180630,4424088⟩,
  ⟨4180517,4423980⟩,
  ⟨4180405,4423873⟩,
  ⟨4180292,4423766⟩,
  ⟨4180179,4423659⟩
]

theorem screenB552400Block04000_04032 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04000 screenB552400Boundary04032 screenB552400Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4000 screenB552400Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04032_04064 : List CellEndpoint := [
  ⟨4180066,4423552⟩,
  ⟨4179953,4423445⟩,
  ⟨4179841,4423338⟩,
  ⟨4179728,4423230⟩,
  ⟨4179615,4423123⟩,
  ⟨4179503,4423016⟩,
  ⟨4179390,4422909⟩,
  ⟨4179277,4422803⟩,
  ⟨4179165,4422696⟩,
  ⟨4179052,4422589⟩,
  ⟨4178940,4422482⟩,
  ⟨4178827,4422375⟩,
  ⟨4178715,4422268⟩,
  ⟨4178602,4422161⟩,
  ⟨4178490,4422055⟩,
  ⟨4178377,4421948⟩,
  ⟨4178265,4421841⟩,
  ⟨4178153,4421734⟩,
  ⟨4178040,4421628⟩,
  ⟨4177928,4421521⟩,
  ⟨4177816,4421414⟩,
  ⟨4177703,4421308⟩,
  ⟨4177591,4421201⟩,
  ⟨4177479,4421094⟩,
  ⟨4177367,4420988⟩,
  ⟨4177255,4420881⟩,
  ⟨4177143,4420775⟩,
  ⟨4177030,4420668⟩,
  ⟨4176918,4420562⟩,
  ⟨4176806,4420456⟩,
  ⟨4176694,4420349⟩,
  ⟨4176582,4420243⟩
]

theorem screenB552400Block04032_04064 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04032 screenB552400Boundary04064 screenB552400Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4032 screenB552400Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows04064_04096 : List CellEndpoint := [
  ⟨4176470,4420136⟩,
  ⟨4176358,4420030⟩,
  ⟨4176246,4419924⟩,
  ⟨4176134,4419817⟩,
  ⟨4176023,4419711⟩,
  ⟨4175911,4419605⟩,
  ⟨4175799,4419499⟩,
  ⟨4175687,4419393⟩,
  ⟨4175575,4419286⟩,
  ⟨4175464,4419180⟩,
  ⟨4175352,4419074⟩,
  ⟨4175240,4418968⟩,
  ⟨4175128,4418862⟩,
  ⟨4175017,4418756⟩,
  ⟨4174905,4418650⟩,
  ⟨4174793,4418544⟩,
  ⟨4174682,4418438⟩,
  ⟨4174570,4418332⟩,
  ⟨4174459,4418226⟩,
  ⟨4174347,4418120⟩,
  ⟨4174236,4418014⟩,
  ⟨4174124,4417908⟩,
  ⟨4174013,4417803⟩,
  ⟨4173901,4417697⟩,
  ⟨4173790,4417591⟩,
  ⟨4173679,4417485⟩,
  ⟨4173567,4417379⟩,
  ⟨4173456,4417274⟩,
  ⟨4173345,4417168⟩,
  ⟨4173234,4417062⟩,
  ⟨4173122,4416957⟩,
  ⟨4173011,4416851⟩
]

theorem screenB552400Block04064_04096 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04064 screenB552400Boundary04096 screenB552400Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 4064 screenB552400Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows03072_03136 : List CellEndpoint := screenB552400Rows03072_03104++screenB552400Rows03104_03136
theorem screenB552400Block03072_03136 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03072 screenB552400Boundary03136 screenB552400Rows03072_03136 :=
  screenB552400Block03072_03104.append screenB552400Block03104_03136

def screenB552400Rows03136_03200 : List CellEndpoint := screenB552400Rows03136_03168++screenB552400Rows03168_03200
theorem screenB552400Block03136_03200 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03136 screenB552400Boundary03200 screenB552400Rows03136_03200 :=
  screenB552400Block03136_03168.append screenB552400Block03168_03200

def screenB552400Rows03072_03200 : List CellEndpoint := screenB552400Rows03072_03136++screenB552400Rows03136_03200
theorem screenB552400Block03072_03200 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03072 screenB552400Boundary03200 screenB552400Rows03072_03200 :=
  screenB552400Block03072_03136.append screenB552400Block03136_03200

def screenB552400Rows03200_03264 : List CellEndpoint := screenB552400Rows03200_03232++screenB552400Rows03232_03264
theorem screenB552400Block03200_03264 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03200 screenB552400Boundary03264 screenB552400Rows03200_03264 :=
  screenB552400Block03200_03232.append screenB552400Block03232_03264

def screenB552400Rows03264_03328 : List CellEndpoint := screenB552400Rows03264_03296++screenB552400Rows03296_03328
theorem screenB552400Block03264_03328 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03264 screenB552400Boundary03328 screenB552400Rows03264_03328 :=
  screenB552400Block03264_03296.append screenB552400Block03296_03328

def screenB552400Rows03200_03328 : List CellEndpoint := screenB552400Rows03200_03264++screenB552400Rows03264_03328
theorem screenB552400Block03200_03328 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03200 screenB552400Boundary03328 screenB552400Rows03200_03328 :=
  screenB552400Block03200_03264.append screenB552400Block03264_03328

def screenB552400Rows03072_03328 : List CellEndpoint := screenB552400Rows03072_03200++screenB552400Rows03200_03328
theorem screenB552400Block03072_03328 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03072 screenB552400Boundary03328 screenB552400Rows03072_03328 :=
  screenB552400Block03072_03200.append screenB552400Block03200_03328

def screenB552400Rows03328_03392 : List CellEndpoint := screenB552400Rows03328_03360++screenB552400Rows03360_03392
theorem screenB552400Block03328_03392 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03328 screenB552400Boundary03392 screenB552400Rows03328_03392 :=
  screenB552400Block03328_03360.append screenB552400Block03360_03392

def screenB552400Rows03392_03456 : List CellEndpoint := screenB552400Rows03392_03424++screenB552400Rows03424_03456
theorem screenB552400Block03392_03456 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03392 screenB552400Boundary03456 screenB552400Rows03392_03456 :=
  screenB552400Block03392_03424.append screenB552400Block03424_03456

def screenB552400Rows03328_03456 : List CellEndpoint := screenB552400Rows03328_03392++screenB552400Rows03392_03456
theorem screenB552400Block03328_03456 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03328 screenB552400Boundary03456 screenB552400Rows03328_03456 :=
  screenB552400Block03328_03392.append screenB552400Block03392_03456

def screenB552400Rows03456_03520 : List CellEndpoint := screenB552400Rows03456_03488++screenB552400Rows03488_03520
theorem screenB552400Block03456_03520 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03456 screenB552400Boundary03520 screenB552400Rows03456_03520 :=
  screenB552400Block03456_03488.append screenB552400Block03488_03520

def screenB552400Rows03520_03584 : List CellEndpoint := screenB552400Rows03520_03552++screenB552400Rows03552_03584
theorem screenB552400Block03520_03584 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03520 screenB552400Boundary03584 screenB552400Rows03520_03584 :=
  screenB552400Block03520_03552.append screenB552400Block03552_03584

def screenB552400Rows03456_03584 : List CellEndpoint := screenB552400Rows03456_03520++screenB552400Rows03520_03584
theorem screenB552400Block03456_03584 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03456 screenB552400Boundary03584 screenB552400Rows03456_03584 :=
  screenB552400Block03456_03520.append screenB552400Block03520_03584

def screenB552400Rows03328_03584 : List CellEndpoint := screenB552400Rows03328_03456++screenB552400Rows03456_03584
theorem screenB552400Block03328_03584 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03328 screenB552400Boundary03584 screenB552400Rows03328_03584 :=
  screenB552400Block03328_03456.append screenB552400Block03456_03584

def screenB552400Rows03072_03584 : List CellEndpoint := screenB552400Rows03072_03328++screenB552400Rows03328_03584
theorem screenB552400Block03072_03584 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03072 screenB552400Boundary03584 screenB552400Rows03072_03584 :=
  screenB552400Block03072_03328.append screenB552400Block03328_03584

def screenB552400Rows03584_03648 : List CellEndpoint := screenB552400Rows03584_03616++screenB552400Rows03616_03648
theorem screenB552400Block03584_03648 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03584 screenB552400Boundary03648 screenB552400Rows03584_03648 :=
  screenB552400Block03584_03616.append screenB552400Block03616_03648

def screenB552400Rows03648_03712 : List CellEndpoint := screenB552400Rows03648_03680++screenB552400Rows03680_03712
theorem screenB552400Block03648_03712 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03648 screenB552400Boundary03712 screenB552400Rows03648_03712 :=
  screenB552400Block03648_03680.append screenB552400Block03680_03712

def screenB552400Rows03584_03712 : List CellEndpoint := screenB552400Rows03584_03648++screenB552400Rows03648_03712
theorem screenB552400Block03584_03712 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03584 screenB552400Boundary03712 screenB552400Rows03584_03712 :=
  screenB552400Block03584_03648.append screenB552400Block03648_03712

def screenB552400Rows03712_03776 : List CellEndpoint := screenB552400Rows03712_03744++screenB552400Rows03744_03776
theorem screenB552400Block03712_03776 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03712 screenB552400Boundary03776 screenB552400Rows03712_03776 :=
  screenB552400Block03712_03744.append screenB552400Block03744_03776

def screenB552400Rows03776_03840 : List CellEndpoint := screenB552400Rows03776_03808++screenB552400Rows03808_03840
theorem screenB552400Block03776_03840 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03776 screenB552400Boundary03840 screenB552400Rows03776_03840 :=
  screenB552400Block03776_03808.append screenB552400Block03808_03840

def screenB552400Rows03712_03840 : List CellEndpoint := screenB552400Rows03712_03776++screenB552400Rows03776_03840
theorem screenB552400Block03712_03840 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03712 screenB552400Boundary03840 screenB552400Rows03712_03840 :=
  screenB552400Block03712_03776.append screenB552400Block03776_03840

def screenB552400Rows03584_03840 : List CellEndpoint := screenB552400Rows03584_03712++screenB552400Rows03712_03840
theorem screenB552400Block03584_03840 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03584 screenB552400Boundary03840 screenB552400Rows03584_03840 :=
  screenB552400Block03584_03712.append screenB552400Block03712_03840

def screenB552400Rows03840_03904 : List CellEndpoint := screenB552400Rows03840_03872++screenB552400Rows03872_03904
theorem screenB552400Block03840_03904 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03840 screenB552400Boundary03904 screenB552400Rows03840_03904 :=
  screenB552400Block03840_03872.append screenB552400Block03872_03904

def screenB552400Rows03904_03968 : List CellEndpoint := screenB552400Rows03904_03936++screenB552400Rows03936_03968
theorem screenB552400Block03904_03968 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03904 screenB552400Boundary03968 screenB552400Rows03904_03968 :=
  screenB552400Block03904_03936.append screenB552400Block03936_03968

def screenB552400Rows03840_03968 : List CellEndpoint := screenB552400Rows03840_03904++screenB552400Rows03904_03968
theorem screenB552400Block03840_03968 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03840 screenB552400Boundary03968 screenB552400Rows03840_03968 :=
  screenB552400Block03840_03904.append screenB552400Block03904_03968

def screenB552400Rows03968_04032 : List CellEndpoint := screenB552400Rows03968_04000++screenB552400Rows04000_04032
theorem screenB552400Block03968_04032 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03968 screenB552400Boundary04032 screenB552400Rows03968_04032 :=
  screenB552400Block03968_04000.append screenB552400Block04000_04032

def screenB552400Rows04032_04096 : List CellEndpoint := screenB552400Rows04032_04064++screenB552400Rows04064_04096
theorem screenB552400Block04032_04096 : GridCertificateBlock screenB552400Parameters screenB552400Boundary04032 screenB552400Boundary04096 screenB552400Rows04032_04096 :=
  screenB552400Block04032_04064.append screenB552400Block04064_04096

def screenB552400Rows03968_04096 : List CellEndpoint := screenB552400Rows03968_04032++screenB552400Rows04032_04096
theorem screenB552400Block03968_04096 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03968 screenB552400Boundary04096 screenB552400Rows03968_04096 :=
  screenB552400Block03968_04032.append screenB552400Block04032_04096

def screenB552400Rows03840_04096 : List CellEndpoint := screenB552400Rows03840_03968++screenB552400Rows03968_04096
theorem screenB552400Block03840_04096 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03840 screenB552400Boundary04096 screenB552400Rows03840_04096 :=
  screenB552400Block03840_03968.append screenB552400Block03968_04096

def screenB552400Rows03584_04096 : List CellEndpoint := screenB552400Rows03584_03840++screenB552400Rows03840_04096
theorem screenB552400Block03584_04096 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03584 screenB552400Boundary04096 screenB552400Rows03584_04096 :=
  screenB552400Block03584_03840.append screenB552400Block03840_04096

def screenB552400Rows03072_04096 : List CellEndpoint := screenB552400Rows03072_03584++screenB552400Rows03584_04096
theorem screenB552400Block03072_04096 : GridCertificateBlock screenB552400Parameters screenB552400Boundary03072 screenB552400Boundary04096 screenB552400Rows03072_04096 :=
  screenB552400Block03072_03584.append screenB552400Block03584_04096

end V8.RealModel.ScreenGrid
