import V8Math.ScreenB564600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB564600Rows03072_03104 : List CellEndpoint := [
  ⟨4306931,4544211⟩,
  ⟨4306787,4544074⟩,
  ⟨4306643,4543936⟩,
  ⟨4306499,4543799⟩,
  ⟨4306355,4543662⟩,
  ⟨4306211,4543525⟩,
  ⟨4306068,4543389⟩,
  ⟨4305924,4543252⟩,
  ⟨4305780,4543115⟩,
  ⟨4305637,4542978⟩,
  ⟨4305493,4542841⟩,
  ⟨4305349,4542704⟩,
  ⟨4305206,4542568⟩,
  ⟨4305062,4542431⟩,
  ⟨4304919,4542295⟩,
  ⟨4304775,4542158⟩,
  ⟨4304632,4542021⟩,
  ⟨4304489,4541885⟩,
  ⟨4304346,4541749⟩,
  ⟨4304202,4541612⟩,
  ⟨4304059,4541476⟩,
  ⟨4303916,4541339⟩,
  ⟨4303773,4541203⟩,
  ⟨4303630,4541067⟩,
  ⟨4303487,4540931⟩,
  ⟨4303344,4540795⟩,
  ⟨4303201,4540658⟩,
  ⟨4303058,4540522⟩,
  ⟨4302915,4540386⟩,
  ⟨4302772,4540250⟩,
  ⟨4302629,4540114⟩,
  ⟨4302487,4539978⟩
]

theorem screenB564600Block03072_03104 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03072 screenB564600Boundary03104 screenB564600Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3072 screenB564600Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03104_03136 : List CellEndpoint := [
  ⟨4302344,4539843⟩,
  ⟨4302201,4539707⟩,
  ⟨4302059,4539571⟩,
  ⟨4301916,4539435⟩,
  ⟨4301774,4539299⟩,
  ⟨4301631,4539164⟩,
  ⟨4301489,4539028⟩,
  ⟨4301346,4538893⟩,
  ⟨4301204,4538757⟩,
  ⟨4301062,4538621⟩,
  ⟨4300919,4538486⟩,
  ⟨4300777,4538351⟩,
  ⟨4300635,4538215⟩,
  ⟨4300493,4538080⟩,
  ⟨4300351,4537944⟩,
  ⟨4300209,4537809⟩,
  ⟨4300066,4537674⟩,
  ⟨4299924,4537539⟩,
  ⟨4299783,4537404⟩,
  ⟨4299641,4537268⟩,
  ⟨4299499,4537133⟩,
  ⟨4299357,4536998⟩,
  ⟨4299215,4536863⟩,
  ⟨4299073,4536728⟩,
  ⟨4298932,4536593⟩,
  ⟨4298790,4536459⟩,
  ⟨4298648,4536324⟩,
  ⟨4298507,4536189⟩,
  ⟨4298365,4536054⟩,
  ⟨4298224,4535919⟩,
  ⟨4298082,4535785⟩,
  ⟨4297941,4535650⟩
]

theorem screenB564600Block03104_03136 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03104 screenB564600Boundary03136 screenB564600Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3104 screenB564600Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03136_03168 : List CellEndpoint := [
  ⟨4297800,4535515⟩,
  ⟨4297658,4535381⟩,
  ⟨4297517,4535246⟩,
  ⟨4297376,4535112⟩,
  ⟨4297234,4534977⟩,
  ⟨4297093,4534843⟩,
  ⟨4296952,4534709⟩,
  ⟨4296811,4534574⟩,
  ⟨4296670,4534440⟩,
  ⟨4296529,4534306⟩,
  ⟨4296388,4534171⟩,
  ⟨4296247,4534037⟩,
  ⟨4296106,4533903⟩,
  ⟨4295965,4533769⟩,
  ⟨4295825,4533635⟩,
  ⟨4295684,4533501⟩,
  ⟨4295543,4533367⟩,
  ⟨4295402,4533233⟩,
  ⟨4295262,4533099⟩,
  ⟨4295121,4532965⟩,
  ⟨4294981,4532831⟩,
  ⟨4294840,4532698⟩,
  ⟨4294700,4532564⟩,
  ⟨4294559,4532430⟩,
  ⟨4294419,4532297⟩,
  ⟨4294278,4532163⟩,
  ⟨4294138,4532029⟩,
  ⟨4293998,4531896⟩,
  ⟨4293857,4531762⟩,
  ⟨4293717,4531629⟩,
  ⟨4293577,4531495⟩,
  ⟨4293437,4531362⟩
]

theorem screenB564600Block03136_03168 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03136 screenB564600Boundary03168 screenB564600Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3136 screenB564600Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03168_03200 : List CellEndpoint := [
  ⟨4293297,4531228⟩,
  ⟨4293157,4531095⟩,
  ⟨4293017,4530962⟩,
  ⟨4292877,4530829⟩,
  ⟨4292737,4530695⟩,
  ⟨4292597,4530562⟩,
  ⟨4292457,4530429⟩,
  ⟨4292317,4530296⟩,
  ⟨4292178,4530163⟩,
  ⟨4292038,4530030⟩,
  ⟨4291898,4529897⟩,
  ⟨4291759,4529764⟩,
  ⟨4291619,4529631⟩,
  ⟨4291479,4529498⟩,
  ⟨4291340,4529365⟩,
  ⟨4291200,4529233⟩,
  ⟨4291061,4529100⟩,
  ⟨4290922,4528967⟩,
  ⟨4290782,4528834⟩,
  ⟨4290643,4528702⟩,
  ⟨4290504,4528569⟩,
  ⟨4290364,4528437⟩,
  ⟨4290225,4528304⟩,
  ⟨4290086,4528172⟩,
  ⟨4289947,4528039⟩,
  ⟨4289808,4527907⟩,
  ⟨4289669,4527774⟩,
  ⟨4289530,4527642⟩,
  ⟨4289391,4527510⟩,
  ⟨4289252,4527378⟩,
  ⟨4289113,4527245⟩,
  ⟨4288974,4527113⟩
]

theorem screenB564600Block03168_03200 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03168 screenB564600Boundary03200 screenB564600Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3168 screenB564600Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03200_03232 : List CellEndpoint := [
  ⟨4288835,4526981⟩,
  ⟨4288697,4526849⟩,
  ⟨4288558,4526717⟩,
  ⟨4288419,4526585⟩,
  ⟨4288280,4526453⟩,
  ⟨4288142,4526321⟩,
  ⟨4288003,4526189⟩,
  ⟨4287865,4526057⟩,
  ⟨4287726,4525925⟩,
  ⟨4287588,4525793⟩,
  ⟨4287449,4525662⟩,
  ⟨4287311,4525530⟩,
  ⟨4287173,4525398⟩,
  ⟨4287034,4525266⟩,
  ⟨4286896,4525135⟩,
  ⟨4286758,4525003⟩,
  ⟨4286620,4524872⟩,
  ⟨4286481,4524740⟩,
  ⟨4286343,4524609⟩,
  ⟨4286205,4524477⟩,
  ⟨4286067,4524346⟩,
  ⟨4285929,4524215⟩,
  ⟨4285791,4524083⟩,
  ⟨4285653,4523952⟩,
  ⟨4285515,4523821⟩,
  ⟨4285378,4523689⟩,
  ⟨4285240,4523558⟩,
  ⟨4285102,4523427⟩,
  ⟨4284964,4523296⟩,
  ⟨4284827,4523165⟩,
  ⟨4284689,4523034⟩,
  ⟨4284551,4522903⟩
]

theorem screenB564600Block03200_03232 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03200 screenB564600Boundary03232 screenB564600Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3200 screenB564600Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03232_03264 : List CellEndpoint := [
  ⟨4284414,4522772⟩,
  ⟨4284276,4522641⟩,
  ⟨4284139,4522510⟩,
  ⟨4284001,4522379⟩,
  ⟨4283864,4522249⟩,
  ⟨4283727,4522118⟩,
  ⟨4283589,4521987⟩,
  ⟨4283452,4521856⟩,
  ⟨4283315,4521726⟩,
  ⟨4283177,4521595⟩,
  ⟨4283040,4521465⟩,
  ⟨4282903,4521334⟩,
  ⟨4282766,4521204⟩,
  ⟨4282629,4521073⟩,
  ⟨4282492,4520943⟩,
  ⟨4282355,4520812⟩,
  ⟨4282218,4520682⟩,
  ⟨4282081,4520552⟩,
  ⟨4281944,4520421⟩,
  ⟨4281807,4520291⟩,
  ⟨4281671,4520161⟩,
  ⟨4281534,4520031⟩,
  ⟨4281397,4519900⟩,
  ⟨4281260,4519770⟩,
  ⟨4281124,4519640⟩,
  ⟨4280987,4519510⟩,
  ⟨4280851,4519380⟩,
  ⟨4280714,4519250⟩,
  ⟨4280577,4519120⟩,
  ⟨4280441,4518990⟩,
  ⟨4280305,4518861⟩,
  ⟨4280168,4518731⟩
]

theorem screenB564600Block03232_03264 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03232 screenB564600Boundary03264 screenB564600Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3232 screenB564600Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03264_03296 : List CellEndpoint := [
  ⟨4280032,4518601⟩,
  ⟨4279896,4518471⟩,
  ⟨4279759,4518342⟩,
  ⟨4279623,4518212⟩,
  ⟨4279487,4518082⟩,
  ⟨4279351,4517953⟩,
  ⟨4279215,4517823⟩,
  ⟨4279078,4517694⟩,
  ⟨4278942,4517564⟩,
  ⟨4278806,4517435⟩,
  ⟨4278670,4517305⟩,
  ⟨4278535,4517176⟩,
  ⟨4278399,4517047⟩,
  ⟨4278263,4516917⟩,
  ⟨4278127,4516788⟩,
  ⟨4277991,4516659⟩,
  ⟨4277855,4516530⟩,
  ⟨4277720,4516400⟩,
  ⟨4277584,4516271⟩,
  ⟨4277448,4516142⟩,
  ⟨4277313,4516013⟩,
  ⟨4277177,4515884⟩,
  ⟨4277042,4515755⟩,
  ⟨4276906,4515626⟩,
  ⟨4276771,4515497⟩,
  ⟨4276635,4515368⟩,
  ⟨4276500,4515240⟩,
  ⟨4276365,4515111⟩,
  ⟨4276229,4514982⟩,
  ⟨4276094,4514853⟩,
  ⟨4275959,4514725⟩,
  ⟨4275824,4514596⟩
]

theorem screenB564600Block03264_03296 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03264 screenB564600Boundary03296 screenB564600Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3264 screenB564600Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03296_03328 : List CellEndpoint := [
  ⟨4275689,4514467⟩,
  ⟨4275553,4514339⟩,
  ⟨4275418,4514210⟩,
  ⟨4275283,4514082⟩,
  ⟨4275148,4513953⟩,
  ⟨4275013,4513825⟩,
  ⟨4274878,4513696⟩,
  ⟨4274744,4513568⟩,
  ⟨4274609,4513440⟩,
  ⟨4274474,4513311⟩,
  ⟨4274339,4513183⟩,
  ⟨4274204,4513055⟩,
  ⟨4274070,4512927⟩,
  ⟨4273935,4512798⟩,
  ⟨4273800,4512670⟩,
  ⟨4273666,4512542⟩,
  ⟨4273531,4512414⟩,
  ⟨4273397,4512286⟩,
  ⟨4273262,4512158⟩,
  ⟨4273128,4512030⟩,
  ⟨4272993,4511902⟩,
  ⟨4272859,4511774⟩,
  ⟨4272725,4511647⟩,
  ⟨4272590,4511519⟩,
  ⟨4272456,4511391⟩,
  ⟨4272322,4511263⟩,
  ⟨4272188,4511135⟩,
  ⟨4272053,4511008⟩,
  ⟨4271919,4510880⟩,
  ⟨4271785,4510753⟩,
  ⟨4271651,4510625⟩,
  ⟨4271517,4510497⟩
]

theorem screenB564600Block03296_03328 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03296 screenB564600Boundary03328 screenB564600Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3296 screenB564600Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03328_03360 : List CellEndpoint := [
  ⟨4271383,4510370⟩,
  ⟨4271249,4510243⟩,
  ⟨4271115,4510115⟩,
  ⟨4270982,4509988⟩,
  ⟨4270848,4509860⟩,
  ⟨4270714,4509733⟩,
  ⟨4270580,4509606⟩,
  ⟨4270446,4509479⟩,
  ⟨4270313,4509351⟩,
  ⟨4270179,4509224⟩,
  ⟨4270046,4509097⟩,
  ⟨4269912,4508970⟩,
  ⟨4269778,4508843⟩,
  ⟨4269645,4508716⟩,
  ⟨4269511,4508589⟩,
  ⟨4269378,4508462⟩,
  ⟨4269245,4508335⟩,
  ⟨4269111,4508208⟩,
  ⟨4268978,4508081⟩,
  ⟨4268845,4507954⟩,
  ⟨4268711,4507827⟩,
  ⟨4268578,4507701⟩,
  ⟨4268445,4507574⟩,
  ⟨4268312,4507447⟩,
  ⟨4268179,4507321⟩,
  ⟨4268046,4507194⟩,
  ⟨4267913,4507067⟩,
  ⟨4267780,4506941⟩,
  ⟨4267647,4506814⟩,
  ⟨4267514,4506688⟩,
  ⟨4267381,4506561⟩,
  ⟨4267248,4506435⟩
]

theorem screenB564600Block03328_03360 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03328 screenB564600Boundary03360 screenB564600Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3328 screenB564600Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03360_03392 : List CellEndpoint := [
  ⟨4267115,4506309⟩,
  ⟨4266982,4506182⟩,
  ⟨4266850,4506056⟩,
  ⟨4266717,4505930⟩,
  ⟨4266584,4505803⟩,
  ⟨4266452,4505677⟩,
  ⟨4266319,4505551⟩,
  ⟨4266186,4505425⟩,
  ⟨4266054,4505299⟩,
  ⟨4265921,4505173⟩,
  ⟨4265789,4505047⟩,
  ⟨4265657,4504921⟩,
  ⟨4265524,4504795⟩,
  ⟨4265392,4504669⟩,
  ⟨4265259,4504543⟩,
  ⟨4265127,4504417⟩,
  ⟨4264995,4504291⟩,
  ⟨4264863,4504165⟩,
  ⟨4264731,4504039⟩,
  ⟨4264598,4503914⟩,
  ⟨4264466,4503788⟩,
  ⟨4264334,4503662⟩,
  ⟨4264202,4503537⟩,
  ⟨4264070,4503411⟩,
  ⟨4263938,4503286⟩,
  ⟨4263806,4503160⟩,
  ⟨4263674,4503035⟩,
  ⟨4263543,4502909⟩,
  ⟨4263411,4502784⟩,
  ⟨4263279,4502658⟩,
  ⟨4263147,4502533⟩,
  ⟨4263015,4502408⟩
]

theorem screenB564600Block03360_03392 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03360 screenB564600Boundary03392 screenB564600Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3360 screenB564600Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03392_03424 : List CellEndpoint := [
  ⟨4262884,4502282⟩,
  ⟨4262752,4502157⟩,
  ⟨4262621,4502032⟩,
  ⟨4262489,4501907⟩,
  ⟨4262357,4501781⟩,
  ⟨4262226,4501656⟩,
  ⟨4262094,4501531⟩,
  ⟨4261963,4501406⟩,
  ⟨4261832,4501281⟩,
  ⟨4261700,4501156⟩,
  ⟨4261569,4501031⟩,
  ⟨4261438,4500906⟩,
  ⟨4261306,4500781⟩,
  ⟨4261175,4500657⟩,
  ⟨4261044,4500532⟩,
  ⟨4260913,4500407⟩,
  ⟨4260782,4500282⟩,
  ⟨4260650,4500157⟩,
  ⟨4260519,4500033⟩,
  ⟨4260388,4499908⟩,
  ⟨4260257,4499783⟩,
  ⟨4260126,4499659⟩,
  ⟨4259996,4499534⟩,
  ⟨4259865,4499410⟩,
  ⟨4259734,4499285⟩,
  ⟨4259603,4499161⟩,
  ⟨4259472,4499036⟩,
  ⟨4259341,4498912⟩,
  ⟨4259211,4498788⟩,
  ⟨4259080,4498663⟩,
  ⟨4258949,4498539⟩,
  ⟨4258819,4498415⟩
]

theorem screenB564600Block03392_03424 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03392 screenB564600Boundary03424 screenB564600Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3392 screenB564600Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03424_03456 : List CellEndpoint := [
  ⟨4258688,4498291⟩,
  ⟨4258558,4498166⟩,
  ⟨4258427,4498042⟩,
  ⟨4258297,4497918⟩,
  ⟨4258166,4497794⟩,
  ⟨4258036,4497670⟩,
  ⟨4257906,4497546⟩,
  ⟨4257775,4497422⟩,
  ⟨4257645,4497298⟩,
  ⟨4257515,4497174⟩,
  ⟨4257384,4497050⟩,
  ⟨4257254,4496926⟩,
  ⟨4257124,4496802⟩,
  ⟨4256994,4496679⟩,
  ⟨4256864,4496555⟩,
  ⟨4256734,4496431⟩,
  ⟨4256604,4496307⟩,
  ⟨4256474,4496184⟩,
  ⟨4256344,4496060⟩,
  ⟨4256214,4495937⟩,
  ⟨4256084,4495813⟩,
  ⟨4255954,4495689⟩,
  ⟨4255824,4495566⟩,
  ⟨4255695,4495442⟩,
  ⟨4255565,4495319⟩,
  ⟨4255435,4495196⟩,
  ⟨4255305,4495072⟩,
  ⟨4255176,4494949⟩,
  ⟨4255046,4494826⟩,
  ⟨4254917,4494702⟩,
  ⟨4254787,4494579⟩,
  ⟨4254658,4494456⟩
]

theorem screenB564600Block03424_03456 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03424 screenB564600Boundary03456 screenB564600Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3424 screenB564600Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03456_03488 : List CellEndpoint := [
  ⟨4254528,4494333⟩,
  ⟨4254399,4494210⟩,
  ⟨4254269,4494086⟩,
  ⟨4254140,4493963⟩,
  ⟨4254011,4493840⟩,
  ⟨4253881,4493717⟩,
  ⟨4253752,4493594⟩,
  ⟨4253623,4493471⟩,
  ⟨4253493,4493349⟩,
  ⟨4253364,4493226⟩,
  ⟨4253235,4493103⟩,
  ⟨4253106,4492980⟩,
  ⟨4252977,4492857⟩,
  ⟨4252848,4492734⟩,
  ⟨4252719,4492612⟩,
  ⟨4252590,4492489⟩,
  ⟨4252461,4492366⟩,
  ⟨4252332,4492244⟩,
  ⟨4252203,4492121⟩,
  ⟨4252074,4491999⟩,
  ⟨4251946,4491876⟩,
  ⟨4251817,4491754⟩,
  ⟨4251688,4491631⟩,
  ⟨4251559,4491509⟩,
  ⟨4251431,4491386⟩,
  ⟨4251302,4491264⟩,
  ⟨4251174,4491142⟩,
  ⟨4251045,4491019⟩,
  ⟨4250916,4490897⟩,
  ⟨4250788,4490775⟩,
  ⟨4250659,4490653⟩,
  ⟨4250531,4490530⟩
]

theorem screenB564600Block03456_03488 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03456 screenB564600Boundary03488 screenB564600Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3456 screenB564600Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03488_03520 : List CellEndpoint := [
  ⟨4250403,4490408⟩,
  ⟨4250274,4490286⟩,
  ⟨4250146,4490164⟩,
  ⟨4250018,4490042⟩,
  ⟨4249889,4489920⟩,
  ⟨4249761,4489798⟩,
  ⟨4249633,4489676⟩,
  ⟨4249505,4489554⟩,
  ⟨4249377,4489432⟩,
  ⟨4249248,4489310⟩,
  ⟨4249120,4489189⟩,
  ⟨4248992,4489067⟩,
  ⟨4248864,4488945⟩,
  ⟨4248736,4488823⟩,
  ⟨4248608,4488702⟩,
  ⟨4248481,4488580⟩,
  ⟨4248353,4488458⟩,
  ⟨4248225,4488337⟩,
  ⟨4248097,4488215⟩,
  ⟨4247969,4488094⟩,
  ⟨4247841,4487972⟩,
  ⟨4247714,4487851⟩,
  ⟨4247586,4487729⟩,
  ⟨4247458,4487608⟩,
  ⟨4247331,4487486⟩,
  ⟨4247203,4487365⟩,
  ⟨4247076,4487244⟩,
  ⟨4246948,4487122⟩,
  ⟨4246821,4487001⟩,
  ⟨4246693,4486880⟩,
  ⟨4246566,4486759⟩,
  ⟨4246438,4486638⟩
]

theorem screenB564600Block03488_03520 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03488 screenB564600Boundary03520 screenB564600Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3488 screenB564600Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03520_03552 : List CellEndpoint := [
  ⟨4246311,4486516⟩,
  ⟨4246184,4486395⟩,
  ⟨4246057,4486274⟩,
  ⟨4245929,4486153⟩,
  ⟨4245802,4486032⟩,
  ⟨4245675,4485911⟩,
  ⟨4245548,4485790⟩,
  ⟨4245421,4485669⟩,
  ⟨4245294,4485549⟩,
  ⟨4245166,4485428⟩,
  ⟨4245039,4485307⟩,
  ⟨4244912,4485186⟩,
  ⟨4244785,4485065⟩,
  ⟨4244659,4484945⟩,
  ⟨4244532,4484824⟩,
  ⟨4244405,4484703⟩,
  ⟨4244278,4484583⟩,
  ⟨4244151,4484462⟩,
  ⟨4244024,4484342⟩,
  ⟨4243898,4484221⟩,
  ⟨4243771,4484100⟩,
  ⟨4243644,4483980⟩,
  ⟨4243518,4483860⟩,
  ⟨4243391,4483739⟩,
  ⟨4243265,4483619⟩,
  ⟨4243138,4483498⟩,
  ⟨4243011,4483378⟩,
  ⟨4242885,4483258⟩,
  ⟨4242759,4483138⟩,
  ⟨4242632,4483017⟩,
  ⟨4242506,4482897⟩,
  ⟨4242379,4482777⟩
]

theorem screenB564600Block03520_03552 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03520 screenB564600Boundary03552 screenB564600Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3520 screenB564600Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03552_03584 : List CellEndpoint := [
  ⟨4242253,4482657⟩,
  ⟨4242127,4482537⟩,
  ⟨4242001,4482417⟩,
  ⟨4241874,4482297⟩,
  ⟨4241748,4482177⟩,
  ⟨4241622,4482057⟩,
  ⟨4241496,4481937⟩,
  ⟨4241370,4481817⟩,
  ⟨4241244,4481697⟩,
  ⟨4241118,4481577⟩,
  ⟨4240992,4481457⟩,
  ⟨4240866,4481337⟩,
  ⟨4240740,4481218⟩,
  ⟨4240614,4481098⟩,
  ⟨4240488,4480978⟩,
  ⟨4240362,4480859⟩,
  ⟨4240237,4480739⟩,
  ⟨4240111,4480619⟩,
  ⟨4239985,4480500⟩,
  ⟨4239859,4480380⟩,
  ⟨4239734,4480261⟩,
  ⟨4239608,4480141⟩,
  ⟨4239482,4480022⟩,
  ⟨4239357,4479902⟩,
  ⟨4239231,4479783⟩,
  ⟨4239106,4479664⟩,
  ⟨4238980,4479544⟩,
  ⟨4238855,4479425⟩,
  ⟨4238729,4479306⟩,
  ⟨4238604,4479186⟩,
  ⟨4238479,4479067⟩,
  ⟨4238353,4478948⟩
]

theorem screenB564600Block03552_03584 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03552 screenB564600Boundary03584 screenB564600Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3552 screenB564600Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03584_03616 : List CellEndpoint := [
  ⟨4238228,4478829⟩,
  ⟨4238103,4478710⟩,
  ⟨4237978,4478591⟩,
  ⟨4237852,4478472⟩,
  ⟨4237727,4478353⟩,
  ⟨4237602,4478234⟩,
  ⟨4237477,4478115⟩,
  ⟨4237352,4477996⟩,
  ⟨4237227,4477877⟩,
  ⟨4237102,4477758⟩,
  ⟨4236977,4477639⟩,
  ⟨4236852,4477520⟩,
  ⟨4236727,4477401⟩,
  ⟨4236602,4477283⟩,
  ⟨4236477,4477164⟩,
  ⟨4236352,4477045⟩,
  ⟨4236228,4476927⟩,
  ⟨4236103,4476808⟩,
  ⟨4235978,4476689⟩,
  ⟨4235853,4476571⟩,
  ⟨4235729,4476452⟩,
  ⟨4235604,4476334⟩,
  ⟨4235480,4476215⟩,
  ⟨4235355,4476097⟩,
  ⟨4235230,4475978⟩,
  ⟨4235106,4475860⟩,
  ⟨4234981,4475741⟩,
  ⟨4234857,4475623⟩,
  ⟨4234733,4475505⟩,
  ⟨4234608,4475387⟩,
  ⟨4234484,4475268⟩,
  ⟨4234360,4475150⟩
]

theorem screenB564600Block03584_03616 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03584 screenB564600Boundary03616 screenB564600Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3584 screenB564600Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03616_03648 : List CellEndpoint := [
  ⟨4234235,4475032⟩,
  ⟨4234111,4474914⟩,
  ⟨4233987,4474796⟩,
  ⟨4233863,4474677⟩,
  ⟨4233738,4474559⟩,
  ⟨4233614,4474441⟩,
  ⟨4233490,4474323⟩,
  ⟨4233366,4474205⟩,
  ⟨4233242,4474087⟩,
  ⟨4233118,4473970⟩,
  ⟨4232994,4473852⟩,
  ⟨4232870,4473734⟩,
  ⟨4232746,4473616⟩,
  ⟨4232622,4473498⟩,
  ⟨4232498,4473380⟩,
  ⟨4232375,4473263⟩,
  ⟨4232251,4473145⟩,
  ⟨4232127,4473027⟩,
  ⟨4232003,4472910⟩,
  ⟨4231880,4472792⟩,
  ⟨4231756,4472674⟩,
  ⟨4231632,4472557⟩,
  ⟨4231509,4472439⟩,
  ⟨4231385,4472322⟩,
  ⟨4231262,4472204⟩,
  ⟨4231138,4472087⟩,
  ⟨4231015,4471969⟩,
  ⟨4230891,4471852⟩,
  ⟨4230768,4471735⟩,
  ⟨4230644,4471617⟩,
  ⟨4230521,4471500⟩,
  ⟨4230398,4471383⟩
]

theorem screenB564600Block03616_03648 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03616 screenB564600Boundary03648 screenB564600Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3616 screenB564600Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03648_03680 : List CellEndpoint := [
  ⟨4230274,4471265⟩,
  ⟨4230151,4471148⟩,
  ⟨4230028,4471031⟩,
  ⟨4229905,4470914⟩,
  ⟨4229781,4470797⟩,
  ⟨4229658,4470680⟩,
  ⟨4229535,4470563⟩,
  ⟨4229412,4470446⟩,
  ⟨4229289,4470329⟩,
  ⟨4229166,4470212⟩,
  ⟨4229043,4470095⟩,
  ⟨4228920,4469978⟩,
  ⟨4228797,4469861⟩,
  ⟨4228674,4469744⟩,
  ⟨4228551,4469627⟩,
  ⟨4228428,4469510⟩,
  ⟨4228306,4469394⟩,
  ⟨4228183,4469277⟩,
  ⟨4228060,4469160⟩,
  ⟨4227937,4469043⟩,
  ⟨4227815,4468927⟩,
  ⟨4227692,4468810⟩,
  ⟨4227569,4468693⟩,
  ⟨4227447,4468577⟩,
  ⟨4227324,4468460⟩,
  ⟨4227202,4468344⟩,
  ⟨4227079,4468227⟩,
  ⟨4226957,4468111⟩,
  ⟨4226834,4467994⟩,
  ⟨4226712,4467878⟩,
  ⟨4226589,4467762⟩,
  ⟨4226467,4467645⟩
]

theorem screenB564600Block03648_03680 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03648 screenB564600Boundary03680 screenB564600Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3648 screenB564600Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03680_03712 : List CellEndpoint := [
  ⟨4226345,4467529⟩,
  ⟨4226222,4467413⟩,
  ⟨4226100,4467297⟩,
  ⟨4225978,4467180⟩,
  ⟨4225855,4467064⟩,
  ⟨4225733,4466948⟩,
  ⟨4225611,4466832⟩,
  ⟨4225489,4466716⟩,
  ⟨4225367,4466600⟩,
  ⟨4225245,4466484⟩,
  ⟨4225123,4466368⟩,
  ⟨4225001,4466252⟩,
  ⟨4224879,4466136⟩,
  ⟨4224757,4466020⟩,
  ⟨4224635,4465904⟩,
  ⟨4224513,4465788⟩,
  ⟨4224391,4465672⟩,
  ⟨4224269,4465556⟩,
  ⟨4224148,4465440⟩,
  ⟨4224026,4465325⟩,
  ⟨4223904,4465209⟩,
  ⟨4223782,4465093⟩,
  ⟨4223661,4464977⟩,
  ⟨4223539,4464862⟩,
  ⟨4223417,4464746⟩,
  ⟨4223296,4464631⟩,
  ⟨4223174,4464515⟩,
  ⟨4223053,4464399⟩,
  ⟨4222931,4464284⟩,
  ⟨4222810,4464168⟩,
  ⟨4222688,4464053⟩,
  ⟨4222567,4463938⟩
]

theorem screenB564600Block03680_03712 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03680 screenB564600Boundary03712 screenB564600Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3680 screenB564600Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03712_03744 : List CellEndpoint := [
  ⟨4222445,4463822⟩,
  ⟨4222324,4463707⟩,
  ⟨4222203,4463591⟩,
  ⟨4222082,4463476⟩,
  ⟨4221960,4463361⟩,
  ⟨4221839,4463246⟩,
  ⟨4221718,4463130⟩,
  ⟨4221597,4463015⟩,
  ⟨4221475,4462900⟩,
  ⟨4221354,4462785⟩,
  ⟨4221233,4462670⟩,
  ⟨4221112,4462555⟩,
  ⟨4220991,4462440⟩,
  ⟨4220870,4462325⟩,
  ⟨4220749,4462210⟩,
  ⟨4220628,4462095⟩,
  ⟨4220507,4461980⟩,
  ⟨4220386,4461865⟩,
  ⟨4220266,4461750⟩,
  ⟨4220145,4461635⟩,
  ⟨4220024,4461520⟩,
  ⟨4219903,4461405⟩,
  ⟨4219782,4461291⟩,
  ⟨4219662,4461176⟩,
  ⟨4219541,4461061⟩,
  ⟨4219420,4460946⟩,
  ⟨4219300,4460832⟩,
  ⟨4219179,4460717⟩,
  ⟨4219059,4460602⟩,
  ⟨4218938,4460488⟩,
  ⟨4218818,4460373⟩,
  ⟨4218697,4460259⟩
]

theorem screenB564600Block03712_03744 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03712 screenB564600Boundary03744 screenB564600Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3712 screenB564600Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03744_03776 : List CellEndpoint := [
  ⟨4218577,4460144⟩,
  ⟨4218456,4460030⟩,
  ⟨4218336,4459915⟩,
  ⟨4218216,4459801⟩,
  ⟨4218095,4459687⟩,
  ⟨4217975,4459572⟩,
  ⟨4217855,4459458⟩,
  ⟨4217734,4459344⟩,
  ⟨4217614,4459229⟩,
  ⟨4217494,4459115⟩,
  ⟨4217374,4459001⟩,
  ⟨4217254,4458887⟩,
  ⟨4217134,4458772⟩,
  ⟨4217014,4458658⟩,
  ⟨4216893,4458544⟩,
  ⟨4216773,4458430⟩,
  ⟨4216653,4458316⟩,
  ⟨4216534,4458202⟩,
  ⟨4216414,4458088⟩,
  ⟨4216294,4457974⟩,
  ⟨4216174,4457860⟩,
  ⟨4216054,4457746⟩,
  ⟨4215934,4457632⟩,
  ⟨4215814,4457518⟩,
  ⟨4215695,4457405⟩,
  ⟨4215575,4457291⟩,
  ⟨4215455,4457177⟩,
  ⟨4215336,4457063⟩,
  ⟨4215216,4456950⟩,
  ⟨4215096,4456836⟩,
  ⟨4214977,4456722⟩,
  ⟨4214857,4456609⟩
]

theorem screenB564600Block03744_03776 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03744 screenB564600Boundary03776 screenB564600Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3744 screenB564600Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03776_03808 : List CellEndpoint := [
  ⟨4214738,4456495⟩,
  ⟨4214618,4456381⟩,
  ⟨4214499,4456268⟩,
  ⟨4214379,4456154⟩,
  ⟨4214260,4456041⟩,
  ⟨4214140,4455927⟩,
  ⟨4214021,4455814⟩,
  ⟨4213902,4455700⟩,
  ⟨4213782,4455587⟩,
  ⟨4213663,4455474⟩,
  ⟨4213544,4455360⟩,
  ⟨4213425,4455247⟩,
  ⟨4213306,4455134⟩,
  ⟨4213186,4455021⟩,
  ⟨4213067,4454907⟩,
  ⟨4212948,4454794⟩,
  ⟨4212829,4454681⟩,
  ⟨4212710,4454568⟩,
  ⟨4212591,4454455⟩,
  ⟨4212472,4454342⟩,
  ⟨4212353,4454228⟩,
  ⟨4212234,4454115⟩,
  ⟨4212115,4454002⟩,
  ⟨4211996,4453889⟩,
  ⟨4211878,4453776⟩,
  ⟨4211759,4453664⟩,
  ⟨4211640,4453551⟩,
  ⟨4211521,4453438⟩,
  ⟨4211402,4453325⟩,
  ⟨4211284,4453212⟩,
  ⟨4211165,4453099⟩,
  ⟨4211046,4452987⟩
]

theorem screenB564600Block03776_03808 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03776 screenB564600Boundary03808 screenB564600Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3776 screenB564600Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03808_03840 : List CellEndpoint := [
  ⟨4210928,4452874⟩,
  ⟨4210809,4452761⟩,
  ⟨4210691,4452648⟩,
  ⟨4210572,4452536⟩,
  ⟨4210454,4452423⟩,
  ⟨4210335,4452310⟩,
  ⟨4210217,4452198⟩,
  ⟨4210098,4452085⟩,
  ⟨4209980,4451973⟩,
  ⟨4209861,4451860⟩,
  ⟨4209743,4451748⟩,
  ⟨4209625,4451635⟩,
  ⟨4209507,4451523⟩,
  ⟨4209388,4451411⟩,
  ⟨4209270,4451298⟩,
  ⟨4209152,4451186⟩,
  ⟨4209034,4451074⟩,
  ⟨4208916,4450961⟩,
  ⟨4208797,4450849⟩,
  ⟨4208679,4450737⟩,
  ⟨4208561,4450625⟩,
  ⟨4208443,4450512⟩,
  ⟨4208325,4450400⟩,
  ⟨4208207,4450288⟩,
  ⟨4208089,4450176⟩,
  ⟨4207971,4450064⟩,
  ⟨4207854,4449952⟩,
  ⟨4207736,4449840⟩,
  ⟨4207618,4449728⟩,
  ⟨4207500,4449616⟩,
  ⟨4207382,4449504⟩,
  ⟨4207264,4449392⟩
]

theorem screenB564600Block03808_03840 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03808 screenB564600Boundary03840 screenB564600Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3808 screenB564600Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03840_03872 : List CellEndpoint := [
  ⟨4207147,4449280⟩,
  ⟨4207029,4449168⟩,
  ⟨4206911,4449056⟩,
  ⟨4206794,4448945⟩,
  ⟨4206676,4448833⟩,
  ⟨4206559,4448721⟩,
  ⟨4206441,4448609⟩,
  ⟨4206323,4448498⟩,
  ⟨4206206,4448386⟩,
  ⟨4206088,4448274⟩,
  ⟨4205971,4448163⟩,
  ⟨4205854,4448051⟩,
  ⟨4205736,4447940⟩,
  ⟨4205619,4447828⟩,
  ⟨4205501,4447717⟩,
  ⟨4205384,4447605⟩,
  ⟨4205267,4447494⟩,
  ⟨4205150,4447382⟩,
  ⟨4205032,4447271⟩,
  ⟨4204915,4447159⟩,
  ⟨4204798,4447048⟩,
  ⟨4204681,4446937⟩,
  ⟨4204564,4446825⟩,
  ⟨4204447,4446714⟩,
  ⟨4204330,4446603⟩,
  ⟨4204212,4446492⟩,
  ⟨4204095,4446380⟩,
  ⟨4203978,4446269⟩,
  ⟨4203862,4446158⟩,
  ⟨4203745,4446047⟩,
  ⟨4203628,4445936⟩,
  ⟨4203511,4445825⟩
]

theorem screenB564600Block03840_03872 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03840 screenB564600Boundary03872 screenB564600Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3840 screenB564600Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03872_03904 : List CellEndpoint := [
  ⟨4203394,4445714⟩,
  ⟨4203277,4445603⟩,
  ⟨4203160,4445492⟩,
  ⟨4203044,4445381⟩,
  ⟨4202927,4445270⟩,
  ⟨4202810,4445159⟩,
  ⟨4202693,4445048⟩,
  ⟨4202577,4444937⟩,
  ⟨4202460,4444826⟩,
  ⟨4202344,4444716⟩,
  ⟨4202227,4444605⟩,
  ⟨4202110,4444494⟩,
  ⟨4201994,4444383⟩,
  ⟨4201877,4444273⟩,
  ⟨4201761,4444162⟩,
  ⟨4201644,4444051⟩,
  ⟨4201528,4443941⟩,
  ⟨4201412,4443830⟩,
  ⟨4201295,4443719⟩,
  ⟨4201179,4443609⟩,
  ⟨4201063,4443498⟩,
  ⟨4200946,4443388⟩,
  ⟨4200830,4443277⟩,
  ⟨4200714,4443167⟩,
  ⟨4200598,4443057⟩,
  ⟨4200482,4442946⟩,
  ⟨4200365,4442836⟩,
  ⟨4200249,4442725⟩,
  ⟨4200133,4442615⟩,
  ⟨4200017,4442505⟩,
  ⟨4199901,4442395⟩,
  ⟨4199785,4442284⟩
]

theorem screenB564600Block03872_03904 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03872 screenB564600Boundary03904 screenB564600Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3872 screenB564600Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03904_03936 : List CellEndpoint := [
  ⟨4199669,4442174⟩,
  ⟨4199553,4442064⟩,
  ⟨4199437,4441954⟩,
  ⟨4199321,4441844⟩,
  ⟨4199205,4441734⟩,
  ⟨4199090,4441623⟩,
  ⟨4198974,4441513⟩,
  ⟨4198858,4441403⟩,
  ⟨4198742,4441293⟩,
  ⟨4198626,4441183⟩,
  ⟨4198511,4441073⟩,
  ⟨4198395,4440963⟩,
  ⟨4198279,4440854⟩,
  ⟨4198164,4440744⟩,
  ⟨4198048,4440634⟩,
  ⟨4197933,4440524⟩,
  ⟨4197817,4440414⟩,
  ⟨4197701,4440304⟩,
  ⟨4197586,4440195⟩,
  ⟨4197470,4440085⟩,
  ⟨4197355,4439975⟩,
  ⟨4197240,4439866⟩,
  ⟨4197124,4439756⟩,
  ⟨4197009,4439646⟩,
  ⟨4196893,4439537⟩,
  ⟨4196778,4439427⟩,
  ⟨4196663,4439318⟩,
  ⟨4196548,4439208⟩,
  ⟨4196432,4439099⟩,
  ⟨4196317,4438989⟩,
  ⟨4196202,4438880⟩,
  ⟨4196087,4438770⟩
]

theorem screenB564600Block03904_03936 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03904 screenB564600Boundary03936 screenB564600Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3904 screenB564600Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03936_03968 : List CellEndpoint := [
  ⟨4195972,4438661⟩,
  ⟨4195857,4438551⟩,
  ⟨4195741,4438442⟩,
  ⟨4195626,4438333⟩,
  ⟨4195511,4438223⟩,
  ⟨4195396,4438114⟩,
  ⟨4195281,4438005⟩,
  ⟨4195166,4437896⟩,
  ⟨4195051,4437787⟩,
  ⟨4194937,4437677⟩,
  ⟨4194822,4437568⟩,
  ⟨4194707,4437459⟩,
  ⟨4194592,4437350⟩,
  ⟨4194477,4437241⟩,
  ⟨4194362,4437132⟩,
  ⟨4194248,4437023⟩,
  ⟨4194133,4436914⟩,
  ⟨4194018,4436805⟩,
  ⟨4193904,4436696⟩,
  ⟨4193789,4436587⟩,
  ⟨4193674,4436478⟩,
  ⟨4193560,4436369⟩,
  ⟨4193445,4436260⟩,
  ⟨4193331,4436152⟩,
  ⟨4193216,4436043⟩,
  ⟨4193102,4435934⟩,
  ⟨4192987,4435825⟩,
  ⟨4192873,4435717⟩,
  ⟨4192759,4435608⟩,
  ⟨4192644,4435499⟩,
  ⟨4192530,4435391⟩,
  ⟨4192415,4435282⟩
]

theorem screenB564600Block03936_03968 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03936 screenB564600Boundary03968 screenB564600Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3936 screenB564600Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03968_04000 : List CellEndpoint := [
  ⟨4192301,4435173⟩,
  ⟨4192187,4435065⟩,
  ⟨4192073,4434956⟩,
  ⟨4191958,4434848⟩,
  ⟨4191844,4434739⟩,
  ⟨4191730,4434631⟩,
  ⟨4191616,4434522⟩,
  ⟨4191502,4434414⟩,
  ⟨4191388,4434306⟩,
  ⟨4191274,4434197⟩,
  ⟨4191160,4434089⟩,
  ⟨4191046,4433981⟩,
  ⟨4190932,4433872⟩,
  ⟨4190818,4433764⟩,
  ⟨4190704,4433656⟩,
  ⟨4190590,4433548⟩,
  ⟨4190476,4433439⟩,
  ⟨4190362,4433331⟩,
  ⟨4190248,4433223⟩,
  ⟨4190134,4433115⟩,
  ⟨4190021,4433007⟩,
  ⟨4189907,4432899⟩,
  ⟨4189793,4432791⟩,
  ⟨4189679,4432683⟩,
  ⟨4189566,4432575⟩,
  ⟨4189452,4432467⟩,
  ⟨4189338,4432359⟩,
  ⟨4189225,4432251⟩,
  ⟨4189111,4432143⟩,
  ⟨4188998,4432035⟩,
  ⟨4188884,4431927⟩,
  ⟨4188771,4431819⟩
]

theorem screenB564600Block03968_04000 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03968 screenB564600Boundary04000 screenB564600Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3968 screenB564600Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04000_04032 : List CellEndpoint := [
  ⟨4188657,4431712⟩,
  ⟨4188544,4431604⟩,
  ⟨4188430,4431496⟩,
  ⟨4188317,4431388⟩,
  ⟨4188204,4431281⟩,
  ⟨4188090,4431173⟩,
  ⟨4187977,4431065⟩,
  ⟨4187864,4430958⟩,
  ⟨4187750,4430850⟩,
  ⟨4187637,4430742⟩,
  ⟨4187524,4430635⟩,
  ⟨4187411,4430527⟩,
  ⟨4187298,4430420⟩,
  ⟨4187184,4430312⟩,
  ⟨4187071,4430205⟩,
  ⟨4186958,4430097⟩,
  ⟨4186845,4429990⟩,
  ⟨4186732,4429883⟩,
  ⟨4186619,4429775⟩,
  ⟨4186506,4429668⟩,
  ⟨4186393,4429561⟩,
  ⟨4186280,4429453⟩,
  ⟨4186167,4429346⟩,
  ⟨4186054,4429239⟩,
  ⟨4185942,4429132⟩,
  ⟨4185829,4429024⟩,
  ⟨4185716,4428917⟩,
  ⟨4185603,4428810⟩,
  ⟨4185490,4428703⟩,
  ⟨4185378,4428596⟩,
  ⟨4185265,4428489⟩,
  ⟨4185152,4428382⟩
]

theorem screenB564600Block04000_04032 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04000 screenB564600Boundary04032 screenB564600Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4000 screenB564600Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04032_04064 : List CellEndpoint := [
  ⟨4185040,4428275⟩,
  ⟨4184927,4428168⟩,
  ⟨4184814,4428061⟩,
  ⟨4184702,4427954⟩,
  ⟨4184589,4427847⟩,
  ⟨4184477,4427740⟩,
  ⟨4184364,4427633⟩,
  ⟨4184252,4427526⟩,
  ⟨4184139,4427420⟩,
  ⟨4184027,4427313⟩,
  ⟨4183914,4427206⟩,
  ⟨4183802,4427099⟩,
  ⟨4183690,4426992⟩,
  ⟨4183577,4426886⟩,
  ⟨4183465,4426779⟩,
  ⟨4183353,4426672⟩,
  ⟨4183240,4426566⟩,
  ⟨4183128,4426459⟩,
  ⟨4183016,4426353⟩,
  ⟨4182904,4426246⟩,
  ⟨4182792,4426139⟩,
  ⟨4182679,4426033⟩,
  ⟨4182567,4425926⟩,
  ⟨4182455,4425820⟩,
  ⟨4182343,4425714⟩,
  ⟨4182231,4425607⟩,
  ⟨4182119,4425501⟩,
  ⟨4182007,4425394⟩,
  ⟨4181895,4425288⟩,
  ⟨4181783,4425182⟩,
  ⟨4181671,4425075⟩,
  ⟨4181559,4424969⟩
]

theorem screenB564600Block04032_04064 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04032 screenB564600Boundary04064 screenB564600Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4032 screenB564600Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows04064_04096 : List CellEndpoint := [
  ⟨4181448,4424863⟩,
  ⟨4181336,4424757⟩,
  ⟨4181224,4424650⟩,
  ⟨4181112,4424544⟩,
  ⟨4181000,4424438⟩,
  ⟨4180889,4424332⟩,
  ⟨4180777,4424226⟩,
  ⟨4180665,4424120⟩,
  ⟨4180554,4424014⟩,
  ⟨4180442,4423908⟩,
  ⟨4180330,4423802⟩,
  ⟨4180219,4423696⟩,
  ⟨4180107,4423590⟩,
  ⟨4179996,4423484⟩,
  ⟨4179884,4423378⟩,
  ⟨4179773,4423272⟩,
  ⟨4179661,4423166⟩,
  ⟨4179550,4423060⟩,
  ⟨4179438,4422954⟩,
  ⟨4179327,4422849⟩,
  ⟨4179216,4422743⟩,
  ⟨4179104,4422637⟩,
  ⟨4178993,4422531⟩,
  ⟨4178882,4422426⟩,
  ⟨4178770,4422320⟩,
  ⟨4178659,4422214⟩,
  ⟨4178548,4422109⟩,
  ⟨4178437,4422003⟩,
  ⟨4178326,4421897⟩,
  ⟨4178214,4421792⟩,
  ⟨4178103,4421686⟩,
  ⟨4177992,4421581⟩
]

theorem screenB564600Block04064_04096 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04064 screenB564600Boundary04096 screenB564600Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 4064 screenB564600Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03072_03136 : List CellEndpoint := screenB564600Rows03072_03104++screenB564600Rows03104_03136
theorem screenB564600Block03072_03136 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03072 screenB564600Boundary03136 screenB564600Rows03072_03136 :=
  screenB564600Block03072_03104.append screenB564600Block03104_03136

def screenB564600Rows03136_03200 : List CellEndpoint := screenB564600Rows03136_03168++screenB564600Rows03168_03200
theorem screenB564600Block03136_03200 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03136 screenB564600Boundary03200 screenB564600Rows03136_03200 :=
  screenB564600Block03136_03168.append screenB564600Block03168_03200

def screenB564600Rows03072_03200 : List CellEndpoint := screenB564600Rows03072_03136++screenB564600Rows03136_03200
theorem screenB564600Block03072_03200 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03072 screenB564600Boundary03200 screenB564600Rows03072_03200 :=
  screenB564600Block03072_03136.append screenB564600Block03136_03200

def screenB564600Rows03200_03264 : List CellEndpoint := screenB564600Rows03200_03232++screenB564600Rows03232_03264
theorem screenB564600Block03200_03264 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03200 screenB564600Boundary03264 screenB564600Rows03200_03264 :=
  screenB564600Block03200_03232.append screenB564600Block03232_03264

def screenB564600Rows03264_03328 : List CellEndpoint := screenB564600Rows03264_03296++screenB564600Rows03296_03328
theorem screenB564600Block03264_03328 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03264 screenB564600Boundary03328 screenB564600Rows03264_03328 :=
  screenB564600Block03264_03296.append screenB564600Block03296_03328

def screenB564600Rows03200_03328 : List CellEndpoint := screenB564600Rows03200_03264++screenB564600Rows03264_03328
theorem screenB564600Block03200_03328 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03200 screenB564600Boundary03328 screenB564600Rows03200_03328 :=
  screenB564600Block03200_03264.append screenB564600Block03264_03328

def screenB564600Rows03072_03328 : List CellEndpoint := screenB564600Rows03072_03200++screenB564600Rows03200_03328
theorem screenB564600Block03072_03328 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03072 screenB564600Boundary03328 screenB564600Rows03072_03328 :=
  screenB564600Block03072_03200.append screenB564600Block03200_03328

def screenB564600Rows03328_03392 : List CellEndpoint := screenB564600Rows03328_03360++screenB564600Rows03360_03392
theorem screenB564600Block03328_03392 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03328 screenB564600Boundary03392 screenB564600Rows03328_03392 :=
  screenB564600Block03328_03360.append screenB564600Block03360_03392

def screenB564600Rows03392_03456 : List CellEndpoint := screenB564600Rows03392_03424++screenB564600Rows03424_03456
theorem screenB564600Block03392_03456 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03392 screenB564600Boundary03456 screenB564600Rows03392_03456 :=
  screenB564600Block03392_03424.append screenB564600Block03424_03456

def screenB564600Rows03328_03456 : List CellEndpoint := screenB564600Rows03328_03392++screenB564600Rows03392_03456
theorem screenB564600Block03328_03456 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03328 screenB564600Boundary03456 screenB564600Rows03328_03456 :=
  screenB564600Block03328_03392.append screenB564600Block03392_03456

def screenB564600Rows03456_03520 : List CellEndpoint := screenB564600Rows03456_03488++screenB564600Rows03488_03520
theorem screenB564600Block03456_03520 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03456 screenB564600Boundary03520 screenB564600Rows03456_03520 :=
  screenB564600Block03456_03488.append screenB564600Block03488_03520

def screenB564600Rows03520_03584 : List CellEndpoint := screenB564600Rows03520_03552++screenB564600Rows03552_03584
theorem screenB564600Block03520_03584 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03520 screenB564600Boundary03584 screenB564600Rows03520_03584 :=
  screenB564600Block03520_03552.append screenB564600Block03552_03584

def screenB564600Rows03456_03584 : List CellEndpoint := screenB564600Rows03456_03520++screenB564600Rows03520_03584
theorem screenB564600Block03456_03584 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03456 screenB564600Boundary03584 screenB564600Rows03456_03584 :=
  screenB564600Block03456_03520.append screenB564600Block03520_03584

def screenB564600Rows03328_03584 : List CellEndpoint := screenB564600Rows03328_03456++screenB564600Rows03456_03584
theorem screenB564600Block03328_03584 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03328 screenB564600Boundary03584 screenB564600Rows03328_03584 :=
  screenB564600Block03328_03456.append screenB564600Block03456_03584

def screenB564600Rows03072_03584 : List CellEndpoint := screenB564600Rows03072_03328++screenB564600Rows03328_03584
theorem screenB564600Block03072_03584 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03072 screenB564600Boundary03584 screenB564600Rows03072_03584 :=
  screenB564600Block03072_03328.append screenB564600Block03328_03584

def screenB564600Rows03584_03648 : List CellEndpoint := screenB564600Rows03584_03616++screenB564600Rows03616_03648
theorem screenB564600Block03584_03648 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03584 screenB564600Boundary03648 screenB564600Rows03584_03648 :=
  screenB564600Block03584_03616.append screenB564600Block03616_03648

def screenB564600Rows03648_03712 : List CellEndpoint := screenB564600Rows03648_03680++screenB564600Rows03680_03712
theorem screenB564600Block03648_03712 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03648 screenB564600Boundary03712 screenB564600Rows03648_03712 :=
  screenB564600Block03648_03680.append screenB564600Block03680_03712

def screenB564600Rows03584_03712 : List CellEndpoint := screenB564600Rows03584_03648++screenB564600Rows03648_03712
theorem screenB564600Block03584_03712 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03584 screenB564600Boundary03712 screenB564600Rows03584_03712 :=
  screenB564600Block03584_03648.append screenB564600Block03648_03712

def screenB564600Rows03712_03776 : List CellEndpoint := screenB564600Rows03712_03744++screenB564600Rows03744_03776
theorem screenB564600Block03712_03776 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03712 screenB564600Boundary03776 screenB564600Rows03712_03776 :=
  screenB564600Block03712_03744.append screenB564600Block03744_03776

def screenB564600Rows03776_03840 : List CellEndpoint := screenB564600Rows03776_03808++screenB564600Rows03808_03840
theorem screenB564600Block03776_03840 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03776 screenB564600Boundary03840 screenB564600Rows03776_03840 :=
  screenB564600Block03776_03808.append screenB564600Block03808_03840

def screenB564600Rows03712_03840 : List CellEndpoint := screenB564600Rows03712_03776++screenB564600Rows03776_03840
theorem screenB564600Block03712_03840 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03712 screenB564600Boundary03840 screenB564600Rows03712_03840 :=
  screenB564600Block03712_03776.append screenB564600Block03776_03840

def screenB564600Rows03584_03840 : List CellEndpoint := screenB564600Rows03584_03712++screenB564600Rows03712_03840
theorem screenB564600Block03584_03840 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03584 screenB564600Boundary03840 screenB564600Rows03584_03840 :=
  screenB564600Block03584_03712.append screenB564600Block03712_03840

def screenB564600Rows03840_03904 : List CellEndpoint := screenB564600Rows03840_03872++screenB564600Rows03872_03904
theorem screenB564600Block03840_03904 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03840 screenB564600Boundary03904 screenB564600Rows03840_03904 :=
  screenB564600Block03840_03872.append screenB564600Block03872_03904

def screenB564600Rows03904_03968 : List CellEndpoint := screenB564600Rows03904_03936++screenB564600Rows03936_03968
theorem screenB564600Block03904_03968 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03904 screenB564600Boundary03968 screenB564600Rows03904_03968 :=
  screenB564600Block03904_03936.append screenB564600Block03936_03968

def screenB564600Rows03840_03968 : List CellEndpoint := screenB564600Rows03840_03904++screenB564600Rows03904_03968
theorem screenB564600Block03840_03968 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03840 screenB564600Boundary03968 screenB564600Rows03840_03968 :=
  screenB564600Block03840_03904.append screenB564600Block03904_03968

def screenB564600Rows03968_04032 : List CellEndpoint := screenB564600Rows03968_04000++screenB564600Rows04000_04032
theorem screenB564600Block03968_04032 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03968 screenB564600Boundary04032 screenB564600Rows03968_04032 :=
  screenB564600Block03968_04000.append screenB564600Block04000_04032

def screenB564600Rows04032_04096 : List CellEndpoint := screenB564600Rows04032_04064++screenB564600Rows04064_04096
theorem screenB564600Block04032_04096 : GridCertificateBlock screenB564600Parameters screenB564600Boundary04032 screenB564600Boundary04096 screenB564600Rows04032_04096 :=
  screenB564600Block04032_04064.append screenB564600Block04064_04096

def screenB564600Rows03968_04096 : List CellEndpoint := screenB564600Rows03968_04032++screenB564600Rows04032_04096
theorem screenB564600Block03968_04096 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03968 screenB564600Boundary04096 screenB564600Rows03968_04096 :=
  screenB564600Block03968_04032.append screenB564600Block04032_04096

def screenB564600Rows03840_04096 : List CellEndpoint := screenB564600Rows03840_03968++screenB564600Rows03968_04096
theorem screenB564600Block03840_04096 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03840 screenB564600Boundary04096 screenB564600Rows03840_04096 :=
  screenB564600Block03840_03968.append screenB564600Block03968_04096

def screenB564600Rows03584_04096 : List CellEndpoint := screenB564600Rows03584_03840++screenB564600Rows03840_04096
theorem screenB564600Block03584_04096 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03584 screenB564600Boundary04096 screenB564600Rows03584_04096 :=
  screenB564600Block03584_03840.append screenB564600Block03840_04096

def screenB564600Rows03072_04096 : List CellEndpoint := screenB564600Rows03072_03584++screenB564600Rows03584_04096
theorem screenB564600Block03072_04096 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03072 screenB564600Boundary04096 screenB564600Rows03072_04096 :=
  screenB564600Block03072_03584.append screenB564600Block03584_04096

end V8.RealModel.ScreenGrid
