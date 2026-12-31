import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows05120_05152 : List CellEndpoint := [
  ⟨4035622,4286576⟩,
  ⟨4035530,4286489⟩,
  ⟨4035439,4286402⟩,
  ⟨4035347,4286315⟩,
  ⟨4035255,4286228⟩,
  ⟨4035164,4286142⟩,
  ⟨4035072,4286055⟩,
  ⟨4034980,4285968⟩,
  ⟨4034889,4285882⟩,
  ⟨4034797,4285795⟩,
  ⟨4034706,4285708⟩,
  ⟨4034614,4285622⟩,
  ⟨4034523,4285535⟩,
  ⟨4034431,4285448⟩,
  ⟨4034340,4285362⟩,
  ⟨4034248,4285275⟩,
  ⟨4034157,4285188⟩,
  ⟨4034065,4285102⟩,
  ⟨4033974,4285015⟩,
  ⟨4033883,4284929⟩,
  ⟨4033791,4284842⟩,
  ⟨4033700,4284756⟩,
  ⟨4033608,4284669⟩,
  ⟨4033517,4284583⟩,
  ⟨4033426,4284496⟩,
  ⟨4033334,4284410⟩,
  ⟨4033243,4284324⟩,
  ⟨4033152,4284237⟩,
  ⟨4033061,4284151⟩,
  ⟨4032969,4284064⟩,
  ⟨4032878,4283978⟩,
  ⟨4032787,4283892⟩
]

theorem screenA482200Block05120_05152 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05120 screenA482200Boundary05152 screenA482200Rows05120_05152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5120 screenA482200Rows05120_05152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05152_05184 : List CellEndpoint := [
  ⟨4032696,4283805⟩,
  ⟨4032605,4283719⟩,
  ⟨4032513,4283633⟩,
  ⟨4032422,4283546⟩,
  ⟨4032331,4283460⟩,
  ⟨4032240,4283374⟩,
  ⟨4032149,4283288⟩,
  ⟨4032058,4283201⟩,
  ⟨4031967,4283115⟩,
  ⟨4031876,4283029⟩,
  ⟨4031785,4282943⟩,
  ⟨4031694,4282857⟩,
  ⟨4031603,4282770⟩,
  ⟨4031512,4282684⟩,
  ⟨4031421,4282598⟩,
  ⟨4031330,4282512⟩,
  ⟨4031239,4282426⟩,
  ⟨4031148,4282340⟩,
  ⟨4031057,4282254⟩,
  ⟨4030966,4282168⟩,
  ⟨4030875,4282082⟩,
  ⟨4030784,4281996⟩,
  ⟨4030693,4281910⟩,
  ⟨4030603,4281824⟩,
  ⟨4030512,4281738⟩,
  ⟨4030421,4281652⟩,
  ⟨4030330,4281566⟩,
  ⟨4030239,4281480⟩,
  ⟨4030149,4281394⟩,
  ⟨4030058,4281308⟩,
  ⟨4029967,4281222⟩,
  ⟨4029876,4281136⟩
]

theorem screenA482200Block05152_05184 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05152 screenA482200Boundary05184 screenA482200Rows05152_05184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5152 screenA482200Rows05152_05184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05184_05216 : List CellEndpoint := [
  ⟨4029786,4281051⟩,
  ⟨4029695,4280965⟩,
  ⟨4029604,4280879⟩,
  ⟨4029514,4280793⟩,
  ⟨4029423,4280707⟩,
  ⟨4029333,4280622⟩,
  ⟨4029242,4280536⟩,
  ⟨4029151,4280450⟩,
  ⟨4029061,4280364⟩,
  ⟨4028970,4280279⟩,
  ⟨4028880,4280193⟩,
  ⟨4028789,4280107⟩,
  ⟨4028699,4280022⟩,
  ⟨4028608,4279936⟩,
  ⟨4028518,4279850⟩,
  ⟨4028427,4279765⟩,
  ⟨4028337,4279679⟩,
  ⟨4028246,4279593⟩,
  ⟨4028156,4279508⟩,
  ⟨4028066,4279422⟩,
  ⟨4027975,4279337⟩,
  ⟨4027885,4279251⟩,
  ⟨4027794,4279166⟩,
  ⟨4027704,4279080⟩,
  ⟨4027614,4278995⟩,
  ⟨4027523,4278909⟩,
  ⟨4027433,4278824⟩,
  ⟨4027343,4278738⟩,
  ⟨4027253,4278653⟩,
  ⟨4027162,4278567⟩,
  ⟨4027072,4278482⟩,
  ⟨4026982,4278397⟩
]

theorem screenA482200Block05184_05216 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05184 screenA482200Boundary05216 screenA482200Rows05184_05216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5184 screenA482200Rows05184_05216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05216_05248 : List CellEndpoint := [
  ⟨4026892,4278311⟩,
  ⟨4026802,4278226⟩,
  ⟨4026711,4278140⟩,
  ⟨4026621,4278055⟩,
  ⟨4026531,4277970⟩,
  ⟨4026441,4277885⟩,
  ⟨4026351,4277799⟩,
  ⟨4026261,4277714⟩,
  ⟨4026171,4277629⟩,
  ⟨4026081,4277543⟩,
  ⟨4025991,4277458⟩,
  ⟨4025901,4277373⟩,
  ⟨4025811,4277288⟩,
  ⟨4025721,4277203⟩,
  ⟨4025631,4277117⟩,
  ⟨4025541,4277032⟩,
  ⟨4025451,4276947⟩,
  ⟨4025361,4276862⟩,
  ⟨4025271,4276777⟩,
  ⟨4025181,4276692⟩,
  ⟨4025091,4276607⟩,
  ⟨4025001,4276522⟩,
  ⟨4024911,4276437⟩,
  ⟨4024822,4276352⟩,
  ⟨4024732,4276267⟩,
  ⟨4024642,4276182⟩,
  ⟨4024552,4276097⟩,
  ⟨4024462,4276012⟩,
  ⟨4024373,4275927⟩,
  ⟨4024283,4275842⟩,
  ⟨4024193,4275757⟩,
  ⟨4024103,4275672⟩
]

theorem screenA482200Block05216_05248 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05216 screenA482200Boundary05248 screenA482200Rows05216_05248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5216 screenA482200Rows05216_05248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05248_05280 : List CellEndpoint := [
  ⟨4024014,4275587⟩,
  ⟨4023924,4275502⟩,
  ⟨4023834,4275417⟩,
  ⟨4023745,4275332⟩,
  ⟨4023655,4275248⟩,
  ⟨4023565,4275163⟩,
  ⟨4023476,4275078⟩,
  ⟨4023386,4274993⟩,
  ⟨4023297,4274908⟩,
  ⟨4023207,4274824⟩,
  ⟨4023117,4274739⟩,
  ⟨4023028,4274654⟩,
  ⟨4022938,4274569⟩,
  ⟨4022849,4274485⟩,
  ⟨4022759,4274400⟩,
  ⟨4022670,4274315⟩,
  ⟨4022580,4274231⟩,
  ⟨4022491,4274146⟩,
  ⟨4022402,4274061⟩,
  ⟨4022312,4273977⟩,
  ⟨4022223,4273892⟩,
  ⟨4022133,4273807⟩,
  ⟨4022044,4273723⟩,
  ⟨4021955,4273638⟩,
  ⟨4021865,4273554⟩,
  ⟨4021776,4273469⟩,
  ⟨4021687,4273385⟩,
  ⟨4021597,4273300⟩,
  ⟨4021508,4273216⟩,
  ⟨4021419,4273131⟩,
  ⟨4021330,4273047⟩,
  ⟨4021240,4272962⟩
]

theorem screenA482200Block05248_05280 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05248 screenA482200Boundary05280 screenA482200Rows05248_05280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5248 screenA482200Rows05248_05280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05280_05312 : List CellEndpoint := [
  ⟨4021151,4272878⟩,
  ⟨4021062,4272793⟩,
  ⟨4020973,4272709⟩,
  ⟨4020884,4272625⟩,
  ⟨4020794,4272540⟩,
  ⟨4020705,4272456⟩,
  ⟨4020616,4272371⟩,
  ⟨4020527,4272287⟩,
  ⟨4020438,4272203⟩,
  ⟨4020349,4272118⟩,
  ⟨4020260,4272034⟩,
  ⟨4020171,4271950⟩,
  ⟨4020082,4271866⟩,
  ⟨4019993,4271781⟩,
  ⟨4019904,4271697⟩,
  ⟨4019815,4271613⟩,
  ⟨4019726,4271529⟩,
  ⟨4019637,4271445⟩,
  ⟨4019548,4271360⟩,
  ⟨4019459,4271276⟩,
  ⟨4019370,4271192⟩,
  ⟨4019281,4271108⟩,
  ⟨4019192,4271024⟩,
  ⟨4019103,4270940⟩,
  ⟨4019014,4270856⟩,
  ⟨4018926,4270772⟩,
  ⟨4018837,4270687⟩,
  ⟨4018748,4270603⟩,
  ⟨4018659,4270519⟩,
  ⟨4018570,4270435⟩,
  ⟨4018482,4270351⟩,
  ⟨4018393,4270267⟩
]

theorem screenA482200Block05280_05312 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05280 screenA482200Boundary05312 screenA482200Rows05280_05312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5280 screenA482200Rows05280_05312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05312_05344 : List CellEndpoint := [
  ⟨4018304,4270183⟩,
  ⟨4018215,4270099⟩,
  ⟨4018127,4270015⟩,
  ⟨4018038,4269932⟩,
  ⟨4017949,4269848⟩,
  ⟨4017861,4269764⟩,
  ⟨4017772,4269680⟩,
  ⟨4017683,4269596⟩,
  ⟨4017595,4269512⟩,
  ⟨4017506,4269428⟩,
  ⟨4017417,4269344⟩,
  ⟨4017329,4269261⟩,
  ⟨4017240,4269177⟩,
  ⟨4017152,4269093⟩,
  ⟨4017063,4269009⟩,
  ⟨4016975,4268925⟩,
  ⟨4016886,4268842⟩,
  ⟨4016798,4268758⟩,
  ⟨4016709,4268674⟩,
  ⟨4016621,4268591⟩,
  ⟨4016532,4268507⟩,
  ⟨4016444,4268423⟩,
  ⟨4016356,4268339⟩,
  ⟨4016267,4268256⟩,
  ⟨4016179,4268172⟩,
  ⟨4016090,4268089⟩,
  ⟨4016002,4268005⟩,
  ⟨4015914,4267921⟩,
  ⟨4015825,4267838⟩,
  ⟨4015737,4267754⟩,
  ⟨4015649,4267671⟩,
  ⟨4015560,4267587⟩
]

theorem screenA482200Block05312_05344 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05312 screenA482200Boundary05344 screenA482200Rows05312_05344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5312 screenA482200Rows05312_05344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05344_05376 : List CellEndpoint := [
  ⟨4015472,4267504⟩,
  ⟨4015384,4267420⟩,
  ⟨4015296,4267337⟩,
  ⟨4015208,4267253⟩,
  ⟨4015119,4267170⟩,
  ⟨4015031,4267086⟩,
  ⟨4014943,4267003⟩,
  ⟨4014855,4266919⟩,
  ⟨4014767,4266836⟩,
  ⟨4014678,4266753⟩,
  ⟨4014590,4266669⟩,
  ⟨4014502,4266586⟩,
  ⟨4014414,4266502⟩,
  ⟨4014326,4266419⟩,
  ⟨4014238,4266336⟩,
  ⟨4014150,4266252⟩,
  ⟨4014062,4266169⟩,
  ⟨4013974,4266086⟩,
  ⟨4013886,4266003⟩,
  ⟨4013798,4265919⟩,
  ⟨4013710,4265836⟩,
  ⟨4013622,4265753⟩,
  ⟨4013534,4265670⟩,
  ⟨4013446,4265586⟩,
  ⟨4013358,4265503⟩,
  ⟨4013270,4265420⟩,
  ⟨4013182,4265337⟩,
  ⟨4013095,4265254⟩,
  ⟨4013007,4265171⟩,
  ⟨4012919,4265088⟩,
  ⟨4012831,4265004⟩,
  ⟨4012743,4264921⟩
]

theorem screenA482200Block05344_05376 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05344 screenA482200Boundary05376 screenA482200Rows05344_05376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5344 screenA482200Rows05344_05376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05376_05408 : List CellEndpoint := [
  ⟨4012655,4264838⟩,
  ⟨4012568,4264755⟩,
  ⟨4012480,4264672⟩,
  ⟨4012392,4264589⟩,
  ⟨4012304,4264506⟩,
  ⟨4012217,4264423⟩,
  ⟨4012129,4264340⟩,
  ⟨4012041,4264257⟩,
  ⟨4011954,4264174⟩,
  ⟨4011866,4264091⟩,
  ⟨4011778,4264008⟩,
  ⟨4011691,4263925⟩,
  ⟨4011603,4263843⟩,
  ⟨4011515,4263760⟩,
  ⟨4011428,4263677⟩,
  ⟨4011340,4263594⟩,
  ⟨4011253,4263511⟩,
  ⟨4011165,4263428⟩,
  ⟨4011078,4263345⟩,
  ⟨4010990,4263263⟩,
  ⟨4010903,4263180⟩,
  ⟨4010815,4263097⟩,
  ⟨4010728,4263014⟩,
  ⟨4010640,4262932⟩,
  ⟨4010553,4262849⟩,
  ⟨4010465,4262766⟩,
  ⟨4010378,4262683⟩,
  ⟨4010290,4262601⟩,
  ⟨4010203,4262518⟩,
  ⟨4010116,4262435⟩,
  ⟨4010028,4262353⟩,
  ⟨4009941,4262270⟩
]

theorem screenA482200Block05376_05408 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05376 screenA482200Boundary05408 screenA482200Rows05376_05408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5376 screenA482200Rows05376_05408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05408_05440 : List CellEndpoint := [
  ⟨4009854,4262187⟩,
  ⟨4009766,4262105⟩,
  ⟨4009679,4262022⟩,
  ⟨4009592,4261940⟩,
  ⟨4009504,4261857⟩,
  ⟨4009417,4261774⟩,
  ⟨4009330,4261692⟩,
  ⟨4009243,4261609⟩,
  ⟨4009156,4261527⟩,
  ⟨4009068,4261444⟩,
  ⟨4008981,4261362⟩,
  ⟨4008894,4261279⟩,
  ⟨4008807,4261197⟩,
  ⟨4008720,4261114⟩,
  ⟨4008632,4261032⟩,
  ⟨4008545,4260950⟩,
  ⟨4008458,4260867⟩,
  ⟨4008371,4260785⟩,
  ⟨4008284,4260702⟩,
  ⟨4008197,4260620⟩,
  ⟨4008110,4260538⟩,
  ⟨4008023,4260455⟩,
  ⟨4007936,4260373⟩,
  ⟨4007849,4260291⟩,
  ⟨4007762,4260208⟩,
  ⟨4007675,4260126⟩,
  ⟨4007588,4260044⟩,
  ⟨4007501,4259962⟩,
  ⟨4007414,4259879⟩,
  ⟨4007327,4259797⟩,
  ⟨4007240,4259715⟩,
  ⟨4007153,4259633⟩
]

theorem screenA482200Block05408_05440 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05408 screenA482200Boundary05440 screenA482200Rows05408_05440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5408 screenA482200Rows05408_05440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05440_05472 : List CellEndpoint := [
  ⟨4007067,4259551⟩,
  ⟨4006980,4259468⟩,
  ⟨4006893,4259386⟩,
  ⟨4006806,4259304⟩,
  ⟨4006719,4259222⟩,
  ⟨4006632,4259140⟩,
  ⟨4006546,4259058⟩,
  ⟨4006459,4258976⟩,
  ⟨4006372,4258894⟩,
  ⟨4006285,4258811⟩,
  ⟨4006199,4258729⟩,
  ⟨4006112,4258647⟩,
  ⟨4006025,4258565⟩,
  ⟨4005938,4258483⟩,
  ⟨4005852,4258401⟩,
  ⟨4005765,4258319⟩,
  ⟨4005679,4258237⟩,
  ⟨4005592,4258155⟩,
  ⟨4005505,4258073⟩,
  ⟨4005419,4257992⟩,
  ⟨4005332,4257910⟩,
  ⟨4005245,4257828⟩,
  ⟨4005159,4257746⟩,
  ⟨4005072,4257664⟩,
  ⟨4004986,4257582⟩,
  ⟨4004899,4257500⟩,
  ⟨4004813,4257418⟩,
  ⟨4004726,4257337⟩,
  ⟨4004640,4257255⟩,
  ⟨4004553,4257173⟩,
  ⟨4004467,4257091⟩,
  ⟨4004380,4257009⟩
]

theorem screenA482200Block05440_05472 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05440 screenA482200Boundary05472 screenA482200Rows05440_05472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5440 screenA482200Rows05440_05472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05472_05504 : List CellEndpoint := [
  ⟨4004294,4256928⟩,
  ⟨4004208,4256846⟩,
  ⟨4004121,4256764⟩,
  ⟨4004035,4256683⟩,
  ⟨4003949,4256601⟩,
  ⟨4003862,4256519⟩,
  ⟨4003776,4256437⟩,
  ⟨4003690,4256356⟩,
  ⟨4003603,4256274⟩,
  ⟨4003517,4256193⟩,
  ⟨4003431,4256111⟩,
  ⟨4003344,4256029⟩,
  ⟨4003258,4255948⟩,
  ⟨4003172,4255866⟩,
  ⟨4003086,4255785⟩,
  ⟨4002999,4255703⟩,
  ⟨4002913,4255622⟩,
  ⟨4002827,4255540⟩,
  ⟨4002741,4255458⟩,
  ⟨4002655,4255377⟩,
  ⟨4002569,4255295⟩,
  ⟨4002482,4255214⟩,
  ⟨4002396,4255133⟩,
  ⟨4002310,4255051⟩,
  ⟨4002224,4254970⟩,
  ⟨4002138,4254888⟩,
  ⟨4002052,4254807⟩,
  ⟨4001966,4254725⟩,
  ⟨4001880,4254644⟩,
  ⟨4001794,4254563⟩,
  ⟨4001708,4254481⟩,
  ⟨4001622,4254400⟩
]

theorem screenA482200Block05472_05504 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05472 screenA482200Boundary05504 screenA482200Rows05472_05504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5472 screenA482200Rows05472_05504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05504_05536 : List CellEndpoint := [
  ⟨4001536,4254319⟩,
  ⟨4001450,4254237⟩,
  ⟨4001364,4254156⟩,
  ⟨4001278,4254075⟩,
  ⟨4001192,4253994⟩,
  ⟨4001106,4253912⟩,
  ⟨4001020,4253831⟩,
  ⟨4000935,4253750⟩,
  ⟨4000849,4253669⟩,
  ⟨4000763,4253587⟩,
  ⟨4000677,4253506⟩,
  ⟨4000591,4253425⟩,
  ⟨4000505,4253344⟩,
  ⟨4000420,4253263⟩,
  ⟨4000334,4253182⟩,
  ⟨4000248,4253100⟩,
  ⟨4000162,4253019⟩,
  ⟨4000077,4252938⟩,
  ⟨3999991,4252857⟩,
  ⟨3999905,4252776⟩,
  ⟨3999819,4252695⟩,
  ⟨3999734,4252614⟩,
  ⟨3999648,4252533⟩,
  ⟨3999562,4252452⟩,
  ⟨3999477,4252371⟩,
  ⟨3999391,4252290⟩,
  ⟨3999306,4252209⟩,
  ⟨3999220,4252128⟩,
  ⟨3999134,4252047⟩,
  ⟨3999049,4251966⟩,
  ⟨3998963,4251885⟩,
  ⟨3998878,4251804⟩
]

theorem screenA482200Block05504_05536 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05504 screenA482200Boundary05536 screenA482200Rows05504_05536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5504 screenA482200Rows05504_05536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05536_05568 : List CellEndpoint := [
  ⟨3998792,4251723⟩,
  ⟨3998707,4251643⟩,
  ⟨3998621,4251562⟩,
  ⟨3998536,4251481⟩,
  ⟨3998450,4251400⟩,
  ⟨3998365,4251319⟩,
  ⟨3998279,4251238⟩,
  ⟨3998194,4251157⟩,
  ⟨3998108,4251077⟩,
  ⟨3998023,4250996⟩,
  ⟨3997938,4250915⟩,
  ⟨3997852,4250834⟩,
  ⟨3997767,4250754⟩,
  ⟨3997681,4250673⟩,
  ⟨3997596,4250592⟩,
  ⟨3997511,4250512⟩,
  ⟨3997425,4250431⟩,
  ⟨3997340,4250350⟩,
  ⟨3997255,4250269⟩,
  ⟨3997170,4250189⟩,
  ⟨3997084,4250108⟩,
  ⟨3996999,4250028⟩,
  ⟨3996914,4249947⟩,
  ⟨3996829,4249866⟩,
  ⟨3996743,4249786⟩,
  ⟨3996658,4249705⟩,
  ⟨3996573,4249625⟩,
  ⟨3996488,4249544⟩,
  ⟨3996403,4249464⟩,
  ⟨3996318,4249383⟩,
  ⟨3996233,4249303⟩,
  ⟨3996147,4249222⟩
]

theorem screenA482200Block05536_05568 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05536 screenA482200Boundary05568 screenA482200Rows05536_05568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5536 screenA482200Rows05536_05568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05568_05600 : List CellEndpoint := [
  ⟨3996062,4249142⟩,
  ⟨3995977,4249061⟩,
  ⟨3995892,4248981⟩,
  ⟨3995807,4248900⟩,
  ⟨3995722,4248820⟩,
  ⟨3995637,4248739⟩,
  ⟨3995552,4248659⟩,
  ⟨3995467,4248579⟩,
  ⟨3995382,4248498⟩,
  ⟨3995297,4248418⟩,
  ⟨3995212,4248338⟩,
  ⟨3995127,4248257⟩,
  ⟨3995042,4248177⟩,
  ⟨3994957,4248097⟩,
  ⟨3994873,4248016⟩,
  ⟨3994788,4247936⟩,
  ⟨3994703,4247856⟩,
  ⟨3994618,4247775⟩,
  ⟨3994533,4247695⟩,
  ⟨3994448,4247615⟩,
  ⟨3994363,4247535⟩,
  ⟨3994279,4247455⟩,
  ⟨3994194,4247374⟩,
  ⟨3994109,4247294⟩,
  ⟨3994024,4247214⟩,
  ⟨3993939,4247134⟩,
  ⟨3993855,4247054⟩,
  ⟨3993770,4246974⟩,
  ⟨3993685,4246894⟩,
  ⟨3993601,4246813⟩,
  ⟨3993516,4246733⟩,
  ⟨3993431,4246653⟩
]

theorem screenA482200Block05568_05600 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05568 screenA482200Boundary05600 screenA482200Rows05568_05600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5568 screenA482200Rows05568_05600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05600_05632 : List CellEndpoint := [
  ⟨3993347,4246573⟩,
  ⟨3993262,4246493⟩,
  ⟨3993177,4246413⟩,
  ⟨3993093,4246333⟩,
  ⟨3993008,4246253⟩,
  ⟨3992923,4246173⟩,
  ⟨3992839,4246093⟩,
  ⟨3992754,4246013⟩,
  ⟨3992670,4245933⟩,
  ⟨3992585,4245853⟩,
  ⟨3992501,4245773⟩,
  ⟨3992416,4245693⟩,
  ⟨3992332,4245613⟩,
  ⟨3992247,4245534⟩,
  ⟨3992163,4245454⟩,
  ⟨3992078,4245374⟩,
  ⟨3991994,4245294⟩,
  ⟨3991909,4245214⟩,
  ⟨3991825,4245134⟩,
  ⟨3991741,4245054⟩,
  ⟨3991656,4244975⟩,
  ⟨3991572,4244895⟩,
  ⟨3991487,4244815⟩,
  ⟨3991403,4244735⟩,
  ⟨3991319,4244656⟩,
  ⟨3991234,4244576⟩,
  ⟨3991150,4244496⟩,
  ⟨3991066,4244416⟩,
  ⟨3990982,4244337⟩,
  ⟨3990897,4244257⟩,
  ⟨3990813,4244177⟩,
  ⟨3990729,4244098⟩
]

theorem screenA482200Block05600_05632 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05600 screenA482200Boundary05632 screenA482200Rows05600_05632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 5600 screenA482200Rows05600_05632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows05120_05184 : List CellEndpoint := screenA482200Rows05120_05152++screenA482200Rows05152_05184
theorem screenA482200Block05120_05184 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05120 screenA482200Boundary05184 screenA482200Rows05120_05184 :=
  screenA482200Block05120_05152.append screenA482200Block05152_05184

def screenA482200Rows05184_05248 : List CellEndpoint := screenA482200Rows05184_05216++screenA482200Rows05216_05248
theorem screenA482200Block05184_05248 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05184 screenA482200Boundary05248 screenA482200Rows05184_05248 :=
  screenA482200Block05184_05216.append screenA482200Block05216_05248

def screenA482200Rows05120_05248 : List CellEndpoint := screenA482200Rows05120_05184++screenA482200Rows05184_05248
theorem screenA482200Block05120_05248 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05120 screenA482200Boundary05248 screenA482200Rows05120_05248 :=
  screenA482200Block05120_05184.append screenA482200Block05184_05248

def screenA482200Rows05248_05312 : List CellEndpoint := screenA482200Rows05248_05280++screenA482200Rows05280_05312
theorem screenA482200Block05248_05312 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05248 screenA482200Boundary05312 screenA482200Rows05248_05312 :=
  screenA482200Block05248_05280.append screenA482200Block05280_05312

def screenA482200Rows05312_05376 : List CellEndpoint := screenA482200Rows05312_05344++screenA482200Rows05344_05376
theorem screenA482200Block05312_05376 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05312 screenA482200Boundary05376 screenA482200Rows05312_05376 :=
  screenA482200Block05312_05344.append screenA482200Block05344_05376

def screenA482200Rows05248_05376 : List CellEndpoint := screenA482200Rows05248_05312++screenA482200Rows05312_05376
theorem screenA482200Block05248_05376 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05248 screenA482200Boundary05376 screenA482200Rows05248_05376 :=
  screenA482200Block05248_05312.append screenA482200Block05312_05376

def screenA482200Rows05120_05376 : List CellEndpoint := screenA482200Rows05120_05248++screenA482200Rows05248_05376
theorem screenA482200Block05120_05376 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05120 screenA482200Boundary05376 screenA482200Rows05120_05376 :=
  screenA482200Block05120_05248.append screenA482200Block05248_05376

def screenA482200Rows05376_05440 : List CellEndpoint := screenA482200Rows05376_05408++screenA482200Rows05408_05440
theorem screenA482200Block05376_05440 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05376 screenA482200Boundary05440 screenA482200Rows05376_05440 :=
  screenA482200Block05376_05408.append screenA482200Block05408_05440

def screenA482200Rows05440_05504 : List CellEndpoint := screenA482200Rows05440_05472++screenA482200Rows05472_05504
theorem screenA482200Block05440_05504 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05440 screenA482200Boundary05504 screenA482200Rows05440_05504 :=
  screenA482200Block05440_05472.append screenA482200Block05472_05504

def screenA482200Rows05376_05504 : List CellEndpoint := screenA482200Rows05376_05440++screenA482200Rows05440_05504
theorem screenA482200Block05376_05504 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05376 screenA482200Boundary05504 screenA482200Rows05376_05504 :=
  screenA482200Block05376_05440.append screenA482200Block05440_05504

def screenA482200Rows05504_05568 : List CellEndpoint := screenA482200Rows05504_05536++screenA482200Rows05536_05568
theorem screenA482200Block05504_05568 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05504 screenA482200Boundary05568 screenA482200Rows05504_05568 :=
  screenA482200Block05504_05536.append screenA482200Block05536_05568

def screenA482200Rows05568_05632 : List CellEndpoint := screenA482200Rows05568_05600++screenA482200Rows05600_05632
theorem screenA482200Block05568_05632 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05568 screenA482200Boundary05632 screenA482200Rows05568_05632 :=
  screenA482200Block05568_05600.append screenA482200Block05600_05632

def screenA482200Rows05504_05632 : List CellEndpoint := screenA482200Rows05504_05568++screenA482200Rows05568_05632
theorem screenA482200Block05504_05632 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05504 screenA482200Boundary05632 screenA482200Rows05504_05632 :=
  screenA482200Block05504_05568.append screenA482200Block05568_05632

def screenA482200Rows05376_05632 : List CellEndpoint := screenA482200Rows05376_05504++screenA482200Rows05504_05632
theorem screenA482200Block05376_05632 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05376 screenA482200Boundary05632 screenA482200Rows05376_05632 :=
  screenA482200Block05376_05504.append screenA482200Block05504_05632

def screenA482200Rows05120_05632 : List CellEndpoint := screenA482200Rows05120_05376++screenA482200Rows05376_05632
theorem screenA482200Block05120_05632 : GridCertificateBlock screenA482200Parameters screenA482200Boundary05120 screenA482200Boundary05632 screenA482200Rows05120_05632 :=
  screenA482200Block05120_05376.append screenA482200Block05376_05632

end V8.RealModel.ScreenGrid
