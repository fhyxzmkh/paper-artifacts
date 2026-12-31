import V8Math.ScreenB570600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB570600Rows03072_03104 : List CellEndpoint := [
  ⟨4309312,4546478⟩,
  ⟨4309169,4546341⟩,
  ⟨4309025,4546204⟩,
  ⟨4308881,4546067⟩,
  ⟨4308737,4545930⟩,
  ⟨4308593,4545793⟩,
  ⟨4308450,4545656⟩,
  ⟨4308306,4545519⟩,
  ⟨4308162,4545382⟩,
  ⟨4308019,4545246⟩,
  ⟨4307875,4545109⟩,
  ⟨4307732,4544972⟩,
  ⟨4307588,4544836⟩,
  ⟨4307445,4544699⟩,
  ⟨4307301,4544563⟩,
  ⟨4307158,4544426⟩,
  ⟨4307015,4544290⟩,
  ⟨4306871,4544153⟩,
  ⟨4306728,4544017⟩,
  ⟨4306585,4543881⟩,
  ⟨4306442,4543744⟩,
  ⟨4306299,4543608⟩,
  ⟨4306156,4543472⟩,
  ⟨4306013,4543336⟩,
  ⟨4305870,4543199⟩,
  ⟨4305727,4543063⟩,
  ⟨4305584,4542927⟩,
  ⟨4305441,4542791⟩,
  ⟨4305298,4542655⟩,
  ⟨4305156,4542519⟩,
  ⟨4305013,4542383⟩,
  ⟨4304870,4542248⟩
]

theorem screenB570600Block03072_03104 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03072 screenB570600Boundary03104 screenB570600Rows03072_03104 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3072 screenB570600Rows03072_03104 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03104_03136 : List CellEndpoint := [
  ⟨4304728,4542112⟩,
  ⟨4304585,4541976⟩,
  ⟨4304443,4541840⟩,
  ⟨4304300,4541705⟩,
  ⟨4304158,4541569⟩,
  ⟨4304015,4541433⟩,
  ⟨4303873,4541298⟩,
  ⟨4303731,4541162⟩,
  ⟨4303588,4541027⟩,
  ⟨4303446,4540891⟩,
  ⟨4303304,4540756⟩,
  ⟨4303162,4540620⟩,
  ⟨4303019,4540485⟩,
  ⟨4302877,4540350⟩,
  ⟨4302735,4540215⟩,
  ⟨4302593,4540079⟩,
  ⟨4302451,4539944⟩,
  ⟨4302309,4539809⟩,
  ⟨4302168,4539674⟩,
  ⟨4302026,4539539⟩,
  ⟨4301884,4539404⟩,
  ⟨4301742,4539269⟩,
  ⟨4301600,4539134⟩,
  ⟨4301459,4538999⟩,
  ⟨4301317,4538864⟩,
  ⟨4301176,4538729⟩,
  ⟨4301034,4538595⟩,
  ⟨4300893,4538460⟩,
  ⟨4300751,4538325⟩,
  ⟨4300610,4538190⟩,
  ⟨4300468,4538056⟩,
  ⟨4300327,4537921⟩
]

theorem screenB570600Block03104_03136 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03104 screenB570600Boundary03136 screenB570600Rows03104_03136 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3104 screenB570600Rows03104_03136 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03136_03168 : List CellEndpoint := [
  ⟨4300186,4537787⟩,
  ⟨4300044,4537652⟩,
  ⟨4299903,4537518⟩,
  ⟨4299762,4537383⟩,
  ⟨4299621,4537249⟩,
  ⟨4299480,4537114⟩,
  ⟨4299339,4536980⟩,
  ⟨4299198,4536846⟩,
  ⟨4299057,4536712⟩,
  ⟨4298916,4536577⟩,
  ⟨4298775,4536443⟩,
  ⟨4298634,4536309⟩,
  ⟨4298493,4536175⟩,
  ⟨4298352,4536041⟩,
  ⟨4298212,4535907⟩,
  ⟨4298071,4535773⟩,
  ⟨4297930,4535639⟩,
  ⟨4297790,4535505⟩,
  ⟨4297649,4535371⟩,
  ⟨4297509,4535238⟩,
  ⟨4297368,4535104⟩,
  ⟨4297228,4534970⟩,
  ⟨4297087,4534836⟩,
  ⟨4296947,4534703⟩,
  ⟨4296806,4534569⟩,
  ⟨4296666,4534436⟩,
  ⟨4296526,4534302⟩,
  ⟨4296386,4534169⟩,
  ⟨4296246,4534035⟩,
  ⟨4296105,4533902⟩,
  ⟨4295965,4533768⟩,
  ⟨4295825,4533635⟩
]

theorem screenB570600Block03136_03168 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03136 screenB570600Boundary03168 screenB570600Rows03136_03168 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3136 screenB570600Rows03136_03168 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03168_03200 : List CellEndpoint := [
  ⟨4295685,4533502⟩,
  ⟨4295545,4533368⟩,
  ⟨4295405,4533235⟩,
  ⟨4295265,4533102⟩,
  ⟨4295126,4532969⟩,
  ⟨4294986,4532836⟩,
  ⟨4294846,4532703⟩,
  ⟨4294706,4532570⟩,
  ⟨4294567,4532437⟩,
  ⟨4294427,4532304⟩,
  ⟨4294287,4532171⟩,
  ⟨4294148,4532038⟩,
  ⟨4294008,4531905⟩,
  ⟨4293869,4531772⟩,
  ⟨4293729,4531639⟩,
  ⟨4293590,4531507⟩,
  ⟨4293450,4531374⟩,
  ⟨4293311,4531241⟩,
  ⟨4293172,4531109⟩,
  ⟨4293033,4530976⟩,
  ⟨4292893,4530844⟩,
  ⟨4292754,4530711⟩,
  ⟨4292615,4530579⟩,
  ⟨4292476,4530446⟩,
  ⟨4292337,4530314⟩,
  ⟨4292198,4530181⟩,
  ⟨4292059,4530049⟩,
  ⟨4291920,4529917⟩,
  ⟨4291781,4529785⟩,
  ⟨4291642,4529652⟩,
  ⟨4291503,4529520⟩,
  ⟨4291365,4529388⟩
]

theorem screenB570600Block03168_03200 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03168 screenB570600Boundary03200 screenB570600Rows03168_03200 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3168 screenB570600Rows03168_03200 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03200_03232 : List CellEndpoint := [
  ⟨4291226,4529256⟩,
  ⟨4291087,4529124⟩,
  ⟨4290948,4528992⟩,
  ⟨4290810,4528860⟩,
  ⟨4290671,4528728⟩,
  ⟨4290533,4528596⟩,
  ⟨4290394,4528464⟩,
  ⟨4290256,4528333⟩,
  ⟨4290117,4528201⟩,
  ⟨4289979,4528069⟩,
  ⟨4289841,4527937⟩,
  ⟨4289702,4527806⟩,
  ⟨4289564,4527674⟩,
  ⟨4289426,4527542⟩,
  ⟨4289288,4527411⟩,
  ⟨4289149,4527279⟩,
  ⟨4289011,4527148⟩,
  ⟨4288873,4527016⟩,
  ⟨4288735,4526885⟩,
  ⟨4288597,4526754⟩,
  ⟨4288459,4526622⟩,
  ⟨4288321,4526491⟩,
  ⟨4288183,4526360⟩,
  ⟨4288046,4526228⟩,
  ⟨4287908,4526097⟩,
  ⟨4287770,4525966⟩,
  ⟨4287632,4525835⟩,
  ⟨4287495,4525704⟩,
  ⟨4287357,4525573⟩,
  ⟨4287219,4525442⟩,
  ⟨4287082,4525311⟩,
  ⟨4286944,4525180⟩
]

theorem screenB570600Block03200_03232 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03200 screenB570600Boundary03232 screenB570600Rows03200_03232 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3200 screenB570600Rows03200_03232 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03232_03264 : List CellEndpoint := [
  ⟨4286807,4525049⟩,
  ⟨4286669,4524918⟩,
  ⟨4286532,4524787⟩,
  ⟨4286394,4524657⟩,
  ⟨4286257,4524526⟩,
  ⟨4286120,4524395⟩,
  ⟨4285982,4524265⟩,
  ⟨4285845,4524134⟩,
  ⟨4285708,4524003⟩,
  ⟨4285571,4523873⟩,
  ⟨4285434,4523742⟩,
  ⟨4285297,4523612⟩,
  ⟨4285160,4523481⟩,
  ⟨4285023,4523351⟩,
  ⟨4284886,4523221⟩,
  ⟨4284749,4523090⟩,
  ⟨4284612,4522960⟩,
  ⟨4284475,4522830⟩,
  ⟨4284338,4522699⟩,
  ⟨4284201,4522569⟩,
  ⟨4284065,4522439⟩,
  ⟨4283928,4522309⟩,
  ⟨4283791,4522179⟩,
  ⟨4283655,4522049⟩,
  ⟨4283518,4521919⟩,
  ⟨4283382,4521789⟩,
  ⟨4283245,4521659⟩,
  ⟨4283109,4521529⟩,
  ⟨4282972,4521399⟩,
  ⟨4282836,4521269⟩,
  ⟨4282700,4521140⟩,
  ⟨4282563,4521010⟩
]

theorem screenB570600Block03232_03264 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03232 screenB570600Boundary03264 screenB570600Rows03232_03264 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3232 screenB570600Rows03232_03264 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03264_03296 : List CellEndpoint := [
  ⟨4282427,4520880⟩,
  ⟨4282291,4520750⟩,
  ⟨4282154,4520621⟩,
  ⟨4282018,4520491⟩,
  ⟨4281882,4520362⟩,
  ⟨4281746,4520232⟩,
  ⟨4281610,4520103⟩,
  ⟨4281474,4519973⟩,
  ⟨4281338,4519844⟩,
  ⟨4281202,4519714⟩,
  ⟨4281066,4519585⟩,
  ⟨4280930,4519456⟩,
  ⟨4280795,4519326⟩,
  ⟨4280659,4519197⟩,
  ⟨4280523,4519068⟩,
  ⟨4280387,4518939⟩,
  ⟨4280252,4518810⟩,
  ⟨4280116,4518680⟩,
  ⟨4279980,4518551⟩,
  ⟨4279845,4518422⟩,
  ⟨4279709,4518293⟩,
  ⟨4279574,4518164⟩,
  ⟨4279438,4518035⟩,
  ⟨4279303,4517907⟩,
  ⟨4279168,4517778⟩,
  ⟨4279032,4517649⟩,
  ⟨4278897,4517520⟩,
  ⟨4278762,4517391⟩,
  ⟨4278626,4517263⟩,
  ⟨4278491,4517134⟩,
  ⟨4278356,4517005⟩,
  ⟨4278221,4516877⟩
]

theorem screenB570600Block03264_03296 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03264 screenB570600Boundary03296 screenB570600Rows03264_03296 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3264 screenB570600Rows03264_03296 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03296_03328 : List CellEndpoint := [
  ⟨4278086,4516748⟩,
  ⟨4277951,4516620⟩,
  ⟨4277816,4516491⟩,
  ⟨4277681,4516363⟩,
  ⟨4277546,4516234⟩,
  ⟨4277411,4516106⟩,
  ⟨4277276,4515978⟩,
  ⟨4277141,4515849⟩,
  ⟨4277007,4515721⟩,
  ⟨4276872,4515593⟩,
  ⟨4276737,4515464⟩,
  ⟨4276602,4515336⟩,
  ⟨4276468,4515208⟩,
  ⟨4276333,4515080⟩,
  ⟨4276199,4514952⟩,
  ⟨4276064,4514824⟩,
  ⟨4275930,4514696⟩,
  ⟨4275795,4514568⟩,
  ⟨4275661,4514440⟩,
  ⟨4275526,4514312⟩,
  ⟨4275392,4514184⟩,
  ⟨4275258,4514057⟩,
  ⟨4275123,4513929⟩,
  ⟨4274989,4513801⟩,
  ⟨4274855,4513673⟩,
  ⟨4274721,4513546⟩,
  ⟨4274587,4513418⟩,
  ⟨4274453,4513290⟩,
  ⟨4274319,4513163⟩,
  ⟨4274185,4513035⟩,
  ⟨4274051,4512908⟩,
  ⟨4273917,4512780⟩
]

theorem screenB570600Block03296_03328 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03296 screenB570600Boundary03328 screenB570600Rows03296_03328 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3296 screenB570600Rows03296_03328 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03328_03360 : List CellEndpoint := [
  ⟨4273783,4512653⟩,
  ⟨4273649,4512525⟩,
  ⟨4273515,4512398⟩,
  ⟨4273381,4512271⟩,
  ⟨4273247,4512143⟩,
  ⟨4273114,4512016⟩,
  ⟨4272980,4511889⟩,
  ⟨4272846,4511762⟩,
  ⟨4272713,4511635⟩,
  ⟨4272579,4511507⟩,
  ⟨4272446,4511380⟩,
  ⟨4272312,4511253⟩,
  ⟨4272179,4511126⟩,
  ⟨4272045,4510999⟩,
  ⟨4271912,4510872⟩,
  ⟨4271779,4510745⟩,
  ⟨4271645,4510619⟩,
  ⟨4271512,4510492⟩,
  ⟨4271379,4510365⟩,
  ⟨4271245,4510238⟩,
  ⟨4271112,4510111⟩,
  ⟨4270979,4509985⟩,
  ⟨4270846,4509858⟩,
  ⟨4270713,4509731⟩,
  ⟨4270580,4509605⟩,
  ⟨4270447,4509478⟩,
  ⟨4270314,4509352⟩,
  ⟨4270181,4509225⟩,
  ⟨4270048,4509099⟩,
  ⟨4269915,4508972⟩,
  ⟨4269782,4508846⟩,
  ⟨4269650,4508720⟩
]

theorem screenB570600Block03328_03360 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03328 screenB570600Boundary03360 screenB570600Rows03328_03360 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3328 screenB570600Rows03328_03360 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03360_03392 : List CellEndpoint := [
  ⟨4269517,4508593⟩,
  ⟨4269384,4508467⟩,
  ⟨4269252,4508341⟩,
  ⟨4269119,4508214⟩,
  ⟨4268986,4508088⟩,
  ⟨4268854,4507962⟩,
  ⟨4268721,4507836⟩,
  ⟨4268589,4507710⟩,
  ⟨4268456,4507584⟩,
  ⟨4268324,4507458⟩,
  ⟨4268191,4507332⟩,
  ⟨4268059,4507206⟩,
  ⟨4267927,4507080⟩,
  ⟨4267794,4506954⟩,
  ⟨4267662,4506828⟩,
  ⟨4267530,4506702⟩,
  ⟨4267398,4506577⟩,
  ⟨4267266,4506451⟩,
  ⟨4267133,4506325⟩,
  ⟨4267001,4506200⟩,
  ⟨4266869,4506074⟩,
  ⟨4266737,4505948⟩,
  ⟨4266605,4505823⟩,
  ⟨4266473,4505697⟩,
  ⟨4266342,4505572⟩,
  ⟨4266210,4505446⟩,
  ⟨4266078,4505321⟩,
  ⟨4265946,4505195⟩,
  ⟨4265814,4505070⟩,
  ⟨4265683,4504945⟩,
  ⟨4265551,4504819⟩,
  ⟨4265419,4504694⟩
]

theorem screenB570600Block03360_03392 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03360 screenB570600Boundary03392 screenB570600Rows03360_03392 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3360 screenB570600Rows03360_03392 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03392_03424 : List CellEndpoint := [
  ⟨4265288,4504569⟩,
  ⟨4265156,4504444⟩,
  ⟨4265025,4504318⟩,
  ⟨4264893,4504193⟩,
  ⟨4264762,4504068⟩,
  ⟨4264630,4503943⟩,
  ⟨4264499,4503818⟩,
  ⟨4264367,4503693⟩,
  ⟨4264236,4503568⟩,
  ⟨4264105,4503443⟩,
  ⟨4263973,4503318⟩,
  ⟨4263842,4503193⟩,
  ⟨4263711,4503069⟩,
  ⟨4263580,4502944⟩,
  ⟨4263449,4502819⟩,
  ⟨4263318,4502694⟩,
  ⟨4263187,4502570⟩,
  ⟨4263056,4502445⟩,
  ⟨4262925,4502320⟩,
  ⟨4262794,4502196⟩,
  ⟨4262663,4502071⟩,
  ⟨4262532,4501947⟩,
  ⟨4262401,4501822⟩,
  ⟨4262270,4501698⟩,
  ⟨4262139,4501573⟩,
  ⟨4262009,4501449⟩,
  ⟨4261878,4501324⟩,
  ⟨4261747,4501200⟩,
  ⟨4261617,4501076⟩,
  ⟨4261486,4500952⟩,
  ⟨4261355,4500827⟩,
  ⟨4261225,4500703⟩
]

theorem screenB570600Block03392_03424 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03392 screenB570600Boundary03424 screenB570600Rows03392_03424 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3392 screenB570600Rows03392_03424 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03424_03456 : List CellEndpoint := [
  ⟨4261094,4500579⟩,
  ⟨4260964,4500455⟩,
  ⟨4260833,4500331⟩,
  ⟨4260703,4500207⟩,
  ⟨4260573,4500083⟩,
  ⟨4260442,4499959⟩,
  ⟨4260312,4499835⟩,
  ⟨4260182,4499711⟩,
  ⟨4260052,4499587⟩,
  ⟨4259921,4499463⟩,
  ⟨4259791,4499339⟩,
  ⟨4259661,4499215⟩,
  ⟨4259531,4499092⟩,
  ⟨4259401,4498968⟩,
  ⟨4259271,4498844⟩,
  ⟨4259141,4498720⟩,
  ⟨4259011,4498597⟩,
  ⟨4258881,4498473⟩,
  ⟨4258751,4498350⟩,
  ⟨4258621,4498226⟩,
  ⟨4258491,4498103⟩,
  ⟨4258362,4497979⟩,
  ⟨4258232,4497856⟩,
  ⟨4258102,4497732⟩,
  ⟨4257972,4497609⟩,
  ⟨4257843,4497486⟩,
  ⟨4257713,4497362⟩,
  ⟨4257584,4497239⟩,
  ⟨4257454,4497116⟩,
  ⟨4257325,4496992⟩,
  ⟨4257195,4496869⟩,
  ⟨4257066,4496746⟩
]

theorem screenB570600Block03424_03456 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03424 screenB570600Boundary03456 screenB570600Rows03424_03456 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3424 screenB570600Rows03424_03456 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03456_03488 : List CellEndpoint := [
  ⟨4256936,4496623⟩,
  ⟨4256807,4496500⟩,
  ⟨4256678,4496377⟩,
  ⟨4256548,4496254⟩,
  ⟨4256419,4496131⟩,
  ⟨4256290,4496008⟩,
  ⟨4256161,4495885⟩,
  ⟨4256031,4495762⟩,
  ⟨4255902,4495639⟩,
  ⟨4255773,4495516⟩,
  ⟨4255644,4495394⟩,
  ⟨4255515,4495271⟩,
  ⟨4255386,4495148⟩,
  ⟨4255257,4495025⟩,
  ⟨4255128,4494903⟩,
  ⟨4254999,4494780⟩,
  ⟨4254870,4494658⟩,
  ⟨4254741,4494535⟩,
  ⟨4254613,4494412⟩,
  ⟨4254484,4494290⟩,
  ⟨4254355,4494168⟩,
  ⟨4254226,4494045⟩,
  ⟨4254098,4493923⟩,
  ⟨4253969,4493800⟩,
  ⟨4253841,4493678⟩,
  ⟨4253712,4493556⟩,
  ⟨4253583,4493433⟩,
  ⟨4253455,4493311⟩,
  ⟨4253326,4493189⟩,
  ⟨4253198,4493067⟩,
  ⟨4253070,4492945⟩,
  ⟨4252941,4492822⟩
]

theorem screenB570600Block03456_03488 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03456 screenB570600Boundary03488 screenB570600Rows03456_03488 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3456 screenB570600Rows03456_03488 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03488_03520 : List CellEndpoint := [
  ⟨4252813,4492700⟩,
  ⟨4252685,4492578⟩,
  ⟨4252556,4492456⟩,
  ⟨4252428,4492334⟩,
  ⟨4252300,4492212⟩,
  ⟨4252172,4492090⟩,
  ⟨4252044,4491969⟩,
  ⟨4251915,4491847⟩,
  ⟨4251787,4491725⟩,
  ⟨4251659,4491603⟩,
  ⟨4251531,4491481⟩,
  ⟨4251403,4491360⟩,
  ⟨4251275,4491238⟩,
  ⟨4251147,4491116⟩,
  ⟨4251020,4490995⟩,
  ⟨4250892,4490873⟩,
  ⟨4250764,4490751⟩,
  ⟨4250636,4490630⟩,
  ⟨4250508,4490508⟩,
  ⟨4250381,4490387⟩,
  ⟨4250253,4490265⟩,
  ⟨4250125,4490144⟩,
  ⟨4249998,4490023⟩,
  ⟨4249870,4489901⟩,
  ⟨4249743,4489780⟩,
  ⟨4249615,4489659⟩,
  ⟨4249488,4489537⟩,
  ⟨4249360,4489416⟩,
  ⟨4249233,4489295⟩,
  ⟨4249105,4489174⟩,
  ⟨4248978,4489053⟩,
  ⟨4248851,4488932⟩
]

theorem screenB570600Block03488_03520 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03488 screenB570600Boundary03520 screenB570600Rows03488_03520 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3488 screenB570600Rows03488_03520 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03520_03552 : List CellEndpoint := [
  ⟨4248724,4488810⟩,
  ⟨4248596,4488689⟩,
  ⟨4248469,4488568⟩,
  ⟨4248342,4488447⟩,
  ⟨4248215,4488326⟩,
  ⟨4248088,4488206⟩,
  ⟨4247961,4488085⟩,
  ⟨4247833,4487964⟩,
  ⟨4247706,4487843⟩,
  ⟨4247579,4487722⟩,
  ⟨4247452,4487601⟩,
  ⟨4247326,4487481⟩,
  ⟨4247199,4487360⟩,
  ⟨4247072,4487239⟩,
  ⟨4246945,4487119⟩,
  ⟨4246818,4486998⟩,
  ⟨4246691,4486878⟩,
  ⟨4246565,4486757⟩,
  ⟨4246438,4486636⟩,
  ⟨4246311,4486516⟩,
  ⟨4246185,4486396⟩,
  ⟨4246058,4486275⟩,
  ⟨4245932,4486155⟩,
  ⟨4245805,4486034⟩,
  ⟨4245679,4485914⟩,
  ⟨4245552,4485794⟩,
  ⟨4245426,4485674⟩,
  ⟨4245299,4485553⟩,
  ⟨4245173,4485433⟩,
  ⟨4245046,4485313⟩,
  ⟨4244920,4485193⟩,
  ⟨4244794,4485073⟩
]

theorem screenB570600Block03520_03552 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03520 screenB570600Boundary03552 screenB570600Rows03520_03552 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3520 screenB570600Rows03520_03552 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03552_03584 : List CellEndpoint := [
  ⟨4244668,4484953⟩,
  ⟨4244541,4484833⟩,
  ⟨4244415,4484713⟩,
  ⟨4244289,4484593⟩,
  ⟨4244163,4484473⟩,
  ⟨4244037,4484353⟩,
  ⟨4243911,4484233⟩,
  ⟨4243785,4484113⟩,
  ⟨4243659,4483993⟩,
  ⟨4243533,4483873⟩,
  ⟨4243407,4483754⟩,
  ⟨4243281,4483634⟩,
  ⟨4243155,4483514⟩,
  ⟨4243029,4483394⟩,
  ⟨4242904,4483275⟩,
  ⟨4242778,4483155⟩,
  ⟨4242652,4483036⟩,
  ⟨4242526,4482916⟩,
  ⟨4242401,4482797⟩,
  ⟨4242275,4482677⟩,
  ⟨4242149,4482558⟩,
  ⟨4242024,4482438⟩,
  ⟨4241898,4482319⟩,
  ⟨4241773,4482199⟩,
  ⟨4241647,4482080⟩,
  ⟨4241522,4481961⟩,
  ⟨4241396,4481841⟩,
  ⟨4241271,4481722⟩,
  ⟨4241146,4481603⟩,
  ⟨4241020,4481484⟩,
  ⟨4240895,4481365⟩,
  ⟨4240770,4481246⟩
]

theorem screenB570600Block03552_03584 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03552 screenB570600Boundary03584 screenB570600Rows03552_03584 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3552 screenB570600Rows03552_03584 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03584_03616 : List CellEndpoint := [
  ⟨4240645,4481126⟩,
  ⟨4240519,4481007⟩,
  ⟨4240394,4480888⟩,
  ⟨4240269,4480769⟩,
  ⟨4240144,4480650⟩,
  ⟨4240019,4480531⟩,
  ⟨4239894,4480412⟩,
  ⟨4239769,4480294⟩,
  ⟨4239644,4480175⟩,
  ⟨4239519,4480056⟩,
  ⟨4239394,4479937⟩,
  ⟨4239269,4479818⟩,
  ⟨4239144,4479700⟩,
  ⟨4239020,4479581⟩,
  ⟨4238895,4479462⟩,
  ⟨4238770,4479344⟩,
  ⟨4238645,4479225⟩,
  ⟨4238521,4479106⟩,
  ⟨4238396,4478988⟩,
  ⟨4238271,4478869⟩,
  ⟨4238147,4478751⟩,
  ⟨4238022,4478632⟩,
  ⟨4237898,4478514⟩,
  ⟨4237773,4478396⟩,
  ⟨4237649,4478277⟩,
  ⟨4237524,4478159⟩,
  ⟨4237400,4478041⟩,
  ⟨4237275,4477922⟩,
  ⟨4237151,4477804⟩,
  ⟨4237027,4477686⟩,
  ⟨4236902,4477568⟩,
  ⟨4236778,4477449⟩
]

theorem screenB570600Block03584_03616 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03584 screenB570600Boundary03616 screenB570600Rows03584_03616 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3584 screenB570600Rows03584_03616 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03616_03648 : List CellEndpoint := [
  ⟨4236654,4477331⟩,
  ⟨4236530,4477213⟩,
  ⟨4236406,4477095⟩,
  ⟨4236281,4476977⟩,
  ⟨4236157,4476859⟩,
  ⟨4236033,4476741⟩,
  ⟨4235909,4476623⟩,
  ⟨4235785,4476505⟩,
  ⟨4235661,4476387⟩,
  ⟨4235537,4476269⟩,
  ⟨4235413,4476152⟩,
  ⟨4235289,4476034⟩,
  ⟨4235166,4475916⟩,
  ⟨4235042,4475798⟩,
  ⟨4234918,4475681⟩,
  ⟨4234794,4475563⟩,
  ⟨4234671,4475445⟩,
  ⟨4234547,4475328⟩,
  ⟨4234423,4475210⟩,
  ⟨4234300,4475092⟩,
  ⟨4234176,4474975⟩,
  ⟨4234052,4474857⟩,
  ⟨4233929,4474740⟩,
  ⟨4233805,4474622⟩,
  ⟨4233682,4474505⟩,
  ⟨4233558,4474388⟩,
  ⟨4233435,4474270⟩,
  ⟨4233312,4474153⟩,
  ⟨4233188,4474036⟩,
  ⟨4233065,4473918⟩,
  ⟨4232942,4473801⟩,
  ⟨4232818,4473684⟩
]

theorem screenB570600Block03616_03648 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03616 screenB570600Boundary03648 screenB570600Rows03616_03648 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3616 screenB570600Rows03616_03648 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03648_03680 : List CellEndpoint := [
  ⟨4232695,4473567⟩,
  ⟨4232572,4473449⟩,
  ⟨4232449,4473332⟩,
  ⟨4232325,4473215⟩,
  ⟨4232202,4473098⟩,
  ⟨4232079,4472981⟩,
  ⟨4231956,4472864⟩,
  ⟨4231833,4472747⟩,
  ⟨4231710,4472630⟩,
  ⟨4231587,4472513⟩,
  ⟨4231464,4472396⟩,
  ⟨4231341,4472279⟩,
  ⟨4231218,4472163⟩,
  ⟨4231096,4472046⟩,
  ⟨4230973,4471929⟩,
  ⟨4230850,4471812⟩,
  ⟨4230727,4471696⟩,
  ⟨4230605,4471579⟩,
  ⟨4230482,4471462⟩,
  ⟨4230359,4471346⟩,
  ⟨4230237,4471229⟩,
  ⟨4230114,4471112⟩,
  ⟨4229991,4470996⟩,
  ⟨4229869,4470879⟩,
  ⟨4229746,4470763⟩,
  ⟨4229624,4470646⟩,
  ⟨4229501,4470530⟩,
  ⟨4229379,4470414⟩,
  ⟨4229257,4470297⟩,
  ⟨4229134,4470181⟩,
  ⟨4229012,4470065⟩,
  ⟨4228890,4469948⟩
]

theorem screenB570600Block03648_03680 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03648 screenB570600Boundary03680 screenB570600Rows03648_03680 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3648 screenB570600Rows03648_03680 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03680_03712 : List CellEndpoint := [
  ⟨4228767,4469832⟩,
  ⟨4228645,4469716⟩,
  ⟨4228523,4469600⟩,
  ⟨4228401,4469483⟩,
  ⟨4228279,4469367⟩,
  ⟨4228156,4469251⟩,
  ⟨4228034,4469135⟩,
  ⟨4227912,4469019⟩,
  ⟨4227790,4468903⟩,
  ⟨4227668,4468787⟩,
  ⟨4227546,4468671⟩,
  ⟨4227424,4468555⟩,
  ⟨4227302,4468439⟩,
  ⟨4227180,4468323⟩,
  ⟨4227059,4468207⟩,
  ⟨4226937,4468092⟩,
  ⟨4226815,4467976⟩,
  ⟨4226693,4467860⟩,
  ⟨4226572,4467744⟩,
  ⟨4226450,4467629⟩,
  ⟨4226328,4467513⟩,
  ⟨4226206,4467397⟩,
  ⟨4226085,4467282⟩,
  ⟨4225963,4467166⟩,
  ⟨4225842,4467050⟩,
  ⟨4225720,4466935⟩,
  ⟨4225599,4466819⟩,
  ⟨4225477,4466704⟩,
  ⟨4225356,4466588⟩,
  ⟨4225234,4466473⟩,
  ⟨4225113,4466358⟩,
  ⟨4224992,4466242⟩
]

theorem screenB570600Block03680_03712 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03680 screenB570600Boundary03712 screenB570600Rows03680_03712 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3680 screenB570600Rows03680_03712 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03712_03744 : List CellEndpoint := [
  ⟨4224870,4466127⟩,
  ⟨4224749,4466012⟩,
  ⟨4224628,4465896⟩,
  ⟨4224507,4465781⟩,
  ⟨4224385,4465666⟩,
  ⟨4224264,4465551⟩,
  ⟨4224143,4465435⟩,
  ⟨4224022,4465320⟩,
  ⟨4223901,4465205⟩,
  ⟨4223780,4465090⟩,
  ⟨4223659,4464975⟩,
  ⟨4223538,4464860⟩,
  ⟨4223417,4464745⟩,
  ⟨4223296,4464630⟩,
  ⟨4223175,4464515⟩,
  ⟨4223054,4464400⟩,
  ⟨4222933,4464285⟩,
  ⟨4222812,4464170⟩,
  ⟨4222692,4464055⟩,
  ⟨4222571,4463941⟩,
  ⟨4222450,4463826⟩,
  ⟨4222329,4463711⟩,
  ⟨4222209,4463596⟩,
  ⟨4222088,4463482⟩,
  ⟨4221967,4463367⟩,
  ⟨4221847,4463252⟩,
  ⟨4221726,4463138⟩,
  ⟨4221606,4463023⟩,
  ⟨4221485,4462909⟩,
  ⟨4221365,4462794⟩,
  ⟨4221244,4462680⟩,
  ⟨4221124,4462565⟩
]

theorem screenB570600Block03712_03744 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03712 screenB570600Boundary03744 screenB570600Rows03712_03744 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3712 screenB570600Rows03712_03744 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03744_03776 : List CellEndpoint := [
  ⟨4221004,4462451⟩,
  ⟨4220883,4462336⟩,
  ⟨4220763,4462222⟩,
  ⟨4220643,4462108⟩,
  ⟨4220522,4461993⟩,
  ⟨4220402,4461879⟩,
  ⟨4220282,4461765⟩,
  ⟨4220162,4461650⟩,
  ⟨4220042,4461536⟩,
  ⟨4219921,4461422⟩,
  ⟨4219801,4461308⟩,
  ⟨4219681,4461194⟩,
  ⟨4219561,4461080⟩,
  ⟨4219441,4460965⟩,
  ⟨4219321,4460851⟩,
  ⟨4219201,4460737⟩,
  ⟨4219081,4460623⟩,
  ⟨4218961,4460509⟩,
  ⟨4218842,4460395⟩,
  ⟨4218722,4460282⟩,
  ⟨4218602,4460168⟩,
  ⟨4218482,4460054⟩,
  ⟨4218362,4459940⟩,
  ⟨4218243,4459826⟩,
  ⟨4218123,4459712⟩,
  ⟨4218003,4459599⟩,
  ⟨4217884,4459485⟩,
  ⟨4217764,4459371⟩,
  ⟨4217645,4459258⟩,
  ⟨4217525,4459144⟩,
  ⟨4217405,4459030⟩,
  ⟨4217286,4458917⟩
]

theorem screenB570600Block03744_03776 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03744 screenB570600Boundary03776 screenB570600Rows03744_03776 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3744 screenB570600Rows03744_03776 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03776_03808 : List CellEndpoint := [
  ⟨4217166,4458803⟩,
  ⟨4217047,4458690⟩,
  ⟨4216928,4458576⟩,
  ⟨4216808,4458463⟩,
  ⟨4216689,4458349⟩,
  ⟨4216570,4458236⟩,
  ⟨4216450,4458122⟩,
  ⟨4216331,4458009⟩,
  ⟨4216212,4457896⟩,
  ⟨4216093,4457782⟩,
  ⟨4215973,4457669⟩,
  ⟨4215854,4457556⟩,
  ⟨4215735,4457443⟩,
  ⟨4215616,4457329⟩,
  ⟨4215497,4457216⟩,
  ⟨4215378,4457103⟩,
  ⟨4215259,4456990⟩,
  ⟨4215140,4456877⟩,
  ⟨4215021,4456764⟩,
  ⟨4214902,4456651⟩,
  ⟨4214783,4456538⟩,
  ⟨4214664,4456425⟩,
  ⟨4214545,4456312⟩,
  ⟨4214427,4456199⟩,
  ⟨4214308,4456086⟩,
  ⟨4214189,4455973⟩,
  ⟨4214070,4455860⟩,
  ⟨4213952,4455747⟩,
  ⟨4213833,4455635⟩,
  ⟨4213714,4455522⟩,
  ⟨4213596,4455409⟩,
  ⟨4213477,4455296⟩
]

theorem screenB570600Block03776_03808 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03776 screenB570600Boundary03808 screenB570600Rows03776_03808 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3776 screenB570600Rows03776_03808 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03808_03840 : List CellEndpoint := [
  ⟨4213359,4455184⟩,
  ⟨4213240,4455071⟩,
  ⟨4213122,4454958⟩,
  ⟨4213003,4454846⟩,
  ⟨4212885,4454733⟩,
  ⟨4212766,4454621⟩,
  ⟨4212648,4454508⟩,
  ⟨4212530,4454396⟩,
  ⟨4212411,4454283⟩,
  ⟨4212293,4454171⟩,
  ⟨4212175,4454058⟩,
  ⟨4212056,4453946⟩,
  ⟨4211938,4453833⟩,
  ⟨4211820,4453721⟩,
  ⟨4211702,4453609⟩,
  ⟨4211584,4453497⟩,
  ⟨4211466,4453384⟩,
  ⟨4211347,4453272⟩,
  ⟨4211229,4453160⟩,
  ⟨4211111,4453048⟩,
  ⟨4210993,4452935⟩,
  ⟨4210875,4452823⟩,
  ⟨4210757,4452711⟩,
  ⟨4210640,4452599⟩,
  ⟨4210522,4452487⟩,
  ⟨4210404,4452375⟩,
  ⟨4210286,4452263⟩,
  ⟨4210168,4452151⟩,
  ⟨4210050,4452039⟩,
  ⟨4209933,4451927⟩,
  ⟨4209815,4451815⟩,
  ⟨4209697,4451704⟩
]

theorem screenB570600Block03808_03840 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03808 screenB570600Boundary03840 screenB570600Rows03808_03840 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3808 screenB570600Rows03808_03840 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03840_03872 : List CellEndpoint := [
  ⟨4209580,4451592⟩,
  ⟨4209462,4451480⟩,
  ⟨4209344,4451368⟩,
  ⟨4209227,4451256⟩,
  ⟨4209109,4451145⟩,
  ⟨4208992,4451033⟩,
  ⟨4208874,4450921⟩,
  ⟨4208757,4450810⟩,
  ⟨4208639,4450698⟩,
  ⟨4208522,4450586⟩,
  ⟨4208404,4450475⟩,
  ⟨4208287,4450363⟩,
  ⟨4208170,4450252⟩,
  ⟨4208052,4450140⟩,
  ⟨4207935,4450029⟩,
  ⟨4207818,4449917⟩,
  ⟨4207701,4449806⟩,
  ⟨4207583,4449695⟩,
  ⟨4207466,4449583⟩,
  ⟨4207349,4449472⟩,
  ⟨4207232,4449361⟩,
  ⟨4207115,4449249⟩,
  ⟨4206998,4449138⟩,
  ⟨4206881,4449027⟩,
  ⟨4206764,4448916⟩,
  ⟨4206647,4448805⟩,
  ⟨4206530,4448693⟩,
  ⟨4206413,4448582⟩,
  ⟨4206296,4448471⟩,
  ⟨4206179,4448360⟩,
  ⟨4206062,4448249⟩,
  ⟨4205946,4448138⟩
]

theorem screenB570600Block03840_03872 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03840 screenB570600Boundary03872 screenB570600Rows03840_03872 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3840 screenB570600Rows03840_03872 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03872_03904 : List CellEndpoint := [
  ⟨4205829,4448027⟩,
  ⟨4205712,4447916⟩,
  ⟨4205595,4447805⟩,
  ⟨4205479,4447694⟩,
  ⟨4205362,4447583⟩,
  ⟨4205245,4447472⟩,
  ⟨4205129,4447362⟩,
  ⟨4205012,4447251⟩,
  ⟨4204895,4447140⟩,
  ⟨4204779,4447029⟩,
  ⟨4204662,4446919⟩,
  ⟨4204546,4446808⟩,
  ⟨4204429,4446697⟩,
  ⟨4204313,4446587⟩,
  ⟨4204197,4446476⟩,
  ⟨4204080,4446365⟩,
  ⟨4203964,4446255⟩,
  ⟨4203848,4446144⟩,
  ⟨4203731,4446034⟩,
  ⟨4203615,4445923⟩,
  ⟨4203499,4445813⟩,
  ⟨4203383,4445702⟩,
  ⟨4203266,4445592⟩,
  ⟨4203150,4445481⟩,
  ⟨4203034,4445371⟩,
  ⟨4202918,4445261⟩,
  ⟨4202802,4445150⟩,
  ⟨4202686,4445040⟩,
  ⟨4202570,4444930⟩,
  ⟨4202454,4444820⟩,
  ⟨4202338,4444709⟩,
  ⟨4202222,4444599⟩
]

theorem screenB570600Block03872_03904 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03872 screenB570600Boundary03904 screenB570600Rows03872_03904 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3872 screenB570600Rows03872_03904 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03904_03936 : List CellEndpoint := [
  ⟨4202106,4444489⟩,
  ⟨4201990,4444379⟩,
  ⟨4201874,4444269⟩,
  ⟨4201758,4444159⟩,
  ⟨4201642,4444049⟩,
  ⟨4201527,4443939⟩,
  ⟨4201411,4443829⟩,
  ⟨4201295,4443719⟩,
  ⟨4201179,4443609⟩,
  ⟨4201064,4443499⟩,
  ⟨4200948,4443389⟩,
  ⟨4200832,4443279⟩,
  ⟨4200717,4443169⟩,
  ⟨4200601,4443059⟩,
  ⟨4200486,4442950⟩,
  ⟨4200370,4442840⟩,
  ⟨4200255,4442730⟩,
  ⟨4200139,4442620⟩,
  ⟨4200024,4442511⟩,
  ⟨4199908,4442401⟩,
  ⟨4199793,4442291⟩,
  ⟨4199678,4442182⟩,
  ⟨4199562,4442072⟩,
  ⟨4199447,4441962⟩,
  ⟨4199332,4441853⟩,
  ⟨4199216,4441743⟩,
  ⟨4199101,4441634⟩,
  ⟨4198986,4441524⟩,
  ⟨4198871,4441415⟩,
  ⟨4198756,4441306⟩,
  ⟨4198641,4441196⟩,
  ⟨4198525,4441087⟩
]

theorem screenB570600Block03904_03936 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03904 screenB570600Boundary03936 screenB570600Rows03904_03936 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3904 screenB570600Rows03904_03936 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03936_03968 : List CellEndpoint := [
  ⟨4198410,4440977⟩,
  ⟨4198295,4440868⟩,
  ⟨4198180,4440759⟩,
  ⟨4198065,4440650⟩,
  ⟨4197950,4440540⟩,
  ⟨4197835,4440431⟩,
  ⟨4197720,4440322⟩,
  ⟨4197606,4440213⟩,
  ⟨4197491,4440104⟩,
  ⟨4197376,4439994⟩,
  ⟨4197261,4439885⟩,
  ⟨4197146,4439776⟩,
  ⟨4197032,4439667⟩,
  ⟨4196917,4439558⟩,
  ⟨4196802,4439449⟩,
  ⟨4196687,4439340⟩,
  ⟨4196573,4439231⟩,
  ⟨4196458,4439122⟩,
  ⟨4196344,4439014⟩,
  ⟨4196229,4438905⟩,
  ⟨4196114,4438796⟩,
  ⟨4196000,4438687⟩,
  ⟨4195885,4438578⟩,
  ⟨4195771,4438469⟩,
  ⟨4195656,4438361⟩,
  ⟨4195542,4438252⟩,
  ⟨4195428,4438143⟩,
  ⟨4195313,4438035⟩,
  ⟨4195199,4437926⟩,
  ⟨4195085,4437817⟩,
  ⟨4194970,4437709⟩,
  ⟨4194856,4437600⟩
]

theorem screenB570600Block03936_03968 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03936 screenB570600Boundary03968 screenB570600Rows03936_03968 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3936 screenB570600Rows03936_03968 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03968_04000 : List CellEndpoint := [
  ⟨4194742,4437492⟩,
  ⟨4194628,4437383⟩,
  ⟨4194513,4437275⟩,
  ⟨4194399,4437166⟩,
  ⟨4194285,4437058⟩,
  ⟨4194171,4436949⟩,
  ⟨4194057,4436841⟩,
  ⟨4193943,4436733⟩,
  ⟨4193829,4436624⟩,
  ⟨4193715,4436516⟩,
  ⟨4193601,4436408⟩,
  ⟨4193487,4436299⟩,
  ⟨4193373,4436191⟩,
  ⟨4193259,4436083⟩,
  ⟨4193145,4435975⟩,
  ⟨4193031,4435867⟩,
  ⟨4192918,4435758⟩,
  ⟨4192804,4435650⟩,
  ⟨4192690,4435542⟩,
  ⟨4192576,4435434⟩,
  ⟨4192463,4435326⟩,
  ⟨4192349,4435218⟩,
  ⟨4192235,4435110⟩,
  ⟨4192122,4435002⟩,
  ⟨4192008,4434894⟩,
  ⟨4191894,4434786⟩,
  ⟨4191781,4434678⟩,
  ⟨4191667,4434571⟩,
  ⟨4191554,4434463⟩,
  ⟨4191440,4434355⟩,
  ⟨4191327,4434247⟩,
  ⟨4191213,4434139⟩
]

theorem screenB570600Block03968_04000 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03968 screenB570600Boundary04000 screenB570600Rows03968_04000 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 3968 screenB570600Rows03968_04000 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04000_04032 : List CellEndpoint := [
  ⟨4191100,4434032⟩,
  ⟨4190987,4433924⟩,
  ⟨4190873,4433816⟩,
  ⟨4190760,4433708⟩,
  ⟨4190646,4433601⟩,
  ⟨4190533,4433493⟩,
  ⟨4190420,4433386⟩,
  ⟨4190307,4433278⟩,
  ⟨4190194,4433170⟩,
  ⟨4190080,4433063⟩,
  ⟨4189967,4432955⟩,
  ⟨4189854,4432848⟩,
  ⟨4189741,4432740⟩,
  ⟨4189628,4432633⟩,
  ⟨4189515,4432526⟩,
  ⟨4189402,4432418⟩,
  ⟨4189289,4432311⟩,
  ⟨4189176,4432204⟩,
  ⟨4189063,4432096⟩,
  ⟨4188950,4431989⟩,
  ⟨4188837,4431882⟩,
  ⟨4188724,4431774⟩,
  ⟨4188611,4431667⟩,
  ⟨4188498,4431560⟩,
  ⟨4188386,4431453⟩,
  ⟨4188273,4431346⟩,
  ⟨4188160,4431239⟩,
  ⟨4188047,4431132⟩,
  ⟨4187935,4431024⟩,
  ⟨4187822,4430917⟩,
  ⟨4187709,4430810⟩,
  ⟨4187597,4430703⟩
]

theorem screenB570600Block04000_04032 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04000 screenB570600Boundary04032 screenB570600Rows04000_04032 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4000 screenB570600Rows04000_04032 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04032_04064 : List CellEndpoint := [
  ⟨4187484,4430596⟩,
  ⟨4187372,4430490⟩,
  ⟨4187259,4430383⟩,
  ⟨4187146,4430276⟩,
  ⟨4187034,4430169⟩,
  ⟨4186921,4430062⟩,
  ⟨4186809,4429955⟩,
  ⟨4186697,4429848⟩,
  ⟨4186584,4429742⟩,
  ⟨4186472,4429635⟩,
  ⟨4186359,4429528⟩,
  ⟨4186247,4429421⟩,
  ⟨4186135,4429315⟩,
  ⟨4186023,4429208⟩,
  ⟨4185910,4429101⟩,
  ⟨4185798,4428995⟩,
  ⟨4185686,4428888⟩,
  ⟨4185574,4428782⟩,
  ⟨4185462,4428675⟩,
  ⟨4185349,4428569⟩,
  ⟨4185237,4428462⟩,
  ⟨4185125,4428356⟩,
  ⟨4185013,4428249⟩,
  ⟨4184901,4428143⟩,
  ⟨4184789,4428036⟩,
  ⟨4184677,4427930⟩,
  ⟨4184565,4427824⟩,
  ⟨4184453,4427717⟩,
  ⟨4184341,4427611⟩,
  ⟨4184230,4427505⟩,
  ⟨4184118,4427399⟩,
  ⟨4184006,4427292⟩
]

theorem screenB570600Block04032_04064 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04032 screenB570600Boundary04064 screenB570600Rows04032_04064 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4032 screenB570600Rows04032_04064 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows04064_04096 : List CellEndpoint := [
  ⟨4183894,4427186⟩,
  ⟨4183782,4427080⟩,
  ⟨4183671,4426974⟩,
  ⟨4183559,4426868⟩,
  ⟨4183447,4426762⟩,
  ⟨4183335,4426655⟩,
  ⟨4183224,4426549⟩,
  ⟨4183112,4426443⟩,
  ⟨4183001,4426337⟩,
  ⟨4182889,4426231⟩,
  ⟨4182777,4426125⟩,
  ⟨4182666,4426019⟩,
  ⟨4182554,4425914⟩,
  ⟨4182443,4425808⟩,
  ⟨4182331,4425702⟩,
  ⟨4182220,4425596⟩,
  ⟨4182109,4425490⟩,
  ⟨4181997,4425384⟩,
  ⟨4181886,4425279⟩,
  ⟨4181775,4425173⟩,
  ⟨4181663,4425067⟩,
  ⟨4181552,4424961⟩,
  ⟨4181441,4424856⟩,
  ⟨4181329,4424750⟩,
  ⟨4181218,4424644⟩,
  ⟨4181107,4424539⟩,
  ⟨4180996,4424433⟩,
  ⟨4180885,4424328⟩,
  ⟨4180774,4424222⟩,
  ⟨4180663,4424117⟩,
  ⟨4180551,4424011⟩,
  ⟨4180440,4423906⟩
]

theorem screenB570600Block04064_04096 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04064 screenB570600Boundary04096 screenB570600Rows04064_04096 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 467000 200 184 2200000 4064 screenB570600Rows04064_04096 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB570600Rows03072_03136 : List CellEndpoint := screenB570600Rows03072_03104++screenB570600Rows03104_03136
theorem screenB570600Block03072_03136 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03072 screenB570600Boundary03136 screenB570600Rows03072_03136 :=
  screenB570600Block03072_03104.append screenB570600Block03104_03136

def screenB570600Rows03136_03200 : List CellEndpoint := screenB570600Rows03136_03168++screenB570600Rows03168_03200
theorem screenB570600Block03136_03200 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03136 screenB570600Boundary03200 screenB570600Rows03136_03200 :=
  screenB570600Block03136_03168.append screenB570600Block03168_03200

def screenB570600Rows03072_03200 : List CellEndpoint := screenB570600Rows03072_03136++screenB570600Rows03136_03200
theorem screenB570600Block03072_03200 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03072 screenB570600Boundary03200 screenB570600Rows03072_03200 :=
  screenB570600Block03072_03136.append screenB570600Block03136_03200

def screenB570600Rows03200_03264 : List CellEndpoint := screenB570600Rows03200_03232++screenB570600Rows03232_03264
theorem screenB570600Block03200_03264 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03200 screenB570600Boundary03264 screenB570600Rows03200_03264 :=
  screenB570600Block03200_03232.append screenB570600Block03232_03264

def screenB570600Rows03264_03328 : List CellEndpoint := screenB570600Rows03264_03296++screenB570600Rows03296_03328
theorem screenB570600Block03264_03328 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03264 screenB570600Boundary03328 screenB570600Rows03264_03328 :=
  screenB570600Block03264_03296.append screenB570600Block03296_03328

def screenB570600Rows03200_03328 : List CellEndpoint := screenB570600Rows03200_03264++screenB570600Rows03264_03328
theorem screenB570600Block03200_03328 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03200 screenB570600Boundary03328 screenB570600Rows03200_03328 :=
  screenB570600Block03200_03264.append screenB570600Block03264_03328

def screenB570600Rows03072_03328 : List CellEndpoint := screenB570600Rows03072_03200++screenB570600Rows03200_03328
theorem screenB570600Block03072_03328 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03072 screenB570600Boundary03328 screenB570600Rows03072_03328 :=
  screenB570600Block03072_03200.append screenB570600Block03200_03328

def screenB570600Rows03328_03392 : List CellEndpoint := screenB570600Rows03328_03360++screenB570600Rows03360_03392
theorem screenB570600Block03328_03392 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03328 screenB570600Boundary03392 screenB570600Rows03328_03392 :=
  screenB570600Block03328_03360.append screenB570600Block03360_03392

def screenB570600Rows03392_03456 : List CellEndpoint := screenB570600Rows03392_03424++screenB570600Rows03424_03456
theorem screenB570600Block03392_03456 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03392 screenB570600Boundary03456 screenB570600Rows03392_03456 :=
  screenB570600Block03392_03424.append screenB570600Block03424_03456

def screenB570600Rows03328_03456 : List CellEndpoint := screenB570600Rows03328_03392++screenB570600Rows03392_03456
theorem screenB570600Block03328_03456 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03328 screenB570600Boundary03456 screenB570600Rows03328_03456 :=
  screenB570600Block03328_03392.append screenB570600Block03392_03456

def screenB570600Rows03456_03520 : List CellEndpoint := screenB570600Rows03456_03488++screenB570600Rows03488_03520
theorem screenB570600Block03456_03520 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03456 screenB570600Boundary03520 screenB570600Rows03456_03520 :=
  screenB570600Block03456_03488.append screenB570600Block03488_03520

def screenB570600Rows03520_03584 : List CellEndpoint := screenB570600Rows03520_03552++screenB570600Rows03552_03584
theorem screenB570600Block03520_03584 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03520 screenB570600Boundary03584 screenB570600Rows03520_03584 :=
  screenB570600Block03520_03552.append screenB570600Block03552_03584

def screenB570600Rows03456_03584 : List CellEndpoint := screenB570600Rows03456_03520++screenB570600Rows03520_03584
theorem screenB570600Block03456_03584 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03456 screenB570600Boundary03584 screenB570600Rows03456_03584 :=
  screenB570600Block03456_03520.append screenB570600Block03520_03584

def screenB570600Rows03328_03584 : List CellEndpoint := screenB570600Rows03328_03456++screenB570600Rows03456_03584
theorem screenB570600Block03328_03584 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03328 screenB570600Boundary03584 screenB570600Rows03328_03584 :=
  screenB570600Block03328_03456.append screenB570600Block03456_03584

def screenB570600Rows03072_03584 : List CellEndpoint := screenB570600Rows03072_03328++screenB570600Rows03328_03584
theorem screenB570600Block03072_03584 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03072 screenB570600Boundary03584 screenB570600Rows03072_03584 :=
  screenB570600Block03072_03328.append screenB570600Block03328_03584

def screenB570600Rows03584_03648 : List CellEndpoint := screenB570600Rows03584_03616++screenB570600Rows03616_03648
theorem screenB570600Block03584_03648 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03584 screenB570600Boundary03648 screenB570600Rows03584_03648 :=
  screenB570600Block03584_03616.append screenB570600Block03616_03648

def screenB570600Rows03648_03712 : List CellEndpoint := screenB570600Rows03648_03680++screenB570600Rows03680_03712
theorem screenB570600Block03648_03712 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03648 screenB570600Boundary03712 screenB570600Rows03648_03712 :=
  screenB570600Block03648_03680.append screenB570600Block03680_03712

def screenB570600Rows03584_03712 : List CellEndpoint := screenB570600Rows03584_03648++screenB570600Rows03648_03712
theorem screenB570600Block03584_03712 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03584 screenB570600Boundary03712 screenB570600Rows03584_03712 :=
  screenB570600Block03584_03648.append screenB570600Block03648_03712

def screenB570600Rows03712_03776 : List CellEndpoint := screenB570600Rows03712_03744++screenB570600Rows03744_03776
theorem screenB570600Block03712_03776 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03712 screenB570600Boundary03776 screenB570600Rows03712_03776 :=
  screenB570600Block03712_03744.append screenB570600Block03744_03776

def screenB570600Rows03776_03840 : List CellEndpoint := screenB570600Rows03776_03808++screenB570600Rows03808_03840
theorem screenB570600Block03776_03840 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03776 screenB570600Boundary03840 screenB570600Rows03776_03840 :=
  screenB570600Block03776_03808.append screenB570600Block03808_03840

def screenB570600Rows03712_03840 : List CellEndpoint := screenB570600Rows03712_03776++screenB570600Rows03776_03840
theorem screenB570600Block03712_03840 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03712 screenB570600Boundary03840 screenB570600Rows03712_03840 :=
  screenB570600Block03712_03776.append screenB570600Block03776_03840

def screenB570600Rows03584_03840 : List CellEndpoint := screenB570600Rows03584_03712++screenB570600Rows03712_03840
theorem screenB570600Block03584_03840 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03584 screenB570600Boundary03840 screenB570600Rows03584_03840 :=
  screenB570600Block03584_03712.append screenB570600Block03712_03840

def screenB570600Rows03840_03904 : List CellEndpoint := screenB570600Rows03840_03872++screenB570600Rows03872_03904
theorem screenB570600Block03840_03904 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03840 screenB570600Boundary03904 screenB570600Rows03840_03904 :=
  screenB570600Block03840_03872.append screenB570600Block03872_03904

def screenB570600Rows03904_03968 : List CellEndpoint := screenB570600Rows03904_03936++screenB570600Rows03936_03968
theorem screenB570600Block03904_03968 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03904 screenB570600Boundary03968 screenB570600Rows03904_03968 :=
  screenB570600Block03904_03936.append screenB570600Block03936_03968

def screenB570600Rows03840_03968 : List CellEndpoint := screenB570600Rows03840_03904++screenB570600Rows03904_03968
theorem screenB570600Block03840_03968 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03840 screenB570600Boundary03968 screenB570600Rows03840_03968 :=
  screenB570600Block03840_03904.append screenB570600Block03904_03968

def screenB570600Rows03968_04032 : List CellEndpoint := screenB570600Rows03968_04000++screenB570600Rows04000_04032
theorem screenB570600Block03968_04032 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03968 screenB570600Boundary04032 screenB570600Rows03968_04032 :=
  screenB570600Block03968_04000.append screenB570600Block04000_04032

def screenB570600Rows04032_04096 : List CellEndpoint := screenB570600Rows04032_04064++screenB570600Rows04064_04096
theorem screenB570600Block04032_04096 : GridCertificateBlock screenB570600Parameters screenB570600Boundary04032 screenB570600Boundary04096 screenB570600Rows04032_04096 :=
  screenB570600Block04032_04064.append screenB570600Block04064_04096

def screenB570600Rows03968_04096 : List CellEndpoint := screenB570600Rows03968_04032++screenB570600Rows04032_04096
theorem screenB570600Block03968_04096 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03968 screenB570600Boundary04096 screenB570600Rows03968_04096 :=
  screenB570600Block03968_04032.append screenB570600Block04032_04096

def screenB570600Rows03840_04096 : List CellEndpoint := screenB570600Rows03840_03968++screenB570600Rows03968_04096
theorem screenB570600Block03840_04096 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03840 screenB570600Boundary04096 screenB570600Rows03840_04096 :=
  screenB570600Block03840_03968.append screenB570600Block03968_04096

def screenB570600Rows03584_04096 : List CellEndpoint := screenB570600Rows03584_03840++screenB570600Rows03840_04096
theorem screenB570600Block03584_04096 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03584 screenB570600Boundary04096 screenB570600Rows03584_04096 :=
  screenB570600Block03584_03840.append screenB570600Block03840_04096

def screenB570600Rows03072_04096 : List CellEndpoint := screenB570600Rows03072_03584++screenB570600Rows03584_04096
theorem screenB570600Block03072_04096 : GridCertificateBlock screenB570600Parameters screenB570600Boundary03072 screenB570600Boundary04096 screenB570600Rows03072_04096 :=
  screenB570600Block03072_03584.append screenB570600Block03584_04096

end V8.RealModel.ScreenGrid
