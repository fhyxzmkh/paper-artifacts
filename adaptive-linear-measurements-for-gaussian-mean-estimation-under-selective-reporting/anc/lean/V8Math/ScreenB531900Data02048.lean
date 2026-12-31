import V8Math.ScreenB531900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridScaledChecks

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB531900Rows02048_02080 : List CellEndpoint := [
  ⟨4470154,4699903⟩,
  ⟨4469946,4699704⟩,
  ⟨4469737,4699505⟩,
  ⟨4469529,4699305⟩,
  ⟨4469320,4699106⟩,
  ⟨4469112,4698907⟩,
  ⟨4468904,4698708⟩,
  ⟨4468695,4698510⟩,
  ⟨4468487,4698311⟩,
  ⟨4468279,4698112⟩,
  ⟨4468071,4697914⟩,
  ⟨4467864,4697715⟩,
  ⟨4467656,4697517⟩,
  ⟨4467448,4697318⟩,
  ⟨4467241,4697120⟩,
  ⟨4467033,4696922⟩,
  ⟨4466826,4696724⟩,
  ⟨4466619,4696526⟩,
  ⟨4466412,4696328⟩,
  ⟨4466205,4696130⟩,
  ⟨4465998,4695933⟩,
  ⟨4465791,4695735⟩,
  ⟨4465584,4695537⟩,
  ⟨4465377,4695340⟩,
  ⟨4465171,4695143⟩,
  ⟨4464964,4694945⟩,
  ⟨4464758,4694748⟩,
  ⟨4464551,4694551⟩,
  ⟨4464345,4694354⟩,
  ⟨4464139,4694157⟩,
  ⟨4463933,4693960⟩,
  ⟨4463727,4693764⟩
]

theorem screenB531900Block02048_02080 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02048 screenB531900Boundary02080 screenB531900Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2048 screenB531900Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02080_02112 : List CellEndpoint := [
  ⟨4463521,4693567⟩,
  ⟨4463315,4693370⟩,
  ⟨4463110,4693174⟩,
  ⟨4462904,4692978⟩,
  ⟨4462699,4692781⟩,
  ⟨4462493,4692585⟩,
  ⟨4462288,4692389⟩,
  ⟨4462083,4692193⟩,
  ⟨4461877,4691997⟩,
  ⟨4461672,4691801⟩,
  ⟨4461467,4691605⟩,
  ⟨4461263,4691410⟩,
  ⟨4461058,4691214⟩,
  ⟨4460853,4691018⟩,
  ⟨4460648,4690823⟩,
  ⟨4460444,4690628⟩,
  ⟨4460239,4690432⟩,
  ⟨4460035,4690237⟩,
  ⟨4459831,4690042⟩,
  ⟨4459627,4689847⟩,
  ⟨4459423,4689652⟩,
  ⟨4459219,4689457⟩,
  ⟨4459015,4689262⟩,
  ⟨4458811,4689068⟩,
  ⟨4458607,4688873⟩,
  ⟨4458403,4688679⟩,
  ⟨4458200,4688484⟩,
  ⟨4457996,4688290⟩,
  ⟨4457793,4688096⟩,
  ⟨4457590,4687902⟩,
  ⟨4457387,4687707⟩,
  ⟨4457183,4687513⟩
]

theorem screenB531900Block02080_02112 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02080 screenB531900Boundary02112 screenB531900Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2080 screenB531900Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02112_02144 : List CellEndpoint := [
  ⟨4456980,4687320⟩,
  ⟨4456777,4687126⟩,
  ⟨4456575,4686932⟩,
  ⟨4456372,4686738⟩,
  ⟨4456169,4686545⟩,
  ⟨4455967,4686351⟩,
  ⟨4455764,4686158⟩,
  ⟨4455562,4685965⟩,
  ⟨4455359,4685771⟩,
  ⟨4455157,4685578⟩,
  ⟨4454955,4685385⟩,
  ⟨4454753,4685192⟩,
  ⟨4454551,4684999⟩,
  ⟨4454349,4684806⟩,
  ⟨4454147,4684614⟩,
  ⟨4453945,4684421⟩,
  ⟨4453744,4684228⟩,
  ⟨4453542,4684036⟩,
  ⟨4453341,4683844⟩,
  ⟨4453139,4683651⟩,
  ⟨4452938,4683459⟩,
  ⟨4452737,4683267⟩,
  ⟨4452536,4683075⟩,
  ⟨4452335,4682883⟩,
  ⟨4452134,4682691⟩,
  ⟨4451933,4682499⟩,
  ⟨4451732,4682307⟩,
  ⟨4451531,4682116⟩,
  ⟨4451331,4681924⟩,
  ⟨4451130,4681733⟩,
  ⟨4450930,4681541⟩,
  ⟨4450729,4681350⟩
]

theorem screenB531900Block02112_02144 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02112 screenB531900Boundary02144 screenB531900Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2112 screenB531900Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02144_02176 : List CellEndpoint := [
  ⟨4450529,4681159⟩,
  ⟨4450329,4680967⟩,
  ⟨4450129,4680776⟩,
  ⟨4449929,4680585⟩,
  ⟨4449729,4680394⟩,
  ⟨4449529,4680204⟩,
  ⟨4449329,4680013⟩,
  ⟨4449130,4679822⟩,
  ⟨4448930,4679632⟩,
  ⟨4448731,4679441⟩,
  ⟨4448531,4679251⟩,
  ⟨4448332,4679060⟩,
  ⟨4448133,4678870⟩,
  ⟨4447933,4678680⟩,
  ⟨4447734,4678490⟩,
  ⟨4447535,4678300⟩,
  ⟨4447336,4678110⟩,
  ⟨4447138,4677920⟩,
  ⟨4446939,4677730⟩,
  ⟨4446740,4677540⟩,
  ⟨4446542,4677351⟩,
  ⟨4446343,4677161⟩,
  ⟨4446145,4676972⟩,
  ⟨4445946,4676782⟩,
  ⟨4445748,4676593⟩,
  ⟨4445550,4676404⟩,
  ⟨4445352,4676215⟩,
  ⟨4445154,4676026⟩,
  ⟨4444956,4675837⟩,
  ⟨4444758,4675648⟩,
  ⟨4444560,4675459⟩,
  ⟨4444363,4675270⟩
]

theorem screenB531900Block02144_02176 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02144 screenB531900Boundary02176 screenB531900Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2144 screenB531900Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02176_02208 : List CellEndpoint := [
  ⟨4444165,4675081⟩,
  ⟨4443968,4674893⟩,
  ⟨4443770,4674704⟩,
  ⟨4443573,4674516⟩,
  ⟨4443376,4674328⟩,
  ⟨4443179,4674139⟩,
  ⟨4442981,4673951⟩,
  ⟨4442784,4673763⟩,
  ⟨4442588,4673575⟩,
  ⟨4442391,4673387⟩,
  ⟨4442194,4673199⟩,
  ⟨4441997,4673011⟩,
  ⟨4441801,4672824⟩,
  ⟨4441604,4672636⟩,
  ⟨4441408,4672449⟩,
  ⟨4441211,4672261⟩,
  ⟨4441015,4672074⟩,
  ⟨4440819,4671886⟩,
  ⟨4440623,4671699⟩,
  ⟨4440427,4671512⟩,
  ⟨4440231,4671325⟩,
  ⟨4440035,4671138⟩,
  ⟨4439839,4670951⟩,
  ⟨4439643,4670764⟩,
  ⟨4439448,4670577⟩,
  ⟨4439252,4670391⟩,
  ⟨4439057,4670204⟩,
  ⟨4438862,4670017⟩,
  ⟨4438666,4669831⟩,
  ⟨4438471,4669645⟩,
  ⟨4438276,4669458⟩,
  ⟨4438081,4669272⟩
]

theorem screenB531900Block02176_02208 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02176 screenB531900Boundary02208 screenB531900Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2176 screenB531900Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02208_02240 : List CellEndpoint := [
  ⟨4437886,4669086⟩,
  ⟨4437691,4668900⟩,
  ⟨4437496,4668714⟩,
  ⟨4437301,4668528⟩,
  ⟨4437107,4668342⟩,
  ⟨4436912,4668156⟩,
  ⟨4436718,4667971⟩,
  ⟨4436523,4667785⟩,
  ⟨4436329,4667600⟩,
  ⟨4436135,4667414⟩,
  ⟨4435941,4667229⟩,
  ⟨4435746,4667043⟩,
  ⟨4435552,4666858⟩,
  ⟨4435359,4666673⟩,
  ⟨4435165,4666488⟩,
  ⟨4434971,4666303⟩,
  ⟨4434777,4666118⟩,
  ⟨4434584,4665933⟩,
  ⟨4434390,4665749⟩,
  ⟨4434197,4665564⟩,
  ⟨4434003,4665379⟩,
  ⟨4433810,4665195⟩,
  ⟨4433617,4665010⟩,
  ⟨4433424,4664826⟩,
  ⟨4433230,4664642⟩,
  ⟨4433038,4664457⟩,
  ⟨4432845,4664273⟩,
  ⟨4432652,4664089⟩,
  ⟨4432459,4663905⟩,
  ⟨4432266,4663721⟩,
  ⟨4432074,4663537⟩,
  ⟨4431881,4663353⟩
]

theorem screenB531900Block02208_02240 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02208 screenB531900Boundary02240 screenB531900Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2208 screenB531900Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02240_02272 : List CellEndpoint := [
  ⟨4431689,4663170⟩,
  ⟨4431496,4662986⟩,
  ⟨4431304,4662803⟩,
  ⟨4431112,4662619⟩,
  ⟨4430920,4662436⟩,
  ⟨4430728,4662252⟩,
  ⟨4430536,4662069⟩,
  ⟨4430344,4661886⟩,
  ⟨4430152,4661703⟩,
  ⟨4429960,4661520⟩,
  ⟨4429769,4661337⟩,
  ⟨4429577,4661154⟩,
  ⟨4429386,4660971⟩,
  ⟨4429194,4660788⟩,
  ⟨4429003,4660606⟩,
  ⟨4428812,4660423⟩,
  ⟨4428620,4660241⟩,
  ⟨4428429,4660058⟩,
  ⟨4428238,4659876⟩,
  ⟨4428047,4659694⟩,
  ⟨4427856,4659511⟩,
  ⟨4427666,4659329⟩,
  ⟨4427475,4659147⟩,
  ⟨4427284,4658965⟩,
  ⟨4427094,4658783⟩,
  ⟨4426903,4658602⟩,
  ⟨4426713,4658420⟩,
  ⟨4426522,4658238⟩,
  ⟨4426332,4658056⟩,
  ⟨4426142,4657875⟩,
  ⟨4425952,4657693⟩,
  ⟨4425762,4657512⟩
]

theorem screenB531900Block02240_02272 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02240 screenB531900Boundary02272 screenB531900Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2240 screenB531900Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02272_02304 : List CellEndpoint := [
  ⟨4425572,4657331⟩,
  ⟨4425382,4657149⟩,
  ⟨4425192,4656968⟩,
  ⟨4425002,4656787⟩,
  ⟨4424813,4656606⟩,
  ⟨4424623,4656425⟩,
  ⟨4424434,4656244⟩,
  ⟨4424244,4656063⟩,
  ⟨4424055,4655883⟩,
  ⟨4423866,4655702⟩,
  ⟨4423676,4655521⟩,
  ⟨4423487,4655341⟩,
  ⟨4423298,4655161⟩,
  ⟨4423109,4654980⟩,
  ⟨4422920,4654800⟩,
  ⟨4422732,4654620⟩,
  ⟨4422543,4654439⟩,
  ⟨4422354,4654259⟩,
  ⟨4422165,4654079⟩,
  ⟨4421977,4653899⟩,
  ⟨4421788,4653720⟩,
  ⟨4421600,4653540⟩,
  ⟨4421412,4653360⟩,
  ⟨4421224,4653180⟩,
  ⟨4421035,4653001⟩,
  ⟨4420847,4652821⟩,
  ⟨4420659,4652642⟩,
  ⟨4420471,4652462⟩,
  ⟨4420284,4652283⟩,
  ⟨4420096,4652104⟩,
  ⟨4419908,4651925⟩,
  ⟨4419720,4651746⟩
]

theorem screenB531900Block02272_02304 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02272 screenB531900Boundary02304 screenB531900Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2272 screenB531900Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02304_02336 : List CellEndpoint := [
  ⟨4419533,4651567⟩,
  ⟨4419345,4651388⟩,
  ⟨4419158,4651209⟩,
  ⟨4418971,4651030⟩,
  ⟨4418783,4650851⟩,
  ⟨4418596,4650673⟩,
  ⟨4418409,4650494⟩,
  ⟨4418222,4650316⟩,
  ⟨4418035,4650137⟩,
  ⟨4417848,4649959⟩,
  ⟨4417661,4649780⟩,
  ⟨4417475,4649602⟩,
  ⟨4417288,4649424⟩,
  ⟨4417101,4649246⟩,
  ⟨4416915,4649068⟩,
  ⟨4416728,4648890⟩,
  ⟨4416542,4648712⟩,
  ⟨4416356,4648534⟩,
  ⟨4416169,4648357⟩,
  ⟨4415983,4648179⟩,
  ⟨4415797,4648001⟩,
  ⟨4415611,4647824⟩,
  ⟨4415425,4647646⟩,
  ⟨4415239,4647469⟩,
  ⟨4415053,4647292⟩,
  ⟨4414868,4647114⟩,
  ⟨4414682,4646937⟩,
  ⟨4414496,4646760⟩,
  ⟨4414311,4646583⟩,
  ⟨4414126,4646406⟩,
  ⟨4413940,4646229⟩,
  ⟨4413755,4646052⟩
]

theorem screenB531900Block02304_02336 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02304 screenB531900Boundary02336 screenB531900Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2304 screenB531900Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02336_02368 : List CellEndpoint := [
  ⟨4413570,4645876⟩,
  ⟨4413384,4645699⟩,
  ⟨4413199,4645522⟩,
  ⟨4413014,4645346⟩,
  ⟨4412829,4645169⟩,
  ⟨4412645,4644993⟩,
  ⟨4412460,4644817⟩,
  ⟨4412275,4644640⟩,
  ⟨4412090,4644464⟩,
  ⟨4411906,4644288⟩,
  ⟨4411721,4644112⟩,
  ⟨4411537,4643936⟩,
  ⟨4411353,4643760⟩,
  ⟨4411168,4643584⟩,
  ⟨4410984,4643408⟩,
  ⟨4410800,4643233⟩,
  ⟨4410616,4643057⟩,
  ⟨4410432,4642881⟩,
  ⟨4410248,4642706⟩,
  ⟨4410064,4642530⟩,
  ⟨4409880,4642355⟩,
  ⟨4409697,4642180⟩,
  ⟨4409513,4642004⟩,
  ⟨4409329,4641829⟩,
  ⟨4409146,4641654⟩,
  ⟨4408962,4641479⟩,
  ⟨4408779,4641304⟩,
  ⟨4408596,4641129⟩,
  ⟨4408413,4640954⟩,
  ⟨4408229,4640780⟩,
  ⟨4408046,4640605⟩,
  ⟨4407863,4640430⟩
]

theorem screenB531900Block02336_02368 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02336 screenB531900Boundary02368 screenB531900Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2336 screenB531900Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02368_02400 : List CellEndpoint := [
  ⟨4407680,4640256⟩,
  ⟨4407497,4640081⟩,
  ⟨4407315,4639907⟩,
  ⟨4407132,4639733⟩,
  ⟨4406949,4639558⟩,
  ⟨4406767,4639384⟩,
  ⟨4406584,4639210⟩,
  ⟨4406402,4639036⟩,
  ⟨4406219,4638862⟩,
  ⟨4406037,4638688⟩,
  ⟨4405855,4638514⟩,
  ⟨4405673,4638340⟩,
  ⟨4405490,4638166⟩,
  ⟨4405308,4637993⟩,
  ⟨4405126,4637819⟩,
  ⟨4404945,4637645⟩,
  ⟨4404763,4637472⟩,
  ⟨4404581,4637299⟩,
  ⟨4404399,4637125⟩,
  ⟨4404218,4636952⟩,
  ⟨4404036,4636779⟩,
  ⟨4403855,4636605⟩,
  ⟨4403673,4636432⟩,
  ⟨4403492,4636259⟩,
  ⟨4403311,4636086⟩,
  ⟨4403129,4635914⟩,
  ⟨4402948,4635741⟩,
  ⟨4402767,4635568⟩,
  ⟨4402586,4635395⟩,
  ⟨4402405,4635223⟩,
  ⟨4402224,4635050⟩,
  ⟨4402044,4634878⟩
]

theorem screenB531900Block02368_02400 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02368 screenB531900Boundary02400 screenB531900Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2368 screenB531900Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02400_02432 : List CellEndpoint := [
  ⟨4401863,4634705⟩,
  ⟨4401682,4634533⟩,
  ⟨4401502,4634361⟩,
  ⟨4401321,4634188⟩,
  ⟨4401141,4634016⟩,
  ⟨4400960,4633844⟩,
  ⟨4400780,4633672⟩,
  ⟨4400600,4633500⟩,
  ⟨4400420,4633328⟩,
  ⟨4400239,4633156⟩,
  ⟨4400059,4632985⟩,
  ⟨4399879,4632813⟩,
  ⟨4399700,4632641⟩,
  ⟨4399520,4632470⟩,
  ⟨4399340,4632298⟩,
  ⟨4399160,4632127⟩,
  ⟨4398981,4631955⟩,
  ⟨4398801,4631784⟩,
  ⟨4398622,4631613⟩,
  ⟨4398442,4631442⟩,
  ⟨4398263,4631270⟩,
  ⟨4398083,4631099⟩,
  ⟨4397904,4630928⟩,
  ⟨4397725,4630757⟩,
  ⟨4397546,4630587⟩,
  ⟨4397367,4630416⟩,
  ⟨4397188,4630245⟩,
  ⟨4397009,4630074⟩,
  ⟨4396830,4629904⟩,
  ⟨4396652,4629733⟩,
  ⟨4396473,4629563⟩,
  ⟨4396294,4629392⟩
]

theorem screenB531900Block02400_02432 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02400 screenB531900Boundary02432 screenB531900Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2400 screenB531900Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02432_02464 : List CellEndpoint := [
  ⟨4396116,4629222⟩,
  ⟨4395937,4629052⟩,
  ⟨4395759,4628882⟩,
  ⟨4395580,4628711⟩,
  ⟨4395402,4628541⟩,
  ⟨4395224,4628371⟩,
  ⟨4395046,4628201⟩,
  ⟨4394868,4628031⟩,
  ⟨4394690,4627862⟩,
  ⟨4394512,4627692⟩,
  ⟨4394334,4627522⟩,
  ⟨4394156,4627353⟩,
  ⟨4393978,4627183⟩,
  ⟨4393800,4627013⟩,
  ⟨4393623,4626844⟩,
  ⟨4393445,4626675⟩,
  ⟨4393268,4626505⟩,
  ⟨4393090,4626336⟩,
  ⟨4392913,4626167⟩,
  ⟨4392736,4625998⟩,
  ⟨4392558,4625829⟩,
  ⟨4392381,4625660⟩,
  ⟨4392204,4625491⟩,
  ⟨4392027,4625322⟩,
  ⟨4391850,4625153⟩,
  ⟨4391673,4624984⟩,
  ⟨4391496,4624816⟩,
  ⟨4391320,4624647⟩,
  ⟨4391143,4624478⟩,
  ⟨4390966,4624310⟩,
  ⟨4390790,4624141⟩,
  ⟨4390613,4623973⟩
]

theorem screenB531900Block02432_02464 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02432 screenB531900Boundary02464 screenB531900Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2432 screenB531900Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02464_02496 : List CellEndpoint := [
  ⟨4390437,4623805⟩,
  ⟨4390260,4623636⟩,
  ⟨4390084,4623468⟩,
  ⟨4389908,4623300⟩,
  ⟨4389732,4623132⟩,
  ⟨4389555,4622964⟩,
  ⟨4389379,4622796⟩,
  ⟨4389203,4622628⟩,
  ⟨4389027,4622460⟩,
  ⟨4388852,4622293⟩,
  ⟨4388676,4622125⟩,
  ⟨4388500,4621957⟩,
  ⟨4388324,4621790⟩,
  ⟨4388149,4621622⟩,
  ⟨4387973,4621455⟩,
  ⟨4387798,4621288⟩,
  ⟨4387622,4621120⟩,
  ⟨4387447,4620953⟩,
  ⟨4387272,4620786⟩,
  ⟨4387096,4620619⟩,
  ⟨4386921,4620452⟩,
  ⟨4386746,4620285⟩,
  ⟨4386571,4620118⟩,
  ⟨4386396,4619951⟩,
  ⟨4386221,4619784⟩,
  ⟨4386046,4619617⟩,
  ⟨4385872,4619450⟩,
  ⟨4385697,4619284⟩,
  ⟨4385522,4619117⟩,
  ⟨4385348,4618951⟩,
  ⟨4385173,4618784⟩,
  ⟨4384999,4618618⟩
]

theorem screenB531900Block02464_02496 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02464 screenB531900Boundary02496 screenB531900Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2464 screenB531900Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02496_02528 : List CellEndpoint := [
  ⟨4384824,4618452⟩,
  ⟨4384650,4618285⟩,
  ⟨4384476,4618119⟩,
  ⟨4384302,4617953⟩,
  ⟨4384127,4617787⟩,
  ⟨4383953,4617621⟩,
  ⟨4383779,4617455⟩,
  ⟨4383605,4617289⟩,
  ⟨4383432,4617123⟩,
  ⟨4383258,4616957⟩,
  ⟨4383084,4616792⟩,
  ⟨4382910,4616626⟩,
  ⟨4382737,4616460⟩,
  ⟨4382563,4616295⟩,
  ⟨4382390,4616129⟩,
  ⟨4382216,4615964⟩,
  ⟨4382043,4615799⟩,
  ⟨4381869,4615633⟩,
  ⟨4381696,4615468⟩,
  ⟨4381523,4615303⟩,
  ⟨4381350,4615138⟩,
  ⟨4381177,4614973⟩,
  ⟨4381004,4614808⟩,
  ⟨4380831,4614643⟩,
  ⟨4380658,4614478⟩,
  ⟨4380485,4614313⟩,
  ⟨4380312,4614148⟩,
  ⟨4380140,4613984⟩,
  ⟨4379967,4613819⟩,
  ⟨4379794,4613654⟩,
  ⟨4379622,4613490⟩,
  ⟨4379449,4613325⟩
]

theorem screenB531900Block02496_02528 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02496 screenB531900Boundary02528 screenB531900Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2496 screenB531900Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02528_02560 : List CellEndpoint := [
  ⟨4379277,4613161⟩,
  ⟨4379105,4612997⟩,
  ⟨4378933,4612832⟩,
  ⟨4378760,4612668⟩,
  ⟨4378588,4612504⟩,
  ⟨4378416,4612340⟩,
  ⟨4378244,4612176⟩,
  ⟨4378072,4612012⟩,
  ⟨4377900,4611848⟩,
  ⟨4377728,4611684⟩,
  ⟨4377557,4611520⟩,
  ⟨4377385,4611356⟩,
  ⟨4377213,4611193⟩,
  ⟨4377042,4611029⟩,
  ⟨4376870,4610866⟩,
  ⟨4376699,4610702⟩,
  ⟨4376527,4610539⟩,
  ⟨4376356,4610375⟩,
  ⟨4376185,4610212⟩,
  ⟨4376013,4610049⟩,
  ⟨4375842,4609885⟩,
  ⟨4375671,4609722⟩,
  ⟨4375500,4609559⟩,
  ⟨4375329,4609396⟩,
  ⟨4375158,4609233⟩,
  ⟨4374987,4609070⟩,
  ⟨4374817,4608907⟩,
  ⟨4374646,4608745⟩,
  ⟨4374475,4608582⟩,
  ⟨4374305,4608419⟩,
  ⟨4374134,4608256⟩,
  ⟨4373964,4608094⟩
]

theorem screenB531900Block02528_02560 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02528 screenB531900Boundary02560 screenB531900Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2528 screenB531900Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02560_02592 : List CellEndpoint := [
  ⟨4373793,4607931⟩,
  ⟨4373623,4607769⟩,
  ⟨4373453,4607607⟩,
  ⟨4373282,4607444⟩,
  ⟨4373112,4607282⟩,
  ⟨4372942,4607120⟩,
  ⟨4372772,4606958⟩,
  ⟨4372602,4606795⟩,
  ⟨4372432,4606633⟩,
  ⟨4372262,4606471⟩,
  ⟨4372092,4606309⟩,
  ⟨4371923,4606148⟩,
  ⟨4371753,4605986⟩,
  ⟨4371583,4605824⟩,
  ⟨4371414,4605662⟩,
  ⟨4371244,4605501⟩,
  ⟨4371075,4605339⟩,
  ⟨4370905,4605178⟩,
  ⟨4370736,4605016⟩,
  ⟨4370567,4604855⟩,
  ⟨4370397,4604693⟩,
  ⟨4370228,4604532⟩,
  ⟨4370059,4604371⟩,
  ⟨4369890,4604210⟩,
  ⟨4369721,4604048⟩,
  ⟨4369552,4603887⟩,
  ⟨4369383,4603726⟩,
  ⟨4369214,4603565⟩,
  ⟨4369046,4603404⟩,
  ⟨4368877,4603244⟩,
  ⟨4368708,4603083⟩,
  ⟨4368540,4602922⟩
]

theorem screenB531900Block02560_02592 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02560 screenB531900Boundary02592 screenB531900Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2560 screenB531900Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02592_02624 : List CellEndpoint := [
  ⟨4368371,4602761⟩,
  ⟨4368203,4602601⟩,
  ⟨4368034,4602440⟩,
  ⟨4367866,4602280⟩,
  ⟨4367698,4602119⟩,
  ⟨4367530,4601959⟩,
  ⟨4367361,4601799⟩,
  ⟨4367193,4601638⟩,
  ⟨4367025,4601478⟩,
  ⟨4366857,4601318⟩,
  ⟨4366689,4601158⟩,
  ⟨4366522,4600998⟩,
  ⟨4366354,4600838⟩,
  ⟨4366186,4600678⟩,
  ⟨4366018,4600518⟩,
  ⟨4365851,4600358⟩,
  ⟨4365683,4600198⟩,
  ⟨4365516,4600039⟩,
  ⟨4365348,4599879⟩,
  ⟨4365181,4599719⟩,
  ⟨4365013,4599560⟩,
  ⟨4364846,4599400⟩,
  ⟨4364679,4599241⟩,
  ⟨4364512,4599082⟩,
  ⟨4364345,4598922⟩,
  ⟨4364177,4598763⟩,
  ⟨4364011,4598604⟩,
  ⟨4363844,4598445⟩,
  ⟨4363677,4598285⟩,
  ⟨4363510,4598126⟩,
  ⟨4363343,4597967⟩,
  ⟨4363176,4597809⟩
]

theorem screenB531900Block02592_02624 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02592 screenB531900Boundary02624 screenB531900Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2592 screenB531900Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02624_02656 : List CellEndpoint := [
  ⟨4363010,4597650⟩,
  ⟨4362843,4597491⟩,
  ⟨4362677,4597332⟩,
  ⟨4362510,4597173⟩,
  ⟨4362344,4597015⟩,
  ⟨4362177,4596856⟩,
  ⟨4362011,4596698⟩,
  ⟨4361845,4596539⟩,
  ⟨4361679,4596381⟩,
  ⟨4361513,4596222⟩,
  ⟨4361346,4596064⟩,
  ⟨4361180,4595906⟩,
  ⟨4361014,4595747⟩,
  ⟨4360849,4595589⟩,
  ⟨4360683,4595431⟩,
  ⟨4360517,4595273⟩,
  ⟨4360351,4595115⟩,
  ⟨4360186,4594957⟩,
  ⟨4360020,4594799⟩,
  ⟨4359854,4594641⟩,
  ⟨4359689,4594484⟩,
  ⟨4359523,4594326⟩,
  ⟨4359358,4594168⟩,
  ⟨4359193,4594011⟩,
  ⟨4359027,4593853⟩,
  ⟨4358862,4593696⟩,
  ⟨4358697,4593538⟩,
  ⟨4358532,4593381⟩,
  ⟨4358367,4593223⟩,
  ⟨4358202,4593066⟩,
  ⟨4358037,4592909⟩,
  ⟨4357872,4592752⟩
]

theorem screenB531900Block02624_02656 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02624 screenB531900Boundary02656 screenB531900Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2624 screenB531900Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02656_02688 : List CellEndpoint := [
  ⟨4357707,4592595⟩,
  ⟨4357543,4592438⟩,
  ⟨4357378,4592281⟩,
  ⟨4357213,4592124⟩,
  ⟨4357049,4591967⟩,
  ⟨4356884,4591810⟩,
  ⟨4356720,4591653⟩,
  ⟨4356555,4591496⟩,
  ⟨4356391,4591340⟩,
  ⟨4356226,4591183⟩,
  ⟨4356062,4591026⟩,
  ⟨4355898,4590870⟩,
  ⟨4355734,4590713⟩,
  ⟨4355570,4590557⟩,
  ⟨4355406,4590401⟩,
  ⟨4355242,4590244⟩,
  ⟨4355078,4590088⟩,
  ⟨4354914,4589932⟩,
  ⟨4354750,4589776⟩,
  ⟨4354586,4589620⟩,
  ⟨4354423,4589464⟩,
  ⟨4354259,4589308⟩,
  ⟨4354095,4589152⟩,
  ⟨4353932,4588996⟩,
  ⟨4353768,4588840⟩,
  ⟨4353605,4588684⟩,
  ⟨4353442,4588528⟩,
  ⟨4353278,4588373⟩,
  ⟨4353115,4588217⟩,
  ⟨4352952,4588062⟩,
  ⟨4352789,4587906⟩,
  ⟨4352626,4587751⟩
]

theorem screenB531900Block02656_02688 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02656 screenB531900Boundary02688 screenB531900Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2656 screenB531900Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02688_02720 : List CellEndpoint := [
  ⟨4352462,4587595⟩,
  ⟨4352300,4587440⟩,
  ⟨4352137,4587285⟩,
  ⟨4351974,4587129⟩,
  ⟨4351811,4586974⟩,
  ⟨4351648,4586819⟩,
  ⟨4351485,4586664⟩,
  ⟨4351323,4586509⟩,
  ⟨4351160,4586354⟩,
  ⟨4350998,4586199⟩,
  ⟨4350835,4586044⟩,
  ⟨4350673,4585889⟩,
  ⟨4350510,4585734⟩,
  ⟨4350348,4585580⟩,
  ⟨4350186,4585425⟩,
  ⟨4350023,4585270⟩,
  ⟨4349861,4585116⟩,
  ⟨4349699,4584961⟩,
  ⟨4349537,4584807⟩,
  ⟨4349375,4584652⟩,
  ⟨4349213,4584498⟩,
  ⟨4349051,4584344⟩,
  ⟨4348889,4584190⟩,
  ⟨4348728,4584035⟩,
  ⟨4348566,4583881⟩,
  ⟨4348404,4583727⟩,
  ⟨4348243,4583573⟩,
  ⟨4348081,4583419⟩,
  ⟨4347920,4583265⟩,
  ⟨4347758,4583111⟩,
  ⟨4347597,4582957⟩,
  ⟨4347435,4582804⟩
]

theorem screenB531900Block02688_02720 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02688 screenB531900Boundary02720 screenB531900Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2688 screenB531900Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02720_02752 : List CellEndpoint := [
  ⟨4347274,4582650⟩,
  ⟨4347113,4582496⟩,
  ⟨4346952,4582343⟩,
  ⟨4346790,4582189⟩,
  ⟨4346629,4582036⟩,
  ⟨4346468,4581882⟩,
  ⟨4346307,4581729⟩,
  ⟨4346146,4581575⟩,
  ⟨4345986,4581422⟩,
  ⟨4345825,4581269⟩,
  ⟨4345664,4581115⟩,
  ⟨4345503,4580962⟩,
  ⟨4345343,4580809⟩,
  ⟨4345182,4580656⟩,
  ⟨4345022,4580503⟩,
  ⟨4344861,4580350⟩,
  ⟨4344701,4580197⟩,
  ⟨4344540,4580044⟩,
  ⟨4344380,4579892⟩,
  ⟨4344220,4579739⟩,
  ⟨4344059,4579586⟩,
  ⟨4343899,4579433⟩,
  ⟨4343739,4579281⟩,
  ⟨4343579,4579128⟩,
  ⟨4343419,4578976⟩,
  ⟨4343259,4578823⟩,
  ⟨4343099,4578671⟩,
  ⟨4342939,4578519⟩,
  ⟨4342779,4578366⟩,
  ⟨4342620,4578214⟩,
  ⟨4342460,4578062⟩,
  ⟨4342300,4577910⟩
]

theorem screenB531900Block02720_02752 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02720 screenB531900Boundary02752 screenB531900Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2720 screenB531900Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02752_02784 : List CellEndpoint := [
  ⟨4342141,4577758⟩,
  ⟨4341981,4577606⟩,
  ⟨4341822,4577454⟩,
  ⟨4341662,4577302⟩,
  ⟨4341503,4577150⟩,
  ⟨4341344,4576998⟩,
  ⟨4341184,4576846⟩,
  ⟨4341025,4576694⟩,
  ⟨4340866,4576543⟩,
  ⟨4340707,4576391⟩,
  ⟨4340548,4576240⟩,
  ⟨4340389,4576088⟩,
  ⟨4340230,4575937⟩,
  ⟨4340071,4575785⟩,
  ⟨4339912,4575634⟩,
  ⟨4339753,4575482⟩,
  ⟨4339594,4575331⟩,
  ⟨4339436,4575180⟩,
  ⟨4339277,4575029⟩,
  ⟨4339118,4574878⟩,
  ⟨4338960,4574726⟩,
  ⟨4338801,4574575⟩,
  ⟨4338643,4574424⟩,
  ⟨4338484,4574273⟩,
  ⟨4338326,4574123⟩,
  ⟨4338168,4573972⟩,
  ⟨4338010,4573821⟩,
  ⟨4337851,4573670⟩,
  ⟨4337693,4573520⟩,
  ⟨4337535,4573369⟩,
  ⟨4337377,4573218⟩,
  ⟨4337219,4573068⟩
]

theorem screenB531900Block02752_02784 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02752 screenB531900Boundary02784 screenB531900Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2752 screenB531900Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02784_02816 : List CellEndpoint := [
  ⟨4337061,4572917⟩,
  ⟨4336903,4572767⟩,
  ⟨4336746,4572616⟩,
  ⟨4336588,4572466⟩,
  ⟨4336430,4572316⟩,
  ⟨4336272,4572166⟩,
  ⟨4336115,4572015⟩,
  ⟨4335957,4571865⟩,
  ⟨4335800,4571715⟩,
  ⟨4335642,4571565⟩,
  ⟨4335485,4571415⟩,
  ⟨4335327,4571265⟩,
  ⟨4335170,4571115⟩,
  ⟨4335013,4570965⟩,
  ⟨4334856,4570816⟩,
  ⟨4334698,4570666⟩,
  ⟨4334541,4570516⟩,
  ⟨4334384,4570366⟩,
  ⟨4334227,4570217⟩,
  ⟨4334070,4570067⟩,
  ⟨4333913,4569918⟩,
  ⟨4333757,4569768⟩,
  ⟨4333600,4569619⟩,
  ⟨4333443,4569470⟩,
  ⟨4333286,4569320⟩,
  ⟨4333130,4569171⟩,
  ⟨4332973,4569022⟩,
  ⟨4332816,4568873⟩,
  ⟨4332660,4568723⟩,
  ⟨4332504,4568574⟩,
  ⟨4332347,4568425⟩,
  ⟨4332191,4568276⟩
]

theorem screenB531900Block02784_02816 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02784 screenB531900Boundary02816 screenB531900Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2784 screenB531900Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02816_02848 : List CellEndpoint := [
  ⟨4332034,4568127⟩,
  ⟨4331878,4567979⟩,
  ⟨4331722,4567830⟩,
  ⟨4331566,4567681⟩,
  ⟨4331410,4567532⟩,
  ⟨4331254,4567384⟩,
  ⟨4331098,4567235⟩,
  ⟨4330942,4567086⟩,
  ⟨4330786,4566938⟩,
  ⟨4330630,4566789⟩,
  ⟨4330474,4566641⟩,
  ⟨4330318,4566493⟩,
  ⟨4330163,4566344⟩,
  ⟨4330007,4566196⟩,
  ⟨4329852,4566048⟩,
  ⟨4329696,4565899⟩,
  ⟨4329540,4565751⟩,
  ⟨4329385,4565603⟩,
  ⟨4329230,4565455⟩,
  ⟨4329074,4565307⟩,
  ⟨4328919,4565159⟩,
  ⟨4328764,4565011⟩,
  ⟨4328608,4564863⟩,
  ⟨4328453,4564716⟩,
  ⟨4328298,4564568⟩,
  ⟨4328143,4564420⟩,
  ⟨4327988,4564272⟩,
  ⟨4327833,4564125⟩,
  ⟨4327678,4563977⟩,
  ⟨4327523,4563830⟩,
  ⟨4327369,4563682⟩,
  ⟨4327214,4563535⟩
]

theorem screenB531900Block02816_02848 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02816 screenB531900Boundary02848 screenB531900Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2816 screenB531900Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02848_02880 : List CellEndpoint := [
  ⟨4327059,4563387⟩,
  ⟨4326905,4563240⟩,
  ⟨4326750,4563093⟩,
  ⟨4326595,4562945⟩,
  ⟨4326441,4562798⟩,
  ⟨4326286,4562651⟩,
  ⟨4326132,4562504⟩,
  ⟨4325978,4562357⟩,
  ⟨4325823,4562210⟩,
  ⟨4325669,4562063⟩,
  ⟨4325515,4561916⟩,
  ⟨4325361,4561769⟩,
  ⟨4325207,4561622⟩,
  ⟨4325052,4561476⟩,
  ⟨4324898,4561329⟩,
  ⟨4324744,4561182⟩,
  ⟨4324591,4561035⟩,
  ⟨4324437,4560889⟩,
  ⟨4324283,4560742⟩,
  ⟨4324129,4560596⟩,
  ⟨4323975,4560449⟩,
  ⟨4323822,4560303⟩,
  ⟨4323668,4560157⟩,
  ⟨4323514,4560010⟩,
  ⟨4323361,4559864⟩,
  ⟨4323207,4559718⟩,
  ⟨4323054,4559572⟩,
  ⟨4322901,4559426⟩,
  ⟨4322747,4559279⟩,
  ⟨4322594,4559133⟩,
  ⟨4322441,4558987⟩,
  ⟨4322288,4558842⟩
]

theorem screenB531900Block02848_02880 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02848 screenB531900Boundary02880 screenB531900Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2848 screenB531900Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02880_02912 : List CellEndpoint := [
  ⟨4322134,4558696⟩,
  ⟨4321981,4558550⟩,
  ⟨4321828,4558404⟩,
  ⟨4321675,4558258⟩,
  ⟨4321522,4558113⟩,
  ⟨4321369,4557967⟩,
  ⟨4321216,4557821⟩,
  ⟨4321064,4557676⟩,
  ⟨4320911,4557530⟩,
  ⟨4320758,4557385⟩,
  ⟨4320606,4557239⟩,
  ⟨4320453,4557094⟩,
  ⟨4320300,4556949⟩,
  ⟨4320148,4556803⟩,
  ⟨4319995,4556658⟩,
  ⟨4319843,4556513⟩,
  ⟨4319691,4556368⟩,
  ⟨4319538,4556223⟩,
  ⟨4319386,4556077⟩,
  ⟨4319234,4555932⟩,
  ⟨4319081,4555787⟩,
  ⟨4318929,4555643⟩,
  ⟨4318777,4555498⟩,
  ⟨4318625,4555353⟩,
  ⟨4318473,4555208⟩,
  ⟨4318321,4555063⟩,
  ⟨4318169,4554919⟩,
  ⟨4318017,4554774⟩,
  ⟨4317866,4554629⟩,
  ⟨4317714,4554485⟩,
  ⟨4317562,4554340⟩,
  ⟨4317410,4554196⟩
]

theorem screenB531900Block02880_02912 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02880 screenB531900Boundary02912 screenB531900Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2880 screenB531900Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02912_02944 : List CellEndpoint := [
  ⟨4317259,4554051⟩,
  ⟨4317107,4553907⟩,
  ⟨4316956,4553763⟩,
  ⟨4316804,4553618⟩,
  ⟨4316653,4553474⟩,
  ⟨4316501,4553330⟩,
  ⟨4316350,4553186⟩,
  ⟨4316199,4553042⟩,
  ⟨4316048,4552898⟩,
  ⟨4315896,4552754⟩,
  ⟨4315745,4552610⟩,
  ⟨4315594,4552466⟩,
  ⟨4315443,4552322⟩,
  ⟨4315292,4552178⟩,
  ⟨4315141,4552034⟩,
  ⟨4314990,4551890⟩,
  ⟨4314839,4551747⟩,
  ⟨4314688,4551603⟩,
  ⟨4314538,4551459⟩,
  ⟨4314387,4551316⟩,
  ⟨4314236,4551172⟩,
  ⟨4314086,4551029⟩,
  ⟨4313935,4550885⟩,
  ⟨4313785,4550742⟩,
  ⟨4313634,4550599⟩,
  ⟨4313484,4550455⟩,
  ⟨4313333,4550312⟩,
  ⟨4313183,4550169⟩,
  ⟨4313032,4550026⟩,
  ⟨4312882,4549883⟩,
  ⟨4312732,4549740⟩,
  ⟨4312582,4549597⟩
]

theorem screenB531900Block02912_02944 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02912 screenB531900Boundary02944 screenB531900Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2912 screenB531900Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02944_02976 : List CellEndpoint := [
  ⟨4312432,4549454⟩,
  ⟨4312282,4549311⟩,
  ⟨4312132,4549168⟩,
  ⟨4311982,4549025⟩,
  ⟨4311832,4548882⟩,
  ⟨4311682,4548739⟩,
  ⟨4311532,4548597⟩,
  ⟨4311382,4548454⟩,
  ⟨4311232,4548311⟩,
  ⟨4311083,4548169⟩,
  ⟨4310933,4548026⟩,
  ⟨4310783,4547884⟩,
  ⟨4310634,4547741⟩,
  ⟨4310484,4547599⟩,
  ⟨4310335,4547456⟩,
  ⟨4310185,4547314⟩,
  ⟨4310036,4547172⟩,
  ⟨4309887,4547030⟩,
  ⟨4309737,4546887⟩,
  ⟨4309588,4546745⟩,
  ⟨4309439,4546603⟩,
  ⟨4309290,4546461⟩,
  ⟨4309141,4546319⟩,
  ⟨4308991,4546177⟩,
  ⟨4308842,4546035⟩,
  ⟨4308693,4545893⟩,
  ⟨4308544,4545751⟩,
  ⟨4308396,4545610⟩,
  ⟨4308247,4545468⟩,
  ⟨4308098,4545326⟩,
  ⟨4307949,4545185⟩,
  ⟨4307800,4545043⟩
]

theorem screenB531900Block02944_02976 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02944 screenB531900Boundary02976 screenB531900Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2944 screenB531900Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02976_03008 : List CellEndpoint := [
  ⟨4307652,4544901⟩,
  ⟨4307503,4544760⟩,
  ⟨4307355,4544618⟩,
  ⟨4307206,4544477⟩,
  ⟨4307058,4544335⟩,
  ⟨4306909,4544194⟩,
  ⟨4306761,4544053⟩,
  ⟨4306612,4543912⟩,
  ⟨4306464,4543770⟩,
  ⟨4306316,4543629⟩,
  ⟨4306168,4543488⟩,
  ⟨4306019,4543347⟩,
  ⟨4305871,4543206⟩,
  ⟨4305723,4543065⟩,
  ⟨4305575,4542924⟩,
  ⟨4305427,4542783⟩,
  ⟨4305279,4542642⟩,
  ⟨4305131,4542501⟩,
  ⟨4304984,4542360⟩,
  ⟨4304836,4542220⟩,
  ⟨4304688,4542079⟩,
  ⟨4304540,4541938⟩,
  ⟨4304393,4541798⟩,
  ⟨4304245,4541657⟩,
  ⟨4304097,4541516⟩,
  ⟨4303950,4541376⟩,
  ⟨4303802,4541235⟩,
  ⟨4303655,4541095⟩,
  ⟨4303507,4540955⟩,
  ⟨4303360,4540814⟩,
  ⟨4303213,4540674⟩,
  ⟨4303066,4540534⟩
]

theorem screenB531900Block02976_03008 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02976 screenB531900Boundary03008 screenB531900Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 2976 screenB531900Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03008_03040 : List CellEndpoint := [
  ⟨4302918,4540394⟩,
  ⟨4302771,4540253⟩,
  ⟨4302624,4540113⟩,
  ⟨4302477,4539973⟩,
  ⟨4302330,4539833⟩,
  ⟨4302183,4539693⟩,
  ⟨4302036,4539553⟩,
  ⟨4301889,4539413⟩,
  ⟨4301742,4539274⟩,
  ⟨4301595,4539134⟩,
  ⟨4301448,4538994⟩,
  ⟨4301302,4538854⟩,
  ⟨4301155,4538715⟩,
  ⟨4301008,4538575⟩,
  ⟨4300862,4538435⟩,
  ⟨4300715,4538296⟩,
  ⟨4300569,4538156⟩,
  ⟨4300422,4538017⟩,
  ⟨4300276,4537877⟩,
  ⟨4300129,4537738⟩,
  ⟨4299983,4537599⟩,
  ⟨4299837,4537459⟩,
  ⟨4299690,4537320⟩,
  ⟨4299544,4537181⟩,
  ⟨4299398,4537042⟩,
  ⟨4299252,4536902⟩,
  ⟨4299106,4536763⟩,
  ⟨4298960,4536624⟩,
  ⟨4298814,4536485⟩,
  ⟨4298668,4536346⟩,
  ⟨4298522,4536207⟩,
  ⟨4298376,4536068⟩
]

theorem screenB531900Block03008_03040 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03008 screenB531900Boundary03040 screenB531900Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3008 screenB531900Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows03040_03072 : List CellEndpoint := [
  ⟨4298230,4535930⟩,
  ⟨4298084,4535791⟩,
  ⟨4297939,4535652⟩,
  ⟨4297793,4535513⟩,
  ⟨4297647,4535375⟩,
  ⟨4297502,4535236⟩,
  ⟨4297356,4535097⟩,
  ⟨4297211,4534959⟩,
  ⟨4297065,4534820⟩,
  ⟨4296920,4534682⟩,
  ⟨4296774,4534543⟩,
  ⟨4296629,4534405⟩,
  ⟨4296484,4534267⟩,
  ⟨4296338,4534128⟩,
  ⟨4296193,4533990⟩,
  ⟨4296048,4533852⟩,
  ⟨4295903,4533714⟩,
  ⟨4295758,4533575⟩,
  ⟨4295613,4533437⟩,
  ⟨4295468,4533299⟩,
  ⟨4295323,4533161⟩,
  ⟨4295178,4533023⟩,
  ⟨4295033,4532885⟩,
  ⟨4294888,4532747⟩,
  ⟨4294743,4532610⟩,
  ⟨4294599,4532472⟩,
  ⟨4294454,4532334⟩,
  ⟨4294309,4532196⟩,
  ⟨4294165,4532059⟩,
  ⟨4294020,4531921⟩,
  ⟨4293875,4531783⟩,
  ⟨4293731,4531646⟩
]

theorem screenB531900Block03040_03072 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03040 screenB531900Boundary03072 screenB531900Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 435000 200 184 2200000 3040 screenB531900Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB531900Rows02048_02112 : List CellEndpoint := screenB531900Rows02048_02080++screenB531900Rows02080_02112
theorem screenB531900Block02048_02112 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02048 screenB531900Boundary02112 screenB531900Rows02048_02112 :=
  screenB531900Block02048_02080.append screenB531900Block02080_02112

def screenB531900Rows02112_02176 : List CellEndpoint := screenB531900Rows02112_02144++screenB531900Rows02144_02176
theorem screenB531900Block02112_02176 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02112 screenB531900Boundary02176 screenB531900Rows02112_02176 :=
  screenB531900Block02112_02144.append screenB531900Block02144_02176

def screenB531900Rows02048_02176 : List CellEndpoint := screenB531900Rows02048_02112++screenB531900Rows02112_02176
theorem screenB531900Block02048_02176 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02048 screenB531900Boundary02176 screenB531900Rows02048_02176 :=
  screenB531900Block02048_02112.append screenB531900Block02112_02176

def screenB531900Rows02176_02240 : List CellEndpoint := screenB531900Rows02176_02208++screenB531900Rows02208_02240
theorem screenB531900Block02176_02240 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02176 screenB531900Boundary02240 screenB531900Rows02176_02240 :=
  screenB531900Block02176_02208.append screenB531900Block02208_02240

def screenB531900Rows02240_02304 : List CellEndpoint := screenB531900Rows02240_02272++screenB531900Rows02272_02304
theorem screenB531900Block02240_02304 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02240 screenB531900Boundary02304 screenB531900Rows02240_02304 :=
  screenB531900Block02240_02272.append screenB531900Block02272_02304

def screenB531900Rows02176_02304 : List CellEndpoint := screenB531900Rows02176_02240++screenB531900Rows02240_02304
theorem screenB531900Block02176_02304 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02176 screenB531900Boundary02304 screenB531900Rows02176_02304 :=
  screenB531900Block02176_02240.append screenB531900Block02240_02304

def screenB531900Rows02048_02304 : List CellEndpoint := screenB531900Rows02048_02176++screenB531900Rows02176_02304
theorem screenB531900Block02048_02304 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02048 screenB531900Boundary02304 screenB531900Rows02048_02304 :=
  screenB531900Block02048_02176.append screenB531900Block02176_02304

def screenB531900Rows02304_02368 : List CellEndpoint := screenB531900Rows02304_02336++screenB531900Rows02336_02368
theorem screenB531900Block02304_02368 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02304 screenB531900Boundary02368 screenB531900Rows02304_02368 :=
  screenB531900Block02304_02336.append screenB531900Block02336_02368

def screenB531900Rows02368_02432 : List CellEndpoint := screenB531900Rows02368_02400++screenB531900Rows02400_02432
theorem screenB531900Block02368_02432 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02368 screenB531900Boundary02432 screenB531900Rows02368_02432 :=
  screenB531900Block02368_02400.append screenB531900Block02400_02432

def screenB531900Rows02304_02432 : List CellEndpoint := screenB531900Rows02304_02368++screenB531900Rows02368_02432
theorem screenB531900Block02304_02432 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02304 screenB531900Boundary02432 screenB531900Rows02304_02432 :=
  screenB531900Block02304_02368.append screenB531900Block02368_02432

def screenB531900Rows02432_02496 : List CellEndpoint := screenB531900Rows02432_02464++screenB531900Rows02464_02496
theorem screenB531900Block02432_02496 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02432 screenB531900Boundary02496 screenB531900Rows02432_02496 :=
  screenB531900Block02432_02464.append screenB531900Block02464_02496

def screenB531900Rows02496_02560 : List CellEndpoint := screenB531900Rows02496_02528++screenB531900Rows02528_02560
theorem screenB531900Block02496_02560 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02496 screenB531900Boundary02560 screenB531900Rows02496_02560 :=
  screenB531900Block02496_02528.append screenB531900Block02528_02560

def screenB531900Rows02432_02560 : List CellEndpoint := screenB531900Rows02432_02496++screenB531900Rows02496_02560
theorem screenB531900Block02432_02560 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02432 screenB531900Boundary02560 screenB531900Rows02432_02560 :=
  screenB531900Block02432_02496.append screenB531900Block02496_02560

def screenB531900Rows02304_02560 : List CellEndpoint := screenB531900Rows02304_02432++screenB531900Rows02432_02560
theorem screenB531900Block02304_02560 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02304 screenB531900Boundary02560 screenB531900Rows02304_02560 :=
  screenB531900Block02304_02432.append screenB531900Block02432_02560

def screenB531900Rows02048_02560 : List CellEndpoint := screenB531900Rows02048_02304++screenB531900Rows02304_02560
theorem screenB531900Block02048_02560 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02048 screenB531900Boundary02560 screenB531900Rows02048_02560 :=
  screenB531900Block02048_02304.append screenB531900Block02304_02560

def screenB531900Rows02560_02624 : List CellEndpoint := screenB531900Rows02560_02592++screenB531900Rows02592_02624
theorem screenB531900Block02560_02624 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02560 screenB531900Boundary02624 screenB531900Rows02560_02624 :=
  screenB531900Block02560_02592.append screenB531900Block02592_02624

def screenB531900Rows02624_02688 : List CellEndpoint := screenB531900Rows02624_02656++screenB531900Rows02656_02688
theorem screenB531900Block02624_02688 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02624 screenB531900Boundary02688 screenB531900Rows02624_02688 :=
  screenB531900Block02624_02656.append screenB531900Block02656_02688

def screenB531900Rows02560_02688 : List CellEndpoint := screenB531900Rows02560_02624++screenB531900Rows02624_02688
theorem screenB531900Block02560_02688 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02560 screenB531900Boundary02688 screenB531900Rows02560_02688 :=
  screenB531900Block02560_02624.append screenB531900Block02624_02688

def screenB531900Rows02688_02752 : List CellEndpoint := screenB531900Rows02688_02720++screenB531900Rows02720_02752
theorem screenB531900Block02688_02752 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02688 screenB531900Boundary02752 screenB531900Rows02688_02752 :=
  screenB531900Block02688_02720.append screenB531900Block02720_02752

def screenB531900Rows02752_02816 : List CellEndpoint := screenB531900Rows02752_02784++screenB531900Rows02784_02816
theorem screenB531900Block02752_02816 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02752 screenB531900Boundary02816 screenB531900Rows02752_02816 :=
  screenB531900Block02752_02784.append screenB531900Block02784_02816

def screenB531900Rows02688_02816 : List CellEndpoint := screenB531900Rows02688_02752++screenB531900Rows02752_02816
theorem screenB531900Block02688_02816 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02688 screenB531900Boundary02816 screenB531900Rows02688_02816 :=
  screenB531900Block02688_02752.append screenB531900Block02752_02816

def screenB531900Rows02560_02816 : List CellEndpoint := screenB531900Rows02560_02688++screenB531900Rows02688_02816
theorem screenB531900Block02560_02816 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02560 screenB531900Boundary02816 screenB531900Rows02560_02816 :=
  screenB531900Block02560_02688.append screenB531900Block02688_02816

def screenB531900Rows02816_02880 : List CellEndpoint := screenB531900Rows02816_02848++screenB531900Rows02848_02880
theorem screenB531900Block02816_02880 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02816 screenB531900Boundary02880 screenB531900Rows02816_02880 :=
  screenB531900Block02816_02848.append screenB531900Block02848_02880

def screenB531900Rows02880_02944 : List CellEndpoint := screenB531900Rows02880_02912++screenB531900Rows02912_02944
theorem screenB531900Block02880_02944 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02880 screenB531900Boundary02944 screenB531900Rows02880_02944 :=
  screenB531900Block02880_02912.append screenB531900Block02912_02944

def screenB531900Rows02816_02944 : List CellEndpoint := screenB531900Rows02816_02880++screenB531900Rows02880_02944
theorem screenB531900Block02816_02944 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02816 screenB531900Boundary02944 screenB531900Rows02816_02944 :=
  screenB531900Block02816_02880.append screenB531900Block02880_02944

def screenB531900Rows02944_03008 : List CellEndpoint := screenB531900Rows02944_02976++screenB531900Rows02976_03008
theorem screenB531900Block02944_03008 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02944 screenB531900Boundary03008 screenB531900Rows02944_03008 :=
  screenB531900Block02944_02976.append screenB531900Block02976_03008

def screenB531900Rows03008_03072 : List CellEndpoint := screenB531900Rows03008_03040++screenB531900Rows03040_03072
theorem screenB531900Block03008_03072 : GridCertificateBlock screenB531900Parameters screenB531900Boundary03008 screenB531900Boundary03072 screenB531900Rows03008_03072 :=
  screenB531900Block03008_03040.append screenB531900Block03040_03072

def screenB531900Rows02944_03072 : List CellEndpoint := screenB531900Rows02944_03008++screenB531900Rows03008_03072
theorem screenB531900Block02944_03072 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02944 screenB531900Boundary03072 screenB531900Rows02944_03072 :=
  screenB531900Block02944_03008.append screenB531900Block03008_03072

def screenB531900Rows02816_03072 : List CellEndpoint := screenB531900Rows02816_02944++screenB531900Rows02944_03072
theorem screenB531900Block02816_03072 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02816 screenB531900Boundary03072 screenB531900Rows02816_03072 :=
  screenB531900Block02816_02944.append screenB531900Block02944_03072

def screenB531900Rows02560_03072 : List CellEndpoint := screenB531900Rows02560_02816++screenB531900Rows02816_03072
theorem screenB531900Block02560_03072 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02560 screenB531900Boundary03072 screenB531900Rows02560_03072 :=
  screenB531900Block02560_02816.append screenB531900Block02816_03072

def screenB531900Rows02048_03072 : List CellEndpoint := screenB531900Rows02048_02560++screenB531900Rows02560_03072
theorem screenB531900Block02048_03072 : GridCertificateBlock screenB531900Parameters screenB531900Boundary02048 screenB531900Boundary03072 screenB531900Rows02048_03072 :=
  screenB531900Block02048_02560.append screenB531900Block02560_03072

end V8.RealModel.ScreenGrid
