import V8Math.ScreenB564600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB564600Rows02048_02080 : List CellEndpoint := [
  ⟨4483017,4712186⟩,
  ⟨4482809,4711987⟩,
  ⟨4482600,4711789⟩,
  ⟨4482392,4711590⟩,
  ⟨4482185,4711391⟩,
  ⟨4481977,4711193⟩,
  ⟨4481769,4710994⟩,
  ⟨4481561,4710796⟩,
  ⟨4481354,4710598⟩,
  ⟨4481147,4710399⟩,
  ⟨4480939,4710201⟩,
  ⟨4480732,4710003⟩,
  ⟨4480525,4709805⟩,
  ⟨4480318,4709607⟩,
  ⟨4480111,4709410⟩,
  ⟨4479904,4709212⟩,
  ⟨4479697,4709014⟩,
  ⟨4479490,4708817⟩,
  ⟨4479284,4708620⟩,
  ⟨4479077,4708422⟩,
  ⟨4478871,4708225⟩,
  ⟨4478665,4708028⟩,
  ⟨4478458,4707831⟩,
  ⟨4478252,4707634⟩,
  ⟨4478046,4707437⟩,
  ⟨4477840,4707240⟩,
  ⟨4477634,4707044⟩,
  ⟨4477429,4706847⟩,
  ⟨4477223,4706650⟩,
  ⟨4477017,4706454⟩,
  ⟨4476812,4706258⟩,
  ⟨4476606,4706061⟩
]

theorem screenB564600Block02048_02080 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02048 screenB564600Boundary02080 screenB564600Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2048 screenB564600Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02080_02112 : List CellEndpoint := [
  ⟨4476401,4705865⟩,
  ⟨4476196,4705669⟩,
  ⟨4475991,4705473⟩,
  ⟨4475786,4705277⟩,
  ⟨4475581,4705081⟩,
  ⟨4475376,4704886⟩,
  ⟨4475171,4704690⟩,
  ⟨4474966,4704494⟩,
  ⟨4474762,4704299⟩,
  ⟨4474557,4704103⟩,
  ⟨4474353,4703908⟩,
  ⟨4474148,4703713⟩,
  ⟨4473944,4703518⟩,
  ⟨4473740,4703323⟩,
  ⟨4473536,4703128⟩,
  ⟨4473332,4702933⟩,
  ⟨4473128,4702738⟩,
  ⟨4472924,4702543⟩,
  ⟨4472720,4702349⟩,
  ⟨4472517,4702154⟩,
  ⟨4472313,4701960⟩,
  ⟨4472110,4701765⟩,
  ⟨4471906,4701571⟩,
  ⟨4471703,4701377⟩,
  ⟨4471500,4701183⟩,
  ⟨4471297,4700989⟩,
  ⟨4471094,4700795⟩,
  ⟨4470891,4700601⟩,
  ⟨4470688,4700407⟩,
  ⟨4470485,4700213⟩,
  ⟨4470283,4700020⟩,
  ⟨4470080,4699826⟩
]

theorem screenB564600Block02080_02112 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02080 screenB564600Boundary02112 screenB564600Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2080 screenB564600Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02112_02144 : List CellEndpoint := [
  ⟨4469877,4699633⟩,
  ⟨4469675,4699440⟩,
  ⟨4469473,4699246⟩,
  ⟨4469271,4699053⟩,
  ⟨4469068,4698860⟩,
  ⟨4468866,4698667⟩,
  ⟨4468664,4698474⟩,
  ⟨4468462,4698281⟩,
  ⟨4468261,4698088⟩,
  ⟨4468059,4697896⟩,
  ⟨4467857,4697703⟩,
  ⟨4467656,4697511⟩,
  ⟨4467454,4697318⟩,
  ⟨4467253,4697126⟩,
  ⟨4467052,4696934⟩,
  ⟨4466851,4696741⟩,
  ⟨4466649,4696549⟩,
  ⟨4466448,4696357⟩,
  ⟨4466247,4696165⟩,
  ⟨4466047,4695973⟩,
  ⟨4465846,4695782⟩,
  ⟨4465645,4695590⟩,
  ⟨4465445,4695398⟩,
  ⟨4465244,4695207⟩,
  ⟨4465044,4695015⟩,
  ⟨4464843,4694824⟩,
  ⟨4464643,4694633⟩,
  ⟨4464443,4694442⟩,
  ⟨4464243,4694250⟩,
  ⟨4464043,4694059⟩,
  ⟨4463843,4693868⟩,
  ⟨4463643,4693678⟩
]

theorem screenB564600Block02112_02144 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02112 screenB564600Boundary02144 screenB564600Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2112 screenB564600Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02144_02176 : List CellEndpoint := [
  ⟨4463443,4693487⟩,
  ⟨4463244,4693296⟩,
  ⟨4463044,4693106⟩,
  ⟨4462845,4692915⟩,
  ⟨4462645,4692725⟩,
  ⟨4462446,4692534⟩,
  ⟨4462247,4692344⟩,
  ⟨4462048,4692154⟩,
  ⟨4461849,4691964⟩,
  ⟨4461650,4691773⟩,
  ⟨4461451,4691583⟩,
  ⟨4461252,4691394⟩,
  ⟨4461053,4691204⟩,
  ⟨4460855,4691014⟩,
  ⟨4460656,4690824⟩,
  ⟨4460458,4690635⟩,
  ⟨4460259,4690445⟩,
  ⟨4460061,4690256⟩,
  ⟨4459863,4690067⟩,
  ⟨4459665,4689877⟩,
  ⟨4459466,4689688⟩,
  ⟨4459269,4689499⟩,
  ⟨4459071,4689310⟩,
  ⟨4458873,4689121⟩,
  ⟨4458675,4688932⟩,
  ⟨4458477,4688744⟩,
  ⟨4458280,4688555⟩,
  ⟨4458082,4688366⟩,
  ⟨4457885,4688178⟩,
  ⟨4457688,4687989⟩,
  ⟨4457491,4687801⟩,
  ⟨4457293,4687613⟩
]

theorem screenB564600Block02144_02176 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02144 screenB564600Boundary02176 screenB564600Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2144 screenB564600Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02176_02208 : List CellEndpoint := [
  ⟨4457096,4687425⟩,
  ⟨4456899,4687236⟩,
  ⟨4456702,4687048⟩,
  ⟨4456506,4686860⟩,
  ⟨4456309,4686673⟩,
  ⟨4456112,4686485⟩,
  ⟨4455916,4686297⟩,
  ⟨4455719,4686109⟩,
  ⟨4455523,4685922⟩,
  ⟨4455327,4685734⟩,
  ⟨4455130,4685547⟩,
  ⟨4454934,4685360⟩,
  ⟨4454738,4685172⟩,
  ⟨4454542,4684985⟩,
  ⟨4454346,4684798⟩,
  ⟨4454150,4684611⟩,
  ⟨4453955,4684424⟩,
  ⟨4453759,4684237⟩,
  ⟨4453563,4684050⟩,
  ⟨4453368,4683864⟩,
  ⟨4453172,4683677⟩,
  ⟨4452977,4683491⟩,
  ⟨4452782,4683304⟩,
  ⟨4452587,4683118⟩,
  ⟨4452392,4682931⟩,
  ⟨4452197,4682745⟩,
  ⟨4452002,4682559⟩,
  ⟨4451807,4682373⟩,
  ⟨4451612,4682187⟩,
  ⟨4451417,4682001⟩,
  ⟨4451223,4681815⟩,
  ⟨4451028,4681629⟩
]

theorem screenB564600Block02176_02208 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02176 screenB564600Boundary02208 screenB564600Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2176 screenB564600Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02208_02240 : List CellEndpoint := [
  ⟨4450834,4681444⟩,
  ⟨4450639,4681258⟩,
  ⟨4450445,4681073⟩,
  ⟨4450251,4680887⟩,
  ⟨4450057,4680702⟩,
  ⟨4449863,4680516⟩,
  ⟨4449669,4680331⟩,
  ⟨4449475,4680146⟩,
  ⟨4449281,4679961⟩,
  ⟨4449087,4679776⟩,
  ⟨4448894,4679591⟩,
  ⟨4448700,4679406⟩,
  ⟨4448507,4679221⟩,
  ⟨4448313,4679037⟩,
  ⟨4448120,4678852⟩,
  ⟨4447927,4678668⟩,
  ⟨4447733,4678483⟩,
  ⟨4447540,4678299⟩,
  ⟨4447347,4678114⟩,
  ⟨4447154,4677930⟩,
  ⟨4446961,4677746⟩,
  ⟨4446769,4677562⟩,
  ⟨4446576,4677378⟩,
  ⟨4446383,4677194⟩,
  ⟨4446191,4677010⟩,
  ⟨4445998,4676826⟩,
  ⟨4445806,4676643⟩,
  ⟨4445614,4676459⟩,
  ⟨4445421,4676275⟩,
  ⟨4445229,4676092⟩,
  ⟨4445037,4675909⟩,
  ⟨4444845,4675725⟩
]

theorem screenB564600Block02208_02240 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02208 screenB564600Boundary02240 screenB564600Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2208 screenB564600Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02240_02272 : List CellEndpoint := [
  ⟨4444653,4675542⟩,
  ⟨4444461,4675359⟩,
  ⟨4444270,4675176⟩,
  ⟨4444078,4674993⟩,
  ⟨4443886,4674810⟩,
  ⟨4443695,4674627⟩,
  ⟨4443503,4674444⟩,
  ⟨4443312,4674261⟩,
  ⟨4443121,4674079⟩,
  ⟨4442930,4673896⟩,
  ⟨4442738,4673714⟩,
  ⟨4442547,4673531⟩,
  ⟨4442356,4673349⟩,
  ⟨4442165,4673166⟩,
  ⟨4441975,4672984⟩,
  ⟨4441784,4672802⟩,
  ⟨4441593,4672620⟩,
  ⟨4441403,4672438⟩,
  ⟨4441212,4672256⟩,
  ⟨4441022,4672074⟩,
  ⟨4440831,4671893⟩,
  ⟨4440641,4671711⟩,
  ⟨4440451,4671529⟩,
  ⟨4440261,4671348⟩,
  ⟨4440070,4671166⟩,
  ⟨4439881,4670985⟩,
  ⟨4439691,4670804⟩,
  ⟨4439501,4670622⟩,
  ⟨4439311,4670441⟩,
  ⟨4439121,4670260⟩,
  ⟨4438932,4670079⟩,
  ⟨4438742,4669898⟩
]

theorem screenB564600Block02240_02272 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02240 screenB564600Boundary02272 screenB564600Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2240 screenB564600Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02272_02304 : List CellEndpoint := [
  ⟨4438553,4669717⟩,
  ⟨4438363,4669536⟩,
  ⟨4438174,4669356⟩,
  ⟨4437985,4669175⟩,
  ⟨4437796,4668994⟩,
  ⟨4437607,4668814⟩,
  ⟨4437418,4668633⟩,
  ⟨4437229,4668453⟩,
  ⟨4437040,4668273⟩,
  ⟨4436851,4668093⟩,
  ⟨4436662,4667912⟩,
  ⟨4436474,4667732⟩,
  ⟨4436285,4667552⟩,
  ⟨4436097,4667372⟩,
  ⟨4435908,4667192⟩,
  ⟨4435720,4667013⟩,
  ⟨4435532,4666833⟩,
  ⟨4435344,4666653⟩,
  ⟨4435155,4666474⟩,
  ⟨4434967,4666294⟩,
  ⟨4434779,4666115⟩,
  ⟨4434592,4665935⟩,
  ⟨4434404,4665756⟩,
  ⟨4434216,4665577⟩,
  ⟨4434028,4665398⟩,
  ⟨4433841,4665219⟩,
  ⟨4433653,4665040⟩,
  ⟨4433466,4664861⟩,
  ⟨4433279,4664682⟩,
  ⟨4433091,4664503⟩,
  ⟨4432904,4664324⟩,
  ⟨4432717,4664146⟩
]

theorem screenB564600Block02272_02304 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02272 screenB564600Boundary02304 screenB564600Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2272 screenB564600Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02304_02336 : List CellEndpoint := [
  ⟨4432530,4663967⟩,
  ⟨4432343,4663789⟩,
  ⟨4432156,4663610⟩,
  ⟨4431969,4663432⟩,
  ⟨4431782,4663254⟩,
  ⟨4431596,4663075⟩,
  ⟨4431409,4662897⟩,
  ⟨4431223,4662719⟩,
  ⟨4431036,4662541⟩,
  ⟨4430850,4662363⟩,
  ⟨4430663,4662185⟩,
  ⟨4430477,4662008⟩,
  ⟨4430291,4661830⟩,
  ⟨4430105,4661652⟩,
  ⟨4429919,4661475⟩,
  ⟨4429733,4661297⟩,
  ⟨4429547,4661120⟩,
  ⟨4429361,4660942⟩,
  ⟨4429175,4660765⟩,
  ⟨4428990,4660588⟩,
  ⟨4428804,4660411⟩,
  ⟨4428619,4660234⟩,
  ⟨4428433,4660057⟩,
  ⟨4428248,4659880⟩,
  ⟨4428063,4659703⟩,
  ⟨4427877,4659526⟩,
  ⟨4427692,4659349⟩,
  ⟨4427507,4659173⟩,
  ⟨4427322,4658996⟩,
  ⟨4427137,4658819⟩,
  ⟨4426952,4658643⟩,
  ⟨4426768,4658467⟩
]

theorem screenB564600Block02304_02336 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02304 screenB564600Boundary02336 screenB564600Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2304 screenB564600Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02336_02368 : List CellEndpoint := [
  ⟨4426583,4658290⟩,
  ⟨4426398,4658114⟩,
  ⟨4426214,4657938⟩,
  ⟨4426029,4657762⟩,
  ⟨4425845,4657586⟩,
  ⟨4425660,4657410⟩,
  ⟨4425476,4657234⟩,
  ⟨4425292,4657058⟩,
  ⟨4425108,4656882⟩,
  ⟨4424924,4656706⟩,
  ⟨4424740,4656531⟩,
  ⟨4424556,4656355⟩,
  ⟨4424372,4656180⟩,
  ⟨4424188,4656004⟩,
  ⟨4424004,4655829⟩,
  ⟨4423821,4655654⟩,
  ⟨4423637,4655478⟩,
  ⟨4423453,4655303⟩,
  ⟨4423270,4655128⟩,
  ⟨4423087,4654953⟩,
  ⟨4422903,4654778⟩,
  ⟨4422720,4654603⟩,
  ⟨4422537,4654429⟩,
  ⟨4422354,4654254⟩,
  ⟨4422171,4654079⟩,
  ⟨4421988,4653905⟩,
  ⟨4421805,4653730⟩,
  ⟨4421622,4653556⟩,
  ⟨4421440,4653381⟩,
  ⟨4421257,4653207⟩,
  ⟨4421074,4653033⟩,
  ⟨4420892,4652858⟩
]

theorem screenB564600Block02336_02368 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02336 screenB564600Boundary02368 screenB564600Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2336 screenB564600Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02368_02400 : List CellEndpoint := [
  ⟨4420709,4652684⟩,
  ⟨4420527,4652510⟩,
  ⟨4420345,4652336⟩,
  ⟨4420162,4652162⟩,
  ⟨4419980,4651988⟩,
  ⟨4419798,4651815⟩,
  ⟨4419616,4651641⟩,
  ⟨4419434,4651467⟩,
  ⟨4419252,4651294⟩,
  ⟨4419070,4651120⟩,
  ⟨4418889,4650947⟩,
  ⟨4418707,4650773⟩,
  ⟨4418525,4650600⟩,
  ⟨4418344,4650427⟩,
  ⟨4418162,4650253⟩,
  ⟨4417981,4650080⟩,
  ⟨4417800,4649907⟩,
  ⟨4417618,4649734⟩,
  ⟨4417437,4649561⟩,
  ⟨4417256,4649388⟩,
  ⟨4417075,4649216⟩,
  ⟨4416894,4649043⟩,
  ⟨4416713,4648870⟩,
  ⟨4416532,4648698⟩,
  ⟨4416351,4648525⟩,
  ⟨4416171,4648353⟩,
  ⟨4415990,4648180⟩,
  ⟨4415810,4648008⟩,
  ⟨4415629,4647836⟩,
  ⟨4415449,4647664⟩,
  ⟨4415268,4647491⟩,
  ⟨4415088,4647319⟩
]

theorem screenB564600Block02368_02400 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02368 screenB564600Boundary02400 screenB564600Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2368 screenB564600Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02400_02432 : List CellEndpoint := [
  ⟨4414908,4647147⟩,
  ⟨4414728,4646975⟩,
  ⟨4414547,4646804⟩,
  ⟨4414367,4646632⟩,
  ⟨4414187,4646460⟩,
  ⟨4414008,4646288⟩,
  ⟨4413828,4646117⟩,
  ⟨4413648,4645945⟩,
  ⟨4413468,4645774⟩,
  ⟨4413289,4645602⟩,
  ⟨4413109,4645431⟩,
  ⟨4412930,4645260⟩,
  ⟨4412750,4645088⟩,
  ⟨4412571,4644917⟩,
  ⟨4412392,4644746⟩,
  ⟨4412212,4644575⟩,
  ⟨4412033,4644404⟩,
  ⟨4411854,4644233⟩,
  ⟨4411675,4644063⟩,
  ⟨4411496,4643892⟩,
  ⟨4411317,4643721⟩,
  ⟨4411138,4643550⟩,
  ⟨4410960,4643380⟩,
  ⟨4410781,4643209⟩,
  ⟨4410602,4643039⟩,
  ⟨4410424,4642869⟩,
  ⟨4410245,4642698⟩,
  ⟨4410067,4642528⟩,
  ⟨4409889,4642358⟩,
  ⟨4409710,4642188⟩,
  ⟨4409532,4642018⟩,
  ⟨4409354,4641848⟩
]

theorem screenB564600Block02400_02432 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02400 screenB564600Boundary02432 screenB564600Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2400 screenB564600Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02432_02464 : List CellEndpoint := [
  ⟨4409176,4641678⟩,
  ⟨4408998,4641508⟩,
  ⟨4408820,4641338⟩,
  ⟨4408642,4641168⟩,
  ⟨4408464,4640999⟩,
  ⟨4408287,4640829⟩,
  ⟨4408109,4640660⟩,
  ⟨4407931,4640490⟩,
  ⟨4407754,4640321⟩,
  ⟨4407576,4640151⟩,
  ⟨4407399,4639982⟩,
  ⟨4407222,4639813⟩,
  ⟨4407044,4639644⟩,
  ⟨4406867,4639475⟩,
  ⟨4406690,4639306⟩,
  ⟨4406513,4639137⟩,
  ⟨4406336,4638968⟩,
  ⟨4406159,4638799⟩,
  ⟨4405982,4638630⟩,
  ⟨4405805,4638461⟩,
  ⟨4405628,4638293⟩,
  ⟨4405452,4638124⟩,
  ⟨4405275,4637956⟩,
  ⟨4405099,4637787⟩,
  ⟨4404922,4637619⟩,
  ⟨4404746,4637450⟩,
  ⟨4404569,4637282⟩,
  ⟨4404393,4637114⟩,
  ⟨4404217,4636946⟩,
  ⟨4404041,4636778⟩,
  ⟨4403864,4636610⟩,
  ⟨4403688,4636442⟩
]

theorem screenB564600Block02432_02464 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02432 screenB564600Boundary02464 screenB564600Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2432 screenB564600Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02464_02496 : List CellEndpoint := [
  ⟨4403512,4636274⟩,
  ⟨4403337,4636106⟩,
  ⟨4403161,4635938⟩,
  ⟨4402985,4635771⟩,
  ⟨4402809,4635603⟩,
  ⟨4402634,4635435⟩,
  ⟨4402458,4635268⟩,
  ⟨4402283,4635100⟩,
  ⟨4402107,4634933⟩,
  ⟨4401932,4634766⟩,
  ⟨4401756,4634598⟩,
  ⟨4401581,4634431⟩,
  ⟨4401406,4634264⟩,
  ⟨4401231,4634097⟩,
  ⟨4401056,4633930⟩,
  ⟨4400881,4633763⟩,
  ⟨4400706,4633596⟩,
  ⟨4400531,4633429⟩,
  ⟨4400356,4633262⟩,
  ⟨4400181,4633096⟩,
  ⟨4400007,4632929⟩,
  ⟨4399832,4632762⟩,
  ⟨4399657,4632596⟩,
  ⟨4399483,4632429⟩,
  ⟨4399309,4632263⟩,
  ⟨4399134,4632097⟩,
  ⟨4398960,4631930⟩,
  ⟨4398786,4631764⟩,
  ⟨4398612,4631598⟩,
  ⟨4398437,4631432⟩,
  ⟨4398263,4631266⟩,
  ⟨4398089,4631100⟩
]

theorem screenB564600Block02464_02496 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02464 screenB564600Boundary02496 screenB564600Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2464 screenB564600Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02496_02528 : List CellEndpoint := [
  ⟨4397915,4630934⟩,
  ⟨4397742,4630768⟩,
  ⟨4397568,4630602⟩,
  ⟨4397394,4630437⟩,
  ⟨4397220,4630271⟩,
  ⟨4397047,4630105⟩,
  ⟨4396873,4629940⟩,
  ⟨4396700,4629774⟩,
  ⟨4396526,4629609⟩,
  ⟨4396353,4629444⟩,
  ⟨4396180,4629278⟩,
  ⟨4396007,4629113⟩,
  ⟨4395833,4628948⟩,
  ⟨4395660,4628783⟩,
  ⟨4395487,4628618⟩,
  ⟨4395314,4628453⟩,
  ⟨4395141,4628288⟩,
  ⟨4394969,4628123⟩,
  ⟨4394796,4627958⟩,
  ⟨4394623,4627793⟩,
  ⟨4394450,4627628⟩,
  ⟨4394278,4627464⟩,
  ⟨4394105,4627299⟩,
  ⟨4393933,4627135⟩,
  ⟨4393760,4626970⟩,
  ⟨4393588,4626806⟩,
  ⟨4393416,4626641⟩,
  ⟨4393244,4626477⟩,
  ⟨4393071,4626313⟩,
  ⟨4392899,4626149⟩,
  ⟨4392727,4625985⟩,
  ⟨4392555,4625821⟩
]

theorem screenB564600Block02496_02528 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02496 screenB564600Boundary02528 screenB564600Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2496 screenB564600Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02528_02560 : List CellEndpoint := [
  ⟨4392383,4625657⟩,
  ⟨4392211,4625493⟩,
  ⟨4392040,4625329⟩,
  ⟨4391868,4625165⟩,
  ⟨4391696,4625001⟩,
  ⟨4391525,4624838⟩,
  ⟨4391353,4624674⟩,
  ⟨4391182,4624510⟩,
  ⟨4391010,4624347⟩,
  ⟨4390839,4624183⟩,
  ⟨4390668,4624020⟩,
  ⟨4390496,4623857⟩,
  ⟨4390325,4623693⟩,
  ⟨4390154,4623530⟩,
  ⟨4389983,4623367⟩,
  ⟨4389812,4623204⟩,
  ⟨4389641,4623041⟩,
  ⟨4389470,4622878⟩,
  ⟨4389299,4622715⟩,
  ⟨4389129,4622552⟩,
  ⟨4388958,4622389⟩,
  ⟨4388787,4622226⟩,
  ⟨4388617,4622064⟩,
  ⟨4388446,4621901⟩,
  ⟨4388276,4621739⟩,
  ⟨4388105,4621576⟩,
  ⟨4387935,4621414⟩,
  ⟨4387765,4621251⟩,
  ⟨4387595,4621089⟩,
  ⟨4387425,4620927⟩,
  ⟨4387254,4620764⟩,
  ⟨4387084,4620602⟩
]

theorem screenB564600Block02528_02560 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02528 screenB564600Boundary02560 screenB564600Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2528 screenB564600Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02560_02592 : List CellEndpoint := [
  ⟨4386914,4620440⟩,
  ⟨4386745,4620278⟩,
  ⟨4386575,4620116⟩,
  ⟨4386405,4619954⟩,
  ⟨4386235,4619792⟩,
  ⟨4386066,4619630⟩,
  ⟨4385896,4619469⟩,
  ⟨4385726,4619307⟩,
  ⟨4385557,4619145⟩,
  ⟨4385388,4618984⟩,
  ⟨4385218,4618822⟩,
  ⟨4385049,4618661⟩,
  ⟨4384880,4618499⟩,
  ⟨4384710,4618338⟩,
  ⟨4384541,4618177⟩,
  ⟨4384372,4618015⟩,
  ⟨4384203,4617854⟩,
  ⟨4384034,4617693⟩,
  ⟨4383865,4617532⟩,
  ⟨4383697,4617371⟩,
  ⟨4383528,4617210⟩,
  ⟨4383359,4617049⟩,
  ⟨4383191,4616888⟩,
  ⟨4383022,4616728⟩,
  ⟨4382853,4616567⟩,
  ⟨4382685,4616406⟩,
  ⟨4382517,4616246⟩,
  ⟨4382348,4616085⟩,
  ⟨4382180,4615924⟩,
  ⟨4382012,4615764⟩,
  ⟨4381844,4615604⟩,
  ⟨4381675,4615443⟩
]

theorem screenB564600Block02560_02592 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02560 screenB564600Boundary02592 screenB564600Rows02560_02592 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2560 screenB564600Rows02560_02592 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02592_02624 : List CellEndpoint := [
  ⟨4381507,4615283⟩,
  ⟨4381339,4615123⟩,
  ⟨4381171,4614963⟩,
  ⟨4381004,4614803⟩,
  ⟨4380836,4614643⟩,
  ⟨4380668,4614483⟩,
  ⟨4380500,4614323⟩,
  ⟨4380333,4614163⟩,
  ⟨4380165,4614003⟩,
  ⟨4379998,4613843⟩,
  ⟨4379830,4613683⟩,
  ⟨4379663,4613524⟩,
  ⟨4379495,4613364⟩,
  ⟨4379328,4613205⟩,
  ⟨4379161,4613045⟩,
  ⟨4378994,4612886⟩,
  ⟨4378827,4612726⟩,
  ⟨4378659,4612567⟩,
  ⟨4378492,4612408⟩,
  ⟨4378326,4612249⟩,
  ⟨4378159,4612089⟩,
  ⟨4377992,4611930⟩,
  ⟨4377825,4611771⟩,
  ⟨4377658,4611612⟩,
  ⟨4377492,4611453⟩,
  ⟨4377325,4611295⟩,
  ⟨4377159,4611136⟩,
  ⟨4376992,4610977⟩,
  ⟨4376826,4610818⟩,
  ⟨4376659,4610660⟩,
  ⟨4376493,4610501⟩,
  ⟨4376327,4610343⟩
]

theorem screenB564600Block02592_02624 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02592 screenB564600Boundary02624 screenB564600Rows02592_02624 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2592 screenB564600Rows02592_02624 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02624_02656 : List CellEndpoint := [
  ⟨4376161,4610184⟩,
  ⟨4375994,4610026⟩,
  ⟨4375828,4609867⟩,
  ⟨4375662,4609709⟩,
  ⟨4375496,4609551⟩,
  ⟨4375331,4609393⟩,
  ⟨4375165,4609234⟩,
  ⟨4374999,4609076⟩,
  ⟨4374833,4608918⟩,
  ⟨4374667,4608760⟩,
  ⟨4374502,4608602⟩,
  ⟨4374336,4608444⟩,
  ⟨4374171,4608287⟩,
  ⟨4374005,4608129⟩,
  ⟨4373840,4607971⟩,
  ⟨4373675,4607814⟩,
  ⟨4373509,4607656⟩,
  ⟨4373344,4607498⟩,
  ⟨4373179,4607341⟩,
  ⟨4373014,4607183⟩,
  ⟨4372849,4607026⟩,
  ⟨4372684,4606869⟩,
  ⟨4372519,4606712⟩,
  ⟨4372354,4606554⟩,
  ⟨4372189,4606397⟩,
  ⟨4372024,4606240⟩,
  ⟨4371860,4606083⟩,
  ⟨4371695,4605926⟩,
  ⟨4371531,4605769⟩,
  ⟨4371366,4605612⟩,
  ⟨4371202,4605455⟩,
  ⟨4371037,4605299⟩
]

theorem screenB564600Block02624_02656 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02624 screenB564600Boundary02656 screenB564600Rows02624_02656 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2624 screenB564600Rows02624_02656 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02656_02688 : List CellEndpoint := [
  ⟨4370873,4605142⟩,
  ⟨4370708,4604985⟩,
  ⟨4370544,4604829⟩,
  ⟨4370380,4604672⟩,
  ⟨4370216,4604515⟩,
  ⟨4370052,4604359⟩,
  ⟨4369888,4604203⟩,
  ⟨4369724,4604046⟩,
  ⟨4369560,4603890⟩,
  ⟨4369396,4603734⟩,
  ⟨4369232,4603578⟩,
  ⟨4369068,4603421⟩,
  ⟨4368905,4603265⟩,
  ⟨4368741,4603109⟩,
  ⟨4368577,4602953⟩,
  ⟨4368414,4602797⟩,
  ⟨4368250,4602642⟩,
  ⟨4368087,4602486⟩,
  ⟨4367924,4602330⟩,
  ⟨4367760,4602174⟩,
  ⟨4367597,4602019⟩,
  ⟨4367434,4601863⟩,
  ⟨4367271,4601707⟩,
  ⟨4367108,4601552⟩,
  ⟨4366945,4601397⟩,
  ⟨4366782,4601241⟩,
  ⟨4366619,4601086⟩,
  ⟨4366456,4600931⟩,
  ⟨4366293,4600775⟩,
  ⟨4366130,4600620⟩,
  ⟨4365968,4600465⟩,
  ⟨4365805,4600310⟩
]

theorem screenB564600Block02656_02688 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02656 screenB564600Boundary02688 screenB564600Rows02656_02688 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2656 screenB564600Rows02656_02688 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02688_02720 : List CellEndpoint := [
  ⟨4365642,4600155⟩,
  ⟨4365480,4600000⟩,
  ⟨4365317,4599845⟩,
  ⟨4365155,4599690⟩,
  ⟨4364993,4599535⟩,
  ⟨4364830,4599381⟩,
  ⟨4364668,4599226⟩,
  ⟨4364506,4599071⟩,
  ⟨4364344,4598917⟩,
  ⟨4364182,4598762⟩,
  ⟨4364020,4598608⟩,
  ⟨4363858,4598453⟩,
  ⟨4363696,4598299⟩,
  ⟨4363534,4598144⟩,
  ⟨4363372,4597990⟩,
  ⟨4363210,4597836⟩,
  ⟨4363048,4597682⟩,
  ⟨4362887,4597528⟩,
  ⟨4362725,4597374⟩,
  ⟨4362564,4597220⟩,
  ⟨4362402,4597066⟩,
  ⟨4362241,4596912⟩,
  ⟨4362079,4596758⟩,
  ⟨4361918,4596604⟩,
  ⟨4361757,4596450⟩,
  ⟨4361595,4596297⟩,
  ⟨4361434,4596143⟩,
  ⟨4361273,4595989⟩,
  ⟨4361112,4595836⟩,
  ⟨4360951,4595682⟩,
  ⟨4360790,4595529⟩,
  ⟨4360629,4595375⟩
]

theorem screenB564600Block02688_02720 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02688 screenB564600Boundary02720 screenB564600Rows02688_02720 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2688 screenB564600Rows02688_02720 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02720_02752 : List CellEndpoint := [
  ⟨4360468,4595222⟩,
  ⟨4360308,4595069⟩,
  ⟨4360147,4594916⟩,
  ⟨4359986,4594762⟩,
  ⟨4359825,4594609⟩,
  ⟨4359665,4594456⟩,
  ⟨4359504,4594303⟩,
  ⟨4359344,4594150⟩,
  ⟨4359183,4593997⟩,
  ⟨4359023,4593844⟩,
  ⟨4358863,4593692⟩,
  ⟨4358703,4593539⟩,
  ⟨4358542,4593386⟩,
  ⟨4358382,4593233⟩,
  ⟨4358222,4593081⟩,
  ⟨4358062,4592928⟩,
  ⟨4357902,4592776⟩,
  ⟨4357742,4592623⟩,
  ⟨4357582,4592471⟩,
  ⟨4357422,4592318⟩,
  ⟨4357263,4592166⟩,
  ⟨4357103,4592014⟩,
  ⟨4356943,4591862⟩,
  ⟨4356783,4591709⟩,
  ⟨4356624,4591557⟩,
  ⟨4356464,4591405⟩,
  ⟨4356305,4591253⟩,
  ⟨4356146,4591101⟩,
  ⟨4355986,4590949⟩,
  ⟨4355827,4590797⟩,
  ⟨4355668,4590646⟩,
  ⟨4355508,4590494⟩
]

theorem screenB564600Block02720_02752 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02720 screenB564600Boundary02752 screenB564600Rows02720_02752 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2720 screenB564600Rows02720_02752 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02752_02784 : List CellEndpoint := [
  ⟨4355349,4590342⟩,
  ⟨4355190,4590191⟩,
  ⟨4355031,4590039⟩,
  ⟨4354872,4589887⟩,
  ⟨4354713,4589736⟩,
  ⟨4354554,4589584⟩,
  ⟨4354395,4589433⟩,
  ⟨4354237,4589282⟩,
  ⟨4354078,4589130⟩,
  ⟨4353919,4588979⟩,
  ⟨4353761,4588828⟩,
  ⟨4353602,4588677⟩,
  ⟨4353443,4588526⟩,
  ⟨4353285,4588375⟩,
  ⟨4353127,4588224⟩,
  ⟨4352968,4588073⟩,
  ⟨4352810,4587922⟩,
  ⟨4352652,4587771⟩,
  ⟨4352493,4587620⟩,
  ⟨4352335,4587469⟩,
  ⟨4352177,4587319⟩,
  ⟨4352019,4587168⟩,
  ⟨4351861,4587017⟩,
  ⟨4351703,4586867⟩,
  ⟨4351545,4586716⟩,
  ⟨4351387,4586566⟩,
  ⟨4351230,4586415⟩,
  ⟨4351072,4586265⟩,
  ⟨4350914,4586115⟩,
  ⟨4350756,4585964⟩,
  ⟨4350599,4585814⟩,
  ⟨4350441,4585664⟩
]

theorem screenB564600Block02752_02784 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02752 screenB564600Boundary02784 screenB564600Rows02752_02784 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2752 screenB564600Rows02752_02784 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02784_02816 : List CellEndpoint := [
  ⟨4350284,4585514⟩,
  ⟨4350126,4585364⟩,
  ⟨4349969,4585214⟩,
  ⟨4349812,4585064⟩,
  ⟨4349654,4584914⟩,
  ⟨4349497,4584764⟩,
  ⟨4349340,4584614⟩,
  ⟨4349183,4584465⟩,
  ⟨4349026,4584315⟩,
  ⟨4348869,4584165⟩,
  ⟨4348712,4584016⟩,
  ⟨4348555,4583866⟩,
  ⟨4348398,4583717⟩,
  ⟨4348241,4583567⟩,
  ⟨4348084,4583418⟩,
  ⟨4347928,4583268⟩,
  ⟨4347771,4583119⟩,
  ⟨4347614,4582970⟩,
  ⟨4347458,4582820⟩,
  ⟨4347301,4582671⟩,
  ⟨4347145,4582522⟩,
  ⟨4346988,4582373⟩,
  ⟨4346832,4582224⟩,
  ⟨4346676,4582075⟩,
  ⟨4346519,4581926⟩,
  ⟨4346363,4581777⟩,
  ⟨4346207,4581628⟩,
  ⟨4346051,4581480⟩,
  ⟨4345895,4581331⟩,
  ⟨4345739,4581182⟩,
  ⟨4345583,4581034⟩,
  ⟨4345427,4580885⟩
]

theorem screenB564600Block02784_02816 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02784 screenB564600Boundary02816 screenB564600Rows02784_02816 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2784 screenB564600Rows02784_02816 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02816_02848 : List CellEndpoint := [
  ⟨4345271,4580736⟩,
  ⟨4345115,4580588⟩,
  ⟨4344959,4580439⟩,
  ⟨4344804,4580291⟩,
  ⟨4344648,4580143⟩,
  ⟨4344492,4579994⟩,
  ⟨4344337,4579846⟩,
  ⟨4344181,4579698⟩,
  ⟨4344026,4579550⟩,
  ⟨4343871,4579402⟩,
  ⟨4343715,4579254⟩,
  ⟨4343560,4579106⟩,
  ⟨4343405,4578958⟩,
  ⟨4343249,4578810⟩,
  ⟨4343094,4578662⟩,
  ⟨4342939,4578514⟩,
  ⟨4342784,4578366⟩,
  ⟨4342629,4578218⟩,
  ⟨4342474,4578071⟩,
  ⟨4342319,4577923⟩,
  ⟨4342164,4577776⟩,
  ⟨4342009,4577628⟩,
  ⟨4341855,4577481⟩,
  ⟨4341700,4577333⟩,
  ⟨4341545,4577186⟩,
  ⟨4341391,4577038⟩,
  ⟨4341236,4576891⟩,
  ⟨4341082,4576744⟩,
  ⟨4340927,4576597⟩,
  ⟨4340773,4576449⟩,
  ⟨4340618,4576302⟩,
  ⟨4340464,4576155⟩
]

theorem screenB564600Block02816_02848 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02816 screenB564600Boundary02848 screenB564600Rows02816_02848 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2816 screenB564600Rows02816_02848 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02848_02880 : List CellEndpoint := [
  ⟨4340310,4576008⟩,
  ⟨4340155,4575861⟩,
  ⟨4340001,4575714⟩,
  ⟨4339847,4575567⟩,
  ⟨4339693,4575421⟩,
  ⟨4339539,4575274⟩,
  ⟨4339385,4575127⟩,
  ⟨4339231,4574980⟩,
  ⟨4339077,4574834⟩,
  ⟨4338923,4574687⟩,
  ⟨4338770,4574541⟩,
  ⟨4338616,4574394⟩,
  ⟨4338462,4574248⟩,
  ⟨4338309,4574101⟩,
  ⟨4338155,4573955⟩,
  ⟨4338001,4573809⟩,
  ⟨4337848,4573662⟩,
  ⟨4337694,4573516⟩,
  ⟨4337541,4573370⟩,
  ⟨4337388,4573224⟩,
  ⟨4337234,4573078⟩,
  ⟨4337081,4572932⟩,
  ⟨4336928,4572786⟩,
  ⟨4336775,4572640⟩,
  ⟨4336622,4572494⟩,
  ⟨4336469,4572348⟩,
  ⟨4336316,4572202⟩,
  ⟨4336163,4572057⟩,
  ⟨4336010,4571911⟩,
  ⟨4335857,4571765⟩,
  ⟨4335704,4571620⟩,
  ⟨4335551,4571474⟩
]

theorem screenB564600Block02848_02880 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02848 screenB564600Boundary02880 screenB564600Rows02848_02880 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2848 screenB564600Rows02848_02880 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02880_02912 : List CellEndpoint := [
  ⟨4335399,4571328⟩,
  ⟨4335246,4571183⟩,
  ⟨4335093,4571038⟩,
  ⟨4334941,4570892⟩,
  ⟨4334788,4570747⟩,
  ⟨4334636,4570602⟩,
  ⟨4334483,4570456⟩,
  ⟨4334331,4570311⟩,
  ⟨4334179,4570166⟩,
  ⟨4334026,4570021⟩,
  ⟨4333874,4569876⟩,
  ⟨4333722,4569731⟩,
  ⟨4333570,4569586⟩,
  ⟨4333418,4569441⟩,
  ⟨4333266,4569296⟩,
  ⟨4333114,4569151⟩,
  ⟨4332962,4569006⟩,
  ⟨4332810,4568862⟩,
  ⟨4332658,4568717⟩,
  ⟨4332506,4568572⟩,
  ⟨4332354,4568428⟩,
  ⟨4332203,4568283⟩,
  ⟨4332051,4568139⟩,
  ⟨4331899,4567994⟩,
  ⟨4331748,4567850⟩,
  ⟨4331596,4567705⟩,
  ⟨4331445,4567561⟩,
  ⟨4331293,4567417⟩,
  ⟨4331142,4567273⟩,
  ⟨4330990,4567128⟩,
  ⟨4330839,4566984⟩,
  ⟨4330688,4566840⟩
]

theorem screenB564600Block02880_02912 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02880 screenB564600Boundary02912 screenB564600Rows02880_02912 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2880 screenB564600Rows02880_02912 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02912_02944 : List CellEndpoint := [
  ⟨4330537,4566696⟩,
  ⟨4330386,4566552⟩,
  ⟨4330234,4566408⟩,
  ⟨4330083,4566264⟩,
  ⟨4329932,4566120⟩,
  ⟨4329781,4565977⟩,
  ⟨4329631,4565833⟩,
  ⟨4329480,4565689⟩,
  ⟨4329329,4565545⟩,
  ⟨4329178,4565402⟩,
  ⟨4329027,4565258⟩,
  ⟨4328877,4565114⟩,
  ⟨4328726,4564971⟩,
  ⟨4328575,4564827⟩,
  ⟨4328425,4564684⟩,
  ⟨4328274,4564541⟩,
  ⟨4328124,4564397⟩,
  ⟨4327974,4564254⟩,
  ⟨4327823,4564111⟩,
  ⟨4327673,4563968⟩,
  ⟨4327523,4563824⟩,
  ⟨4327372,4563681⟩,
  ⟨4327222,4563538⟩,
  ⟨4327072,4563395⟩,
  ⟨4326922,4563252⟩,
  ⟨4326772,4563109⟩,
  ⟨4326622,4562966⟩,
  ⟨4326472,4562824⟩,
  ⟨4326322,4562681⟩,
  ⟨4326172,4562538⟩,
  ⟨4326023,4562395⟩,
  ⟨4325873,4562253⟩
]

theorem screenB564600Block02912_02944 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02912 screenB564600Boundary02944 screenB564600Rows02912_02944 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2912 screenB564600Rows02912_02944 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02944_02976 : List CellEndpoint := [
  ⟨4325723,4562110⟩,
  ⟨4325573,4561967⟩,
  ⟨4325424,4561825⟩,
  ⟨4325274,4561682⟩,
  ⟨4325125,4561540⟩,
  ⟨4324975,4561398⟩,
  ⟨4324826,4561255⟩,
  ⟨4324676,4561113⟩,
  ⟨4324527,4560971⟩,
  ⟨4324378,4560828⟩,
  ⟨4324229,4560686⟩,
  ⟨4324079,4560544⟩,
  ⟨4323930,4560402⟩,
  ⟨4323781,4560260⟩,
  ⟨4323632,4560118⟩,
  ⟨4323483,4559976⟩,
  ⟨4323334,4559834⟩,
  ⟨4323185,4559692⟩,
  ⟨4323036,4559550⟩,
  ⟨4322887,4559409⟩,
  ⟨4322739,4559267⟩,
  ⟨4322590,4559125⟩,
  ⟨4322441,4558984⟩,
  ⟨4322293,4558842⟩,
  ⟨4322144,4558700⟩,
  ⟨4321995,4558559⟩,
  ⟨4321847,4558417⟩,
  ⟨4321698,4558276⟩,
  ⟨4321550,4558135⟩,
  ⟨4321402,4557993⟩,
  ⟨4321253,4557852⟩,
  ⟨4321105,4557711⟩
]

theorem screenB564600Block02944_02976 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02944 screenB564600Boundary02976 screenB564600Rows02944_02976 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2944 screenB564600Rows02944_02976 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02976_03008 : List CellEndpoint := [
  ⟨4320957,4557569⟩,
  ⟨4320808,4557428⟩,
  ⟨4320660,4557287⟩,
  ⟨4320512,4557146⟩,
  ⟨4320364,4557005⟩,
  ⟨4320216,4556864⟩,
  ⟨4320068,4556723⟩,
  ⟨4319920,4556582⟩,
  ⟨4319772,4556441⟩,
  ⟨4319624,4556300⟩,
  ⟨4319477,4556160⟩,
  ⟨4319329,4556019⟩,
  ⟨4319181,4555878⟩,
  ⟨4319034,4555738⟩,
  ⟨4318886,4555597⟩,
  ⟨4318738,4555456⟩,
  ⟨4318591,4555316⟩,
  ⟨4318443,4555175⟩,
  ⟨4318296,4555035⟩,
  ⟨4318149,4554895⟩,
  ⟨4318001,4554754⟩,
  ⟨4317854,4554614⟩,
  ⟨4317707,4554474⟩,
  ⟨4317559,4554333⟩,
  ⟨4317412,4554193⟩,
  ⟨4317265,4554053⟩,
  ⟨4317118,4553913⟩,
  ⟨4316971,4553773⟩,
  ⟨4316824,4553633⟩,
  ⟨4316677,4553493⟩,
  ⟨4316530,4553353⟩,
  ⟨4316383,4553213⟩
]

theorem screenB564600Block02976_03008 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02976 screenB564600Boundary03008 screenB564600Rows02976_03008 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 2976 screenB564600Rows02976_03008 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03008_03040 : List CellEndpoint := [
  ⟨4316236,4553073⟩,
  ⟨4316090,4552933⟩,
  ⟨4315943,4552794⟩,
  ⟨4315796,4552654⟩,
  ⟨4315650,4552514⟩,
  ⟨4315503,4552375⟩,
  ⟨4315357,4552235⟩,
  ⟨4315210,4552096⟩,
  ⟨4315064,4551956⟩,
  ⟨4314917,4551817⟩,
  ⟨4314771,4551677⟩,
  ⟨4314624,4551538⟩,
  ⟨4314478,4551398⟩,
  ⟨4314332,4551259⟩,
  ⟨4314186,4551120⟩,
  ⟨4314040,4550981⟩,
  ⟨4313893,4550842⟩,
  ⟨4313747,4550702⟩,
  ⟨4313601,4550563⟩,
  ⟨4313455,4550424⟩,
  ⟨4313309,4550285⟩,
  ⟨4313164,4550146⟩,
  ⟨4313018,4550007⟩,
  ⟨4312872,4549869⟩,
  ⟨4312726,4549730⟩,
  ⟨4312580,4549591⟩,
  ⟨4312435,4549452⟩,
  ⟨4312289,4549314⟩,
  ⟨4312143,4549175⟩,
  ⟨4311998,4549036⟩,
  ⟨4311852,4548898⟩,
  ⟨4311707,4548759⟩
]

theorem screenB564600Block03008_03040 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03008 screenB564600Boundary03040 screenB564600Rows03008_03040 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3008 screenB564600Rows03008_03040 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows03040_03072 : List CellEndpoint := [
  ⟨4311562,4548621⟩,
  ⟨4311416,4548482⟩,
  ⟨4311271,4548344⟩,
  ⟨4311126,4548205⟩,
  ⟨4310980,4548067⟩,
  ⟨4310835,4547929⟩,
  ⟨4310690,4547791⟩,
  ⟨4310545,4547652⟩,
  ⟨4310400,4547514⟩,
  ⟨4310255,4547376⟩,
  ⟨4310110,4547238⟩,
  ⟨4309965,4547100⟩,
  ⟨4309820,4546962⟩,
  ⟨4309675,4546824⟩,
  ⟨4309530,4546686⟩,
  ⟨4309386,4546548⟩,
  ⟨4309241,4546410⟩,
  ⟨4309096,4546273⟩,
  ⟨4308951,4546135⟩,
  ⟨4308807,4545997⟩,
  ⟨4308662,4545860⟩,
  ⟨4308518,4545722⟩,
  ⟨4308373,4545584⟩,
  ⟨4308229,4545447⟩,
  ⟨4308085,4545309⟩,
  ⟨4307940,4545172⟩,
  ⟨4307796,4545034⟩,
  ⟨4307652,4544897⟩,
  ⟨4307507,4544760⟩,
  ⟨4307363,4544622⟩,
  ⟨4307219,4544485⟩,
  ⟨4307075,4544348⟩
]

theorem screenB564600Block03040_03072 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03040 screenB564600Boundary03072 screenB564600Rows03040_03072 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 462000 200 184 2200000 3040 screenB564600Rows03040_03072 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB564600Rows02048_02112 : List CellEndpoint := screenB564600Rows02048_02080++screenB564600Rows02080_02112
theorem screenB564600Block02048_02112 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02048 screenB564600Boundary02112 screenB564600Rows02048_02112 :=
  screenB564600Block02048_02080.append screenB564600Block02080_02112

def screenB564600Rows02112_02176 : List CellEndpoint := screenB564600Rows02112_02144++screenB564600Rows02144_02176
theorem screenB564600Block02112_02176 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02112 screenB564600Boundary02176 screenB564600Rows02112_02176 :=
  screenB564600Block02112_02144.append screenB564600Block02144_02176

def screenB564600Rows02048_02176 : List CellEndpoint := screenB564600Rows02048_02112++screenB564600Rows02112_02176
theorem screenB564600Block02048_02176 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02048 screenB564600Boundary02176 screenB564600Rows02048_02176 :=
  screenB564600Block02048_02112.append screenB564600Block02112_02176

def screenB564600Rows02176_02240 : List CellEndpoint := screenB564600Rows02176_02208++screenB564600Rows02208_02240
theorem screenB564600Block02176_02240 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02176 screenB564600Boundary02240 screenB564600Rows02176_02240 :=
  screenB564600Block02176_02208.append screenB564600Block02208_02240

def screenB564600Rows02240_02304 : List CellEndpoint := screenB564600Rows02240_02272++screenB564600Rows02272_02304
theorem screenB564600Block02240_02304 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02240 screenB564600Boundary02304 screenB564600Rows02240_02304 :=
  screenB564600Block02240_02272.append screenB564600Block02272_02304

def screenB564600Rows02176_02304 : List CellEndpoint := screenB564600Rows02176_02240++screenB564600Rows02240_02304
theorem screenB564600Block02176_02304 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02176 screenB564600Boundary02304 screenB564600Rows02176_02304 :=
  screenB564600Block02176_02240.append screenB564600Block02240_02304

def screenB564600Rows02048_02304 : List CellEndpoint := screenB564600Rows02048_02176++screenB564600Rows02176_02304
theorem screenB564600Block02048_02304 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02048 screenB564600Boundary02304 screenB564600Rows02048_02304 :=
  screenB564600Block02048_02176.append screenB564600Block02176_02304

def screenB564600Rows02304_02368 : List CellEndpoint := screenB564600Rows02304_02336++screenB564600Rows02336_02368
theorem screenB564600Block02304_02368 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02304 screenB564600Boundary02368 screenB564600Rows02304_02368 :=
  screenB564600Block02304_02336.append screenB564600Block02336_02368

def screenB564600Rows02368_02432 : List CellEndpoint := screenB564600Rows02368_02400++screenB564600Rows02400_02432
theorem screenB564600Block02368_02432 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02368 screenB564600Boundary02432 screenB564600Rows02368_02432 :=
  screenB564600Block02368_02400.append screenB564600Block02400_02432

def screenB564600Rows02304_02432 : List CellEndpoint := screenB564600Rows02304_02368++screenB564600Rows02368_02432
theorem screenB564600Block02304_02432 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02304 screenB564600Boundary02432 screenB564600Rows02304_02432 :=
  screenB564600Block02304_02368.append screenB564600Block02368_02432

def screenB564600Rows02432_02496 : List CellEndpoint := screenB564600Rows02432_02464++screenB564600Rows02464_02496
theorem screenB564600Block02432_02496 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02432 screenB564600Boundary02496 screenB564600Rows02432_02496 :=
  screenB564600Block02432_02464.append screenB564600Block02464_02496

def screenB564600Rows02496_02560 : List CellEndpoint := screenB564600Rows02496_02528++screenB564600Rows02528_02560
theorem screenB564600Block02496_02560 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02496 screenB564600Boundary02560 screenB564600Rows02496_02560 :=
  screenB564600Block02496_02528.append screenB564600Block02528_02560

def screenB564600Rows02432_02560 : List CellEndpoint := screenB564600Rows02432_02496++screenB564600Rows02496_02560
theorem screenB564600Block02432_02560 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02432 screenB564600Boundary02560 screenB564600Rows02432_02560 :=
  screenB564600Block02432_02496.append screenB564600Block02496_02560

def screenB564600Rows02304_02560 : List CellEndpoint := screenB564600Rows02304_02432++screenB564600Rows02432_02560
theorem screenB564600Block02304_02560 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02304 screenB564600Boundary02560 screenB564600Rows02304_02560 :=
  screenB564600Block02304_02432.append screenB564600Block02432_02560

def screenB564600Rows02048_02560 : List CellEndpoint := screenB564600Rows02048_02304++screenB564600Rows02304_02560
theorem screenB564600Block02048_02560 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02048 screenB564600Boundary02560 screenB564600Rows02048_02560 :=
  screenB564600Block02048_02304.append screenB564600Block02304_02560

def screenB564600Rows02560_02624 : List CellEndpoint := screenB564600Rows02560_02592++screenB564600Rows02592_02624
theorem screenB564600Block02560_02624 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02560 screenB564600Boundary02624 screenB564600Rows02560_02624 :=
  screenB564600Block02560_02592.append screenB564600Block02592_02624

def screenB564600Rows02624_02688 : List CellEndpoint := screenB564600Rows02624_02656++screenB564600Rows02656_02688
theorem screenB564600Block02624_02688 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02624 screenB564600Boundary02688 screenB564600Rows02624_02688 :=
  screenB564600Block02624_02656.append screenB564600Block02656_02688

def screenB564600Rows02560_02688 : List CellEndpoint := screenB564600Rows02560_02624++screenB564600Rows02624_02688
theorem screenB564600Block02560_02688 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02560 screenB564600Boundary02688 screenB564600Rows02560_02688 :=
  screenB564600Block02560_02624.append screenB564600Block02624_02688

def screenB564600Rows02688_02752 : List CellEndpoint := screenB564600Rows02688_02720++screenB564600Rows02720_02752
theorem screenB564600Block02688_02752 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02688 screenB564600Boundary02752 screenB564600Rows02688_02752 :=
  screenB564600Block02688_02720.append screenB564600Block02720_02752

def screenB564600Rows02752_02816 : List CellEndpoint := screenB564600Rows02752_02784++screenB564600Rows02784_02816
theorem screenB564600Block02752_02816 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02752 screenB564600Boundary02816 screenB564600Rows02752_02816 :=
  screenB564600Block02752_02784.append screenB564600Block02784_02816

def screenB564600Rows02688_02816 : List CellEndpoint := screenB564600Rows02688_02752++screenB564600Rows02752_02816
theorem screenB564600Block02688_02816 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02688 screenB564600Boundary02816 screenB564600Rows02688_02816 :=
  screenB564600Block02688_02752.append screenB564600Block02752_02816

def screenB564600Rows02560_02816 : List CellEndpoint := screenB564600Rows02560_02688++screenB564600Rows02688_02816
theorem screenB564600Block02560_02816 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02560 screenB564600Boundary02816 screenB564600Rows02560_02816 :=
  screenB564600Block02560_02688.append screenB564600Block02688_02816

def screenB564600Rows02816_02880 : List CellEndpoint := screenB564600Rows02816_02848++screenB564600Rows02848_02880
theorem screenB564600Block02816_02880 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02816 screenB564600Boundary02880 screenB564600Rows02816_02880 :=
  screenB564600Block02816_02848.append screenB564600Block02848_02880

def screenB564600Rows02880_02944 : List CellEndpoint := screenB564600Rows02880_02912++screenB564600Rows02912_02944
theorem screenB564600Block02880_02944 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02880 screenB564600Boundary02944 screenB564600Rows02880_02944 :=
  screenB564600Block02880_02912.append screenB564600Block02912_02944

def screenB564600Rows02816_02944 : List CellEndpoint := screenB564600Rows02816_02880++screenB564600Rows02880_02944
theorem screenB564600Block02816_02944 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02816 screenB564600Boundary02944 screenB564600Rows02816_02944 :=
  screenB564600Block02816_02880.append screenB564600Block02880_02944

def screenB564600Rows02944_03008 : List CellEndpoint := screenB564600Rows02944_02976++screenB564600Rows02976_03008
theorem screenB564600Block02944_03008 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02944 screenB564600Boundary03008 screenB564600Rows02944_03008 :=
  screenB564600Block02944_02976.append screenB564600Block02976_03008

def screenB564600Rows03008_03072 : List CellEndpoint := screenB564600Rows03008_03040++screenB564600Rows03040_03072
theorem screenB564600Block03008_03072 : GridCertificateBlock screenB564600Parameters screenB564600Boundary03008 screenB564600Boundary03072 screenB564600Rows03008_03072 :=
  screenB564600Block03008_03040.append screenB564600Block03040_03072

def screenB564600Rows02944_03072 : List CellEndpoint := screenB564600Rows02944_03008++screenB564600Rows03008_03072
theorem screenB564600Block02944_03072 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02944 screenB564600Boundary03072 screenB564600Rows02944_03072 :=
  screenB564600Block02944_03008.append screenB564600Block03008_03072

def screenB564600Rows02816_03072 : List CellEndpoint := screenB564600Rows02816_02944++screenB564600Rows02944_03072
theorem screenB564600Block02816_03072 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02816 screenB564600Boundary03072 screenB564600Rows02816_03072 :=
  screenB564600Block02816_02944.append screenB564600Block02944_03072

def screenB564600Rows02560_03072 : List CellEndpoint := screenB564600Rows02560_02816++screenB564600Rows02816_03072
theorem screenB564600Block02560_03072 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02560 screenB564600Boundary03072 screenB564600Rows02560_03072 :=
  screenB564600Block02560_02816.append screenB564600Block02816_03072

def screenB564600Rows02048_03072 : List CellEndpoint := screenB564600Rows02048_02560++screenB564600Rows02560_03072
theorem screenB564600Block02048_03072 : GridCertificateBlock screenB564600Parameters screenB564600Boundary02048 screenB564600Boundary03072 screenB564600Rows02048_03072 :=
  screenB564600Block02048_02560.append screenB564600Block02560_03072

end V8.RealModel.ScreenGrid
