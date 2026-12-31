import V8Math.ScreenA142000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA142000Rows01024_01056 : List CellEndpoint := [
  ⟨4466475,4696589⟩,
  ⟨4466057,4696190⟩,
  ⟨4465640,4695792⟩,
  ⟨4465223,4695394⟩,
  ⟨4464807,4694996⟩,
  ⟨4464391,4694598⟩,
  ⟨4463976,4694201⟩,
  ⟨4463560,4693804⟩,
  ⟨4463145,4693408⟩,
  ⟨4462731,4693012⟩,
  ⟨4462317,4692616⟩,
  ⟨4461903,4692220⟩,
  ⟨4461490,4691825⟩,
  ⟨4461077,4691431⟩,
  ⟨4460664,4691036⟩,
  ⟨4460252,4690642⟩,
  ⟨4459840,4690249⟩,
  ⟨4459428,4689855⟩,
  ⟨4459017,4689462⟩,
  ⟨4458606,4689070⟩,
  ⟨4458195,4688678⟩,
  ⟨4457785,4688286⟩,
  ⟨4457375,4687894⟩,
  ⟨4456966,4687503⟩,
  ⟨4456557,4687112⟩,
  ⟨4456148,4686721⟩,
  ⟨4455740,4686331⟩,
  ⟨4455332,4685941⟩,
  ⟨4454924,4685552⟩,
  ⟨4454517,4685163⟩,
  ⟨4454110,4684774⟩,
  ⟨4453703,4684385⟩
]

theorem screenA142000Block01024_01056 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01024 screenA142000Boundary01056 screenA142000Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1024 screenA142000Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01056_01088 : List CellEndpoint := [
  ⟨4453297,4683997⟩,
  ⟨4452891,4683609⟩,
  ⟨4452485,4683222⟩,
  ⟨4452080,4682835⟩,
  ⟨4451675,4682448⟩,
  ⟨4451271,4682061⟩,
  ⟨4450867,4681675⟩,
  ⟨4450463,4681290⟩,
  ⟨4450059,4680904⟩,
  ⟨4449656,4680519⟩,
  ⟨4449253,4680134⟩,
  ⟨4448851,4679750⟩,
  ⟨4448449,4679365⟩,
  ⟨4448047,4678982⟩,
  ⟨4447646,4678598⟩,
  ⟨4447245,4678215⟩,
  ⟨4446844,4677832⟩,
  ⟨4446444,4677450⟩,
  ⟨4446043,4677068⟩,
  ⟨4445644,4676686⟩,
  ⟨4445244,4676304⟩,
  ⟨4444845,4675923⟩,
  ⟨4444447,4675542⟩,
  ⟨4444048,4675162⟩,
  ⟨4443650,4674781⟩,
  ⟨4443253,4674401⟩,
  ⟨4442855,4674022⟩,
  ⟨4442458,4673643⟩,
  ⟨4442061,4673264⟩,
  ⟨4441665,4672885⟩,
  ⟨4441269,4672507⟩,
  ⟨4440873,4672129⟩
]

theorem screenA142000Block01056_01088 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01056 screenA142000Boundary01088 screenA142000Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1056 screenA142000Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01088_01120 : List CellEndpoint := [
  ⟨4440478,4671751⟩,
  ⟨4440083,4671374⟩,
  ⟨4439688,4670997⟩,
  ⟨4439294,4670620⟩,
  ⟨4438900,4670244⟩,
  ⟨4438506,4669868⟩,
  ⟨4438113,4669492⟩,
  ⟨4437720,4669116⟩,
  ⟨4437327,4668741⟩,
  ⟨4436935,4668367⟩,
  ⟨4436542,4667992⟩,
  ⟨4436151,4667618⟩,
  ⟨4435759,4667244⟩,
  ⟨4435368,4666870⟩,
  ⟨4434977,4666497⟩,
  ⟨4434587,4666124⟩,
  ⟨4434197,4665752⟩,
  ⟨4433807,4665379⟩,
  ⟨4433417,4665007⟩,
  ⟨4433028,4664636⟩,
  ⟨4432639,4664264⟩,
  ⟨4432251,4663893⟩,
  ⟨4431863,4663522⟩,
  ⟨4431475,4663152⟩,
  ⟨4431087,4662782⟩,
  ⟨4430700,4662412⟩,
  ⟨4430313,4662042⟩,
  ⟨4429926,4661673⟩,
  ⟨4429540,4661304⟩,
  ⟨4429154,4660936⟩,
  ⟨4428768,4660567⟩,
  ⟨4428383,4660199⟩
]

theorem screenA142000Block01088_01120 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01088 screenA142000Boundary01120 screenA142000Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1088 screenA142000Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01120_01152 : List CellEndpoint := [
  ⟨4427998,4659832⟩,
  ⟨4427613,4659464⟩,
  ⟨4427229,4659097⟩,
  ⟨4426844,4658730⟩,
  ⟨4426461,4658364⟩,
  ⟨4426077,4657997⟩,
  ⟨4425694,4657632⟩,
  ⟨4425311,4657266⟩,
  ⟨4424928,4656901⟩,
  ⟨4424546,4656536⟩,
  ⟨4424164,4656171⟩,
  ⟨4423783,4655806⟩,
  ⟨4423401,4655442⟩,
  ⟨4423020,4655078⟩,
  ⟨4422639,4654715⟩,
  ⟨4422259,4654352⟩,
  ⟨4421879,4653989⟩,
  ⟨4421499,4653626⟩,
  ⟨4421120,4653264⟩,
  ⟨4420740,4652901⟩,
  ⟨4420361,4652540⟩,
  ⟨4419983,4652178⟩,
  ⟨4419604,4651817⟩,
  ⟨4419226,4651456⟩,
  ⟨4418849,4651095⟩,
  ⟨4418471,4650735⟩,
  ⟨4418094,4650375⟩,
  ⟨4417717,4650015⟩,
  ⟨4417341,4649656⟩,
  ⟨4416965,4649297⟩,
  ⟨4416589,4648938⟩,
  ⟨4416213,4648579⟩
]

theorem screenA142000Block01120_01152 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01120 screenA142000Boundary01152 screenA142000Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1120 screenA142000Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01152_01184 : List CellEndpoint := [
  ⟨4415838,4648221⟩,
  ⟨4415463,4647863⟩,
  ⟨4415088,4647505⟩,
  ⟨4414714,4647147⟩,
  ⟨4414340,4646790⟩,
  ⟨4413966,4646433⟩,
  ⟨4413592,4646077⟩,
  ⟨4413219,4645720⟩,
  ⟨4412846,4645364⟩,
  ⟨4412473,4645009⟩,
  ⟨4412101,4644653⟩,
  ⟨4411729,4644298⟩,
  ⟨4411357,4643943⟩,
  ⟨4410985,4643588⟩,
  ⟨4410614,4643234⟩,
  ⟨4410243,4642880⟩,
  ⟨4409873,4642526⟩,
  ⟨4409502,4642172⟩,
  ⟨4409132,4641819⟩,
  ⟨4408762,4641466⟩,
  ⟨4408393,4641113⟩,
  ⟨4408024,4640761⟩,
  ⟨4407655,4640409⟩,
  ⟨4407286,4640057⟩,
  ⟨4406918,4639705⟩,
  ⟨4406550,4639354⟩,
  ⟨4406182,4639003⟩,
  ⟨4405815,4638652⟩,
  ⟨4405447,4638302⟩,
  ⟨4405080,4637951⟩,
  ⟨4404714,4637601⟩,
  ⟨4404347,4637252⟩
]

theorem screenA142000Block01152_01184 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01152 screenA142000Boundary01184 screenA142000Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1152 screenA142000Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01184_01216 : List CellEndpoint := [
  ⟨4403981,4636902⟩,
  ⟨4403615,4636553⟩,
  ⟨4403250,4636204⟩,
  ⟨4402885,4635856⟩,
  ⟨4402520,4635507⟩,
  ⟨4402155,4635159⟩,
  ⟨4401791,4634811⟩,
  ⟨4401427,4634464⟩,
  ⟨4401063,4634117⟩,
  ⟨4400699,4633770⟩,
  ⟨4400336,4633423⟩,
  ⟨4399973,4633076⟩,
  ⟨4399610,4632730⟩,
  ⟨4399248,4632384⟩,
  ⟨4398885,4632039⟩,
  ⟨4398523,4631693⟩,
  ⟨4398162,4631348⟩,
  ⟨4397800,4631003⟩,
  ⟨4397439,4630659⟩,
  ⟨4397079,4630314⟩,
  ⟨4396718,4629970⟩,
  ⟨4396358,4629626⟩,
  ⟨4395998,4629283⟩,
  ⟨4395638,4628939⟩,
  ⟨4395279,4628596⟩,
  ⟨4394919,4628253⟩,
  ⟨4394560,4627911⟩,
  ⟨4394202,4627569⟩,
  ⟨4393843,4627227⟩,
  ⟨4393485,4626885⟩,
  ⟨4393127,4626543⟩,
  ⟨4392770,4626202⟩
]

theorem screenA142000Block01184_01216 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01184 screenA142000Boundary01216 screenA142000Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1184 screenA142000Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01216_01248 : List CellEndpoint := [
  ⟨4392412,4625861⟩,
  ⟨4392055,4625520⟩,
  ⟨4391699,4625180⟩,
  ⟨4391342,4624840⟩,
  ⟨4390986,4624500⟩,
  ⟨4390630,4624160⟩,
  ⟨4390274,4623821⟩,
  ⟨4389919,4623482⟩,
  ⟨4389564,4623143⟩,
  ⟨4389209,4622804⟩,
  ⟨4388854,4622466⟩,
  ⟨4388500,4622127⟩,
  ⟨4388145,4621789⟩,
  ⟨4387792,4621452⟩,
  ⟨4387438,4621114⟩,
  ⟨4387085,4620777⟩,
  ⟨4386731,4620440⟩,
  ⟨4386379,4620104⟩,
  ⟨4386026,4619767⟩,
  ⟨4385674,4619431⟩,
  ⟨4385322,4619095⟩,
  ⟨4384970,4618759⟩,
  ⟨4384618,4618424⟩,
  ⟨4384267,4618089⟩,
  ⟨4383916,4617754⟩,
  ⟨4383565,4617419⟩,
  ⟨4383215,4617085⟩,
  ⟨4382865,4616751⟩,
  ⟨4382515,4616417⟩,
  ⟨4382165,4616083⟩,
  ⟨4381815,4615750⟩,
  ⟨4381466,4615416⟩
]

theorem screenA142000Block01216_01248 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01216 screenA142000Boundary01248 screenA142000Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1216 screenA142000Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01248_01280 : List CellEndpoint := [
  ⟨4381117,4615083⟩,
  ⟨4380768,4614751⟩,
  ⟨4380420,4614418⟩,
  ⟨4380072,4614086⟩,
  ⟨4379724,4613754⟩,
  ⟨4379376,4613422⟩,
  ⟨4379029,4613091⟩,
  ⟨4378681,4612760⟩,
  ⟨4378334,4612429⟩,
  ⟨4377988,4612098⟩,
  ⟨4377641,4611767⟩,
  ⟨4377295,4611437⟩,
  ⟨4376949,4611107⟩,
  ⟨4376603,4610777⟩,
  ⟨4376258,4610448⟩,
  ⟨4375913,4610118⟩,
  ⟨4375568,4609789⟩,
  ⟨4375223,4609460⟩,
  ⟨4374879,4609132⟩,
  ⟨4374534,4608804⟩,
  ⟨4374190,4608475⟩,
  ⟨4373847,4608147⟩,
  ⟨4373503,4607820⟩,
  ⟨4373160,4607492⟩,
  ⟨4372817,4607165⟩,
  ⟨4372474,4606838⟩,
  ⟨4372132,4606512⟩,
  ⟨4371789,4606185⟩,
  ⟨4371447,4605859⟩,
  ⟨4371106,4605533⟩,
  ⟨4370764,4605207⟩,
  ⟨4370423,4604882⟩
]

theorem screenA142000Block01248_01280 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01248 screenA142000Boundary01280 screenA142000Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1248 screenA142000Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01280_01312 : List CellEndpoint := [
  ⟨4370082,4604556⟩,
  ⟨4369741,4604231⟩,
  ⟨4369400,4603906⟩,
  ⟨4369060,4603582⟩,
  ⟨4368720,4603257⟩,
  ⟨4368380,4602933⟩,
  ⟨4368041,4602609⟩,
  ⟨4367701,4602286⟩,
  ⟨4367362,4601962⟩,
  ⟨4367023,4601639⟩,
  ⟨4366685,4601316⟩,
  ⟨4366346,4600993⟩,
  ⟨4366008,4600671⟩,
  ⟨4365670,4600348⟩,
  ⟨4365332,4600026⟩,
  ⟨4364995,4599704⟩,
  ⟨4364658,4599383⟩,
  ⟨4364321,4599061⟩,
  ⟨4363984,4598740⟩,
  ⟨4363647,4598419⟩,
  ⟨4363311,4598099⟩,
  ⟨4362975,4597778⟩,
  ⟨4362639,4597458⟩,
  ⟨4362304,4597138⟩,
  ⟨4361968,4596818⟩,
  ⟨4361633,4596498⟩,
  ⟨4361298,4596179⟩,
  ⟨4360964,4595860⟩,
  ⟨4360629,4595541⟩,
  ⟨4360295,4595222⟩,
  ⟨4359961,4594904⟩,
  ⟨4359628,4594586⟩
]

theorem screenA142000Block01280_01312 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01280 screenA142000Boundary01312 screenA142000Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1280 screenA142000Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01312_01344 : List CellEndpoint := [
  ⟨4359294,4594268⟩,
  ⟨4358961,4593950⟩,
  ⟨4358628,4593632⟩,
  ⟨4358295,4593315⟩,
  ⟨4357962,4592998⟩,
  ⟨4357630,4592681⟩,
  ⟨4357298,4592364⟩,
  ⟨4356966,4592048⟩,
  ⟨4356634,4591731⟩,
  ⟨4356303,4591415⟩,
  ⟨4355972,4591099⟩,
  ⟨4355641,4590784⟩,
  ⟨4355310,4590468⟩,
  ⟨4354980,4590153⟩,
  ⟨4354649,4589838⟩,
  ⟨4354319,4589524⟩,
  ⟨4353989,4589209⟩,
  ⟨4353660,4588895⟩,
  ⟨4353330,4588581⟩,
  ⟨4353001,4588267⟩,
  ⟨4352672,4587953⟩,
  ⟨4352344,4587640⟩,
  ⟨4352015,4587327⟩,
  ⟨4351687,4587014⟩,
  ⟨4351359,4586701⟩,
  ⟨4351031,4586388⟩,
  ⟨4350703,4586076⟩,
  ⟨4350376,4585764⟩,
  ⟨4350049,4585452⟩,
  ⟨4349722,4585140⟩,
  ⟨4349395,4584829⟩,
  ⟨4349069,4584517⟩
]

theorem screenA142000Block01312_01344 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01312 screenA142000Boundary01344 screenA142000Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1312 screenA142000Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01344_01376 : List CellEndpoint := [
  ⟨4348743,4584206⟩,
  ⟨4348416,4583895⟩,
  ⟨4348091,4583585⟩,
  ⟨4347765,4583274⟩,
  ⟨4347440,4582964⟩,
  ⟨4347114,4582654⟩,
  ⟨4346790,4582344⟩,
  ⟨4346465,4582035⟩,
  ⟨4346140,4581725⟩,
  ⟨4345816,4581416⟩,
  ⟨4345492,4581107⟩,
  ⟨4345168,4580798⟩,
  ⟨4344844,4580490⟩,
  ⟨4344521,4580181⟩,
  ⟨4344198,4579873⟩,
  ⟨4343875,4579565⟩,
  ⟨4343552,4579258⟩,
  ⟨4343229,4578950⟩,
  ⟨4342907,4578643⟩,
  ⟨4342585,4578336⟩,
  ⟨4342263,4578029⟩,
  ⟨4341941,4577722⟩,
  ⟨4341620,4577416⟩,
  ⟨4341298,4577109⟩,
  ⟨4340977,4576803⟩,
  ⟨4340657,4576497⟩,
  ⟨4340336,4576192⟩,
  ⟨4340015,4575886⟩,
  ⟨4339695,4575581⟩,
  ⟨4339375,4575276⟩,
  ⟨4339055,4574971⟩,
  ⟨4338736,4574666⟩
]

theorem screenA142000Block01344_01376 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01344 screenA142000Boundary01376 screenA142000Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1344 screenA142000Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01376_01408 : List CellEndpoint := [
  ⟨4338416,4574362⟩,
  ⟨4338097,4574058⟩,
  ⟨4337778,4573754⟩,
  ⟨4337460,4573450⟩,
  ⟨4337141,4573146⟩,
  ⟨4336823,4572843⟩,
  ⟨4336505,4572540⟩,
  ⟨4336187,4572237⟩,
  ⟨4335869,4571934⟩,
  ⟨4335551,4571631⟩,
  ⟨4335234,4571329⟩,
  ⟨4334917,4571026⟩,
  ⟨4334600,4570724⟩,
  ⟨4334284,4570423⟩,
  ⟨4333967,4570121⟩,
  ⟨4333651,4569819⟩,
  ⟨4333335,4569518⟩,
  ⟨4333019,4569217⟩,
  ⟨4332703,4568916⟩,
  ⟨4332388,4568616⟩,
  ⟨4332073,4568315⟩,
  ⟨4331758,4568015⟩,
  ⟨4331443,4567715⟩,
  ⟨4331128,4567415⟩,
  ⟨4330814,4567115⟩,
  ⟨4330500,4566816⟩,
  ⟨4330186,4566517⟩,
  ⟨4329872,4566218⟩,
  ⟨4329558,4565919⟩,
  ⟨4329245,4565620⟩,
  ⟨4328932,4565322⟩,
  ⟨4328619,4565023⟩
]

theorem screenA142000Block01376_01408 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01376 screenA142000Boundary01408 screenA142000Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1376 screenA142000Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01408_01440 : List CellEndpoint := [
  ⟨4328306,4564725⟩,
  ⟨4327993,4564427⟩,
  ⟨4327681,4564130⟩,
  ⟨4327369,4563832⟩,
  ⟨4327057,4563535⟩,
  ⟨4326745,4563238⟩,
  ⟨4326433,4562941⟩,
  ⟨4326122,4562644⟩,
  ⟨4325811,4562347⟩,
  ⟨4325500,4562051⟩,
  ⟨4325189,4561755⟩,
  ⟨4324878,4561459⟩,
  ⟨4324568,4561163⟩,
  ⟨4324258,4560867⟩,
  ⟨4323948,4560572⟩,
  ⟨4323638,4560277⟩,
  ⟨4323328,4559982⟩,
  ⟨4323019,4559687⟩,
  ⟨4322710,4559392⟩,
  ⟨4322401,4559098⟩,
  ⟨4322092,4558804⟩,
  ⟨4321783,4558509⟩,
  ⟨4321475,4558216⟩,
  ⟨4321167,4557922⟩,
  ⟨4320859,4557628⟩,
  ⟨4320551,4557335⟩,
  ⟨4320243,4557042⟩,
  ⟨4319936,4556749⟩,
  ⟨4319629,4556456⟩,
  ⟨4319321,4556163⟩,
  ⟨4319015,4555871⟩,
  ⟨4318708,4555579⟩
]

theorem screenA142000Block01408_01440 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01408 screenA142000Boundary01440 screenA142000Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1408 screenA142000Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01440_01472 : List CellEndpoint := [
  ⟨4318401,4555287⟩,
  ⟨4318095,4554995⟩,
  ⟨4317789,4554703⟩,
  ⟨4317483,4554412⟩,
  ⟨4317177,4554121⟩,
  ⟨4316872,4553829⟩,
  ⟨4316567,4553539⟩,
  ⟨4316261,4553248⟩,
  ⟨4315956,4552957⟩,
  ⟨4315652,4552667⟩,
  ⟨4315347,4552377⟩,
  ⟨4315043,4552087⟩,
  ⟨4314739,4551797⟩,
  ⟨4314435,4551507⟩,
  ⟨4314131,4551218⟩,
  ⟨4313827,4550928⟩,
  ⟨4313524,4550639⟩,
  ⟨4313221,4550350⟩,
  ⟨4312917,4550062⟩,
  ⟨4312615,4549773⟩,
  ⟨4312312,4549485⟩,
  ⟨4312009,4549197⟩,
  ⟨4311707,4548909⟩,
  ⟨4311405,4548621⟩,
  ⟨4311103,4548333⟩,
  ⟨4310801,4548046⟩,
  ⟨4310500,4547758⟩,
  ⟨4310198,4547471⟩,
  ⟨4309897,4547184⟩,
  ⟨4309596,4546898⟩,
  ⟨4309295,4546611⟩,
  ⟨4308995,4546325⟩
]

theorem screenA142000Block01440_01472 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01440 screenA142000Boundary01472 screenA142000Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1440 screenA142000Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01472_01504 : List CellEndpoint := [
  ⟨4308694,4546038⟩,
  ⟨4308394,4545752⟩,
  ⟨4308094,4545467⟩,
  ⟨4307794,4545181⟩,
  ⟨4307495,4544895⟩,
  ⟨4307195,4544610⟩,
  ⟨4306896,4544325⟩,
  ⟨4306597,4544040⟩,
  ⟨4306298,4543755⟩,
  ⟨4305999,4543470⟩,
  ⟨4305700,4543186⟩,
  ⟨4305402,4542902⟩,
  ⟨4305104,4542618⟩,
  ⟨4304805,4542334⟩,
  ⟨4304508,4542050⟩,
  ⟨4304210,4541766⟩,
  ⟨4303912,4541483⟩,
  ⟨4303615,4541200⟩,
  ⟨4303318,4540917⟩,
  ⟨4303021,4540634⟩,
  ⟨4302724,4540351⟩,
  ⟨4302428,4540069⟩,
  ⟨4302131,4539786⟩,
  ⟨4301835,4539504⟩,
  ⟨4301539,4539222⟩,
  ⟨4301243,4538940⟩,
  ⟨4300947,4538659⟩,
  ⟨4300652,4538377⟩,
  ⟨4300356,4538096⟩,
  ⟨4300061,4537815⟩,
  ⟨4299766,4537534⟩,
  ⟨4299471,4537253⟩
]

theorem screenA142000Block01472_01504 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01472 screenA142000Boundary01504 screenA142000Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1472 screenA142000Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01504_01536 : List CellEndpoint := [
  ⟨4299177,4536972⟩,
  ⟨4298882,4536692⟩,
  ⟨4298588,4536411⟩,
  ⟨4298294,4536131⟩,
  ⟨4298000,4535851⟩,
  ⟨4297706,4535572⟩,
  ⟨4297413,4535292⟩,
  ⟨4297119,4535012⟩,
  ⟨4296826,4534733⟩,
  ⟨4296533,4534454⟩,
  ⟨4296240,4534175⟩,
  ⟨4295947,4533896⟩,
  ⟨4295655,4533618⟩,
  ⟨4295362,4533339⟩,
  ⟨4295070,4533061⟩,
  ⟨4294778,4532783⟩,
  ⟨4294486,4532505⟩,
  ⟨4294195,4532227⟩,
  ⟨4293903,4531950⟩,
  ⟨4293612,4531672⟩,
  ⟨4293321,4531395⟩,
  ⟨4293030,4531118⟩,
  ⟨4292739,4530841⟩,
  ⟨4292448,4530564⟩,
  ⟨4292158,4530288⟩,
  ⟨4291868,4530011⟩,
  ⟨4291578,4529735⟩,
  ⟨4291288,4529459⟩,
  ⟨4290998,4529183⟩,
  ⟨4290708,4528907⟩,
  ⟨4290419,4528631⟩,
  ⟨4290130,4528356⟩
]

theorem screenA142000Block01504_01536 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01504 screenA142000Boundary01536 screenA142000Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 107000 100 92 1850000 1504 screenA142000Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA142000Rows01024_01088 : List CellEndpoint := screenA142000Rows01024_01056++screenA142000Rows01056_01088
theorem screenA142000Block01024_01088 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01024 screenA142000Boundary01088 screenA142000Rows01024_01088 :=
  screenA142000Block01024_01056.append screenA142000Block01056_01088

def screenA142000Rows01088_01152 : List CellEndpoint := screenA142000Rows01088_01120++screenA142000Rows01120_01152
theorem screenA142000Block01088_01152 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01088 screenA142000Boundary01152 screenA142000Rows01088_01152 :=
  screenA142000Block01088_01120.append screenA142000Block01120_01152

def screenA142000Rows01024_01152 : List CellEndpoint := screenA142000Rows01024_01088++screenA142000Rows01088_01152
theorem screenA142000Block01024_01152 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01024 screenA142000Boundary01152 screenA142000Rows01024_01152 :=
  screenA142000Block01024_01088.append screenA142000Block01088_01152

def screenA142000Rows01152_01216 : List CellEndpoint := screenA142000Rows01152_01184++screenA142000Rows01184_01216
theorem screenA142000Block01152_01216 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01152 screenA142000Boundary01216 screenA142000Rows01152_01216 :=
  screenA142000Block01152_01184.append screenA142000Block01184_01216

def screenA142000Rows01216_01280 : List CellEndpoint := screenA142000Rows01216_01248++screenA142000Rows01248_01280
theorem screenA142000Block01216_01280 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01216 screenA142000Boundary01280 screenA142000Rows01216_01280 :=
  screenA142000Block01216_01248.append screenA142000Block01248_01280

def screenA142000Rows01152_01280 : List CellEndpoint := screenA142000Rows01152_01216++screenA142000Rows01216_01280
theorem screenA142000Block01152_01280 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01152 screenA142000Boundary01280 screenA142000Rows01152_01280 :=
  screenA142000Block01152_01216.append screenA142000Block01216_01280

def screenA142000Rows01024_01280 : List CellEndpoint := screenA142000Rows01024_01152++screenA142000Rows01152_01280
theorem screenA142000Block01024_01280 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01024 screenA142000Boundary01280 screenA142000Rows01024_01280 :=
  screenA142000Block01024_01152.append screenA142000Block01152_01280

def screenA142000Rows01280_01344 : List CellEndpoint := screenA142000Rows01280_01312++screenA142000Rows01312_01344
theorem screenA142000Block01280_01344 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01280 screenA142000Boundary01344 screenA142000Rows01280_01344 :=
  screenA142000Block01280_01312.append screenA142000Block01312_01344

def screenA142000Rows01344_01408 : List CellEndpoint := screenA142000Rows01344_01376++screenA142000Rows01376_01408
theorem screenA142000Block01344_01408 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01344 screenA142000Boundary01408 screenA142000Rows01344_01408 :=
  screenA142000Block01344_01376.append screenA142000Block01376_01408

def screenA142000Rows01280_01408 : List CellEndpoint := screenA142000Rows01280_01344++screenA142000Rows01344_01408
theorem screenA142000Block01280_01408 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01280 screenA142000Boundary01408 screenA142000Rows01280_01408 :=
  screenA142000Block01280_01344.append screenA142000Block01344_01408

def screenA142000Rows01408_01472 : List CellEndpoint := screenA142000Rows01408_01440++screenA142000Rows01440_01472
theorem screenA142000Block01408_01472 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01408 screenA142000Boundary01472 screenA142000Rows01408_01472 :=
  screenA142000Block01408_01440.append screenA142000Block01440_01472

def screenA142000Rows01472_01536 : List CellEndpoint := screenA142000Rows01472_01504++screenA142000Rows01504_01536
theorem screenA142000Block01472_01536 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01472 screenA142000Boundary01536 screenA142000Rows01472_01536 :=
  screenA142000Block01472_01504.append screenA142000Block01504_01536

def screenA142000Rows01408_01536 : List CellEndpoint := screenA142000Rows01408_01472++screenA142000Rows01472_01536
theorem screenA142000Block01408_01536 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01408 screenA142000Boundary01536 screenA142000Rows01408_01536 :=
  screenA142000Block01408_01472.append screenA142000Block01472_01536

def screenA142000Rows01280_01536 : List CellEndpoint := screenA142000Rows01280_01408++screenA142000Rows01408_01536
theorem screenA142000Block01280_01536 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01280 screenA142000Boundary01536 screenA142000Rows01280_01536 :=
  screenA142000Block01280_01408.append screenA142000Block01408_01536

def screenA142000Rows01024_01536 : List CellEndpoint := screenA142000Rows01024_01280++screenA142000Rows01280_01536
theorem screenA142000Block01024_01536 : GridCertificateBlock screenA142000Parameters screenA142000Boundary01024 screenA142000Boundary01536 screenA142000Rows01024_01536 :=
  screenA142000Block01024_01280.append screenA142000Block01280_01536

end V8.RealModel.ScreenGrid
