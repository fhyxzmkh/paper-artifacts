import V8Math.ScreenA175400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA175400Rows01024_01056 : List CellEndpoint := [
  ⟨4514399,4742364⟩,
  ⟨4513986,4741969⟩,
  ⟨4513573,4741574⟩,
  ⟨4513160,4741179⟩,
  ⟨4512748,4740785⟩,
  ⟨4512336,4740391⟩,
  ⟨4511924,4739997⟩,
  ⟨4511513,4739604⟩,
  ⟨4511102,4739211⟩,
  ⟨4510692,4738819⟩,
  ⟨4510282,4738426⟩,
  ⟨4509872,4738034⟩,
  ⟨4509463,4737643⟩,
  ⟨4509054,4737252⟩,
  ⟨4508645,4736861⟩,
  ⟨4508237,4736470⟩,
  ⟨4507829,4736080⟩,
  ⟨4507421,4735691⟩,
  ⟨4507014,4735301⟩,
  ⟨4506607,4734912⟩,
  ⟨4506201,4734523⟩,
  ⟨4505795,4734135⟩,
  ⟨4505389,4733747⟩,
  ⟨4504983,4733359⟩,
  ⟨4504578,4732972⟩,
  ⟨4504174,4732585⟩,
  ⟨4503769,4732198⟩,
  ⟨4503365,4731812⟩,
  ⟨4502961,4731426⟩,
  ⟨4502558,4731040⟩,
  ⟨4502155,4730655⟩,
  ⟨4501753,4730270⟩
]

theorem screenA175400Block01024_01056 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01024 screenA175400Boundary01056 screenA175400Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1024 screenA175400Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01056_01088 : List CellEndpoint := [
  ⟨4501350,4729885⟩,
  ⟨4500948,4729501⟩,
  ⟨4500547,4729117⟩,
  ⟨4500145,4728733⟩,
  ⟨4499745,4728350⟩,
  ⟨4499344,4727967⟩,
  ⟨4498944,4727584⟩,
  ⟨4498544,4727202⟩,
  ⟨4498144,4726820⟩,
  ⟨4497745,4726438⟩,
  ⟨4497346,4726057⟩,
  ⟨4496948,4725676⟩,
  ⟨4496550,4725295⟩,
  ⟨4496152,4724914⟩,
  ⟨4495755,4724534⟩,
  ⟨4495357,4724155⟩,
  ⟨4494961,4723775⟩,
  ⟨4494564,4723396⟩,
  ⟨4494168,4723018⟩,
  ⟨4493772,4722639⟩,
  ⟨4493377,4722261⟩,
  ⟨4492982,4721883⟩,
  ⟨4492587,4721506⟩,
  ⟨4492192,4721129⟩,
  ⟨4491798,4720752⟩,
  ⟨4491405,4720375⟩,
  ⟨4491011,4719999⟩,
  ⟨4490618,4719623⟩,
  ⟨4490225,4719248⟩,
  ⟨4489833,4718873⟩,
  ⟨4489441,4718498⟩,
  ⟨4489049,4718123⟩
]

theorem screenA175400Block01056_01088 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01056 screenA175400Boundary01088 screenA175400Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1056 screenA175400Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01088_01120 : List CellEndpoint := [
  ⟨4488657,4717749⟩,
  ⟨4488266,4717375⟩,
  ⟨4487875,4717002⟩,
  ⟨4487485,4716628⟩,
  ⟨4487095,4716255⟩,
  ⟨4486705,4715883⟩,
  ⟨4486315,4715510⟩,
  ⟨4485926,4715138⟩,
  ⟨4485537,4714766⟩,
  ⟨4485149,4714395⟩,
  ⟨4484761,4714024⟩,
  ⟨4484373,4713653⟩,
  ⟨4483985,4713283⟩,
  ⟨4483598,4712912⟩,
  ⟨4483211,4712543⟩,
  ⟨4482824,4712173⟩,
  ⟨4482438,4711804⟩,
  ⟨4482052,4711435⟩,
  ⟨4481667,4711066⟩,
  ⟨4481281,4710698⟩,
  ⟨4480896,4710330⟩,
  ⟨4480511,4709962⟩,
  ⟨4480127,4709595⟩,
  ⟨4479743,4709228⟩,
  ⟨4479359,4708861⟩,
  ⟨4478976,4708494⟩,
  ⟨4478593,4708128⟩,
  ⟨4478210,4707762⟩,
  ⟨4477827,4707397⟩,
  ⟨4477445,4707031⟩,
  ⟨4477063,4706666⟩,
  ⟨4476682,4706302⟩
]

theorem screenA175400Block01088_01120 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01088 screenA175400Boundary01120 screenA175400Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1088 screenA175400Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01120_01152 : List CellEndpoint := [
  ⟨4476301,4705937⟩,
  ⟨4475920,4705573⟩,
  ⟨4475539,4705209⟩,
  ⟨4475159,4704846⟩,
  ⟨4474779,4704483⟩,
  ⟨4474399,4704120⟩,
  ⟨4474020,4703757⟩,
  ⟨4473640,4703395⟩,
  ⟨4473262,4703033⟩,
  ⟨4472883,4702671⟩,
  ⟨4472505,4702310⟩,
  ⟨4472127,4701949⟩,
  ⟨4471750,4701588⟩,
  ⟨4471372,4701227⟩,
  ⟨4470995,4700867⟩,
  ⟨4470619,4700507⟩,
  ⟨4470242,4700147⟩,
  ⟨4469866,4699788⟩,
  ⟨4469491,4699429⟩,
  ⟨4469115,4699070⟩,
  ⟨4468740,4698712⟩,
  ⟨4468365,4698353⟩,
  ⟨4467991,4697995⟩,
  ⟨4467616,4697638⟩,
  ⟨4467242,4697280⟩,
  ⟨4466869,4696923⟩,
  ⟨4466495,4696567⟩,
  ⟨4466122,4696210⟩,
  ⟨4465749,4695854⟩,
  ⟨4465377,4695498⟩,
  ⟨4465005,4695142⟩,
  ⟨4464633,4694787⟩
]

theorem screenA175400Block01120_01152 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01120 screenA175400Boundary01152 screenA175400Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1120 screenA175400Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01152_01184 : List CellEndpoint := [
  ⟨4464261,4694432⟩,
  ⟨4463890,4694077⟩,
  ⟨4463519,4693723⟩,
  ⟨4463148,4693368⟩,
  ⟨4462778,4693014⟩,
  ⟨4462408,4692661⟩,
  ⟨4462038,4692307⟩,
  ⟨4461668,4691954⟩,
  ⟨4461299,4691602⟩,
  ⟨4460930,4691249⟩,
  ⟨4460562,4690897⟩,
  ⟨4460193,4690545⟩,
  ⟨4459825,4690193⟩,
  ⟨4459457,4689842⟩,
  ⟨4459090,4689490⟩,
  ⟨4458723,4689140⟩,
  ⟨4458356,4688789⟩,
  ⟨4457989,4688439⟩,
  ⟨4457623,4688089⟩,
  ⟨4457257,4687739⟩,
  ⟨4456891,4687389⟩,
  ⟨4456525,4687040⟩,
  ⟨4456160,4686691⟩,
  ⟨4455795,4686343⟩,
  ⟨4455430,4685994⟩,
  ⟨4455066,4685646⟩,
  ⟨4454702,4685298⟩,
  ⟨4454338,4684951⟩,
  ⟨4453975,4684603⟩,
  ⟨4453611,4684256⟩,
  ⟨4453248,4683909⟩,
  ⟨4452886,4683563⟩
]

theorem screenA175400Block01152_01184 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01152 screenA175400Boundary01184 screenA175400Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1152 screenA175400Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01184_01216 : List CellEndpoint := [
  ⟨4452523,4683217⟩,
  ⟨4452161,4682871⟩,
  ⟨4451799,4682525⟩,
  ⟨4451438,4682180⟩,
  ⟨4451076,4681834⟩,
  ⟨4450715,4681490⟩,
  ⟨4450354,4681145⟩,
  ⟨4449994,4680801⟩,
  ⟨4449634,4680456⟩,
  ⟨4449274,4680113⟩,
  ⟨4448914,4679769⟩,
  ⟨4448555,4679426⟩,
  ⟨4448196,4679083⟩,
  ⟨4447837,4678740⟩,
  ⟨4447478,4678397⟩,
  ⟨4447120,4678055⟩,
  ⟨4446762,4677713⟩,
  ⟨4446404,4677371⟩,
  ⟨4446047,4677030⟩,
  ⟨4445690,4676689⟩,
  ⟨4445333,4676348⟩,
  ⟨4444976,4676007⟩,
  ⟨4444620,4675667⟩,
  ⟨4444263,4675327⟩,
  ⟨4443908,4674987⟩,
  ⟨4443552,4674647⟩,
  ⟨4443197,4674308⟩,
  ⟨4442842,4673969⟩,
  ⟨4442487,4673630⟩,
  ⟨4442132,4673291⟩,
  ⟨4441778,4672953⟩,
  ⟨4441424,4672615⟩
]

theorem screenA175400Block01184_01216 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01184 screenA175400Boundary01216 screenA175400Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1184 screenA175400Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01216_01248 : List CellEndpoint := [
  ⟨4441070,4672277⟩,
  ⟨4440717,4671939⟩,
  ⟨4440364,4671602⟩,
  ⟨4440011,4671265⟩,
  ⟨4439658,4670928⟩,
  ⟨4439306,4670591⟩,
  ⟨4438954,4670255⟩,
  ⟨4438602,4669919⟩,
  ⟨4438250,4669583⟩,
  ⟨4437899,4669248⟩,
  ⟨4437548,4668912⟩,
  ⟨4437197,4668577⟩,
  ⟨4436846,4668242⟩,
  ⟨4436496,4667908⟩,
  ⟨4436146,4667573⟩,
  ⟨4435796,4667239⟩,
  ⟨4435447,4666906⟩,
  ⟨4435097,4666572⟩,
  ⟨4434748,4666239⟩,
  ⟨4434399,4665906⟩,
  ⟨4434051,4665573⟩,
  ⟨4433703,4665240⟩,
  ⟨4433355,4664908⟩,
  ⟨4433007,4664576⟩,
  ⟨4432660,4664244⟩,
  ⟨4432312,4663912⟩,
  ⟨4431965,4663581⟩,
  ⟨4431619,4663250⟩,
  ⟨4431272,4662919⟩,
  ⟨4430926,4662589⟩,
  ⟨4430580,4662258⟩,
  ⟨4430234,4661928⟩
]

theorem screenA175400Block01216_01248 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01216 screenA175400Boundary01248 screenA175400Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1216 screenA175400Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01248_01280 : List CellEndpoint := [
  ⟨4429889,4661598⟩,
  ⟨4429544,4661269⟩,
  ⟨4429199,4660939⟩,
  ⟨4428854,4660610⟩,
  ⟨4428509,4660281⟩,
  ⟨4428165,4659952⟩,
  ⟨4427821,4659624⟩,
  ⟨4427478,4659296⟩,
  ⟨4427134,4658968⟩,
  ⟨4426791,4658640⟩,
  ⟨4426448,4658313⟩,
  ⟨4426105,4657985⟩,
  ⟨4425763,4657658⟩,
  ⟨4425421,4657332⟩,
  ⟨4425079,4657005⟩,
  ⟨4424737,4656679⟩,
  ⟨4424395,4656353⟩,
  ⟨4424054,4656027⟩,
  ⟨4423713,4655701⟩,
  ⟨4423373,4655376⟩,
  ⟨4423032,4655051⟩,
  ⟨4422692,4654726⟩,
  ⟨4422352,4654402⟩,
  ⟨4422012,4654077⟩,
  ⟨4421673,4653753⟩,
  ⟨4421333,4653429⟩,
  ⟨4420994,4653105⟩,
  ⟨4420655,4652782⟩,
  ⟨4420317,4652459⟩,
  ⟨4419979,4652136⟩,
  ⟨4419640,4651813⟩,
  ⟨4419303,4651490⟩
]

theorem screenA175400Block01248_01280 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01248 screenA175400Boundary01280 screenA175400Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1248 screenA175400Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01280_01312 : List CellEndpoint := [
  ⟨4418965,4651168⟩,
  ⟨4418628,4650846⟩,
  ⟨4418291,4650524⟩,
  ⟨4417954,4650203⟩,
  ⟨4417617,4649881⟩,
  ⟨4417281,4649560⟩,
  ⟨4416945,4649239⟩,
  ⟨4416609,4648919⟩,
  ⟨4416273,4648598⟩,
  ⟨4415938,4648278⟩,
  ⟨4415602,4647958⟩,
  ⟨4415267,4647638⟩,
  ⟨4414933,4647319⟩,
  ⟨4414598,4646999⟩,
  ⟨4414264,4646680⟩,
  ⟨4413930,4646361⟩,
  ⟨4413596,4646043⟩,
  ⟨4413263,4645724⟩,
  ⟨4412929,4645406⟩,
  ⟨4412596,4645088⟩,
  ⟨4412263,4644770⟩,
  ⟨4411931,4644453⟩,
  ⟨4411598,4644135⟩,
  ⟨4411266,4643818⟩,
  ⟨4410934,4643502⟩,
  ⟨4410602,4643185⟩,
  ⟨4410271,4642869⟩,
  ⟨4409940,4642552⟩,
  ⟨4409609,4642236⟩,
  ⟨4409278,4641921⟩,
  ⟨4408947,4641605⟩,
  ⟨4408617,4641290⟩
]

theorem screenA175400Block01280_01312 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01280 screenA175400Boundary01312 screenA175400Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1280 screenA175400Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01312_01344 : List CellEndpoint := [
  ⟨4408287,4640975⟩,
  ⟨4407957,4640660⟩,
  ⟨4407628,4640345⟩,
  ⟨4407298,4640031⟩,
  ⟨4406969,4639717⟩,
  ⟨4406640,4639403⟩,
  ⟨4406311,4639089⟩,
  ⟨4405983,4638775⟩,
  ⟨4405655,4638462⟩,
  ⟨4405326,4638149⟩,
  ⟨4404999,4637836⟩,
  ⟨4404671,4637524⟩,
  ⟨4404344,4637211⟩,
  ⟨4404017,4636899⟩,
  ⟨4403690,4636587⟩,
  ⟨4403363,4636275⟩,
  ⟨4403036,4635963⟩,
  ⟨4402710,4635652⟩,
  ⟨4402384,4635341⟩,
  ⟨4402058,4635030⟩,
  ⟨4401733,4634719⟩,
  ⟨4401407,4634409⟩,
  ⟨4401082,4634098⟩,
  ⟨4400757,4633788⟩,
  ⟨4400433,4633479⟩,
  ⟨4400108,4633169⟩,
  ⟨4399784,4632859⟩,
  ⟨4399460,4632550⟩,
  ⟨4399136,4632241⟩,
  ⟨4398813,4631932⟩,
  ⟨4398489,4631624⟩,
  ⟨4398166,4631315⟩
]

theorem screenA175400Block01312_01344 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01312 screenA175400Boundary01344 screenA175400Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1312 screenA175400Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01344_01376 : List CellEndpoint := [
  ⟨4397843,4631007⟩,
  ⟨4397520,4630699⟩,
  ⟨4397198,4630391⟩,
  ⟨4396876,4630084⟩,
  ⟨4396554,4629777⟩,
  ⟨4396232,4629469⟩,
  ⟨4395910,4629163⟩,
  ⟨4395589,4628856⟩,
  ⟨4395268,4628549⟩,
  ⟨4394947,4628243⟩,
  ⟨4394626,4627937⟩,
  ⟨4394305,4627631⟩,
  ⟨4393985,4627325⟩,
  ⟨4393665,4627020⟩,
  ⟨4393345,4626715⟩,
  ⟨4393025,4626410⟩,
  ⟨4392706,4626105⟩,
  ⟨4392386,4625800⟩,
  ⟨4392067,4625496⟩,
  ⟨4391749,4625191⟩,
  ⟨4391430,4624887⟩,
  ⟨4391112,4624584⟩,
  ⟨4390793,4624280⟩,
  ⟨4390475,4623977⟩,
  ⟨4390158,4623673⟩,
  ⟨4389840,4623370⟩,
  ⟨4389523,4623068⟩,
  ⟨4389205,4622765⟩,
  ⟨4388889,4622463⟩,
  ⟨4388572,4622160⟩,
  ⟨4388255,4621858⟩,
  ⟨4387939,4621557⟩
]

theorem screenA175400Block01344_01376 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01344 screenA175400Boundary01376 screenA175400Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1344 screenA175400Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01376_01408 : List CellEndpoint := [
  ⟨4387623,4621255⟩,
  ⟨4387307,4620954⟩,
  ⟨4386991,4620652⟩,
  ⟨4386676,4620351⟩,
  ⟨4386361,4620051⟩,
  ⟨4386046,4619750⟩,
  ⟨4385731,4619450⟩,
  ⟨4385416,4619149⟩,
  ⟨4385102,4618849⟩,
  ⟨4384787,4618550⟩,
  ⟨4384473,4618250⟩,
  ⟨4384160,4617951⟩,
  ⟨4383846,4617651⟩,
  ⟨4383533,4617352⟩,
  ⟨4383219,4617054⟩,
  ⟨4382906,4616755⟩,
  ⟨4382594,4616457⟩,
  ⟨4382281,4616158⟩,
  ⟨4381969,4615860⟩,
  ⟨4381656,4615563⟩,
  ⟨4381344,4615265⟩,
  ⟨4381033,4614967⟩,
  ⟨4380721,4614670⟩,
  ⟨4380410,4614373⟩,
  ⟨4380098,4614076⟩,
  ⟨4379788,4613780⟩,
  ⟨4379477,4613483⟩,
  ⟨4379166,4613187⟩,
  ⟨4378856,4612891⟩,
  ⟨4378546,4612595⟩,
  ⟨4378236,4612299⟩,
  ⟨4377926,4612004⟩
]

theorem screenA175400Block01376_01408 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01376 screenA175400Boundary01408 screenA175400Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1376 screenA175400Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01408_01440 : List CellEndpoint := [
  ⟨4377616,4611709⟩,
  ⟨4377307,4611413⟩,
  ⟨4376998,4611119⟩,
  ⟨4376689,4610824⟩,
  ⟨4376380,4610529⟩,
  ⟨4376072,4610235⟩,
  ⟨4375763,4609941⟩,
  ⟨4375455,4609647⟩,
  ⟨4375147,4609353⟩,
  ⟨4374839,4609059⟩,
  ⟨4374532,4608766⟩,
  ⟨4374224,4608473⟩,
  ⟨4373917,4608180⟩,
  ⟨4373610,4607887⟩,
  ⟨4373303,4607594⟩,
  ⟨4372997,4607302⟩,
  ⟨4372690,4607010⟩,
  ⟨4372384,4606718⟩,
  ⟨4372078,4606426⟩,
  ⟨4371772,4606134⟩,
  ⟨4371467,4605843⟩,
  ⟨4371161,4605551⟩,
  ⟨4370856,4605260⟩,
  ⟨4370551,4604969⟩,
  ⟨4370246,4604678⟩,
  ⟨4369941,4604388⟩,
  ⟨4369637,4604097⟩,
  ⟨4369333,4603807⟩,
  ⟨4369029,4603517⟩,
  ⟨4368725,4603227⟩,
  ⟨4368421,4602938⟩,
  ⟨4368118,4602648⟩
]

theorem screenA175400Block01408_01440 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01408 screenA175400Boundary01440 screenA175400Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1408 screenA175400Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01440_01472 : List CellEndpoint := [
  ⟨4367814,4602359⟩,
  ⟨4367511,4602070⟩,
  ⟨4367208,4601781⟩,
  ⟨4366905,4601492⟩,
  ⟨4366603,4601204⟩,
  ⟨4366301,4600915⟩,
  ⟨4365998,4600627⟩,
  ⟨4365696,4600339⟩,
  ⟨4365395,4600051⟩,
  ⟨4365093,4599764⟩,
  ⟨4364792,4599476⟩,
  ⟨4364490,4599189⟩,
  ⟨4364189,4598902⟩,
  ⟨4363889,4598615⟩,
  ⟨4363588,4598328⟩,
  ⟨4363287,4598042⟩,
  ⟨4362987,4597755⟩,
  ⟨4362687,4597469⟩,
  ⟨4362387,4597183⟩,
  ⟨4362087,4596897⟩,
  ⟨4361788,4596612⟩,
  ⟨4361489,4596326⟩,
  ⟨4361189,4596041⟩,
  ⟨4360890,4595756⟩,
  ⟨4360592,4595471⟩,
  ⟨4360293,4595186⟩,
  ⟨4359995,4594902⟩,
  ⟨4359696,4594617⟩,
  ⟨4359398,4594333⟩,
  ⟨4359100,4594049⟩,
  ⟨4358803,4593765⟩,
  ⟨4358505,4593482⟩
]

theorem screenA175400Block01440_01472 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01440 screenA175400Boundary01472 screenA175400Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1440 screenA175400Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01472_01504 : List CellEndpoint := [
  ⟨4358208,4593198⟩,
  ⟨4357911,4592915⟩,
  ⟨4357614,4592632⟩,
  ⟨4357317,4592349⟩,
  ⟨4357020,4592066⟩,
  ⟨4356724,4591783⟩,
  ⟨4356428,4591501⟩,
  ⟨4356132,4591218⟩,
  ⟨4355836,4590936⟩,
  ⟨4355540,4590654⟩,
  ⟨4355245,4590373⟩,
  ⟨4354949,4590091⟩,
  ⟨4354654,4589810⟩,
  ⟨4354359,4589528⟩,
  ⟨4354065,4589247⟩,
  ⟨4353770,4588966⟩,
  ⟨4353476,4588686⟩,
  ⟨4353181,4588405⟩,
  ⟨4352887,4588125⟩,
  ⟨4352593,4587845⟩,
  ⟨4352300,4587565⟩,
  ⟨4352006,4587285⟩,
  ⟨4351713,4587005⟩,
  ⟨4351420,4586726⟩,
  ⟨4351127,4586446⟩,
  ⟨4350834,4586167⟩,
  ⟨4350541,4585888⟩,
  ⟨4350249,4585609⟩,
  ⟨4349957,4585331⟩,
  ⟨4349665,4585052⟩,
  ⟨4349373,4584774⟩,
  ⟨4349081,4584496⟩
]

theorem screenA175400Block01472_01504 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01472 screenA175400Boundary01504 screenA175400Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1472 screenA175400Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01504_01536 : List CellEndpoint := [
  ⟨4348789,4584218⟩,
  ⟨4348498,4583940⟩,
  ⟨4348207,4583662⟩,
  ⟨4347916,4583385⟩,
  ⟨4347625,4583108⟩,
  ⟨4347334,4582830⟩,
  ⟨4347044,4582553⟩,
  ⟨4346753,4582277⟩,
  ⟨4346463,4582000⟩,
  ⟨4346173,4581724⟩,
  ⟨4345883,4581447⟩,
  ⟨4345594,4581171⟩,
  ⟨4345304,4580895⟩,
  ⟨4345015,4580619⟩,
  ⟨4344726,4580344⟩,
  ⟨4344437,4580068⟩,
  ⟨4344148,4579793⟩,
  ⟨4343859,4579518⟩,
  ⟨4343571,4579243⟩,
  ⟨4343283,4578968⟩,
  ⟨4342995,4578693⟩,
  ⟨4342707,4578419⟩,
  ⟨4342419,4578145⟩,
  ⟨4342131,4577871⟩,
  ⟨4341844,4577597⟩,
  ⟨4341557,4577323⟩,
  ⟨4341270,4577049⟩,
  ⟨4340983,4576776⟩,
  ⟨4340696,4576502⟩,
  ⟨4340409,4576229⟩,
  ⟨4340123,4575956⟩,
  ⟨4339837,4575683⟩
]

theorem screenA175400Block01504_01536 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01504 screenA175400Boundary01536 screenA175400Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 134000 100 92 1900000 1504 screenA175400Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA175400Rows01024_01088 : List CellEndpoint := screenA175400Rows01024_01056++screenA175400Rows01056_01088
theorem screenA175400Block01024_01088 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01024 screenA175400Boundary01088 screenA175400Rows01024_01088 :=
  screenA175400Block01024_01056.append screenA175400Block01056_01088

def screenA175400Rows01088_01152 : List CellEndpoint := screenA175400Rows01088_01120++screenA175400Rows01120_01152
theorem screenA175400Block01088_01152 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01088 screenA175400Boundary01152 screenA175400Rows01088_01152 :=
  screenA175400Block01088_01120.append screenA175400Block01120_01152

def screenA175400Rows01024_01152 : List CellEndpoint := screenA175400Rows01024_01088++screenA175400Rows01088_01152
theorem screenA175400Block01024_01152 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01024 screenA175400Boundary01152 screenA175400Rows01024_01152 :=
  screenA175400Block01024_01088.append screenA175400Block01088_01152

def screenA175400Rows01152_01216 : List CellEndpoint := screenA175400Rows01152_01184++screenA175400Rows01184_01216
theorem screenA175400Block01152_01216 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01152 screenA175400Boundary01216 screenA175400Rows01152_01216 :=
  screenA175400Block01152_01184.append screenA175400Block01184_01216

def screenA175400Rows01216_01280 : List CellEndpoint := screenA175400Rows01216_01248++screenA175400Rows01248_01280
theorem screenA175400Block01216_01280 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01216 screenA175400Boundary01280 screenA175400Rows01216_01280 :=
  screenA175400Block01216_01248.append screenA175400Block01248_01280

def screenA175400Rows01152_01280 : List CellEndpoint := screenA175400Rows01152_01216++screenA175400Rows01216_01280
theorem screenA175400Block01152_01280 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01152 screenA175400Boundary01280 screenA175400Rows01152_01280 :=
  screenA175400Block01152_01216.append screenA175400Block01216_01280

def screenA175400Rows01024_01280 : List CellEndpoint := screenA175400Rows01024_01152++screenA175400Rows01152_01280
theorem screenA175400Block01024_01280 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01024 screenA175400Boundary01280 screenA175400Rows01024_01280 :=
  screenA175400Block01024_01152.append screenA175400Block01152_01280

def screenA175400Rows01280_01344 : List CellEndpoint := screenA175400Rows01280_01312++screenA175400Rows01312_01344
theorem screenA175400Block01280_01344 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01280 screenA175400Boundary01344 screenA175400Rows01280_01344 :=
  screenA175400Block01280_01312.append screenA175400Block01312_01344

def screenA175400Rows01344_01408 : List CellEndpoint := screenA175400Rows01344_01376++screenA175400Rows01376_01408
theorem screenA175400Block01344_01408 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01344 screenA175400Boundary01408 screenA175400Rows01344_01408 :=
  screenA175400Block01344_01376.append screenA175400Block01376_01408

def screenA175400Rows01280_01408 : List CellEndpoint := screenA175400Rows01280_01344++screenA175400Rows01344_01408
theorem screenA175400Block01280_01408 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01280 screenA175400Boundary01408 screenA175400Rows01280_01408 :=
  screenA175400Block01280_01344.append screenA175400Block01344_01408

def screenA175400Rows01408_01472 : List CellEndpoint := screenA175400Rows01408_01440++screenA175400Rows01440_01472
theorem screenA175400Block01408_01472 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01408 screenA175400Boundary01472 screenA175400Rows01408_01472 :=
  screenA175400Block01408_01440.append screenA175400Block01440_01472

def screenA175400Rows01472_01536 : List CellEndpoint := screenA175400Rows01472_01504++screenA175400Rows01504_01536
theorem screenA175400Block01472_01536 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01472 screenA175400Boundary01536 screenA175400Rows01472_01536 :=
  screenA175400Block01472_01504.append screenA175400Block01504_01536

def screenA175400Rows01408_01536 : List CellEndpoint := screenA175400Rows01408_01472++screenA175400Rows01472_01536
theorem screenA175400Block01408_01536 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01408 screenA175400Boundary01536 screenA175400Rows01408_01536 :=
  screenA175400Block01408_01472.append screenA175400Block01472_01536

def screenA175400Rows01280_01536 : List CellEndpoint := screenA175400Rows01280_01408++screenA175400Rows01408_01536
theorem screenA175400Block01280_01536 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01280 screenA175400Boundary01536 screenA175400Rows01280_01536 :=
  screenA175400Block01280_01408.append screenA175400Block01408_01536

def screenA175400Rows01024_01536 : List CellEndpoint := screenA175400Rows01024_01280++screenA175400Rows01280_01536
theorem screenA175400Block01024_01536 : GridCertificateBlock screenA175400Parameters screenA175400Boundary01024 screenA175400Boundary01536 screenA175400Rows01024_01536 :=
  screenA175400Block01024_01280.append screenA175400Block01280_01536

end V8.RealModel.ScreenGrid
