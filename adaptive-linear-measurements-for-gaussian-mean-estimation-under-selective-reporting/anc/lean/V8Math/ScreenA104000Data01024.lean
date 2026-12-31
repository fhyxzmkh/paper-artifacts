import V8Math.ScreenA104000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA104000Rows01024_01056 : List CellEndpoint := [
  ⟨4395534,4628902⟩,
  ⟨4395111,4628498⟩,
  ⟨4394688,4628094⟩,
  ⟨4394265,4627690⟩,
  ⟨4393842,4627287⟩,
  ⟨4393420,4626884⟩,
  ⟨4392998,4626481⟩,
  ⟨4392577,4626079⟩,
  ⟨4392156,4625677⟩,
  ⟨4391735,4625276⟩,
  ⟨4391315,4624875⟩,
  ⟨4390895,4624474⟩,
  ⟨4390476,4624074⟩,
  ⟨4390056,4623674⟩,
  ⟨4389638,4623274⟩,
  ⟨4389219,4622875⟩,
  ⟨4388801,4622476⟩,
  ⟨4388383,4622077⟩,
  ⟨4387966,4621679⟩,
  ⟨4387549,4621281⟩,
  ⟨4387133,4620883⟩,
  ⟨4386716,4620486⟩,
  ⟨4386300,4620089⟩,
  ⟨4385885,4619693⟩,
  ⟨4385470,4619296⟩,
  ⟨4385055,4618901⟩,
  ⟨4384640,4618505⟩,
  ⟨4384226,4618110⟩,
  ⟨4383813,4617715⟩,
  ⟨4383399,4617321⟩,
  ⟨4382986,4616927⟩,
  ⟨4382574,4616533⟩
]

theorem screenA104000Block01024_01056 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01024 screenA104000Boundary01056 screenA104000Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1024 screenA104000Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01056_01088 : List CellEndpoint := [
  ⟨4382161,4616139⟩,
  ⟨4381749,4615746⟩,
  ⟨4381338,4615354⟩,
  ⟨4380927,4614961⟩,
  ⟨4380516,4614569⟩,
  ⟨4380105,4614177⟩,
  ⟨4379695,4613786⟩,
  ⟨4379285,4613395⟩,
  ⟨4378876,4613004⟩,
  ⟨4378466,4612614⟩,
  ⟨4378058,4612224⟩,
  ⟨4377649,4611834⟩,
  ⟨4377241,4611445⟩,
  ⟨4376833,4611056⟩,
  ⟨4376426,4610667⟩,
  ⟨4376019,4610279⟩,
  ⟨4375612,4609891⟩,
  ⟨4375206,4609503⟩,
  ⟨4374800,4609115⟩,
  ⟨4374394,4608728⟩,
  ⟨4373989,4608342⟩,
  ⟨4373584,4607955⟩,
  ⟨4373179,4607569⟩,
  ⟨4372775,4607184⟩,
  ⟨4372371,4606798⟩,
  ⟨4371967,4606413⟩,
  ⟨4371564,4606028⟩,
  ⟨4371161,4605644⟩,
  ⟨4370758,4605260⟩,
  ⟨4370356,4604876⟩,
  ⟨4369954,4604493⟩,
  ⟨4369552,4604109⟩
]

theorem screenA104000Block01056_01088 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01056 screenA104000Boundary01088 screenA104000Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1056 screenA104000Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01088_01120 : List CellEndpoint := [
  ⟨4369151,4603727⟩,
  ⟨4368750,4603344⟩,
  ⟨4368350,4602962⟩,
  ⟨4367949,4602580⟩,
  ⟨4367549,4602199⟩,
  ⟨4367150,4601818⟩,
  ⟨4366751,4601437⟩,
  ⟨4366352,4601056⟩,
  ⟨4365953,4600676⟩,
  ⟨4365555,4600296⟩,
  ⟨4365157,4599916⟩,
  ⟨4364759,4599537⟩,
  ⟨4364362,4599158⟩,
  ⟨4363965,4598779⟩,
  ⟨4363568,4598401⟩,
  ⟨4363172,4598023⟩,
  ⟨4362776,4597645⟩,
  ⟨4362380,4597268⟩,
  ⟨4361985,4596891⟩,
  ⟨4361590,4596514⟩,
  ⟨4361195,4596138⟩,
  ⟨4360801,4595761⟩,
  ⟨4360407,4595386⟩,
  ⟨4360013,4595010⟩,
  ⟨4359620,4594635⟩,
  ⟨4359227,4594260⟩,
  ⟨4358834,4593885⟩,
  ⟨4358441,4593511⟩,
  ⟨4358049,4593137⟩,
  ⟨4357657,4592763⟩,
  ⟨4357266,4592390⟩,
  ⟨4356875,4592017⟩
]

theorem screenA104000Block01088_01120 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01088 screenA104000Boundary01120 screenA104000Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1088 screenA104000Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01120_01152 : List CellEndpoint := [
  ⟨4356484,4591644⟩,
  ⟨4356093,4591272⟩,
  ⟨4355703,4590900⟩,
  ⟨4355313,4590528⟩,
  ⟨4354924,4590156⟩,
  ⟨4354534,4589785⟩,
  ⟨4354145,4589414⟩,
  ⟨4353757,4589043⟩,
  ⟨4353368,4588673⟩,
  ⟨4352980,4588303⟩,
  ⟨4352593,4587933⟩,
  ⟨4352205,4587564⟩,
  ⟨4351818,4587195⟩,
  ⟨4351431,4586826⟩,
  ⟨4351045,4586457⟩,
  ⟨4350659,4586089⟩,
  ⟨4350273,4585721⟩,
  ⟨4349887,4585353⟩,
  ⟨4349502,4584986⟩,
  ⟨4349117,4584619⟩,
  ⟨4348733,4584252⟩,
  ⟨4348348,4583886⟩,
  ⟨4347964,4583520⟩,
  ⟨4347580,4583154⟩,
  ⟨4347197,4582788⟩,
  ⟨4346814,4582423⟩,
  ⟨4346431,4582058⟩,
  ⟨4346049,4581693⟩,
  ⟨4345666,4581329⟩,
  ⟨4345285,4580965⟩,
  ⟨4344903,4580601⟩,
  ⟨4344522,4580237⟩
]

theorem screenA104000Block01120_01152 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01120 screenA104000Boundary01152 screenA104000Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1120 screenA104000Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01152_01184 : List CellEndpoint := [
  ⟨4344141,4579874⟩,
  ⟨4343760,4579511⟩,
  ⟨4343380,4579148⟩,
  ⟨4343000,4578786⟩,
  ⟨4342620,4578424⟩,
  ⟨4342240,4578062⟩,
  ⟨4341861,4577700⟩,
  ⟨4341482,4577339⟩,
  ⟨4341104,4576978⟩,
  ⟨4340725,4576618⟩,
  ⟨4340347,4576257⟩,
  ⟨4339969,4575897⟩,
  ⟨4339592,4575537⟩,
  ⟨4339215,4575178⟩,
  ⟨4338838,4574818⟩,
  ⟨4338462,4574459⟩,
  ⟨4338085,4574101⟩,
  ⟨4337709,4573742⟩,
  ⟨4337334,4573384⟩,
  ⟨4336958,4573026⟩,
  ⟨4336583,4572669⟩,
  ⟨4336208,4572311⟩,
  ⟨4335834,4571954⟩,
  ⟨4335460,4571598⟩,
  ⟨4335086,4571241⟩,
  ⟨4334712,4570885⟩,
  ⟨4334339,4570529⟩,
  ⟨4333966,4570173⟩,
  ⟨4333593,4569818⟩,
  ⟨4333220,4569463⟩,
  ⟨4332848,4569108⟩,
  ⟨4332476,4568754⟩
]

theorem screenA104000Block01152_01184 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01152 screenA104000Boundary01184 screenA104000Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1152 screenA104000Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01184_01216 : List CellEndpoint := [
  ⟨4332105,4568399⟩,
  ⟨4331733,4568045⟩,
  ⟨4331362,4567692⟩,
  ⟨4330991,4567338⟩,
  ⟨4330621,4566985⟩,
  ⟨4330251,4566632⟩,
  ⟨4329881,4566280⟩,
  ⟨4329511,4565927⟩,
  ⟨4329142,4565575⟩,
  ⟨4328773,4565223⟩,
  ⟨4328404,4564872⟩,
  ⟨4328035,4564521⟩,
  ⟨4327667,4564170⟩,
  ⟨4327299,4563819⟩,
  ⟨4326931,4563468⟩,
  ⟨4326564,4563118⟩,
  ⟨4326197,4562768⟩,
  ⟨4325830,4562419⟩,
  ⟨4325463,4562069⟩,
  ⟨4325097,4561720⟩,
  ⟨4324731,4561371⟩,
  ⟨4324365,4561023⟩,
  ⟨4324000,4560674⟩,
  ⟨4323635,4560326⟩,
  ⟨4323270,4559978⟩,
  ⟨4322905,4559631⟩,
  ⟨4322541,4559284⟩,
  ⟨4322176,4558937⟩,
  ⟨4321813,4558590⟩,
  ⟨4321449,4558243⟩,
  ⟨4321086,4557897⟩,
  ⟨4320723,4557551⟩
]

theorem screenA104000Block01184_01216 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01184 screenA104000Boundary01216 screenA104000Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1184 screenA104000Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01216_01248 : List CellEndpoint := [
  ⟨4320360,4557205⟩,
  ⟨4319997,4556860⟩,
  ⟨4319635,4556515⟩,
  ⟨4319273,4556170⟩,
  ⟨4318912,4555825⟩,
  ⟨4318550,4555481⟩,
  ⟨4318189,4555137⟩,
  ⟨4317828,4554793⟩,
  ⟨4317467,4554449⟩,
  ⟨4317107,4554106⟩,
  ⟨4316747,4553762⟩,
  ⟨4316387,4553420⟩,
  ⟨4316028,4553077⟩,
  ⟨4315668,4552735⟩,
  ⟨4315309,4552393⟩,
  ⟨4314951,4552051⟩,
  ⟨4314592,4551709⟩,
  ⟨4314234,4551368⟩,
  ⟨4313876,4551027⟩,
  ⟨4313518,4550686⟩,
  ⟨4313161,4550345⟩,
  ⟨4312804,4550005⟩,
  ⟨4312447,4549665⟩,
  ⟨4312090,4549325⟩,
  ⟨4311734,4548985⟩,
  ⟨4311378,4548646⟩,
  ⟨4311022,4548307⟩,
  ⟨4310666,4547968⟩,
  ⟨4310311,4547630⟩,
  ⟨4309956,4547291⟩,
  ⟨4309601,4546953⟩,
  ⟨4309246,4546615⟩
]

theorem screenA104000Block01216_01248 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01216 screenA104000Boundary01248 screenA104000Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1216 screenA104000Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01248_01280 : List CellEndpoint := [
  ⟨4308892,4546278⟩,
  ⟨4308538,4545940⟩,
  ⟨4308184,4545603⟩,
  ⟨4307830,4545266⟩,
  ⟨4307477,4544930⟩,
  ⟨4307124,4544593⟩,
  ⟨4306771,4544257⟩,
  ⟨4306419,4543921⟩,
  ⟨4306066,4543586⟩,
  ⟨4305714,4543250⟩,
  ⟨4305363,4542915⟩,
  ⟨4305011,4542580⟩,
  ⟨4304660,4542246⟩,
  ⟨4304309,4541911⟩,
  ⟨4303958,4541577⟩,
  ⟨4303608,4541243⟩,
  ⟨4303257,4540910⟩,
  ⟨4302907,4540576⟩,
  ⟨4302558,4540243⟩,
  ⟨4302208,4539910⟩,
  ⟨4301859,4539577⟩,
  ⟨4301510,4539245⟩,
  ⟨4301161,4538913⟩,
  ⟨4300812,4538581⟩,
  ⟨4300464,4538249⟩,
  ⟨4300116,4537917⟩,
  ⟨4299768,4537586⟩,
  ⟨4299421,4537255⟩,
  ⟨4299074,4536924⟩,
  ⟨4298727,4536594⟩,
  ⟨4298380,4536263⟩,
  ⟨4298033,4535933⟩
]

theorem screenA104000Block01248_01280 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01248 screenA104000Boundary01280 screenA104000Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1248 screenA104000Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01280_01312 : List CellEndpoint := [
  ⟨4297687,4535603⟩,
  ⟨4297341,4535274⟩,
  ⟨4296995,4534944⟩,
  ⟨4296650,4534615⟩,
  ⟨4296304,4534286⟩,
  ⟨4295959,4533958⟩,
  ⟨4295614,4533629⟩,
  ⟨4295270,4533301⟩,
  ⟨4294925,4532973⟩,
  ⟨4294581,4532645⟩,
  ⟨4294237,4532318⟩,
  ⟨4293894,4531990⟩,
  ⟨4293550,4531663⟩,
  ⟨4293207,4531336⟩,
  ⟨4292864,4531010⟩,
  ⟨4292522,4530684⟩,
  ⟨4292179,4530357⟩,
  ⟨4291837,4530031⟩,
  ⟨4291495,4529706⟩,
  ⟨4291154,4529380⟩,
  ⟨4290812,4529055⟩,
  ⟨4290471,4528730⟩,
  ⟨4290130,4528405⟩,
  ⟨4289789,4528081⟩,
  ⟨4289449,4527757⟩,
  ⟨4289108,4527433⟩,
  ⟨4288768,4527109⟩,
  ⟨4288428,4526785⟩,
  ⟨4288089,4526462⟩,
  ⟨4287750,4526138⟩,
  ⟨4287410,4525816⟩,
  ⟨4287072,4525493⟩
]

theorem screenA104000Block01280_01312 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01280 screenA104000Boundary01312 screenA104000Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1280 screenA104000Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01312_01344 : List CellEndpoint := [
  ⟨4286733,4525170⟩,
  ⟨4286395,4524848⟩,
  ⟨4286056,4524526⟩,
  ⟨4285718,4524204⟩,
  ⟨4285381,4523883⟩,
  ⟨4285043,4523561⟩,
  ⟨4284706,4523240⟩,
  ⟨4284369,4522919⟩,
  ⟨4284032,4522598⟩,
  ⟨4283696,4522278⟩,
  ⟨4283359,4521958⟩,
  ⟨4283023,4521638⟩,
  ⟨4282687,4521318⟩,
  ⟨4282352,4520998⟩,
  ⟨4282016,4520679⟩,
  ⟨4281681,4520360⟩,
  ⟨4281346,4520041⟩,
  ⟨4281012,4519722⟩,
  ⟨4280677,4519403⟩,
  ⟨4280343,4519085⟩,
  ⟨4280009,4518767⟩,
  ⟨4279675,4518449⟩,
  ⟨4279341,4518132⟩,
  ⟨4279008,4517814⟩,
  ⟨4278675,4517497⟩,
  ⟨4278342,4517180⟩,
  ⟨4278009,4516863⟩,
  ⟨4277677,4516547⟩,
  ⟨4277345,4516230⟩,
  ⟨4277013,4515914⟩,
  ⟨4276681,4515598⟩,
  ⟨4276349,4515283⟩
]

theorem screenA104000Block01312_01344 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01312 screenA104000Boundary01344 screenA104000Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1312 screenA104000Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01344_01376 : List CellEndpoint := [
  ⟨4276018,4514967⟩,
  ⟨4275687,4514652⟩,
  ⟨4275356,4514337⟩,
  ⟨4275025,4514022⟩,
  ⟨4274695,4513708⟩,
  ⟨4274365,4513393⟩,
  ⟨4274035,4513079⟩,
  ⟨4273705,4512765⟩,
  ⟨4273375,4512451⟩,
  ⟨4273046,4512138⟩,
  ⟨4272717,4511824⟩,
  ⟨4272388,4511511⟩,
  ⟨4272059,4511198⟩,
  ⟨4271731,4510886⟩,
  ⟨4271402,4510573⟩,
  ⟨4271074,4510261⟩,
  ⟨4270747,4509949⟩,
  ⟨4270419,4509637⟩,
  ⟨4270092,4509325⟩,
  ⟨4269765,4509014⟩,
  ⟨4269438,4508703⟩,
  ⟨4269111,4508392⟩,
  ⟨4268784,4508081⟩,
  ⟨4268458,4507770⟩,
  ⟨4268132,4507460⟩,
  ⟨4267806,4507149⟩,
  ⟨4267481,4506839⟩,
  ⟨4267155,4506530⟩,
  ⟨4266830,4506220⟩,
  ⟨4266505,4505911⟩,
  ⟨4266180,4505602⟩,
  ⟨4265856,4505293⟩
]

theorem screenA104000Block01344_01376 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01344 screenA104000Boundary01376 screenA104000Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1344 screenA104000Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01376_01408 : List CellEndpoint := [
  ⟨4265531,4504984⟩,
  ⟨4265207,4504675⟩,
  ⟨4264883,4504367⟩,
  ⟨4264559,4504059⟩,
  ⟨4264236,4503751⟩,
  ⟨4263913,4503443⟩,
  ⟨4263589,4503136⟩,
  ⟨4263267,4502828⟩,
  ⟨4262944,4502521⟩,
  ⟨4262622,4502214⟩,
  ⟨4262299,4501907⟩,
  ⟨4261977,4501601⟩,
  ⟨4261655,4501295⟩,
  ⟨4261334,4500989⟩,
  ⟨4261012,4500683⟩,
  ⟨4260691,4500377⟩,
  ⟨4260370,4500071⟩,
  ⟨4260049,4499766⟩,
  ⟨4259729,4499461⟩,
  ⟨4259409,4499156⟩,
  ⟨4259088,4498851⟩,
  ⟨4258768,4498547⟩,
  ⟨4258449,4498243⟩,
  ⟨4258129,4497938⟩,
  ⟨4257810,4497634⟩,
  ⟨4257491,4497331⟩,
  ⟨4257172,4497027⟩,
  ⟨4256853,4496724⟩,
  ⟨4256535,4496421⟩,
  ⟨4256216,4496118⟩,
  ⟨4255898,4495815⟩,
  ⟨4255580,4495513⟩
]

theorem screenA104000Block01376_01408 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01376 screenA104000Boundary01408 screenA104000Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1376 screenA104000Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01408_01440 : List CellEndpoint := [
  ⟨4255263,4495210⟩,
  ⟨4254945,4494908⟩,
  ⟨4254628,4494606⟩,
  ⟨4254311,4494304⟩,
  ⟨4253994,4494003⟩,
  ⟨4253677,4493701⟩,
  ⟨4253361,4493400⟩,
  ⟨4253044,4493099⟩,
  ⟨4252728,4492799⟩,
  ⟨4252413,4492498⟩,
  ⟨4252097,4492198⟩,
  ⟨4251781,4491897⟩,
  ⟨4251466,4491597⟩,
  ⟨4251151,4491298⟩,
  ⟨4250836,4490998⟩,
  ⟨4250522,4490699⟩,
  ⟨4250207,4490399⟩,
  ⟨4249893,4490100⟩,
  ⟨4249579,4489801⟩,
  ⟨4249265,4489503⟩,
  ⟨4248951,4489204⟩,
  ⟨4248638,4488906⟩,
  ⟨4248325,4488608⟩,
  ⟨4248012,4488310⟩,
  ⟨4247699,4488012⟩,
  ⟨4247386,4487715⟩,
  ⟨4247073,4487417⟩,
  ⟨4246761,4487120⟩,
  ⟨4246449,4486823⟩,
  ⟨4246137,4486527⟩,
  ⟨4245826,4486230⟩,
  ⟨4245514,4485934⟩
]

theorem screenA104000Block01408_01440 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01408 screenA104000Boundary01440 screenA104000Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1408 screenA104000Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01440_01472 : List CellEndpoint := [
  ⟨4245203,4485637⟩,
  ⟨4244892,4485341⟩,
  ⟨4244581,4485046⟩,
  ⟨4244270,4484750⟩,
  ⟨4243960,4484454⟩,
  ⟨4243649,4484159⟩,
  ⟨4243339,4483864⟩,
  ⟨4243029,4483569⟩,
  ⟨4242719,4483275⟩,
  ⟨4242410,4482980⟩,
  ⟨4242100,4482686⟩,
  ⟨4241791,4482392⟩,
  ⟨4241482,4482098⟩,
  ⟨4241174,4481804⟩,
  ⟨4240865,4481510⟩,
  ⟨4240557,4481217⟩,
  ⟨4240248,4480924⟩,
  ⟨4239940,4480630⟩,
  ⟨4239632,4480338⟩,
  ⟨4239325,4480045⟩,
  ⟨4239017,4479752⟩,
  ⟨4238710,4479460⟩,
  ⟨4238403,4479168⟩,
  ⟨4238096,4478876⟩,
  ⟨4237790,4478584⟩,
  ⟨4237483,4478293⟩,
  ⟨4237177,4478001⟩,
  ⟨4236871,4477710⟩,
  ⟨4236565,4477419⟩,
  ⟨4236259,4477128⟩,
  ⟨4235953,4476838⟩,
  ⟨4235648,4476547⟩
]

theorem screenA104000Block01440_01472 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01440 screenA104000Boundary01472 screenA104000Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1440 screenA104000Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01472_01504 : List CellEndpoint := [
  ⟨4235343,4476257⟩,
  ⟨4235038,4475967⟩,
  ⟨4234733,4475677⟩,
  ⟨4234428,4475387⟩,
  ⟨4234124,4475097⟩,
  ⟨4233820,4474808⟩,
  ⟨4233516,4474519⟩,
  ⟨4233212,4474230⟩,
  ⟨4232908,4473941⟩,
  ⟨4232605,4473652⟩,
  ⟨4232301,4473363⟩,
  ⟨4231998,4473075⟩,
  ⟨4231695,4472787⟩,
  ⟨4231392,4472499⟩,
  ⟨4231090,4472211⟩,
  ⟨4230787,4471923⟩,
  ⟨4230485,4471636⟩,
  ⟨4230183,4471349⟩,
  ⟨4229881,4471062⟩,
  ⟨4229580,4470775⟩,
  ⟨4229278,4470488⟩,
  ⟨4228977,4470201⟩,
  ⟨4228676,4469915⟩,
  ⟨4228375,4469629⟩,
  ⟨4228074,4469343⟩,
  ⟨4227773,4469057⟩,
  ⟨4227473,4468771⟩,
  ⟨4227173,4468485⟩,
  ⟨4226873,4468200⟩,
  ⟨4226573,4467915⟩,
  ⟨4226273,4467630⟩,
  ⟨4225974,4467345⟩
]

theorem screenA104000Block01472_01504 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01472 screenA104000Boundary01504 screenA104000Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1472 screenA104000Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01504_01536 : List CellEndpoint := [
  ⟨4225675,4467060⟩,
  ⟨4225375,4466776⟩,
  ⟨4225076,4466491⟩,
  ⟨4224778,4466207⟩,
  ⟨4224479,4465923⟩,
  ⟨4224181,4465640⟩,
  ⟨4223882,4465356⟩,
  ⟨4223584,4465072⟩,
  ⟨4223286,4464789⟩,
  ⟨4222989,4464506⟩,
  ⟨4222691,4464223⟩,
  ⟨4222394,4463940⟩,
  ⟨4222097,4463658⟩,
  ⟨4221800,4463375⟩,
  ⟨4221503,4463093⟩,
  ⟨4221206,4462811⟩,
  ⟨4220910,4462529⟩,
  ⟨4220613,4462247⟩,
  ⟨4220317,4461965⟩,
  ⟨4220021,4461684⟩,
  ⟨4219726,4461403⟩,
  ⟨4219430,4461122⟩,
  ⟨4219135,4460841⟩,
  ⟨4218839,4460560⟩,
  ⟨4218544,4460279⟩,
  ⟨4218249,4459999⟩,
  ⟨4217955,4459719⟩,
  ⟨4217660,4459439⟩,
  ⟨4217366,4459159⟩,
  ⟨4217072,4458879⟩,
  ⟨4216778,4458599⟩,
  ⟨4216484,4458320⟩
]

theorem screenA104000Block01504_01536 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01504 screenA104000Boundary01536 screenA104000Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 77000 100 92 1800000 1504 screenA104000Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA104000Rows01024_01088 : List CellEndpoint := screenA104000Rows01024_01056++screenA104000Rows01056_01088
theorem screenA104000Block01024_01088 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01024 screenA104000Boundary01088 screenA104000Rows01024_01088 :=
  screenA104000Block01024_01056.append screenA104000Block01056_01088

def screenA104000Rows01088_01152 : List CellEndpoint := screenA104000Rows01088_01120++screenA104000Rows01120_01152
theorem screenA104000Block01088_01152 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01088 screenA104000Boundary01152 screenA104000Rows01088_01152 :=
  screenA104000Block01088_01120.append screenA104000Block01120_01152

def screenA104000Rows01024_01152 : List CellEndpoint := screenA104000Rows01024_01088++screenA104000Rows01088_01152
theorem screenA104000Block01024_01152 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01024 screenA104000Boundary01152 screenA104000Rows01024_01152 :=
  screenA104000Block01024_01088.append screenA104000Block01088_01152

def screenA104000Rows01152_01216 : List CellEndpoint := screenA104000Rows01152_01184++screenA104000Rows01184_01216
theorem screenA104000Block01152_01216 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01152 screenA104000Boundary01216 screenA104000Rows01152_01216 :=
  screenA104000Block01152_01184.append screenA104000Block01184_01216

def screenA104000Rows01216_01280 : List CellEndpoint := screenA104000Rows01216_01248++screenA104000Rows01248_01280
theorem screenA104000Block01216_01280 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01216 screenA104000Boundary01280 screenA104000Rows01216_01280 :=
  screenA104000Block01216_01248.append screenA104000Block01248_01280

def screenA104000Rows01152_01280 : List CellEndpoint := screenA104000Rows01152_01216++screenA104000Rows01216_01280
theorem screenA104000Block01152_01280 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01152 screenA104000Boundary01280 screenA104000Rows01152_01280 :=
  screenA104000Block01152_01216.append screenA104000Block01216_01280

def screenA104000Rows01024_01280 : List CellEndpoint := screenA104000Rows01024_01152++screenA104000Rows01152_01280
theorem screenA104000Block01024_01280 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01024 screenA104000Boundary01280 screenA104000Rows01024_01280 :=
  screenA104000Block01024_01152.append screenA104000Block01152_01280

def screenA104000Rows01280_01344 : List CellEndpoint := screenA104000Rows01280_01312++screenA104000Rows01312_01344
theorem screenA104000Block01280_01344 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01280 screenA104000Boundary01344 screenA104000Rows01280_01344 :=
  screenA104000Block01280_01312.append screenA104000Block01312_01344

def screenA104000Rows01344_01408 : List CellEndpoint := screenA104000Rows01344_01376++screenA104000Rows01376_01408
theorem screenA104000Block01344_01408 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01344 screenA104000Boundary01408 screenA104000Rows01344_01408 :=
  screenA104000Block01344_01376.append screenA104000Block01376_01408

def screenA104000Rows01280_01408 : List CellEndpoint := screenA104000Rows01280_01344++screenA104000Rows01344_01408
theorem screenA104000Block01280_01408 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01280 screenA104000Boundary01408 screenA104000Rows01280_01408 :=
  screenA104000Block01280_01344.append screenA104000Block01344_01408

def screenA104000Rows01408_01472 : List CellEndpoint := screenA104000Rows01408_01440++screenA104000Rows01440_01472
theorem screenA104000Block01408_01472 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01408 screenA104000Boundary01472 screenA104000Rows01408_01472 :=
  screenA104000Block01408_01440.append screenA104000Block01440_01472

def screenA104000Rows01472_01536 : List CellEndpoint := screenA104000Rows01472_01504++screenA104000Rows01504_01536
theorem screenA104000Block01472_01536 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01472 screenA104000Boundary01536 screenA104000Rows01472_01536 :=
  screenA104000Block01472_01504.append screenA104000Block01504_01536

def screenA104000Rows01408_01536 : List CellEndpoint := screenA104000Rows01408_01472++screenA104000Rows01472_01536
theorem screenA104000Block01408_01536 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01408 screenA104000Boundary01536 screenA104000Rows01408_01536 :=
  screenA104000Block01408_01472.append screenA104000Block01472_01536

def screenA104000Rows01280_01536 : List CellEndpoint := screenA104000Rows01280_01408++screenA104000Rows01408_01536
theorem screenA104000Block01280_01536 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01280 screenA104000Boundary01536 screenA104000Rows01280_01536 :=
  screenA104000Block01280_01408.append screenA104000Block01408_01536

def screenA104000Rows01024_01536 : List CellEndpoint := screenA104000Rows01024_01280++screenA104000Rows01280_01536
theorem screenA104000Block01024_01536 : GridCertificateBlock screenA104000Parameters screenA104000Boundary01024 screenA104000Boundary01536 screenA104000Rows01024_01536 :=
  screenA104000Block01024_01280.append screenA104000Block01280_01536

end V8.RealModel.ScreenGrid
