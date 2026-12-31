import V8Math.ScreenA322300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA322300Rows01024_01056 : List CellEndpoint := [
  ⟨4648926,4871055⟩,
  ⟨4648523,4870670⟩,
  ⟨4648121,4870284⟩,
  ⟨4647720,4869899⟩,
  ⟨4647319,4869515⟩,
  ⟨4646918,4869130⟩,
  ⟨4646517,4868747⟩,
  ⟨4646117,4868363⟩,
  ⟨4645717,4867980⟩,
  ⟨4645318,4867597⟩,
  ⟨4644918,4867214⟩,
  ⟨4644520,4866832⟩,
  ⟨4644121,4866450⟩,
  ⟨4643723,4866069⟩,
  ⟨4643326,4865687⟩,
  ⟨4642928,4865306⟩,
  ⟨4642531,4864926⟩,
  ⟨4642135,4864546⟩,
  ⟨4641738,4864166⟩,
  ⟨4641342,4863786⟩,
  ⟨4640947,4863407⟩,
  ⟨4640551,4863028⟩,
  ⟨4640156,4862650⟩,
  ⟨4639762,4862272⟩,
  ⟨4639368,4861894⟩,
  ⟨4638974,4861516⟩,
  ⟨4638580,4861139⟩,
  ⟨4638187,4860762⟩,
  ⟨4637794,4860386⟩,
  ⟨4637402,4860010⟩,
  ⟨4637010,4859634⟩,
  ⟨4636618,4859258⟩
]

theorem screenA322300Block01024_01056 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01024 screenA322300Boundary01056 screenA322300Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1024 screenA322300Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01056_01088 : List CellEndpoint := [
  ⟨4636226,4858883⟩,
  ⟨4635835,4858508⟩,
  ⟨4635444,4858134⟩,
  ⟨4635054,4857759⟩,
  ⟨4634664,4857386⟩,
  ⟨4634274,4857012⟩,
  ⟨4633884,4856639⟩,
  ⟨4633495,4856266⟩,
  ⟨4633107,4855893⟩,
  ⟨4632718,4855521⟩,
  ⟨4632330,4855149⟩,
  ⟨4631942,4854777⟩,
  ⟨4631555,4854406⟩,
  ⟨4631168,4854035⟩,
  ⟨4630781,4853665⟩,
  ⟨4630394,4853294⟩,
  ⟨4630008,4852924⟩,
  ⟨4629623,4852554⟩,
  ⟨4629237,4852185⟩,
  ⟨4628852,4851816⟩,
  ⟨4628467,4851447⟩,
  ⟨4628083,4851079⟩,
  ⟨4627699,4850711⟩,
  ⟨4627315,4850343⟩,
  ⟨4626931,4849976⟩,
  ⟨4626548,4849608⟩,
  ⟨4626165,4849241⟩,
  ⟨4625783,4848875⟩,
  ⟨4625400,4848509⟩,
  ⟨4625019,4848143⟩,
  ⟨4624637,4847777⟩,
  ⟨4624256,4847412⟩
]

theorem screenA322300Block01056_01088 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01056 screenA322300Boundary01088 screenA322300Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1056 screenA322300Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01088_01120 : List CellEndpoint := [
  ⟨4623875,4847047⟩,
  ⟨4623494,4846682⟩,
  ⟨4623114,4846318⟩,
  ⟨4622734,4845954⟩,
  ⟨4622354,4845590⟩,
  ⟨4621975,4845227⟩,
  ⟨4621596,4844864⟩,
  ⟨4621217,4844501⟩,
  ⟨4620839,4844138⟩,
  ⟨4620461,4843776⟩,
  ⟨4620083,4843414⟩,
  ⟨4619706,4843052⟩,
  ⟨4619329,4842691⟩,
  ⟨4618952,4842330⟩,
  ⟨4618576,4841970⟩,
  ⟨4618199,4841609⟩,
  ⟨4617824,4841249⟩,
  ⟨4617448,4840889⟩,
  ⟨4617073,4840530⟩,
  ⟨4616698,4840171⟩,
  ⟨4616323,4839812⟩,
  ⟨4615949,4839453⟩,
  ⟨4615575,4839095⟩,
  ⟨4615201,4838737⟩,
  ⟨4614828,4838379⟩,
  ⟨4614455,4838022⟩,
  ⟨4614082,4837665⟩,
  ⟨4613710,4837308⟩,
  ⟨4613338,4836951⟩,
  ⟨4612966,4836595⟩,
  ⟨4612594,4836239⟩,
  ⟨4612223,4835884⟩
]

theorem screenA322300Block01088_01120 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01088 screenA322300Boundary01120 screenA322300Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1088 screenA322300Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01120_01152 : List CellEndpoint := [
  ⟨4611852,4835528⟩,
  ⟨4611481,4835173⟩,
  ⟨4611111,4834818⟩,
  ⟨4610741,4834464⟩,
  ⟨4610371,4834110⟩,
  ⟨4610002,4833756⟩,
  ⟨4609633,4833402⟩,
  ⟨4609264,4833049⟩,
  ⟨4608896,4832696⟩,
  ⟨4608527,4832343⟩,
  ⟨4608159,4831991⟩,
  ⟨4607792,4831639⟩,
  ⟨4607424,4831287⟩,
  ⟨4607057,4830935⟩,
  ⟨4606691,4830584⟩,
  ⟨4606324,4830233⟩,
  ⟨4605958,4829882⟩,
  ⟨4605592,4829532⟩,
  ⟨4605227,4829182⟩,
  ⟨4604862,4828832⟩,
  ⟨4604497,4828482⟩,
  ⟨4604132,4828133⟩,
  ⟨4603768,4827784⟩,
  ⟨4603403,4827435⟩,
  ⟨4603040,4827087⟩,
  ⟨4602676,4826739⟩,
  ⟨4602313,4826391⟩,
  ⟨4601950,4826043⟩,
  ⟨4601587,4825696⟩,
  ⟨4601225,4825349⟩,
  ⟨4600863,4825002⟩,
  ⟨4600501,4824656⟩
]

theorem screenA322300Block01120_01152 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01120 screenA322300Boundary01152 screenA322300Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1120 screenA322300Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01152_01184 : List CellEndpoint := [
  ⟨4600140,4824310⟩,
  ⟨4599779,4823964⟩,
  ⟨4599418,4823618⟩,
  ⟨4599057,4823273⟩,
  ⟨4598697,4822928⟩,
  ⟨4598337,4822583⟩,
  ⟨4597977,4822238⟩,
  ⟨4597618,4821894⟩,
  ⟨4597258,4821550⟩,
  ⟨4596899,4821206⟩,
  ⟨4596541,4820863⟩,
  ⟨4596182,4820520⟩,
  ⟨4595824,4820177⟩,
  ⟨4595467,4819834⟩,
  ⟨4595109,4819492⟩,
  ⟨4594752,4819150⟩,
  ⟨4594395,4818808⟩,
  ⟨4594038,4818466⟩,
  ⟨4593682,4818125⟩,
  ⟨4593326,4817784⟩,
  ⟨4592970,4817443⟩,
  ⟨4592615,4817103⟩,
  ⟨4592259,4816762⟩,
  ⟨4591904,4816423⟩,
  ⟨4591550,4816083⟩,
  ⟨4591195,4815743⟩,
  ⟨4590841,4815404⟩,
  ⟨4590487,4815065⟩,
  ⟨4590133,4814727⟩,
  ⟨4589780,4814388⟩,
  ⟨4589427,4814050⟩,
  ⟨4589074,4813713⟩
]

theorem screenA322300Block01152_01184 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01152 screenA322300Boundary01184 screenA322300Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1152 screenA322300Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01184_01216 : List CellEndpoint := [
  ⟨4588722,4813375⟩,
  ⟨4588370,4813038⟩,
  ⟨4588018,4812701⟩,
  ⟨4587666,4812364⟩,
  ⟨4587314,4812027⟩,
  ⟨4586963,4811691⟩,
  ⟨4586612,4811355⟩,
  ⟨4586262,4811019⟩,
  ⟨4585911,4810684⟩,
  ⟨4585561,4810349⟩,
  ⟨4585212,4810014⟩,
  ⟨4584862,4809679⟩,
  ⟨4584513,4809345⟩,
  ⟨4584164,4809011⟩,
  ⟨4583815,4808677⟩,
  ⟨4583467,4808343⟩,
  ⟨4583118,4808010⟩,
  ⟨4582770,4807677⟩,
  ⟨4582423,4807344⟩,
  ⟨4582075,4807011⟩,
  ⟨4581728,4806679⟩,
  ⟨4581381,4806347⟩,
  ⟨4581035,4806015⟩,
  ⟨4580688,4805683⟩,
  ⟨4580342,4805352⟩,
  ⟨4579996,4805021⟩,
  ⟨4579651,4804690⟩,
  ⟨4579305,4804359⟩,
  ⟨4578960,4804029⟩,
  ⟨4578616,4803699⟩,
  ⟨4578271,4803369⟩,
  ⟨4577927,4803039⟩
]

theorem screenA322300Block01184_01216 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01184 screenA322300Boundary01216 screenA322300Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1184 screenA322300Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01216_01248 : List CellEndpoint := [
  ⟨4577583,4802710⟩,
  ⟨4577239,4802381⟩,
  ⟨4576896,4802052⟩,
  ⟨4576552,4801723⟩,
  ⟨4576209,4801395⟩,
  ⟨4575867,4801067⟩,
  ⟨4575524,4800739⟩,
  ⟨4575182,4800411⟩,
  ⟨4574840,4800084⟩,
  ⟨4574498,4799757⟩,
  ⟨4574157,4799430⟩,
  ⟨4573816,4799104⟩,
  ⟨4573475,4798777⟩,
  ⟨4573134,4798451⟩,
  ⟨4572794,4798125⟩,
  ⟨4572453,4797800⟩,
  ⟨4572114,4797474⟩,
  ⟨4571774,4797149⟩,
  ⟨4571434,4796824⟩,
  ⟨4571095,4796499⟩,
  ⟨4570756,4796175⟩,
  ⟨4570418,4795851⟩,
  ⟨4570079,4795527⟩,
  ⟨4569741,4795203⟩,
  ⟨4569403,4794880⟩,
  ⟨4569066,4794556⟩,
  ⟨4568728,4794234⟩,
  ⟨4568391,4793911⟩,
  ⟨4568054,4793588⟩,
  ⟨4567717,4793266⟩,
  ⟨4567381,4792944⟩,
  ⟨4567045,4792622⟩
]

theorem screenA322300Block01216_01248 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01216 screenA322300Boundary01248 screenA322300Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1216 screenA322300Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01248_01280 : List CellEndpoint := [
  ⟨4566709,4792301⟩,
  ⟨4566373,4791979⟩,
  ⟨4566038,4791658⟩,
  ⟨4565703,4791337⟩,
  ⟨4565368,4791017⟩,
  ⟨4565033,4790697⟩,
  ⟨4564698,4790376⟩,
  ⟨4564364,4790057⟩,
  ⟨4564030,4789737⟩,
  ⟨4563697,4789417⟩,
  ⟨4563363,4789098⟩,
  ⟨4563030,4788779⟩,
  ⟨4562697,4788461⟩,
  ⟨4562364,4788142⟩,
  ⟨4562032,4787824⟩,
  ⟨4561699,4787506⟩,
  ⟨4561367,4787188⟩,
  ⟨4561035,4786871⟩,
  ⟨4560704,4786553⟩,
  ⟨4560373,4786236⟩,
  ⟨4560042,4785919⟩,
  ⟨4559711,4785603⟩,
  ⟨4559380,4785286⟩,
  ⟨4559050,4784970⟩,
  ⟨4558720,4784654⟩,
  ⟨4558390,4784338⟩,
  ⟨4558060,4784023⟩,
  ⟨4557731,4783708⟩,
  ⟨4557401,4783393⟩,
  ⟨4557073,4783078⟩,
  ⟨4556744,4782763⟩,
  ⟨4556415,4782449⟩
]

theorem screenA322300Block01248_01280 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01248 screenA322300Boundary01280 screenA322300Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1248 screenA322300Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01280_01312 : List CellEndpoint := [
  ⟨4556087,4782135⟩,
  ⟨4555759,4781821⟩,
  ⟨4555431,4781507⟩,
  ⟨4555104,4781194⟩,
  ⟨4554776,4780881⟩,
  ⟨4554449,4780568⟩,
  ⟨4554123,4780255⟩,
  ⟨4553796,4779942⟩,
  ⟨4553470,4779630⟩,
  ⟨4553143,4779318⟩,
  ⟨4552818,4779006⟩,
  ⟨4552492,4778694⟩,
  ⟨4552166,4778383⟩,
  ⟨4551841,4778072⟩,
  ⟨4551516,4777761⟩,
  ⟨4551191,4777450⟩,
  ⟨4550867,4777139⟩,
  ⟨4550543,4776829⟩,
  ⟨4550219,4776519⟩,
  ⟨4549895,4776209⟩,
  ⟨4549571,4775899⟩,
  ⟨4549248,4775590⟩,
  ⟨4548925,4775281⟩,
  ⟨4548602,4774972⟩,
  ⟨4548279,4774663⟩,
  ⟨4547956,4774354⟩,
  ⟨4547634,4774046⟩,
  ⟨4547312,4773738⟩,
  ⟨4546990,4773430⟩,
  ⟨4546669,4773122⟩,
  ⟨4546347,4772815⟩,
  ⟨4546026,4772508⟩
]

theorem screenA322300Block01280_01312 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01280 screenA322300Boundary01312 screenA322300Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1280 screenA322300Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01312_01344 : List CellEndpoint := [
  ⟨4545705,4772201⟩,
  ⟨4545385,4771894⟩,
  ⟨4545064,4771587⟩,
  ⟨4544744,4771281⟩,
  ⟨4544424,4770975⟩,
  ⟨4544104,4770669⟩,
  ⟨4543785,4770363⟩,
  ⟨4543465,4770057⟩,
  ⟨4543146,4769752⟩,
  ⟨4542827,4769447⟩,
  ⟨4542508,4769142⟩,
  ⟨4542190,4768837⟩,
  ⟨4541872,4768533⟩,
  ⟨4541554,4768229⟩,
  ⟨4541236,4767924⟩,
  ⟨4540918,4767621⟩,
  ⟨4540601,4767317⟩,
  ⟨4540284,4767014⟩,
  ⟨4539967,4766710⟩,
  ⟨4539650,4766407⟩,
  ⟨4539334,4766105⟩,
  ⟨4539017,4765802⟩,
  ⟨4538701,4765500⟩,
  ⟨4538385,4765197⟩,
  ⟨4538070,4764895⟩,
  ⟨4537754,4764594⟩,
  ⟨4537439,4764292⟩,
  ⟨4537124,4763991⟩,
  ⟨4536809,4763690⟩,
  ⟨4536495,4763389⟩,
  ⟨4536181,4763088⟩,
  ⟨4535866,4762788⟩
]

theorem screenA322300Block01312_01344 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01312 screenA322300Boundary01344 screenA322300Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1312 screenA322300Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01344_01376 : List CellEndpoint := [
  ⟨4535553,4762487⟩,
  ⟨4535239,4762187⟩,
  ⟨4534925,4761887⟩,
  ⟨4534612,4761588⟩,
  ⟨4534299,4761288⟩,
  ⟨4533986,4760989⟩,
  ⟨4533673,4760690⟩,
  ⟨4533361,4760391⟩,
  ⟨4533049,4760092⟩,
  ⟨4532737,4759794⟩,
  ⟨4532425,4759496⟩,
  ⟨4532113,4759198⟩,
  ⟨4531802,4758900⟩,
  ⟨4531491,4758602⟩,
  ⟨4531180,4758305⟩,
  ⟨4530869,4758007⟩,
  ⟨4530559,4757710⟩,
  ⟨4530248,4757413⟩,
  ⟨4529938,4757117⟩,
  ⟨4529628,4756820⟩,
  ⟨4529319,4756524⟩,
  ⟨4529009,4756228⟩,
  ⟨4528700,4755932⟩,
  ⟨4528391,4755637⟩,
  ⟨4528082,4755341⟩,
  ⟨4527773,4755046⟩,
  ⟨4527465,4754751⟩,
  ⟨4527156,4754456⟩,
  ⟨4526848,4754161⟩,
  ⟨4526541,4753867⟩,
  ⟨4526233,4753573⟩,
  ⟨4525925,4753279⟩
]

theorem screenA322300Block01344_01376 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01344 screenA322300Boundary01376 screenA322300Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1344 screenA322300Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01376_01408 : List CellEndpoint := [
  ⟨4525618,4752985⟩,
  ⟨4525311,4752691⟩,
  ⟨4525004,4752398⟩,
  ⟨4524698,4752104⟩,
  ⟨4524391,4751811⟩,
  ⟨4524085,4751518⟩,
  ⟨4523779,4751226⟩,
  ⟨4523473,4750933⟩,
  ⟨4523168,4750641⟩,
  ⟨4522862,4750349⟩,
  ⟨4522557,4750057⟩,
  ⟨4522252,4749765⟩,
  ⟨4521947,4749474⟩,
  ⟨4521643,4749182⟩,
  ⟨4521338,4748891⟩,
  ⟨4521034,4748600⟩,
  ⟨4520730,4748310⟩,
  ⟨4520426,4748019⟩,
  ⟨4520122,4747729⟩,
  ⟨4519819,4747439⟩,
  ⟨4519516,4747149⟩,
  ⟨4519213,4746859⟩,
  ⟨4518910,4746569⟩,
  ⟨4518607,4746280⟩,
  ⟨4518305,4745991⟩,
  ⟨4518003,4745702⟩,
  ⟨4517701,4745413⟩,
  ⟨4517399,4745124⟩,
  ⟨4517097,4744836⟩,
  ⟨4516796,4744547⟩,
  ⟨4516495,4744259⟩,
  ⟨4516194,4743971⟩
]

theorem screenA322300Block01376_01408 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01376 screenA322300Boundary01408 screenA322300Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1376 screenA322300Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01408_01440 : List CellEndpoint := [
  ⟨4515893,4743684⟩,
  ⟨4515592,4743396⟩,
  ⟨4515292,4743109⟩,
  ⟨4514991,4742822⟩,
  ⟨4514691,4742535⟩,
  ⟨4514391,4742248⟩,
  ⟨4514092,4741961⟩,
  ⟨4513792,4741675⟩,
  ⟨4513493,4741389⟩,
  ⟨4513194,4741103⟩,
  ⟨4512895,4740817⟩,
  ⟨4512596,4740531⟩,
  ⟨4512298,4740246⟩,
  ⟨4511999,4739961⟩,
  ⟨4511701,4739676⟩,
  ⟨4511403,4739391⟩,
  ⟨4511105,4739106⟩,
  ⟨4510808,4738821⟩,
  ⟨4510510,4738537⟩,
  ⟨4510213,4738253⟩,
  ⟨4509916,4737969⟩,
  ⟨4509619,4737685⟩,
  ⟨4509323,4737402⟩,
  ⟨4509026,4737118⟩,
  ⟨4508730,4736835⟩,
  ⟨4508434,4736552⟩,
  ⟨4508138,4736269⟩,
  ⟨4507842,4735986⟩,
  ⟨4507547,4735704⟩,
  ⟨4507252,4735421⟩,
  ⟨4506957,4735139⟩,
  ⟨4506662,4734857⟩
]

theorem screenA322300Block01408_01440 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01408 screenA322300Boundary01440 screenA322300Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1408 screenA322300Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01440_01472 : List CellEndpoint := [
  ⟨4506367,4734575⟩,
  ⟨4506072,4734294⟩,
  ⟨4505778,4734012⟩,
  ⟨4505484,4733731⟩,
  ⟨4505190,4733450⟩,
  ⟨4504896,4733169⟩,
  ⟨4504602,4732888⟩,
  ⟨4504309,4732608⟩,
  ⟨4504016,4732327⟩,
  ⟨4503723,4732047⟩,
  ⟨4503430,4731767⟩,
  ⟨4503137,4731487⟩,
  ⟨4502844,4731208⟩,
  ⟨4502552,4730928⟩,
  ⟨4502260,4730649⟩,
  ⟨4501968,4730370⟩,
  ⟨4501676,4730091⟩,
  ⟨4501385,4729812⟩,
  ⟨4501093,4729533⟩,
  ⟨4500802,4729255⟩,
  ⟨4500511,4728977⟩,
  ⟨4500220,4728699⟩,
  ⟨4499929,4728421⟩,
  ⟨4499639,4728143⟩,
  ⟨4499349,4727866⟩,
  ⟨4499058,4727588⟩,
  ⟨4498768,4727311⟩,
  ⟨4498479,4727034⟩,
  ⟨4498189,4726757⟩,
  ⟨4497900,4726480⟩,
  ⟨4497610,4726204⟩,
  ⟨4497321,4725928⟩
]

theorem screenA322300Block01440_01472 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01440 screenA322300Boundary01472 screenA322300Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1440 screenA322300Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01472_01504 : List CellEndpoint := [
  ⟨4497032,4725651⟩,
  ⟨4496744,4725375⟩,
  ⟨4496455,4725100⟩,
  ⟨4496167,4724824⟩,
  ⟨4495879,4724549⟩,
  ⟨4495591,4724273⟩,
  ⟨4495303,4723998⟩,
  ⟨4495015,4723723⟩,
  ⟨4494728,4723448⟩,
  ⟨4494440,4723174⟩,
  ⟨4494153,4722899⟩,
  ⟨4493866,4722625⟩,
  ⟨4493580,4722351⟩,
  ⟨4493293,4722077⟩,
  ⟨4493007,4721803⟩,
  ⟨4492720,4721530⟩,
  ⟨4492434,4721256⟩,
  ⟨4492149,4720983⟩,
  ⟨4491863,4720710⟩,
  ⟨4491577,4720437⟩,
  ⟨4491292,4720164⟩,
  ⟨4491007,4719892⟩,
  ⟨4490722,4719619⟩,
  ⟨4490437,4719347⟩,
  ⟨4490152,4719075⟩,
  ⟨4489868,4718803⟩,
  ⟨4489584,4718531⟩,
  ⟨4489299,4718260⟩,
  ⟨4489015,4717988⟩,
  ⟨4488732,4717717⟩,
  ⟨4488448,4717446⟩,
  ⟨4488165,4717175⟩
]

theorem screenA322300Block01472_01504 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01472 screenA322300Boundary01504 screenA322300Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1472 screenA322300Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01504_01536 : List CellEndpoint := [
  ⟨4487881,4716904⟩,
  ⟨4487598,4716634⟩,
  ⟨4487315,4716363⟩,
  ⟨4487032,4716093⟩,
  ⟨4486750,4715823⟩,
  ⟨4486467,4715553⟩,
  ⟨4486185,4715283⟩,
  ⟨4485903,4715014⟩,
  ⟨4485621,4714744⟩,
  ⟨4485340,4714475⟩,
  ⟨4485058,4714206⟩,
  ⟨4484777,4713937⟩,
  ⟨4484495,4713668⟩,
  ⟨4484214,4713400⟩,
  ⟨4483933,4713131⟩,
  ⟨4483653,4712863⟩,
  ⟨4483372,4712595⟩,
  ⟨4483092,4712327⟩,
  ⟨4482812,4712059⟩,
  ⟨4482531,4711791⟩,
  ⟨4482252,4711524⟩,
  ⟨4481972,4711257⟩,
  ⟨4481692,4710990⟩,
  ⟨4481413,4710723⟩,
  ⟨4481134,4710456⟩,
  ⟨4480855,4710189⟩,
  ⟨4480576,4709923⟩,
  ⟨4480297,4709656⟩,
  ⟨4480019,4709390⟩,
  ⟨4479740,4709124⟩,
  ⟨4479462,4708858⟩,
  ⟨4479184,4708592⟩
]

theorem screenA322300Block01504_01536 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01504 screenA322300Boundary01536 screenA322300Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 255000 150 138 2050000 1504 screenA322300Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA322300Rows01024_01088 : List CellEndpoint := screenA322300Rows01024_01056++screenA322300Rows01056_01088
theorem screenA322300Block01024_01088 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01024 screenA322300Boundary01088 screenA322300Rows01024_01088 :=
  screenA322300Block01024_01056.append screenA322300Block01056_01088

def screenA322300Rows01088_01152 : List CellEndpoint := screenA322300Rows01088_01120++screenA322300Rows01120_01152
theorem screenA322300Block01088_01152 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01088 screenA322300Boundary01152 screenA322300Rows01088_01152 :=
  screenA322300Block01088_01120.append screenA322300Block01120_01152

def screenA322300Rows01024_01152 : List CellEndpoint := screenA322300Rows01024_01088++screenA322300Rows01088_01152
theorem screenA322300Block01024_01152 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01024 screenA322300Boundary01152 screenA322300Rows01024_01152 :=
  screenA322300Block01024_01088.append screenA322300Block01088_01152

def screenA322300Rows01152_01216 : List CellEndpoint := screenA322300Rows01152_01184++screenA322300Rows01184_01216
theorem screenA322300Block01152_01216 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01152 screenA322300Boundary01216 screenA322300Rows01152_01216 :=
  screenA322300Block01152_01184.append screenA322300Block01184_01216

def screenA322300Rows01216_01280 : List CellEndpoint := screenA322300Rows01216_01248++screenA322300Rows01248_01280
theorem screenA322300Block01216_01280 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01216 screenA322300Boundary01280 screenA322300Rows01216_01280 :=
  screenA322300Block01216_01248.append screenA322300Block01248_01280

def screenA322300Rows01152_01280 : List CellEndpoint := screenA322300Rows01152_01216++screenA322300Rows01216_01280
theorem screenA322300Block01152_01280 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01152 screenA322300Boundary01280 screenA322300Rows01152_01280 :=
  screenA322300Block01152_01216.append screenA322300Block01216_01280

def screenA322300Rows01024_01280 : List CellEndpoint := screenA322300Rows01024_01152++screenA322300Rows01152_01280
theorem screenA322300Block01024_01280 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01024 screenA322300Boundary01280 screenA322300Rows01024_01280 :=
  screenA322300Block01024_01152.append screenA322300Block01152_01280

def screenA322300Rows01280_01344 : List CellEndpoint := screenA322300Rows01280_01312++screenA322300Rows01312_01344
theorem screenA322300Block01280_01344 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01280 screenA322300Boundary01344 screenA322300Rows01280_01344 :=
  screenA322300Block01280_01312.append screenA322300Block01312_01344

def screenA322300Rows01344_01408 : List CellEndpoint := screenA322300Rows01344_01376++screenA322300Rows01376_01408
theorem screenA322300Block01344_01408 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01344 screenA322300Boundary01408 screenA322300Rows01344_01408 :=
  screenA322300Block01344_01376.append screenA322300Block01376_01408

def screenA322300Rows01280_01408 : List CellEndpoint := screenA322300Rows01280_01344++screenA322300Rows01344_01408
theorem screenA322300Block01280_01408 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01280 screenA322300Boundary01408 screenA322300Rows01280_01408 :=
  screenA322300Block01280_01344.append screenA322300Block01344_01408

def screenA322300Rows01408_01472 : List CellEndpoint := screenA322300Rows01408_01440++screenA322300Rows01440_01472
theorem screenA322300Block01408_01472 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01408 screenA322300Boundary01472 screenA322300Rows01408_01472 :=
  screenA322300Block01408_01440.append screenA322300Block01440_01472

def screenA322300Rows01472_01536 : List CellEndpoint := screenA322300Rows01472_01504++screenA322300Rows01504_01536
theorem screenA322300Block01472_01536 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01472 screenA322300Boundary01536 screenA322300Rows01472_01536 :=
  screenA322300Block01472_01504.append screenA322300Block01504_01536

def screenA322300Rows01408_01536 : List CellEndpoint := screenA322300Rows01408_01472++screenA322300Rows01472_01536
theorem screenA322300Block01408_01536 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01408 screenA322300Boundary01536 screenA322300Rows01408_01536 :=
  screenA322300Block01408_01472.append screenA322300Block01472_01536

def screenA322300Rows01280_01536 : List CellEndpoint := screenA322300Rows01280_01408++screenA322300Rows01408_01536
theorem screenA322300Block01280_01536 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01280 screenA322300Boundary01536 screenA322300Rows01280_01536 :=
  screenA322300Block01280_01408.append screenA322300Block01408_01536

def screenA322300Rows01024_01536 : List CellEndpoint := screenA322300Rows01024_01280++screenA322300Rows01280_01536
theorem screenA322300Block01024_01536 : GridCertificateBlock screenA322300Parameters screenA322300Boundary01024 screenA322300Boundary01536 screenA322300Rows01024_01536 :=
  screenA322300Block01024_01280.append screenA322300Block01280_01536

end V8.RealModel.ScreenGrid
