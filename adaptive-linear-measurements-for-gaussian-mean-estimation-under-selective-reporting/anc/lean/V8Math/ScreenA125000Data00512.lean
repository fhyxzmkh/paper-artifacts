import V8Math.ScreenA125000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA125000Rows00512_00544 : List CellEndpoint := [
  ⟨4728008,4947218⟩,
  ⟨4727217,4946458⟩,
  ⟨4726428,4945699⟩,
  ⟨4725639,4944942⟩,
  ⟨4724852,4944186⟩,
  ⟨4724067,4943432⟩,
  ⟨4723283,4942678⟩,
  ⟨4722500,4941927⟩,
  ⟨4721719,4941176⟩,
  ⟨4720939,4940427⟩,
  ⟨4720161,4939679⟩,
  ⟨4719383,4938933⟩,
  ⟨4718608,4938188⟩,
  ⟨4717833,4937444⟩,
  ⟨4717060,4936701⟩,
  ⟨4716288,4935960⟩,
  ⟨4715518,4935220⟩,
  ⟨4714749,4934482⟩,
  ⟨4713981,4933744⟩,
  ⟨4713215,4933008⟩,
  ⟨4712450,4932273⟩,
  ⟨4711686,4931540⟩,
  ⟨4710924,4930808⟩,
  ⟨4710162,4930077⟩,
  ⟨4709403,4929347⟩,
  ⟨4708644,4928619⟩,
  ⟨4707887,4927892⟩,
  ⟨4707131,4927166⟩,
  ⟨4706376,4926441⟩,
  ⟨4705623,4925718⟩,
  ⟨4704871,4924995⟩,
  ⟨4704120,4924275⟩
]

theorem screenA125000Block00512_00544 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00512 screenA125000Boundary00544 screenA125000Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 512 screenA125000Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00544_00576 : List CellEndpoint := [
  ⟨4703370,4923555⟩,
  ⟨4702622,4922836⟩,
  ⟨4701875,4922119⟩,
  ⟨4701129,4921403⟩,
  ⟨4700385,4920688⟩,
  ⟨4699642,4919975⟩,
  ⟨4698900,4919262⟩,
  ⟨4698159,4918551⟩,
  ⟨4697419,4917841⟩,
  ⟨4696681,4917132⟩,
  ⟨4695944,4916424⟩,
  ⟨4695208,4915718⟩,
  ⟨4694473,4915013⟩,
  ⟨4693740,4914308⟩,
  ⟨4693008,4913605⟩,
  ⟨4692277,4912904⟩,
  ⟨4691547,4912203⟩,
  ⟨4690818,4911503⟩,
  ⟨4690091,4910805⟩,
  ⟨4689364,4910108⟩,
  ⟨4688639,4909412⟩,
  ⟨4687915,4908717⟩,
  ⟨4687193,4908023⟩,
  ⟨4686471,4907331⟩,
  ⟨4685751,4906639⟩,
  ⟨4685031,4905949⟩,
  ⟨4684313,4905260⟩,
  ⟨4683596,4904571⟩,
  ⟨4682881,4903884⟩,
  ⟨4682166,4903199⟩,
  ⟨4681452,4902514⟩,
  ⟨4680740,4901830⟩
]

theorem screenA125000Block00544_00576 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00544 screenA125000Boundary00576 screenA125000Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 544 screenA125000Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00576_00608 : List CellEndpoint := [
  ⟨4680029,4901148⟩,
  ⟨4679319,4900466⟩,
  ⟨4678610,4899786⟩,
  ⟨4677902,4899106⟩,
  ⟨4677195,4898428⟩,
  ⟨4676490,4897751⟩,
  ⟨4675785,4897075⟩,
  ⟨4675082,4896400⟩,
  ⟨4674380,4895726⟩,
  ⟨4673679,4895053⟩,
  ⟨4672978,4894381⟩,
  ⟨4672280,4893711⟩,
  ⟨4671582,4893041⟩,
  ⟨4670885,4892372⟩,
  ⟨4670189,4891705⟩,
  ⟨4669495,4891038⟩,
  ⟨4668801,4890373⟩,
  ⟨4668109,4889708⟩,
  ⟨4667417,4889045⟩,
  ⟨4666727,4888382⟩,
  ⟨4666038,4887721⟩,
  ⟨4665349,4887061⟩,
  ⟨4664662,4886401⟩,
  ⟨4663976,4885743⟩,
  ⟨4663291,4885086⟩,
  ⟨4662607,4884430⟩,
  ⟨4661924,4883774⟩,
  ⟨4661242,4883120⟩,
  ⟨4660561,4882467⟩,
  ⟨4659881,4881815⟩,
  ⟨4659203,4881163⟩,
  ⟨4658525,4880513⟩
]

theorem screenA125000Block00576_00608 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00576 screenA125000Boundary00608 screenA125000Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 576 screenA125000Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00608_00640 : List CellEndpoint := [
  ⟨4657848,4879864⟩,
  ⟨4657172,4879216⟩,
  ⟨4656498,4878568⟩,
  ⟨4655824,4877922⟩,
  ⟨4655151,4877277⟩,
  ⟨4654479,4876632⟩,
  ⟨4653809,4875989⟩,
  ⟨4653139,4875347⟩,
  ⟨4652470,4874705⟩,
  ⟨4651803,4874065⟩,
  ⟨4651136,4873425⟩,
  ⟨4650470,4872787⟩,
  ⟨4649805,4872149⟩,
  ⟨4649142,4871512⟩,
  ⟨4648479,4870877⟩,
  ⟨4647817,4870242⟩,
  ⟨4647156,4869608⟩,
  ⟨4646496,4868975⟩,
  ⟨4645837,4868343⟩,
  ⟨4645179,4867712⟩,
  ⟨4644523,4867082⟩,
  ⟨4643866,4866453⟩,
  ⟨4643211,4865825⟩,
  ⟨4642557,4865197⟩,
  ⟨4641904,4864571⟩,
  ⟨4641252,4863945⟩,
  ⟨4640601,4863321⟩,
  ⟨4639950,4862697⟩,
  ⟨4639301,4862074⟩,
  ⟨4638653,4861452⟩,
  ⟨4638005,4860831⟩,
  ⟨4637358,4860211⟩
]

theorem screenA125000Block00608_00640 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00608 screenA125000Boundary00640 screenA125000Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 608 screenA125000Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00640_00672 : List CellEndpoint := [
  ⟨4636713,4859592⟩,
  ⟨4636068,4858974⟩,
  ⟨4635424,4858357⟩,
  ⟨4634781,4857740⟩,
  ⟨4634139,4857125⟩,
  ⟨4633498,4856510⟩,
  ⟨4632858,4855896⟩,
  ⟨4632219,4855283⟩,
  ⟨4631580,4854671⟩,
  ⟨4630943,4854060⟩,
  ⟨4630306,4853449⟩,
  ⟨4629671,4852840⟩,
  ⟨4629036,4852231⟩,
  ⟨4628402,4851623⟩,
  ⟨4627769,4851017⟩,
  ⟨4627137,4850411⟩,
  ⟨4626506,4849805⟩,
  ⟨4625875,4849201⟩,
  ⟨4625246,4848598⟩,
  ⟨4624617,4847995⟩,
  ⟨4623990,4847393⟩,
  ⟨4623363,4846792⟩,
  ⟨4622737,4846192⟩,
  ⟨4622112,4845593⟩,
  ⟨4621488,4844994⟩,
  ⟨4620864,4844397⟩,
  ⟨4620242,4843800⟩,
  ⟨4619620,4843204⟩,
  ⟨4618999,4842609⟩,
  ⟨4618379,4842015⟩,
  ⟨4617760,4841421⟩,
  ⟨4617142,4840828⟩
]

theorem screenA125000Block00640_00672 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00640 screenA125000Boundary00672 screenA125000Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 640 screenA125000Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00672_00704 : List CellEndpoint := [
  ⟨4616524,4840237⟩,
  ⟨4615908,4839646⟩,
  ⟨4615292,4839055⟩,
  ⟨4614677,4838466⟩,
  ⟨4614063,4837877⟩,
  ⟨4613450,4837290⟩,
  ⟨4612837,4836703⟩,
  ⟨4612226,4836116⟩,
  ⟨4611615,4835531⟩,
  ⟨4611005,4834946⟩,
  ⟨4610396,4834362⟩,
  ⟨4609788,4833779⟩,
  ⟨4609180,4833197⟩,
  ⟨4608573,4832616⟩,
  ⟨4607968,4832035⟩,
  ⟨4607362,4831455⟩,
  ⟨4606758,4830876⟩,
  ⟨4606155,4830298⟩,
  ⟨4605552,4829720⟩,
  ⟨4604950,4829143⟩,
  ⟨4604349,4828567⟩,
  ⟨4603749,4827992⟩,
  ⟨4603149,4827418⟩,
  ⟨4602551,4826844⟩,
  ⟨4601953,4826271⟩,
  ⟨4601356,4825699⟩,
  ⟨4600759,4825127⟩,
  ⟨4600164,4824557⟩,
  ⟨4599569,4823987⟩,
  ⟨4598975,4823418⟩,
  ⟨4598382,4822849⟩,
  ⟨4597789,4822281⟩
]

theorem screenA125000Block00672_00704 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00672 screenA125000Boundary00704 screenA125000Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 672 screenA125000Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00704_00736 : List CellEndpoint := [
  ⟨4597198,4821714⟩,
  ⟨4596607,4821148⟩,
  ⟨4596017,4820583⟩,
  ⟨4595427,4820018⟩,
  ⟨4594839,4819454⟩,
  ⟨4594251,4818891⟩,
  ⟨4593664,4818328⟩,
  ⟨4593078,4817767⟩,
  ⟨4592492,4817205⟩,
  ⟨4591907,4816645⟩,
  ⟨4591323,4816086⟩,
  ⟨4590740,4815527⟩,
  ⟨4590157,4814969⟩,
  ⟨4589575,4814411⟩,
  ⟨4588994,4813854⟩,
  ⟨4588414,4813298⟩,
  ⟨4587834,4812743⟩,
  ⟨4587255,4812188⟩,
  ⟨4586677,4811635⟩,
  ⟨4586100,4811081⟩,
  ⟨4585523,4810529⟩,
  ⟨4584947,4809977⟩,
  ⟨4584372,4809426⟩,
  ⟨4583797,4808876⟩,
  ⟨4583224,4808326⟩,
  ⟨4582650,4807777⟩,
  ⟨4582078,4807229⟩,
  ⟨4581506,4806681⟩,
  ⟨4580936,4806134⟩,
  ⟨4580365,4805588⟩,
  ⟨4579796,4805043⟩,
  ⟨4579227,4804498⟩
]

theorem screenA125000Block00704_00736 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00704 screenA125000Boundary00736 screenA125000Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 704 screenA125000Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00736_00768 : List CellEndpoint := [
  ⟨4578659,4803954⟩,
  ⟨4578092,4803410⟩,
  ⟨4577525,4802868⟩,
  ⟨4576959,4802325⟩,
  ⟨4576394,4801784⟩,
  ⟨4575829,4801243⟩,
  ⟨4575265,4800703⟩,
  ⟨4574702,4800164⟩,
  ⟨4574140,4799625⟩,
  ⟨4573578,4799087⟩,
  ⟨4573017,4798550⟩,
  ⟨4572456,4798013⟩,
  ⟨4571897,4797477⟩,
  ⟨4571338,4796941⟩,
  ⟨4570779,4796407⟩,
  ⟨4570221,4795873⟩,
  ⟨4569664,4795339⟩,
  ⟨4569108,4794806⟩,
  ⟨4568553,4794274⟩,
  ⟨4567998,4793743⟩,
  ⟨4567443,4793212⟩,
  ⟨4566890,4792682⟩,
  ⟨4566337,4792152⟩,
  ⟨4565784,4791623⟩,
  ⟨4565233,4791095⟩,
  ⟨4564682,4790567⟩,
  ⟨4564131,4790040⟩,
  ⟨4563582,4789514⟩,
  ⟨4563033,4788988⟩,
  ⟨4562484,4788463⟩,
  ⟨4561937,4787939⟩,
  ⟨4561390,4787415⟩
]

theorem screenA125000Block00736_00768 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00736 screenA125000Boundary00768 screenA125000Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 736 screenA125000Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00768_00800 : List CellEndpoint := [
  ⟨4560843,4786892⟩,
  ⟨4560298,4786369⟩,
  ⟨4559752,4785847⟩,
  ⟨4559208,4785326⟩,
  ⟨4558664,4784805⟩,
  ⟨4558121,4784285⟩,
  ⟨4557579,4783766⟩,
  ⟨4557037,4783247⟩,
  ⟨4556495,4782729⟩,
  ⟨4555955,4782211⟩,
  ⟨4555415,4781694⟩,
  ⟨4554876,4781178⟩,
  ⟨4554337,4780662⟩,
  ⟨4553799,4780147⟩,
  ⟨4553261,4779633⟩,
  ⟨4552725,4779119⟩,
  ⟨4552188,4778605⟩,
  ⟨4551653,4778093⟩,
  ⟨4551118,4777581⟩,
  ⟨4550584,4777069⟩,
  ⟨4550050,4776558⟩,
  ⟨4549517,4776048⟩,
  ⟨4548984,4775538⟩,
  ⟨4548453,4775029⟩,
  ⟨4547921,4774521⟩,
  ⟨4547391,4774013⟩,
  ⟨4546861,4773505⟩,
  ⟨4546331,4772998⟩,
  ⟨4545803,4772492⟩,
  ⟨4545274,4771987⟩,
  ⟨4544747,4771482⟩,
  ⟨4544220,4770977⟩
]

theorem screenA125000Block00768_00800 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00768 screenA125000Boundary00800 screenA125000Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 768 screenA125000Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00800_00832 : List CellEndpoint := [
  ⟨4543693,4770473⟩,
  ⟨4543168,4769970⟩,
  ⟨4542643,4769468⟩,
  ⟨4542118,4768965⟩,
  ⟨4541594,4768464⟩,
  ⟨4541071,4767963⟩,
  ⟨4540548,4767463⟩,
  ⟨4540026,4766963⟩,
  ⟨4539504,4766464⟩,
  ⟨4538983,4765965⟩,
  ⟨4538463,4765467⟩,
  ⟨4537943,4764969⟩,
  ⟨4537424,4764472⟩,
  ⟨4536905,4763976⟩,
  ⟨4536387,4763480⟩,
  ⟨4535869,4762985⟩,
  ⟨4535352,4762490⟩,
  ⟨4534836,4761996⟩,
  ⟨4534320,4761502⟩,
  ⟨4533805,4761009⟩,
  ⟨4533290,4760517⟩,
  ⟨4532776,4760025⟩,
  ⟨4532263,4759533⟩,
  ⟨4531750,4759043⟩,
  ⟨4531238,4758552⟩,
  ⟨4530726,4758063⟩,
  ⟨4530215,4757573⟩,
  ⟨4529704,4757085⟩,
  ⟨4529194,4756597⟩,
  ⟨4528684,4756109⟩,
  ⟨4528176,4755622⟩,
  ⟨4527667,4755135⟩
]

theorem screenA125000Block00800_00832 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00800 screenA125000Boundary00832 screenA125000Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 800 screenA125000Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00832_00864 : List CellEndpoint := [
  ⟨4527159,4754650⟩,
  ⟨4526652,4754164⟩,
  ⟨4526145,4753679⟩,
  ⟨4525639,4753195⟩,
  ⟨4525133,4752711⟩,
  ⟨4524628,4752228⟩,
  ⟨4524124,4751745⟩,
  ⟨4523620,4751263⟩,
  ⟨4523117,4750781⟩,
  ⟨4522614,4750300⟩,
  ⟨4522111,4749819⟩,
  ⟨4521610,4749339⟩,
  ⟨4521108,4748860⟩,
  ⟨4520608,4748381⟩,
  ⟨4520107,4747902⟩,
  ⟨4519608,4747424⟩,
  ⟨4519109,4746947⟩,
  ⟨4518610,4746470⟩,
  ⟨4518112,4745993⟩,
  ⟨4517615,4745517⟩,
  ⟨4517118,4745042⟩,
  ⟨4516621,4744567⟩,
  ⟨4516126,4744093⟩,
  ⟨4515630,4743619⟩,
  ⟨4515135,4743145⟩,
  ⟨4514641,4742673⟩,
  ⟨4514147,4742200⟩,
  ⟨4513654,4741728⟩,
  ⟨4513161,4741257⟩,
  ⟨4512669,4740786⟩,
  ⟨4512178,4740316⟩,
  ⟨4511686,4739846⟩
]

theorem screenA125000Block00832_00864 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00832 screenA125000Boundary00864 screenA125000Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 832 screenA125000Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00864_00896 : List CellEndpoint := [
  ⟨4511196,4739377⟩,
  ⟨4510706,4738908⟩,
  ⟨4510216,4738440⟩,
  ⟨4509727,4737972⟩,
  ⟨4509238,4737504⟩,
  ⟨4508750,4737038⟩,
  ⟨4508263,4736571⟩,
  ⟨4507776,4736105⟩,
  ⟨4507289,4735640⟩,
  ⟨4506803,4735175⟩,
  ⟨4506318,4734711⟩,
  ⟨4505833,4734247⟩,
  ⟨4505348,4733783⟩,
  ⟨4504864,4733320⟩,
  ⟨4504381,4732858⟩,
  ⟨4503898,4732396⟩,
  ⟨4503415,4731935⟩,
  ⟨4502933,4731474⟩,
  ⟨4502452,4731013⟩,
  ⟨4501971,4730553⟩,
  ⟨4501490,4730094⟩,
  ⟨4501010,4729635⟩,
  ⟨4500531,4729176⟩,
  ⟨4500052,4728718⟩,
  ⟨4499573,4728260⟩,
  ⟨4499095,4727803⟩,
  ⟨4498618,4727346⟩,
  ⟨4498141,4726890⟩,
  ⟨4497664,4726434⟩,
  ⟨4497188,4725979⟩,
  ⟨4496713,4725524⟩,
  ⟨4496238,4725070⟩
]

theorem screenA125000Block00864_00896 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00864 screenA125000Boundary00896 screenA125000Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 864 screenA125000Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00896_00928 : List CellEndpoint := [
  ⟨4495763,4724616⟩,
  ⟨4495289,4724163⟩,
  ⟨4494815,4723710⟩,
  ⟨4494342,4723257⟩,
  ⟨4493869,4722805⟩,
  ⟨4493397,4722354⟩,
  ⟨4492925,4721903⟩,
  ⟨4492454,4721452⟩,
  ⟨4491983,4721002⟩,
  ⟨4491513,4720552⟩,
  ⟨4491043,4720103⟩,
  ⟨4490574,4719654⟩,
  ⟨4490105,4719206⟩,
  ⟨4489637,4718758⟩,
  ⟨4489169,4718310⟩,
  ⟨4488701,4717863⟩,
  ⟨4488234,4717417⟩,
  ⟨4487768,4716971⟩,
  ⟨4487302,4716525⟩,
  ⟨4486836,4716080⟩,
  ⟨4486371,4715635⟩,
  ⟨4485906,4715191⟩,
  ⟨4485442,4714747⟩,
  ⟨4484978,4714304⟩,
  ⟨4484515,4713861⟩,
  ⟨4484052,4713418⟩,
  ⟨4483590,4712976⟩,
  ⟨4483128,4712535⟩,
  ⟨4482666,4712093⟩,
  ⟨4482205,4711653⟩,
  ⟨4481745,4711212⟩,
  ⟨4481284,4710772⟩
]

theorem screenA125000Block00896_00928 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00896 screenA125000Boundary00928 screenA125000Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 896 screenA125000Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00928_00960 : List CellEndpoint := [
  ⟨4480825,4710333⟩,
  ⟨4480366,4709894⟩,
  ⟨4479907,4709455⟩,
  ⟨4479449,4709017⟩,
  ⟨4478991,4708580⟩,
  ⟨4478533,4708142⟩,
  ⟨4478076,4707705⟩,
  ⟨4477620,4707269⟩,
  ⟨4477164,4706833⟩,
  ⟨4476708,4706397⟩,
  ⟨4476253,4705962⟩,
  ⟨4475798,4705528⟩,
  ⟨4475344,4705093⟩,
  ⟨4474890,4704660⟩,
  ⟨4474437,4704226⟩,
  ⟨4473984,4703793⟩,
  ⟨4473531,4703361⟩,
  ⟨4473079,4702928⟩,
  ⟨4472627,4702497⟩,
  ⟨4472176,4702065⟩,
  ⟨4471725,4701634⟩,
  ⟨4471275,4701204⟩,
  ⟨4470825,4700774⟩,
  ⟨4470375,4700344⟩,
  ⟨4469926,4699915⟩,
  ⟨4469478,4699486⟩,
  ⟨4469029,4699058⟩,
  ⟨4468582,4698630⟩,
  ⟨4468134,4698202⟩,
  ⟨4467687,4697775⟩,
  ⟨4467241,4697348⟩,
  ⟨4466795,4696922⟩
]

theorem screenA125000Block00928_00960 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00928 screenA125000Boundary00960 screenA125000Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 928 screenA125000Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00960_00992 : List CellEndpoint := [
  ⟨4466349,4696496⟩,
  ⟨4465904,4696070⟩,
  ⟨4465459,4695645⟩,
  ⟨4465015,4695221⟩,
  ⟨4464571,4694796⟩,
  ⟨4464127,4694372⟩,
  ⟨4463684,4693949⟩,
  ⟨4463241,4693526⟩,
  ⟨4462799,4693103⟩,
  ⟨4462357,4692681⟩,
  ⟨4461915,4692259⟩,
  ⟨4461474,4691837⟩,
  ⟨4461034,4691416⟩,
  ⟨4460593,4690995⟩,
  ⟨4460154,4690575⟩,
  ⟨4459714,4690155⟩,
  ⟨4459275,4689736⟩,
  ⟨4458837,4689317⟩,
  ⟨4458398,4688898⟩,
  ⟨4457961,4688480⟩,
  ⟨4457523,4688062⟩,
  ⟨4457086,4687644⟩,
  ⟨4456650,4687227⟩,
  ⟨4456214,4686810⟩,
  ⟨4455778,4686394⟩,
  ⟨4455343,4685978⟩,
  ⟨4454908,4685562⟩,
  ⟨4454473,4685147⟩,
  ⟨4454039,4684732⟩,
  ⟨4453605,4684318⟩,
  ⟨4453172,4683904⟩,
  ⟨4452739,4683490⟩
]

theorem screenA125000Block00960_00992 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00960 screenA125000Boundary00992 screenA125000Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 960 screenA125000Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00992_01024 : List CellEndpoint := [
  ⟨4452306,4683077⟩,
  ⟨4451874,4682664⟩,
  ⟨4451442,4682251⟩,
  ⟨4451011,4681839⟩,
  ⟨4450580,4681427⟩,
  ⟨4450150,4681016⟩,
  ⟨4449719,4680605⟩,
  ⟨4449290,4680194⟩,
  ⟨4448860,4679784⟩,
  ⟨4448431,4679374⟩,
  ⟨4448003,4678965⟩,
  ⟨4447574,4678556⟩,
  ⟨4447146,4678147⟩,
  ⟨4446719,4677738⟩,
  ⟨4446292,4677330⟩,
  ⟨4445865,4676923⟩,
  ⟨4445439,4676516⟩,
  ⟨4445013,4676109⟩,
  ⟨4444588,4675702⟩,
  ⟨4444162,4675296⟩,
  ⟨4443738,4674890⟩,
  ⟨4443313,4674485⟩,
  ⟨4442889,4674080⟩,
  ⟨4442466,4673675⟩,
  ⟨4442042,4673271⟩,
  ⟨4441620,4672867⟩,
  ⟨4441197,4672463⟩,
  ⟨4440775,4672060⟩,
  ⟨4440353,4671657⟩,
  ⟨4439932,4671255⟩,
  ⟨4439511,4670853⟩,
  ⟨4439090,4670451⟩
]

theorem screenA125000Block00992_01024 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00992 screenA125000Boundary01024 screenA125000Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 94000 100 92 1850000 992 screenA125000Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA125000Rows00512_00576 : List CellEndpoint := screenA125000Rows00512_00544++screenA125000Rows00544_00576
theorem screenA125000Block00512_00576 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00512 screenA125000Boundary00576 screenA125000Rows00512_00576 :=
  screenA125000Block00512_00544.append screenA125000Block00544_00576

def screenA125000Rows00576_00640 : List CellEndpoint := screenA125000Rows00576_00608++screenA125000Rows00608_00640
theorem screenA125000Block00576_00640 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00576 screenA125000Boundary00640 screenA125000Rows00576_00640 :=
  screenA125000Block00576_00608.append screenA125000Block00608_00640

def screenA125000Rows00512_00640 : List CellEndpoint := screenA125000Rows00512_00576++screenA125000Rows00576_00640
theorem screenA125000Block00512_00640 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00512 screenA125000Boundary00640 screenA125000Rows00512_00640 :=
  screenA125000Block00512_00576.append screenA125000Block00576_00640

def screenA125000Rows00640_00704 : List CellEndpoint := screenA125000Rows00640_00672++screenA125000Rows00672_00704
theorem screenA125000Block00640_00704 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00640 screenA125000Boundary00704 screenA125000Rows00640_00704 :=
  screenA125000Block00640_00672.append screenA125000Block00672_00704

def screenA125000Rows00704_00768 : List CellEndpoint := screenA125000Rows00704_00736++screenA125000Rows00736_00768
theorem screenA125000Block00704_00768 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00704 screenA125000Boundary00768 screenA125000Rows00704_00768 :=
  screenA125000Block00704_00736.append screenA125000Block00736_00768

def screenA125000Rows00640_00768 : List CellEndpoint := screenA125000Rows00640_00704++screenA125000Rows00704_00768
theorem screenA125000Block00640_00768 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00640 screenA125000Boundary00768 screenA125000Rows00640_00768 :=
  screenA125000Block00640_00704.append screenA125000Block00704_00768

def screenA125000Rows00512_00768 : List CellEndpoint := screenA125000Rows00512_00640++screenA125000Rows00640_00768
theorem screenA125000Block00512_00768 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00512 screenA125000Boundary00768 screenA125000Rows00512_00768 :=
  screenA125000Block00512_00640.append screenA125000Block00640_00768

def screenA125000Rows00768_00832 : List CellEndpoint := screenA125000Rows00768_00800++screenA125000Rows00800_00832
theorem screenA125000Block00768_00832 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00768 screenA125000Boundary00832 screenA125000Rows00768_00832 :=
  screenA125000Block00768_00800.append screenA125000Block00800_00832

def screenA125000Rows00832_00896 : List CellEndpoint := screenA125000Rows00832_00864++screenA125000Rows00864_00896
theorem screenA125000Block00832_00896 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00832 screenA125000Boundary00896 screenA125000Rows00832_00896 :=
  screenA125000Block00832_00864.append screenA125000Block00864_00896

def screenA125000Rows00768_00896 : List CellEndpoint := screenA125000Rows00768_00832++screenA125000Rows00832_00896
theorem screenA125000Block00768_00896 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00768 screenA125000Boundary00896 screenA125000Rows00768_00896 :=
  screenA125000Block00768_00832.append screenA125000Block00832_00896

def screenA125000Rows00896_00960 : List CellEndpoint := screenA125000Rows00896_00928++screenA125000Rows00928_00960
theorem screenA125000Block00896_00960 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00896 screenA125000Boundary00960 screenA125000Rows00896_00960 :=
  screenA125000Block00896_00928.append screenA125000Block00928_00960

def screenA125000Rows00960_01024 : List CellEndpoint := screenA125000Rows00960_00992++screenA125000Rows00992_01024
theorem screenA125000Block00960_01024 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00960 screenA125000Boundary01024 screenA125000Rows00960_01024 :=
  screenA125000Block00960_00992.append screenA125000Block00992_01024

def screenA125000Rows00896_01024 : List CellEndpoint := screenA125000Rows00896_00960++screenA125000Rows00960_01024
theorem screenA125000Block00896_01024 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00896 screenA125000Boundary01024 screenA125000Rows00896_01024 :=
  screenA125000Block00896_00960.append screenA125000Block00960_01024

def screenA125000Rows00768_01024 : List CellEndpoint := screenA125000Rows00768_00896++screenA125000Rows00896_01024
theorem screenA125000Block00768_01024 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00768 screenA125000Boundary01024 screenA125000Rows00768_01024 :=
  screenA125000Block00768_00896.append screenA125000Block00896_01024

def screenA125000Rows00512_01024 : List CellEndpoint := screenA125000Rows00512_00768++screenA125000Rows00768_01024
theorem screenA125000Block00512_01024 : GridCertificateBlock screenA125000Parameters screenA125000Boundary00512 screenA125000Boundary01024 screenA125000Rows00512_01024 :=
  screenA125000Block00512_00768.append screenA125000Block00768_01024

end V8.RealModel.ScreenGrid
