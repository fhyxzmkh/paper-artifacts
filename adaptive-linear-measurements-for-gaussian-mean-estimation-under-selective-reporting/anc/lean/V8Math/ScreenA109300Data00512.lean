import V8Math.ScreenA109300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA109300Rows00512_00544 : List CellEndpoint := [
  ⟨4697689,4918154⟩,
  ⟨4696893,4917390⟩,
  ⟨4696098,4916627⟩,
  ⟨4695306,4915866⟩,
  ⟨4694514,4915106⟩,
  ⟨4693724,4914347⟩,
  ⟨4692935,4913590⟩,
  ⟨4692148,4912834⟩,
  ⟨4691362,4912080⟩,
  ⟨4690577,4911326⟩,
  ⟨4689794,4910574⟩,
  ⟨4689012,4909824⟩,
  ⟨4688232,4909075⟩,
  ⟨4687453,4908327⟩,
  ⟨4686675,4907580⟩,
  ⟨4685899,4906835⟩,
  ⟨4685124,4906091⟩,
  ⟨4684350,4905348⟩,
  ⟨4683578,4904607⟩,
  ⟨4682807,4903866⟩,
  ⟨4682037,4903128⟩,
  ⟨4681269,4902390⟩,
  ⟨4680502,4901654⟩,
  ⟨4679736,4900919⟩,
  ⟨4678971,4900185⟩,
  ⟨4678208,4899453⟩,
  ⟨4677447,4898722⟩,
  ⟨4676686,4897992⟩,
  ⟨4675927,4897263⟩,
  ⟨4675169,4896536⟩,
  ⟨4674412,4895809⟩,
  ⟨4673657,4895084⟩
]

theorem screenA109300Block00512_00544 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00512 screenA109300Boundary00544 screenA109300Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 512 screenA109300Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00544_00576 : List CellEndpoint := [
  ⟨4672903,4894361⟩,
  ⟨4672150,4893638⟩,
  ⟨4671399,4892917⟩,
  ⟨4670648,4892197⟩,
  ⟨4669899,4891478⟩,
  ⟨4669152,4890761⟩,
  ⟨4668405,4890044⟩,
  ⟨4667660,4889329⟩,
  ⟨4666916,4888615⟩,
  ⟨4666173,4887902⟩,
  ⟨4665432,4887191⟩,
  ⟨4664691,4886480⟩,
  ⟨4663952,4885771⟩,
  ⟨4663214,4885063⟩,
  ⟨4662477,4884356⟩,
  ⟨4661742,4883650⟩,
  ⟨4661008,4882946⟩,
  ⟨4660275,4882242⟩,
  ⟨4659543,4881540⟩,
  ⟨4658812,4880839⟩,
  ⟨4658083,4880139⟩,
  ⟨4657354,4879440⟩,
  ⟨4656627,4878743⟩,
  ⟨4655901,4878046⟩,
  ⟨4655177,4877351⟩,
  ⟨4654453,4876657⟩,
  ⟨4653730,4875964⟩,
  ⟨4653009,4875272⟩,
  ⟨4652289,4874581⟩,
  ⟨4651570,4873891⟩,
  ⟨4650852,4873202⟩,
  ⟨4650136,4872515⟩
]

theorem screenA109300Block00544_00576 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00544 screenA109300Boundary00576 screenA109300Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 544 screenA109300Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00576_00608 : List CellEndpoint := [
  ⟨4649420,4871829⟩,
  ⟨4648706,4871143⟩,
  ⟨4647992,4870459⟩,
  ⟨4647280,4869776⟩,
  ⟨4646569,4869094⟩,
  ⟨4645859,4868413⟩,
  ⟨4645151,4867733⟩,
  ⟨4644443,4867054⟩,
  ⟨4643736,4866377⟩,
  ⟨4643031,4865700⟩,
  ⟨4642327,4865024⟩,
  ⟨4641623,4864350⟩,
  ⟨4640921,4863677⟩,
  ⟨4640220,4863004⟩,
  ⟨4639520,4862333⟩,
  ⟨4638822,4861663⟩,
  ⟨4638124,4860993⟩,
  ⟨4637427,4860325⟩,
  ⟨4636731,4859658⟩,
  ⟨4636037,4858992⟩,
  ⟨4635343,4858327⟩,
  ⟨4634651,4857663⟩,
  ⟨4633960,4857000⟩,
  ⟨4633269,4856338⟩,
  ⟨4632580,4855677⟩,
  ⟨4631892,4855017⟩,
  ⟨4631205,4854358⟩,
  ⟨4630519,4853700⟩,
  ⟨4629834,4853043⟩,
  ⟨4629150,4852387⟩,
  ⟨4628467,4851732⟩,
  ⟨4627785,4851078⟩
]

theorem screenA109300Block00576_00608 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00576 screenA109300Boundary00608 screenA109300Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 576 screenA109300Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00608_00640 : List CellEndpoint := [
  ⟨4627104,4850425⟩,
  ⟨4626424,4849774⟩,
  ⟨4625745,4849123⟩,
  ⟨4625067,4848473⟩,
  ⟨4624390,4847824⟩,
  ⟨4623714,4847176⟩,
  ⟨4623040,4846529⟩,
  ⟨4622366,4845883⟩,
  ⟨4621693,4845238⟩,
  ⟨4621021,4844593⟩,
  ⟨4620350,4843950⟩,
  ⟨4619680,4843308⟩,
  ⟨4619012,4842667⟩,
  ⟨4618344,4842027⟩,
  ⟨4617677,4841387⟩,
  ⟨4617011,4840749⟩,
  ⟨4616346,4840112⟩,
  ⟨4615682,4839475⟩,
  ⟨4615019,4838839⟩,
  ⟨4614357,4838205⟩,
  ⟨4613696,4837571⟩,
  ⟨4613036,4836938⟩,
  ⟨4612377,4836307⟩,
  ⟨4611719,4835676⟩,
  ⟨4611062,4835046⟩,
  ⟨4610406,4834417⟩,
  ⟨4609750,4833789⟩,
  ⟨4609096,4833161⟩,
  ⟨4608442,4832535⟩,
  ⟨4607790,4831910⟩,
  ⟨4607138,4831285⟩,
  ⟨4606488,4830662⟩
]

theorem screenA109300Block00608_00640 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00608 screenA109300Boundary00640 screenA109300Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 608 screenA109300Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00640_00672 : List CellEndpoint := [
  ⟨4605838,4830039⟩,
  ⟨4605189,4829417⟩,
  ⟨4604542,4828796⟩,
  ⟨4603895,4828176⟩,
  ⟨4603249,4827557⟩,
  ⟨4602604,4826939⟩,
  ⟨4601960,4826322⟩,
  ⟨4601316,4825705⟩,
  ⟨4600674,4825090⟩,
  ⟨4600033,4824475⟩,
  ⟨4599392,4823861⟩,
  ⟨4598753,4823248⟩,
  ⟨4598114,4822636⟩,
  ⟨4597476,4822025⟩,
  ⟨4596839,4821415⟩,
  ⟨4596203,4820805⟩,
  ⟨4595568,4820196⟩,
  ⟨4594934,4819589⟩,
  ⟨4594300,4818982⟩,
  ⟨4593668,4818376⟩,
  ⟨4593036,4817770⟩,
  ⟨4592406,4817166⟩,
  ⟨4591776,4816563⟩,
  ⟨4591147,4815960⟩,
  ⟨4590519,4815358⟩,
  ⟨4589891,4814757⟩,
  ⟨4589265,4814157⟩,
  ⟨4588639,4813557⟩,
  ⟨4588015,4812959⟩,
  ⟨4587391,4812361⟩,
  ⟨4586768,4811764⟩,
  ⟨4586146,4811168⟩
]

theorem screenA109300Block00640_00672 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00640 screenA109300Boundary00672 screenA109300Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 640 screenA109300Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00672_00704 : List CellEndpoint := [
  ⟨4585525,4810573⟩,
  ⟨4584904,4809979⟩,
  ⟨4584284,4809385⟩,
  ⟨4583666,4808792⟩,
  ⟨4583048,4808200⟩,
  ⟨4582431,4807609⟩,
  ⟨4581815,4807019⟩,
  ⟨4581199,4806429⟩,
  ⟨4580585,4805840⟩,
  ⟨4579971,4805252⟩,
  ⟨4579358,4804665⟩,
  ⟨4578746,4804079⟩,
  ⟨4578134,4803493⟩,
  ⟨4577524,4802908⟩,
  ⟨4576914,4802324⟩,
  ⟨4576305,4801741⟩,
  ⟨4575697,4801159⟩,
  ⟨4575090,4800577⟩,
  ⟨4574484,4799996⟩,
  ⟨4573878,4799416⟩,
  ⟨4573273,4798837⟩,
  ⟨4572669,4798258⟩,
  ⟨4572066,4797680⟩,
  ⟨4571464,4797103⟩,
  ⟨4570862,4796527⟩,
  ⟨4570261,4795952⟩,
  ⟨4569661,4795377⟩,
  ⟨4569062,4794803⟩,
  ⟨4568463,4794230⟩,
  ⟨4567866,4793657⟩,
  ⟨4567269,4793086⟩,
  ⟨4566672,4792515⟩
]

theorem screenA109300Block00672_00704 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00672 screenA109300Boundary00704 screenA109300Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 672 screenA109300Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00704_00736 : List CellEndpoint := [
  ⟨4566077,4791944⟩,
  ⟨4565482,4791375⟩,
  ⟨4564889,4790806⟩,
  ⟨4564295,4790238⟩,
  ⟨4563703,4789671⟩,
  ⟨4563112,4789105⟩,
  ⟨4562521,4788539⟩,
  ⟨4561931,4787974⟩,
  ⟨4561342,4787409⟩,
  ⟨4560753,4786846⟩,
  ⟨4560165,4786283⟩,
  ⟨4559578,4785721⟩,
  ⟨4558992,4785160⟩,
  ⟨4558407,4784599⟩,
  ⟨4557822,4784039⟩,
  ⟨4557238,4783480⟩,
  ⟨4556654,4782921⟩,
  ⟨4556072,4782363⟩,
  ⟨4555490,4781806⟩,
  ⟨4554909,4781250⟩,
  ⟨4554329,4780694⟩,
  ⟨4553749,4780139⟩,
  ⟨4553170,4779585⟩,
  ⟨4552592,4779032⟩,
  ⟨4552015,4778479⟩,
  ⟨4551438,4777927⟩,
  ⟨4550862,4777375⟩,
  ⟨4550287,4776824⟩,
  ⟨4549712,4776274⟩,
  ⟨4549139,4775725⟩,
  ⟨4548565,4775176⟩,
  ⟨4547993,4774628⟩
]

theorem screenA109300Block00704_00736 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00704 screenA109300Boundary00736 screenA109300Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 704 screenA109300Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00736_00768 : List CellEndpoint := [
  ⟨4547421,4774081⟩,
  ⟨4546850,4773535⟩,
  ⟨4546280,4772989⟩,
  ⟨4545711,4772443⟩,
  ⟨4545142,4771899⟩,
  ⟨4544574,4771355⟩,
  ⟨4544006,4770812⟩,
  ⟨4543439,4770269⟩,
  ⟨4542873,4769727⟩,
  ⟨4542308,4769186⟩,
  ⟨4541743,4768646⟩,
  ⟨4541179,4768106⟩,
  ⟨4540616,4767567⟩,
  ⟨4540054,4767028⟩,
  ⟨4539492,4766490⟩,
  ⟨4538930,4765953⟩,
  ⟨4538370,4765416⟩,
  ⟨4537810,4764881⟩,
  ⟨4537251,4764345⟩,
  ⟨4536692,4763811⟩,
  ⟨4536134,4763277⟩,
  ⟨4535577,4762744⟩,
  ⟨4535021,4762211⟩,
  ⟨4534465,4761679⟩,
  ⟨4533910,4761148⟩,
  ⟨4533355,4760617⟩,
  ⟨4532802,4760087⟩,
  ⟨4532248,4759557⟩,
  ⟨4531696,4759029⟩,
  ⟨4531144,4758501⟩,
  ⟨4530593,4757973⟩,
  ⟨4530042,4757446⟩
]

theorem screenA109300Block00736_00768 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00736 screenA109300Boundary00768 screenA109300Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 736 screenA109300Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00768_00800 : List CellEndpoint := [
  ⟨4529492,4756920⟩,
  ⟨4528943,4756394⟩,
  ⟨4528395,4755869⟩,
  ⟨4527847,4755345⟩,
  ⟨4527300,4754821⟩,
  ⟨4526753,4754298⟩,
  ⟨4526207,4753776⟩,
  ⟨4525662,4753254⟩,
  ⟨4525117,4752733⟩,
  ⟨4524573,4752212⟩,
  ⟨4524030,4751692⟩,
  ⟨4523487,4751173⟩,
  ⟨4522945,4750654⟩,
  ⟨4522403,4750136⟩,
  ⟨4521862,4749618⟩,
  ⟨4521322,4749101⟩,
  ⟨4520782,4748585⟩,
  ⟨4520243,4748069⟩,
  ⟨4519705,4747554⟩,
  ⟨4519167,4747040⟩,
  ⟨4518630,4746526⟩,
  ⟨4518094,4746012⟩,
  ⟨4517558,4745500⟩,
  ⟨4517023,4744988⟩,
  ⟨4516488,4744476⟩,
  ⟨4515954,4743965⟩,
  ⟨4515421,4743455⟩,
  ⟨4514888,4742945⟩,
  ⟨4514356,4742436⟩,
  ⟨4513824,4741927⟩,
  ⟨4513293,4741419⟩,
  ⟨4512763,4740912⟩
]

theorem screenA109300Block00768_00800 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00768 screenA109300Boundary00800 screenA109300Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 768 screenA109300Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00800_00832 : List CellEndpoint := [
  ⟨4512233,4740405⟩,
  ⟨4511704,4739899⟩,
  ⟨4511175,4739393⟩,
  ⟨4510647,4738888⟩,
  ⟨4510120,4738384⟩,
  ⟨4509593,4737880⟩,
  ⟨4509067,4737377⟩,
  ⟨4508542,4736874⟩,
  ⟨4508017,4736372⟩,
  ⟨4507492,4735870⟩,
  ⟨4506969,4735369⟩,
  ⟨4506445,4734869⟩,
  ⟨4505923,4734369⟩,
  ⟨4505401,4733869⟩,
  ⟨4504879,4733371⟩,
  ⟨4504359,4732873⟩,
  ⟨4503838,4732375⟩,
  ⟨4503319,4731878⟩,
  ⟨4502800,4731381⟩,
  ⟨4502281,4730885⟩,
  ⟨4501763,4730390⟩,
  ⟨4501246,4729895⟩,
  ⟨4500729,4729401⟩,
  ⟨4500213,4728907⟩,
  ⟨4499697,4728414⟩,
  ⟨4499182,4727921⟩,
  ⟨4498668,4727429⟩,
  ⟨4498154,4726938⟩,
  ⟨4497640,4726447⟩,
  ⟨4497127,4725956⟩,
  ⟨4496615,4725466⟩,
  ⟨4496104,4724977⟩
]

theorem screenA109300Block00800_00832 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00800 screenA109300Boundary00832 screenA109300Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 800 screenA109300Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00832_00864 : List CellEndpoint := [
  ⟨4495592,4724488⟩,
  ⟨4495082,4724000⟩,
  ⟨4494572,4723512⟩,
  ⟨4494062,4723025⟩,
  ⟨4493554,4722538⟩,
  ⟨4493045,4722052⟩,
  ⟨4492538,4721567⟩,
  ⟨4492030,4721081⟩,
  ⟨4491524,4720597⟩,
  ⟨4491017,4720113⟩,
  ⟨4490512,4719630⟩,
  ⟨4490007,4719147⟩,
  ⟨4489502,4718664⟩,
  ⟨4488998,4718182⟩,
  ⟨4488495,4717701⟩,
  ⟨4487992,4717220⟩,
  ⟨4487490,4716740⟩,
  ⟨4486988,4716260⟩,
  ⟨4486487,4715781⟩,
  ⟨4485986,4715302⟩,
  ⟨4485486,4714824⟩,
  ⟨4484986,4714346⟩,
  ⟨4484487,4713869⟩,
  ⟨4483989,4713392⟩,
  ⟨4483491,4712916⟩,
  ⟨4482993,4712440⟩,
  ⟨4482496,4711965⟩,
  ⟨4482000,4711490⟩,
  ⟨4481504,4711016⟩,
  ⟨4481009,4710543⟩,
  ⟨4480514,4710069⟩,
  ⟨4480019,4709597⟩
]

theorem screenA109300Block00832_00864 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00832 screenA109300Boundary00864 screenA109300Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 832 screenA109300Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00864_00896 : List CellEndpoint := [
  ⟨4479526,4709125⟩,
  ⟨4479032,4708653⟩,
  ⟨4478540,4708182⟩,
  ⟨4478047,4707711⟩,
  ⟨4477556,4707241⟩,
  ⟨4477064,4706772⟩,
  ⟨4476574,4706303⟩,
  ⟨4476083,4705834⟩,
  ⟨4475594,4705366⟩,
  ⟨4475105,4704898⟩,
  ⟨4474616,4704431⟩,
  ⟨4474128,4703964⟩,
  ⟨4473640,4703498⟩,
  ⟨4473153,4703032⟩,
  ⟨4472666,4702567⟩,
  ⟨4472180,4702103⟩,
  ⟨4471695,4701638⟩,
  ⟨4471209,4701175⟩,
  ⟨4470725,4700711⟩,
  ⟨4470241,4700249⟩,
  ⟨4469757,4699786⟩,
  ⟨4469274,4699325⟩,
  ⟨4468791,4698863⟩,
  ⟨4468309,4698402⟩,
  ⟨4467828,4697942⟩,
  ⟨4467346,4697482⟩,
  ⟨4466866,4697023⟩,
  ⟨4466386,4696564⟩,
  ⟨4465906,4696105⟩,
  ⟨4465427,4695647⟩,
  ⟨4464948,4695190⟩,
  ⟨4464470,4694733⟩
]

theorem screenA109300Block00864_00896 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00864 screenA109300Boundary00896 screenA109300Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 864 screenA109300Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00896_00928 : List CellEndpoint := [
  ⟨4463992,4694276⟩,
  ⟨4463515,4693820⟩,
  ⟨4463038,4693364⟩,
  ⟨4462562,4692909⟩,
  ⟨4462086,4692454⟩,
  ⟨4461611,4692000⟩,
  ⟨4461136,4691546⟩,
  ⟨4460662,4691093⟩,
  ⟨4460188,4690640⟩,
  ⟨4459714,4690188⟩,
  ⟨4459242,4689736⟩,
  ⟨4458769,4689284⟩,
  ⟨4458297,4688833⟩,
  ⟨4457826,4688383⟩,
  ⟨4457355,4687933⟩,
  ⟨4456884,4687483⟩,
  ⟨4456414,4687034⟩,
  ⟨4455944,4686585⟩,
  ⟨4455475,4686137⟩,
  ⟨4455007,4685689⟩,
  ⟨4454538,4685242⟩,
  ⟨4454071,4684795⟩,
  ⟨4453603,4684348⟩,
  ⟨4453137,4683902⟩,
  ⟨4452670,4683456⟩,
  ⟨4452204,4683011⟩,
  ⟨4451739,4682566⟩,
  ⟨4451274,4682122⟩,
  ⟨4450810,4681678⟩,
  ⟨4450345,4681235⟩,
  ⟨4449882,4680792⟩,
  ⟨4449419,4680349⟩
]

theorem screenA109300Block00896_00928 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00896 screenA109300Boundary00928 screenA109300Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 896 screenA109300Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00928_00960 : List CellEndpoint := [
  ⟨4448956,4679907⟩,
  ⟨4448494,4679466⟩,
  ⟨4448032,4679025⟩,
  ⟨4447571,4678584⟩,
  ⟨4447110,4678143⟩,
  ⟨4446649,4677704⟩,
  ⟨4446189,4677264⟩,
  ⟨4445730,4676825⟩,
  ⟨4445271,4676386⟩,
  ⟨4444812,4675948⟩,
  ⟨4444354,4675510⟩,
  ⟨4443896,4675073⟩,
  ⟨4443439,4674636⟩,
  ⟨4442982,4674200⟩,
  ⟨4442526,4673764⟩,
  ⟨4442070,4673328⟩,
  ⟨4441614,4672893⟩,
  ⟨4441159,4672458⟩,
  ⟨4440704,4672024⟩,
  ⟨4440250,4671590⟩,
  ⟨4439796,4671156⟩,
  ⟨4439343,4670723⟩,
  ⟨4438890,4670291⟩,
  ⟨4438438,4669858⟩,
  ⟨4437986,4669427⟩,
  ⟨4437534,4668995⟩,
  ⟨4437083,4668564⟩,
  ⟨4436632,4668134⟩,
  ⟨4436182,4667703⟩,
  ⟨4435732,4667274⟩,
  ⟨4435282,4666844⟩,
  ⟨4434833,4666415⟩
]

theorem screenA109300Block00928_00960 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00928 screenA109300Boundary00960 screenA109300Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 928 screenA109300Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00960_00992 : List CellEndpoint := [
  ⟨4434385,4665987⟩,
  ⟨4433937,4665559⟩,
  ⟨4433489,4665131⟩,
  ⟨4433041,4664704⟩,
  ⟨4432595,4664277⟩,
  ⟨4432148,4663850⟩,
  ⟨4431702,4663424⟩,
  ⟨4431256,4662999⟩,
  ⟨4430811,4662573⟩,
  ⟨4430366,4662149⟩,
  ⟨4429922,4661724⟩,
  ⟨4429478,4661300⟩,
  ⟨4429034,4660876⟩,
  ⟨4428591,4660453⟩,
  ⟨4428148,4660030⟩,
  ⟨4427706,4659608⟩,
  ⟨4427264,4659186⟩,
  ⟨4426823,4658764⟩,
  ⟨4426382,4658343⟩,
  ⟨4425941,4657922⟩,
  ⟨4425501,4657502⟩,
  ⟨4425061,4657081⟩,
  ⟨4424621,4656662⟩,
  ⟨4424182,4656242⟩,
  ⟨4423744,4655824⟩,
  ⟨4423305,4655405⟩,
  ⟨4422868,4654987⟩,
  ⟨4422430,4654569⟩,
  ⟨4421993,4654152⟩,
  ⟨4421556,4653735⟩,
  ⟨4421120,4653318⟩,
  ⟨4420684,4652902⟩
]

theorem screenA109300Block00960_00992 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00960 screenA109300Boundary00992 screenA109300Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 960 screenA109300Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00992_01024 : List CellEndpoint := [
  ⟨4420249,4652486⟩,
  ⟨4419814,4652071⟩,
  ⟨4419379,4651656⟩,
  ⟨4418945,4651241⟩,
  ⟨4418511,4650827⟩,
  ⟨4418078,4650413⟩,
  ⟨4417645,4650000⟩,
  ⟨4417212,4649586⟩,
  ⟨4416780,4649174⟩,
  ⟨4416348,4648761⟩,
  ⟨4415917,4648349⟩,
  ⟨4415485,4647938⟩,
  ⟨4415055,4647527⟩,
  ⟨4414624,4647116⟩,
  ⟨4414195,4646705⟩,
  ⟨4413765,4646295⟩,
  ⟨4413336,4645885⟩,
  ⟨4412907,4645476⟩,
  ⟨4412479,4645067⟩,
  ⟨4412051,4644658⟩,
  ⟨4411623,4644250⟩,
  ⟨4411196,4643842⟩,
  ⟨4410769,4643435⟩,
  ⟨4410343,4643028⟩,
  ⟨4409917,4642621⟩,
  ⟨4409491,4642214⟩,
  ⟨4409066,4641808⟩,
  ⟨4408641,4641403⟩,
  ⟨4408216,4640997⟩,
  ⟨4407792,4640592⟩,
  ⟨4407368,4640188⟩,
  ⟨4406945,4639784⟩
]

theorem screenA109300Block00992_01024 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00992 screenA109300Boundary01024 screenA109300Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 81000 100 92 1800000 992 screenA109300Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA109300Rows00512_00576 : List CellEndpoint := screenA109300Rows00512_00544++screenA109300Rows00544_00576
theorem screenA109300Block00512_00576 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00512 screenA109300Boundary00576 screenA109300Rows00512_00576 :=
  screenA109300Block00512_00544.append screenA109300Block00544_00576

def screenA109300Rows00576_00640 : List CellEndpoint := screenA109300Rows00576_00608++screenA109300Rows00608_00640
theorem screenA109300Block00576_00640 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00576 screenA109300Boundary00640 screenA109300Rows00576_00640 :=
  screenA109300Block00576_00608.append screenA109300Block00608_00640

def screenA109300Rows00512_00640 : List CellEndpoint := screenA109300Rows00512_00576++screenA109300Rows00576_00640
theorem screenA109300Block00512_00640 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00512 screenA109300Boundary00640 screenA109300Rows00512_00640 :=
  screenA109300Block00512_00576.append screenA109300Block00576_00640

def screenA109300Rows00640_00704 : List CellEndpoint := screenA109300Rows00640_00672++screenA109300Rows00672_00704
theorem screenA109300Block00640_00704 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00640 screenA109300Boundary00704 screenA109300Rows00640_00704 :=
  screenA109300Block00640_00672.append screenA109300Block00672_00704

def screenA109300Rows00704_00768 : List CellEndpoint := screenA109300Rows00704_00736++screenA109300Rows00736_00768
theorem screenA109300Block00704_00768 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00704 screenA109300Boundary00768 screenA109300Rows00704_00768 :=
  screenA109300Block00704_00736.append screenA109300Block00736_00768

def screenA109300Rows00640_00768 : List CellEndpoint := screenA109300Rows00640_00704++screenA109300Rows00704_00768
theorem screenA109300Block00640_00768 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00640 screenA109300Boundary00768 screenA109300Rows00640_00768 :=
  screenA109300Block00640_00704.append screenA109300Block00704_00768

def screenA109300Rows00512_00768 : List CellEndpoint := screenA109300Rows00512_00640++screenA109300Rows00640_00768
theorem screenA109300Block00512_00768 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00512 screenA109300Boundary00768 screenA109300Rows00512_00768 :=
  screenA109300Block00512_00640.append screenA109300Block00640_00768

def screenA109300Rows00768_00832 : List CellEndpoint := screenA109300Rows00768_00800++screenA109300Rows00800_00832
theorem screenA109300Block00768_00832 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00768 screenA109300Boundary00832 screenA109300Rows00768_00832 :=
  screenA109300Block00768_00800.append screenA109300Block00800_00832

def screenA109300Rows00832_00896 : List CellEndpoint := screenA109300Rows00832_00864++screenA109300Rows00864_00896
theorem screenA109300Block00832_00896 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00832 screenA109300Boundary00896 screenA109300Rows00832_00896 :=
  screenA109300Block00832_00864.append screenA109300Block00864_00896

def screenA109300Rows00768_00896 : List CellEndpoint := screenA109300Rows00768_00832++screenA109300Rows00832_00896
theorem screenA109300Block00768_00896 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00768 screenA109300Boundary00896 screenA109300Rows00768_00896 :=
  screenA109300Block00768_00832.append screenA109300Block00832_00896

def screenA109300Rows00896_00960 : List CellEndpoint := screenA109300Rows00896_00928++screenA109300Rows00928_00960
theorem screenA109300Block00896_00960 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00896 screenA109300Boundary00960 screenA109300Rows00896_00960 :=
  screenA109300Block00896_00928.append screenA109300Block00928_00960

def screenA109300Rows00960_01024 : List CellEndpoint := screenA109300Rows00960_00992++screenA109300Rows00992_01024
theorem screenA109300Block00960_01024 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00960 screenA109300Boundary01024 screenA109300Rows00960_01024 :=
  screenA109300Block00960_00992.append screenA109300Block00992_01024

def screenA109300Rows00896_01024 : List CellEndpoint := screenA109300Rows00896_00960++screenA109300Rows00960_01024
theorem screenA109300Block00896_01024 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00896 screenA109300Boundary01024 screenA109300Rows00896_01024 :=
  screenA109300Block00896_00960.append screenA109300Block00960_01024

def screenA109300Rows00768_01024 : List CellEndpoint := screenA109300Rows00768_00896++screenA109300Rows00896_01024
theorem screenA109300Block00768_01024 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00768 screenA109300Boundary01024 screenA109300Rows00768_01024 :=
  screenA109300Block00768_00896.append screenA109300Block00896_01024

def screenA109300Rows00512_01024 : List CellEndpoint := screenA109300Rows00512_00768++screenA109300Rows00768_01024
theorem screenA109300Block00512_01024 : GridCertificateBlock screenA109300Parameters screenA109300Boundary00512 screenA109300Boundary01024 screenA109300Rows00512_01024 :=
  screenA109300Block00512_00768.append screenA109300Block00768_01024

end V8.RealModel.ScreenGrid
