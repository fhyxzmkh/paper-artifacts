import V8Math.ScreenA102700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA102700Rows00512_00544 : List CellEndpoint := [
  ⟨4684654,4905664⟩,
  ⟨4683857,4904898⟩,
  ⟨4683060,4904134⟩,
  ⟨4682265,4903371⟩,
  ⟨4681471,4902609⟩,
  ⟨4680679,4901848⟩,
  ⟨4679889,4901089⟩,
  ⟨4679099,4900332⟩,
  ⟨4678311,4899575⟩,
  ⟨4677525,4898820⟩,
  ⟨4676739,4898066⟩,
  ⟨4675956,4897314⟩,
  ⟨4675173,4896563⟩,
  ⟨4674392,4895813⟩,
  ⟨4673612,4895065⟩,
  ⟨4672834,4894318⟩,
  ⟨4672057,4893572⟩,
  ⟨4671281,4892828⟩,
  ⟨4670507,4892084⟩,
  ⟨4669734,4891343⟩,
  ⟨4668962,4890602⟩,
  ⟨4668192,4889863⟩,
  ⟨4667423,4889125⟩,
  ⟨4666655,4888388⟩,
  ⟨4665889,4887652⟩,
  ⟨4665124,4886918⟩,
  ⟨4664360,4886185⟩,
  ⟨4663598,4885454⟩,
  ⟨4662836,4884723⟩,
  ⟨4662077,4883994⟩,
  ⟨4661318,4883266⟩,
  ⟨4660561,4882540⟩
]

theorem screenA102700Block00512_00544 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00512 screenA102700Boundary00544 screenA102700Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 512 screenA102700Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00544_00576 : List CellEndpoint := [
  ⟨4659805,4881814⟩,
  ⟨4659050,4881090⟩,
  ⟨4658296,4880367⟩,
  ⟨4657544,4879645⟩,
  ⟨4656793,4878925⟩,
  ⟨4656044,4878205⟩,
  ⟨4655295,4877487⟩,
  ⟨4654548,4876770⟩,
  ⟨4653802,4876055⟩,
  ⟨4653057,4875340⟩,
  ⟨4652314,4874627⟩,
  ⟨4651571,4873915⟩,
  ⟨4650830,4873204⟩,
  ⟨4650091,4872494⟩,
  ⟨4649352,4871785⟩,
  ⟨4648615,4871078⟩,
  ⟨4647878,4870372⟩,
  ⟨4647143,4869667⟩,
  ⟨4646410,4868963⟩,
  ⟨4645677,4868260⟩,
  ⟨4644946,4867558⟩,
  ⟨4644215,4866858⟩,
  ⟨4643486,4866159⟩,
  ⟨4642759,4865461⟩,
  ⟨4642032,4864764⟩,
  ⟨4641306,4864068⟩,
  ⟨4640582,4863373⟩,
  ⟨4639859,4862679⟩,
  ⟨4639137,4861987⟩,
  ⟨4638416,4861295⟩,
  ⟨4637696,4860605⟩,
  ⟨4636978,4859916⟩
]

theorem screenA102700Block00544_00576 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00544 screenA102700Boundary00576 screenA102700Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 544 screenA102700Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00576_00608 : List CellEndpoint := [
  ⟨4636260,4859228⟩,
  ⟨4635544,4858541⟩,
  ⟨4634829,4857855⟩,
  ⟨4634115,4857170⟩,
  ⟨4633402,4856487⟩,
  ⟨4632690,4855804⟩,
  ⟨4631980,4855123⟩,
  ⟨4631270,4854442⟩,
  ⟨4630562,4853763⟩,
  ⟨4629855,4853085⟩,
  ⟨4629148,4852407⟩,
  ⟨4628443,4851731⟩,
  ⟨4627739,4851056⟩,
  ⟨4627037,4850382⟩,
  ⟨4626335,4849709⟩,
  ⟨4625634,4849037⟩,
  ⟨4624934,4848366⟩,
  ⟨4624236,4847697⟩,
  ⟨4623538,4847028⟩,
  ⟨4622842,4846360⟩,
  ⟨4622147,4845694⟩,
  ⟨4621453,4845028⟩,
  ⟨4620759,4844363⟩,
  ⟨4620067,4843700⟩,
  ⟨4619376,4843037⟩,
  ⟨4618686,4842376⟩,
  ⟨4617997,4841715⟩,
  ⟨4617309,4841055⟩,
  ⟨4616622,4840397⟩,
  ⟨4615937,4839739⟩,
  ⟨4615252,4839083⟩,
  ⟨4614568,4838427⟩
]

theorem screenA102700Block00576_00608 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00576 screenA102700Boundary00608 screenA102700Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 576 screenA102700Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00608_00640 : List CellEndpoint := [
  ⟨4613885,4837773⟩,
  ⟨4613204,4837119⟩,
  ⟨4612523,4836467⟩,
  ⟨4611843,4835815⟩,
  ⟨4611165,4835165⟩,
  ⟨4610487,4834515⟩,
  ⟨4609810,4833867⟩,
  ⟨4609135,4833219⟩,
  ⟨4608460,4832572⟩,
  ⟨4607787,4831927⟩,
  ⟨4607114,4831282⟩,
  ⟨4606442,4830638⟩,
  ⟨4605772,4829996⟩,
  ⟨4605102,4829354⟩,
  ⟨4604434,4828713⟩,
  ⟨4603766,4828073⟩,
  ⟨4603099,4827434⟩,
  ⟨4602434,4826796⟩,
  ⟨4601769,4826159⟩,
  ⟨4601105,4825523⟩,
  ⟨4600442,4824887⟩,
  ⟨4599781,4824253⟩,
  ⟨4599120,4823620⟩,
  ⟨4598460,4822987⟩,
  ⟨4597801,4822356⟩,
  ⟨4597143,4821725⟩,
  ⟨4596486,4821096⟩,
  ⟨4595830,4820467⟩,
  ⟨4595175,4819839⟩,
  ⟨4594520,4819212⟩,
  ⟨4593867,4818586⟩,
  ⟨4593215,4817961⟩
]

theorem screenA102700Block00608_00640 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00608 screenA102700Boundary00640 screenA102700Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 608 screenA102700Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00640_00672 : List CellEndpoint := [
  ⟨4592563,4817337⟩,
  ⟨4591913,4816714⟩,
  ⟨4591263,4816091⟩,
  ⟨4590615,4815470⟩,
  ⟨4589967,4814849⟩,
  ⟨4589320,4814229⟩,
  ⟨4588674,4813610⟩,
  ⟨4588030,4812992⟩,
  ⟨4587385,4812375⟩,
  ⟨4586742,4811759⟩,
  ⟨4586100,4811144⟩,
  ⟨4585459,4810529⟩,
  ⟨4584818,4809916⟩,
  ⟨4584179,4809303⟩,
  ⟨4583540,4808691⟩,
  ⟨4582903,4808080⟩,
  ⟨4582266,4807470⟩,
  ⟨4581630,4806861⟩,
  ⟨4580995,4806252⟩,
  ⟨4580361,4805645⟩,
  ⟨4579727,4805038⟩,
  ⟨4579095,4804432⟩,
  ⟨4578463,4803827⟩,
  ⟨4577833,4803223⟩,
  ⟨4577203,4802620⟩,
  ⟨4576574,4802017⟩,
  ⟨4575946,4801416⟩,
  ⟨4575319,4800815⟩,
  ⟨4574692,4800215⟩,
  ⟨4574067,4799616⟩,
  ⟨4573442,4799017⟩,
  ⟨4572818,4798420⟩
]

theorem screenA102700Block00640_00672 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00640 screenA102700Boundary00672 screenA102700Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 640 screenA102700Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00672_00704 : List CellEndpoint := [
  ⟨4572195,4797823⟩,
  ⟨4571573,4797227⟩,
  ⟨4570952,4796632⟩,
  ⟨4570332,4796038⟩,
  ⟨4569712,4795444⟩,
  ⟨4569093,4794852⟩,
  ⟨4568475,4794260⟩,
  ⟨4567858,4793669⟩,
  ⟨4567242,4793079⟩,
  ⟨4566627,4792489⟩,
  ⟨4566012,4791901⟩,
  ⟨4565398,4791313⟩,
  ⟨4564785,4790726⟩,
  ⟨4564173,4790140⟩,
  ⟨4563562,4789554⟩,
  ⟨4562951,4788969⟩,
  ⟨4562342,4788386⟩,
  ⟨4561733,4787802⟩,
  ⟨4561125,4787220⟩,
  ⟨4560518,4786639⟩,
  ⟨4559911,4786058⟩,
  ⟨4559305,4785478⟩,
  ⟨4558701,4784899⟩,
  ⟨4558096,4784320⟩,
  ⟨4557493,4783742⟩,
  ⟨4556891,4783166⟩,
  ⟨4556289,4782589⟩,
  ⟨4555688,4782014⟩,
  ⟨4555088,4781439⟩,
  ⟨4554489,4780865⟩,
  ⟨4553890,4780292⟩,
  ⟨4553292,4779720⟩
]

theorem screenA102700Block00672_00704 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00672 screenA102700Boundary00704 screenA102700Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 672 screenA102700Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00704_00736 : List CellEndpoint := [
  ⟨4552695,4779148⟩,
  ⟨4552099,4778577⟩,
  ⟨4551504,4778007⟩,
  ⟨4550909,4777438⟩,
  ⟨4550315,4776869⟩,
  ⟨4549722,4776301⟩,
  ⟨4549130,4775734⟩,
  ⟨4548538,4775168⟩,
  ⟨4547947,4774602⟩,
  ⟨4547357,4774037⟩,
  ⟨4546768,4773473⟩,
  ⟨4546179,4772909⟩,
  ⟨4545591,4772347⟩,
  ⟨4545004,4771785⟩,
  ⟨4544418,4771223⟩,
  ⟨4543832,4770663⟩,
  ⟨4543247,4770103⟩,
  ⟨4542663,4769544⟩,
  ⟨4542080,4768985⟩,
  ⟨4541497,4768427⟩,
  ⟨4540915,4767870⟩,
  ⟨4540334,4767314⟩,
  ⟨4539754,4766758⟩,
  ⟨4539174,4766203⟩,
  ⟨4538595,4765649⟩,
  ⟨4538017,4765096⟩,
  ⟨4537439,4764543⟩,
  ⟨4536862,4763991⟩,
  ⟨4536286,4763439⟩,
  ⟨4535711,4762889⟩,
  ⟨4535136,4762339⟩,
  ⟨4534562,4761789⟩
]

theorem screenA102700Block00704_00736 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00704 screenA102700Boundary00736 screenA102700Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 704 screenA102700Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00736_00768 : List CellEndpoint := [
  ⟨4533989,4761241⟩,
  ⟨4533417,4760693⟩,
  ⟨4532845,4760145⟩,
  ⟨4532274,4759599⟩,
  ⟨4531703,4759053⟩,
  ⟨4531133,4758508⟩,
  ⟨4530565,4757963⟩,
  ⟨4529996,4757419⟩,
  ⟨4529429,4756876⟩,
  ⟨4528862,4756333⟩,
  ⟨4528296,4755791⟩,
  ⟨4527730,4755250⟩,
  ⟨4527165,4754710⟩,
  ⟨4526601,4754170⟩,
  ⟨4526038,4753631⟩,
  ⟨4525475,4753092⟩,
  ⟨4524913,4752554⟩,
  ⟨4524351,4752017⟩,
  ⟨4523791,4751480⟩,
  ⟨4523231,4750944⟩,
  ⟨4522671,4750409⟩,
  ⟨4522113,4749875⟩,
  ⟨4521555,4749341⟩,
  ⟨4520997,4748807⟩,
  ⟨4520441,4748275⟩,
  ⟨4519885,4747743⟩,
  ⟨4519329,4747211⟩,
  ⟨4518775,4746680⟩,
  ⟨4518221,4746150⟩,
  ⟨4517667,4745621⟩,
  ⟨4517114,4745092⟩,
  ⟨4516562,4744564⟩
]

theorem screenA102700Block00736_00768 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00736 screenA102700Boundary00768 screenA102700Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 736 screenA102700Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00768_00800 : List CellEndpoint := [
  ⟨4516011,4744036⟩,
  ⟨4515460,4743509⟩,
  ⟨4514910,4742983⟩,
  ⟨4514361,4742457⟩,
  ⟨4513812,4741932⟩,
  ⟨4513264,4741408⟩,
  ⟨4512717,4740884⟩,
  ⟨4512170,4740361⟩,
  ⟨4511624,4739839⟩,
  ⟨4511078,4739317⟩,
  ⟨4510533,4738795⟩,
  ⟨4509989,4738275⟩,
  ⟨4509445,4737755⟩,
  ⟨4508902,4737235⟩,
  ⟨4508360,4736716⟩,
  ⟨4507818,4736198⟩,
  ⟨4507277,4735680⟩,
  ⟨4506737,4735163⟩,
  ⟨4506197,4734647⟩,
  ⟨4505658,4734131⟩,
  ⟨4505119,4733616⟩,
  ⟨4504581,4733101⟩,
  ⟨4504044,4732587⟩,
  ⟨4503507,4732074⟩,
  ⟨4502971,4731561⟩,
  ⟨4502435,4731049⟩,
  ⟨4501900,4730537⟩,
  ⟨4501366,4730026⟩,
  ⟨4500833,4729516⟩,
  ⟨4500300,4729006⟩,
  ⟨4499767,4728497⟩,
  ⟨4499235,4727988⟩
]

theorem screenA102700Block00768_00800 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00768 screenA102700Boundary00800 screenA102700Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 768 screenA102700Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00800_00832 : List CellEndpoint := [
  ⟨4498704,4727480⟩,
  ⟨4498174,4726973⟩,
  ⟨4497644,4726466⟩,
  ⟨4497114,4725959⟩,
  ⟨4496585,4725454⟩,
  ⟨4496057,4724948⟩,
  ⟨4495530,4724444⟩,
  ⟨4495003,4723940⟩,
  ⟨4494476,4723436⟩,
  ⟨4493950,4722933⟩,
  ⟨4493425,4722431⟩,
  ⟨4492900,4721929⟩,
  ⟨4492376,4721428⟩,
  ⟨4491853,4720928⟩,
  ⟨4491330,4720428⟩,
  ⟨4490808,4719928⟩,
  ⟨4490286,4719429⟩,
  ⟨4489765,4718931⟩,
  ⟨4489244,4718433⟩,
  ⟨4488725,4717936⟩,
  ⟨4488205,4717439⟩,
  ⟨4487686,4716943⟩,
  ⟨4487168,4716448⟩,
  ⟨4486651,4715953⟩,
  ⟨4486133,4715458⟩,
  ⟨4485617,4714964⟩,
  ⟨4485101,4714471⟩,
  ⟨4484586,4713978⟩,
  ⟨4484071,4713486⟩,
  ⟨4483557,4712994⟩,
  ⟨4483043,4712503⟩,
  ⟨4482530,4712012⟩
]

theorem screenA102700Block00800_00832 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00800 screenA102700Boundary00832 screenA102700Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 800 screenA102700Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00832_00864 : List CellEndpoint := [
  ⟨4482017,4711522⟩,
  ⟨4481505,4711033⟩,
  ⟨4480994,4710544⟩,
  ⟨4480483,4710055⟩,
  ⟨4479973,4709568⟩,
  ⟨4479463,4709080⟩,
  ⟨4478954,4708593⟩,
  ⟨4478445,4708107⟩,
  ⟨4477937,4707621⟩,
  ⟨4477430,4707136⟩,
  ⟨4476923,4706651⟩,
  ⟨4476416,4706167⟩,
  ⟨4475910,4705684⟩,
  ⟨4475405,4705200⟩,
  ⟨4474900,4704718⟩,
  ⟨4474396,4704236⟩,
  ⟨4473892,4703754⟩,
  ⟨4473389,4703273⟩,
  ⟨4472886,4702793⟩,
  ⟨4472384,4702313⟩,
  ⟨4471883,4701833⟩,
  ⟨4471382,4701354⟩,
  ⟨4470881,4700876⟩,
  ⟨4470381,4700398⟩,
  ⟨4469882,4699921⟩,
  ⟨4469383,4699444⟩,
  ⟨4468885,4698967⟩,
  ⟨4468387,4698492⟩,
  ⟨4467890,4698016⟩,
  ⟨4467393,4697541⟩,
  ⟨4466896,4697067⟩,
  ⟨4466401,4696593⟩
]

theorem screenA102700Block00832_00864 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00832 screenA102700Boundary00864 screenA102700Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 832 screenA102700Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00864_00896 : List CellEndpoint := [
  ⟨4465906,4696120⟩,
  ⟨4465411,4695647⟩,
  ⟨4464917,4695175⟩,
  ⟨4464423,4694703⟩,
  ⟨4463930,4694232⟩,
  ⟨4463437,4693761⟩,
  ⟨4462945,4693290⟩,
  ⟨4462454,4692821⟩,
  ⟨4461963,4692351⟩,
  ⟨4461472,4691882⟩,
  ⟨4460982,4691414⟩,
  ⟨4460493,4690946⟩,
  ⟨4460004,4690479⟩,
  ⟨4459515,4690012⟩,
  ⟨4459027,4689546⟩,
  ⟨4458540,4689080⟩,
  ⟨4458053,4688614⟩,
  ⟨4457566,4688149⟩,
  ⟨4457080,4687685⟩,
  ⟨4456595,4687221⟩,
  ⟨4456110,4686757⟩,
  ⟨4455625,4686294⟩,
  ⟨4455141,4685832⟩,
  ⟨4454658,4685370⟩,
  ⟨4454175,4684908⟩,
  ⟨4453692,4684447⟩,
  ⟨4453210,4683987⟩,
  ⟨4452729,4683527⟩,
  ⟨4452248,4683067⟩,
  ⟨4451767,4682608⟩,
  ⟨4451287,4682149⟩,
  ⟨4450808,4681691⟩
]

theorem screenA102700Block00864_00896 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00864 screenA102700Boundary00896 screenA102700Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 864 screenA102700Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00896_00928 : List CellEndpoint := [
  ⟨4450328,4681233⟩,
  ⟨4449850,4680776⟩,
  ⟨4449372,4680319⟩,
  ⟨4448894,4679863⟩,
  ⟨4448417,4679407⟩,
  ⟨4447940,4678951⟩,
  ⟨4447464,4678496⟩,
  ⟨4446989,4678042⟩,
  ⟨4446513,4677588⟩,
  ⟨4446039,4677134⟩,
  ⟨4445564,4676681⟩,
  ⟨4445091,4676228⟩,
  ⟨4444617,4675776⟩,
  ⟨4444145,4675325⟩,
  ⟨4443672,4674873⟩,
  ⟨4443200,4674422⟩,
  ⟨4442729,4673972⟩,
  ⟨4442258,4673522⟩,
  ⟨4441788,4673073⟩,
  ⟨4441318,4672624⟩,
  ⟨4440848,4672175⟩,
  ⟨4440379,4671727⟩,
  ⟨4439910,4671279⟩,
  ⟨4439442,4670832⟩,
  ⟨4438975,4670385⟩,
  ⟨4438507,4669939⟩,
  ⟨4438041,4669493⟩,
  ⟨4437574,4669048⟩,
  ⟨4437109,4668603⟩,
  ⟨4436643,4668158⟩,
  ⟨4436178,4667714⟩,
  ⟨4435714,4667270⟩
]

theorem screenA102700Block00896_00928 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00896 screenA102700Boundary00928 screenA102700Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 896 screenA102700Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00928_00960 : List CellEndpoint := [
  ⟨4435250,4666827⟩,
  ⟨4434786,4666384⟩,
  ⟨4434323,4665942⟩,
  ⟨4433861,4665500⟩,
  ⟨4433398,4665059⟩,
  ⟨4432937,4664618⟩,
  ⟨4432475,4664177⟩,
  ⟨4432015,4663737⟩,
  ⟨4431554,4663297⟩,
  ⟨4431094,4662858⟩,
  ⟨4430635,4662419⟩,
  ⟨4430176,4661980⟩,
  ⟨4429717,4661542⟩,
  ⟨4429259,4661105⟩,
  ⟨4428801,4660668⟩,
  ⟨4428344,4660231⟩,
  ⟨4427887,4659795⟩,
  ⟨4427431,4659359⟩,
  ⟨4426975,4658923⟩,
  ⟨4426519,4658488⟩,
  ⟨4426064,4658053⟩,
  ⟨4425610,4657619⟩,
  ⟨4425155,4657185⟩,
  ⟨4424702,4656752⟩,
  ⟨4424248,4656319⟩,
  ⟨4423795,4655887⟩,
  ⟨4423343,4655455⟩,
  ⟨4422891,4655023⟩,
  ⟨4422439,4654592⟩,
  ⟨4421988,4654161⟩,
  ⟨4421537,4653730⟩,
  ⟨4421087,4653300⟩
]

theorem screenA102700Block00928_00960 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00928 screenA102700Boundary00960 screenA102700Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 928 screenA102700Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00960_00992 : List CellEndpoint := [
  ⟨4420637,4652871⟩,
  ⟨4420188,4652441⟩,
  ⟨4419739,4652013⟩,
  ⟨4419290,4651584⟩,
  ⟨4418842,4651156⟩,
  ⟨4418394,4650729⟩,
  ⟨4417947,4650301⟩,
  ⟨4417500,4649875⟩,
  ⟨4417053,4649448⟩,
  ⟨4416607,4649022⟩,
  ⟨4416162,4648597⟩,
  ⟨4415716,4648171⟩,
  ⟨4415271,4647747⟩,
  ⟨4414827,4647322⟩,
  ⟨4414383,4646898⟩,
  ⟨4413939,4646475⟩,
  ⟨4413496,4646052⟩,
  ⟨4413053,4645629⟩,
  ⟨4412611,4645207⟩,
  ⟨4412169,4644785⟩,
  ⟨4411728,4644363⟩,
  ⟨4411286,4643942⟩,
  ⟨4410846,4643521⟩,
  ⟨4410405,4643101⟩,
  ⟨4409966,4642681⟩,
  ⟨4409526,4642261⟩,
  ⟨4409087,4641842⟩,
  ⟨4408648,4641423⟩,
  ⟨4408210,4641005⟩,
  ⟨4407772,4640587⟩,
  ⟨4407335,4640169⟩,
  ⟨4406898,4639752⟩
]

theorem screenA102700Block00960_00992 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00960 screenA102700Boundary00992 screenA102700Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 960 screenA102700Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00992_01024 : List CellEndpoint := [
  ⟨4406461,4639335⟩,
  ⟨4406025,4638918⟩,
  ⟨4405589,4638502⟩,
  ⟨4405153,4638086⟩,
  ⟨4404718,4637671⟩,
  ⟨4404284,4637256⟩,
  ⟨4403849,4636841⟩,
  ⟨4403415,4636427⟩,
  ⟨4402982,4636013⟩,
  ⟨4402549,4635600⟩,
  ⟨4402116,4635187⟩,
  ⟨4401684,4634774⟩,
  ⟨4401252,4634362⟩,
  ⟨4400820,4633950⟩,
  ⟨4400389,4633538⟩,
  ⟨4399958,4633127⟩,
  ⟨4399528,4632716⟩,
  ⟨4399098,4632306⟩,
  ⟨4398668,4631896⟩,
  ⟨4398239,4631486⟩,
  ⟨4397810,4631077⟩,
  ⟨4397382,4630668⟩,
  ⟨4396954,4630259⟩,
  ⟨4396526,4629851⟩,
  ⟨4396099,4629443⟩,
  ⟨4395672,4629036⟩,
  ⟨4395246,4628629⟩,
  ⟨4394819,4628222⟩,
  ⟨4394394,4627816⟩,
  ⟨4393968,4627410⟩,
  ⟨4393543,4627004⟩,
  ⟨4393119,4626599⟩
]

theorem screenA102700Block00992_01024 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00992 screenA102700Boundary01024 screenA102700Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 76000 100 92 1800000 992 screenA102700Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA102700Rows00512_00576 : List CellEndpoint := screenA102700Rows00512_00544++screenA102700Rows00544_00576
theorem screenA102700Block00512_00576 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00512 screenA102700Boundary00576 screenA102700Rows00512_00576 :=
  screenA102700Block00512_00544.append screenA102700Block00544_00576

def screenA102700Rows00576_00640 : List CellEndpoint := screenA102700Rows00576_00608++screenA102700Rows00608_00640
theorem screenA102700Block00576_00640 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00576 screenA102700Boundary00640 screenA102700Rows00576_00640 :=
  screenA102700Block00576_00608.append screenA102700Block00608_00640

def screenA102700Rows00512_00640 : List CellEndpoint := screenA102700Rows00512_00576++screenA102700Rows00576_00640
theorem screenA102700Block00512_00640 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00512 screenA102700Boundary00640 screenA102700Rows00512_00640 :=
  screenA102700Block00512_00576.append screenA102700Block00576_00640

def screenA102700Rows00640_00704 : List CellEndpoint := screenA102700Rows00640_00672++screenA102700Rows00672_00704
theorem screenA102700Block00640_00704 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00640 screenA102700Boundary00704 screenA102700Rows00640_00704 :=
  screenA102700Block00640_00672.append screenA102700Block00672_00704

def screenA102700Rows00704_00768 : List CellEndpoint := screenA102700Rows00704_00736++screenA102700Rows00736_00768
theorem screenA102700Block00704_00768 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00704 screenA102700Boundary00768 screenA102700Rows00704_00768 :=
  screenA102700Block00704_00736.append screenA102700Block00736_00768

def screenA102700Rows00640_00768 : List CellEndpoint := screenA102700Rows00640_00704++screenA102700Rows00704_00768
theorem screenA102700Block00640_00768 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00640 screenA102700Boundary00768 screenA102700Rows00640_00768 :=
  screenA102700Block00640_00704.append screenA102700Block00704_00768

def screenA102700Rows00512_00768 : List CellEndpoint := screenA102700Rows00512_00640++screenA102700Rows00640_00768
theorem screenA102700Block00512_00768 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00512 screenA102700Boundary00768 screenA102700Rows00512_00768 :=
  screenA102700Block00512_00640.append screenA102700Block00640_00768

def screenA102700Rows00768_00832 : List CellEndpoint := screenA102700Rows00768_00800++screenA102700Rows00800_00832
theorem screenA102700Block00768_00832 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00768 screenA102700Boundary00832 screenA102700Rows00768_00832 :=
  screenA102700Block00768_00800.append screenA102700Block00800_00832

def screenA102700Rows00832_00896 : List CellEndpoint := screenA102700Rows00832_00864++screenA102700Rows00864_00896
theorem screenA102700Block00832_00896 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00832 screenA102700Boundary00896 screenA102700Rows00832_00896 :=
  screenA102700Block00832_00864.append screenA102700Block00864_00896

def screenA102700Rows00768_00896 : List CellEndpoint := screenA102700Rows00768_00832++screenA102700Rows00832_00896
theorem screenA102700Block00768_00896 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00768 screenA102700Boundary00896 screenA102700Rows00768_00896 :=
  screenA102700Block00768_00832.append screenA102700Block00832_00896

def screenA102700Rows00896_00960 : List CellEndpoint := screenA102700Rows00896_00928++screenA102700Rows00928_00960
theorem screenA102700Block00896_00960 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00896 screenA102700Boundary00960 screenA102700Rows00896_00960 :=
  screenA102700Block00896_00928.append screenA102700Block00928_00960

def screenA102700Rows00960_01024 : List CellEndpoint := screenA102700Rows00960_00992++screenA102700Rows00992_01024
theorem screenA102700Block00960_01024 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00960 screenA102700Boundary01024 screenA102700Rows00960_01024 :=
  screenA102700Block00960_00992.append screenA102700Block00992_01024

def screenA102700Rows00896_01024 : List CellEndpoint := screenA102700Rows00896_00960++screenA102700Rows00960_01024
theorem screenA102700Block00896_01024 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00896 screenA102700Boundary01024 screenA102700Rows00896_01024 :=
  screenA102700Block00896_00960.append screenA102700Block00960_01024

def screenA102700Rows00768_01024 : List CellEndpoint := screenA102700Rows00768_00896++screenA102700Rows00896_01024
theorem screenA102700Block00768_01024 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00768 screenA102700Boundary01024 screenA102700Rows00768_01024 :=
  screenA102700Block00768_00896.append screenA102700Block00896_01024

def screenA102700Rows00512_01024 : List CellEndpoint := screenA102700Rows00512_00768++screenA102700Rows00768_01024
theorem screenA102700Block00512_01024 : GridCertificateBlock screenA102700Parameters screenA102700Boundary00512 screenA102700Boundary01024 screenA102700Rows00512_01024 :=
  screenA102700Block00512_00768.append screenA102700Block00768_01024

end V8.RealModel.ScreenGrid
