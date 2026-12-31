import V8Math.ScreenA106600Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA106600Rows00512_00544 : List CellEndpoint := [
  ⟨4692578,4913257⟩,
  ⟨4691782,4912492⟩,
  ⟨4690986,4911729⟩,
  ⟨4690193,4910967⟩,
  ⟨4689400,4910206⟩,
  ⟨4688609,4909446⟩,
  ⟨4687820,4908688⟩,
  ⟨4687032,4907932⟩,
  ⟨4686245,4907176⟩,
  ⟨4685460,4906423⟩,
  ⟨4684676,4905670⟩,
  ⟨4683893,4904919⟩,
  ⟨4683112,4904169⟩,
  ⟨4682332,4903420⟩,
  ⟨4681553,4902673⟩,
  ⟨4680776,4901927⟩,
  ⟨4680000,4901182⟩,
  ⟨4679226,4900439⟩,
  ⟨4678453,4899697⟩,
  ⟨4677681,4898956⟩,
  ⟨4676911,4898216⟩,
  ⟨4676141,4897478⟩,
  ⟨4675374,4896741⟩,
  ⟨4674607,4896005⟩,
  ⟨4673842,4895271⟩,
  ⟨4673078,4894538⟩,
  ⟨4672316,4893806⟩,
  ⟨4671554,4893075⟩,
  ⟨4670794,4892346⟩,
  ⟨4670036,4891618⟩,
  ⟨4669278,4890891⟩,
  ⟨4668522,4890166⟩
]

theorem screenA106600Block00512_00544 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00512 screenA106600Boundary00544 screenA106600Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 512 screenA106600Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00544_00576 : List CellEndpoint := [
  ⟨4667767,4889441⟩,
  ⟨4667014,4888718⟩,
  ⟨4666262,4887996⟩,
  ⟨4665511,4887275⟩,
  ⟨4664761,4886556⟩,
  ⟨4664012,4885838⟩,
  ⟨4663265,4885121⟩,
  ⟨4662519,4884405⟩,
  ⟨4661774,4883690⟩,
  ⟨4661031,4882977⟩,
  ⟨4660288,4882264⟩,
  ⟨4659547,4881553⟩,
  ⟨4658807,4880843⟩,
  ⟨4658069,4880135⟩,
  ⟨4657331,4879427⟩,
  ⟨4656595,4878721⟩,
  ⟨4655860,4878015⟩,
  ⟨4655126,4877311⟩,
  ⟨4654394,4876609⟩,
  ⟨4653662,4875907⟩,
  ⟨4652932,4875206⟩,
  ⟨4652203,4874507⟩,
  ⟨4651475,4873809⟩,
  ⟨4650748,4873111⟩,
  ⟨4650023,4872415⟩,
  ⟨4649298,4871721⟩,
  ⟨4648575,4871027⟩,
  ⟨4647853,4870334⟩,
  ⟨4647132,4869643⟩,
  ⟨4646413,4868952⟩,
  ⟨4645694,4868263⟩,
  ⟨4644977,4867575⟩
]

theorem screenA106600Block00544_00576 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00544 screenA106600Boundary00576 screenA106600Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 544 screenA106600Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00576_00608 : List CellEndpoint := [
  ⟨4644261,4866888⟩,
  ⟨4643545,4866202⟩,
  ⟨4642831,4865517⟩,
  ⟨4642119,4864833⟩,
  ⟨4641407,4864151⟩,
  ⟨4640696,4863469⟩,
  ⟨4639987,4862788⟩,
  ⟨4639278,4862109⟩,
  ⟨4638571,4861431⟩,
  ⟨4637865,4860753⟩,
  ⟨4637160,4860077⟩,
  ⟨4636456,4859402⟩,
  ⟨4635753,4858728⟩,
  ⟨4635051,4858055⟩,
  ⟨4634351,4857383⟩,
  ⟨4633651,4856712⟩,
  ⟨4632953,4856042⟩,
  ⟨4632255,4855374⟩,
  ⟨4631559,4854706⟩,
  ⟨4630864,4854039⟩,
  ⟨4630169,4853373⟩,
  ⟨4629476,4852709⟩,
  ⟨4628784,4852045⟩,
  ⟨4628093,4851382⟩,
  ⟨4627403,4850721⟩,
  ⟨4626714,4850060⟩,
  ⟨4626026,4849401⟩,
  ⟨4625340,4848742⟩,
  ⟨4624654,4848085⟩,
  ⟨4623969,4847428⟩,
  ⟨4623285,4846773⟩,
  ⟨4622603,4846118⟩
]

theorem screenA106600Block00576_00608 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00576 screenA106600Boundary00608 screenA106600Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 576 screenA106600Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00608_00640 : List CellEndpoint := [
  ⟨4621921,4845464⟩,
  ⟨4621241,4844812⟩,
  ⟨4620561,4844160⟩,
  ⟨4619882,4843510⟩,
  ⟨4619205,4842860⟩,
  ⟨4618528,4842212⟩,
  ⟨4617853,4841564⟩,
  ⟨4617178,4840917⟩,
  ⟨4616505,4840272⟩,
  ⟨4615832,4839627⟩,
  ⟨4615161,4838983⟩,
  ⟨4614490,4838340⟩,
  ⟨4613821,4837698⟩,
  ⟨4613152,4837058⟩,
  ⟨4612485,4836418⟩,
  ⟨4611818,4835779⟩,
  ⟨4611152,4835141⟩,
  ⟨4610488,4834504⟩,
  ⟨4609824,4833867⟩,
  ⟨4609161,4833232⟩,
  ⟨4608500,4832598⟩,
  ⟨4607839,4831965⟩,
  ⟨4607179,4831332⟩,
  ⟨4606520,4830701⟩,
  ⟨4605863,4830070⟩,
  ⟨4605206,4829440⟩,
  ⟨4604550,4828812⟩,
  ⟨4603895,4828184⟩,
  ⟨4603241,4827557⟩,
  ⟨4602587,4826931⟩,
  ⟨4601935,4826306⟩,
  ⟨4601284,4825682⟩
]

theorem screenA106600Block00608_00640 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00608 screenA106600Boundary00640 screenA106600Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 608 screenA106600Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00640_00672 : List CellEndpoint := [
  ⟨4600634,4825059⟩,
  ⟨4599984,4824436⟩,
  ⟨4599336,4823815⟩,
  ⟨4598688,4823194⟩,
  ⟨4598041,4822574⟩,
  ⟨4597396,4821956⟩,
  ⟨4596751,4821338⟩,
  ⟨4596107,4820721⟩,
  ⟨4595464,4820104⟩,
  ⟨4594822,4819489⟩,
  ⟨4594181,4818875⟩,
  ⟨4593541,4818261⟩,
  ⟨4592901,4817649⟩,
  ⟨4592263,4817037⟩,
  ⟨4591625,4816426⟩,
  ⟨4590988,4815816⟩,
  ⟨4590353,4815207⟩,
  ⟨4589718,4814598⟩,
  ⟨4589084,4813991⟩,
  ⟨4588451,4813384⟩,
  ⟨4587818,4812778⟩,
  ⟨4587187,4812173⟩,
  ⟨4586556,4811569⟩,
  ⟨4585927,4810966⟩,
  ⟨4585298,4810363⟩,
  ⟨4584670,4809762⟩,
  ⟨4584043,4809161⟩,
  ⟨4583417,4808561⟩,
  ⟨4582791,4807962⟩,
  ⟨4582167,4807364⟩,
  ⟨4581543,4806766⟩,
  ⟨4580920,4806170⟩
]

theorem screenA106600Block00640_00672 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00640 screenA106600Boundary00672 screenA106600Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 640 screenA106600Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00672_00704 : List CellEndpoint := [
  ⟨4580299,4805574⟩,
  ⟨4579677,4804979⟩,
  ⟨4579057,4804385⟩,
  ⟨4578438,4803791⟩,
  ⟨4577819,4803199⟩,
  ⟨4577202,4802607⟩,
  ⟨4576585,4802016⟩,
  ⟨4575969,4801426⟩,
  ⟨4575353,4800837⟩,
  ⟨4574739,4800248⟩,
  ⟨4574125,4799660⟩,
  ⟨4573513,4799073⟩,
  ⟨4572901,4798487⟩,
  ⟨4572290,4797902⟩,
  ⟨4571679,4797317⟩,
  ⟨4571070,4796734⟩,
  ⟨4570461,4796151⟩,
  ⟨4569853,4795568⟩,
  ⟨4569246,4794987⟩,
  ⟨4568640,4794406⟩,
  ⟨4568034,4793826⟩,
  ⟨4567430,4793247⟩,
  ⟨4566826,4792669⟩,
  ⟨4566223,4792091⟩,
  ⟨4565620,4791514⟩,
  ⟨4565019,4790938⟩,
  ⟨4564418,4790363⟩,
  ⟨4563818,4789789⟩,
  ⟨4563219,4789215⟩,
  ⟨4562621,4788642⟩,
  ⟨4562023,4788069⟩,
  ⟨4561427,4787498⟩
]

theorem screenA106600Block00672_00704 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00672 screenA106600Boundary00704 screenA106600Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 672 screenA106600Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00704_00736 : List CellEndpoint := [
  ⟨4560831,4786927⟩,
  ⟨4560235,4786357⟩,
  ⟨4559641,4785788⟩,
  ⟨4559047,4785219⟩,
  ⟨4558454,4784652⟩,
  ⟨4557862,4784085⟩,
  ⟨4557271,4783518⟩,
  ⟨4556680,4782953⟩,
  ⟨4556090,4782388⟩,
  ⟨4555501,4781824⟩,
  ⟨4554913,4781260⟩,
  ⟨4554325,4780698⟩,
  ⟨4553738,4780136⟩,
  ⟨4553152,4779575⟩,
  ⟨4552567,4779014⟩,
  ⟨4551982,4778454⟩,
  ⟨4551398,4777895⟩,
  ⟨4550815,4777337⟩,
  ⟨4550232,4776779⟩,
  ⟨4549651,4776222⟩,
  ⟨4549070,4775666⟩,
  ⟨4548490,4775111⟩,
  ⟨4547910,4774556⟩,
  ⟨4547331,4774002⟩,
  ⟨4546753,4773448⟩,
  ⟨4546176,4772896⟩,
  ⟨4545599,4772344⟩,
  ⟨4545024,4771793⟩,
  ⟨4544448,4771242⟩,
  ⟨4543874,4770692⟩,
  ⟨4543300,4770143⟩,
  ⟨4542727,4769594⟩
]

theorem screenA106600Block00704_00736 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00704 screenA106600Boundary00736 screenA106600Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 704 screenA106600Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00736_00768 : List CellEndpoint := [
  ⟨4542155,4769046⟩,
  ⟨4541583,4768499⟩,
  ⟨4541013,4767953⟩,
  ⟨4540442,4767407⟩,
  ⟨4539873,4766862⟩,
  ⟨4539304,4766318⟩,
  ⟨4538736,4765774⟩,
  ⟨4538169,4765231⟩,
  ⟨4537602,4764688⟩,
  ⟨4537036,4764147⟩,
  ⟨4536471,4763606⟩,
  ⟨4535906,4763065⟩,
  ⟨4535343,4762525⟩,
  ⟨4534779,4761986⟩,
  ⟨4534217,4761448⟩,
  ⟨4533655,4760910⟩,
  ⟨4533094,4760373⟩,
  ⟨4532533,4759837⟩,
  ⟨4531974,4759301⟩,
  ⟨4531414,4758766⟩,
  ⟨4530856,4758232⟩,
  ⟨4530298,4757698⟩,
  ⟨4529741,4757165⟩,
  ⟨4529185,4756632⟩,
  ⟨4528629,4756100⟩,
  ⟨4528074,4755569⟩,
  ⟨4527520,4755038⟩,
  ⟨4526966,4754508⟩,
  ⟨4526413,4753979⟩,
  ⟨4525860,4753451⟩,
  ⟨4525309,4752923⟩,
  ⟨4524757,4752395⟩
]

theorem screenA106600Block00736_00768 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00736 screenA106600Boundary00768 screenA106600Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 736 screenA106600Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00768_00800 : List CellEndpoint := [
  ⟨4524207,4751868⟩,
  ⟨4523657,4751342⟩,
  ⟨4523108,4750817⟩,
  ⟨4522560,4750292⟩,
  ⟨4522012,4749768⟩,
  ⟨4521464,4749244⟩,
  ⟨4520918,4748721⟩,
  ⟨4520372,4748199⟩,
  ⟨4519827,4747677⟩,
  ⟨4519282,4747156⟩,
  ⟨4518738,4746635⟩,
  ⟨4518195,4746116⟩,
  ⟨4517652,4745596⟩,
  ⟨4517110,4745078⟩,
  ⟨4516569,4744560⟩,
  ⟨4516028,4744042⟩,
  ⟨4515487,4743525⟩,
  ⟨4514948,4743009⟩,
  ⟨4514409,4742493⟩,
  ⟨4513871,4741978⟩,
  ⟨4513333,4741464⟩,
  ⟨4512796,4740950⟩,
  ⟨4512260,4740437⟩,
  ⟨4511724,4739924⟩,
  ⟨4511188,4739412⟩,
  ⟨4510654,4738901⟩,
  ⟨4510120,4738390⟩,
  ⟨4509587,4737880⟩,
  ⟨4509054,4737370⟩,
  ⟨4508522,4736861⟩,
  ⟨4507990,4736353⟩,
  ⟨4507459,4735845⟩
]

theorem screenA106600Block00768_00800 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00768 screenA106600Boundary00800 screenA106600Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 768 screenA106600Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00800_00832 : List CellEndpoint := [
  ⟨4506929,4735337⟩,
  ⟨4506399,4734831⟩,
  ⟨4505870,4734325⟩,
  ⟨4505342,4733819⟩,
  ⟨4504814,4733314⟩,
  ⟨4504286,4732810⟩,
  ⟨4503760,4732306⟩,
  ⟨4503234,4731803⟩,
  ⟨4502708,4731300⟩,
  ⟨4502183,4730798⟩,
  ⟨4501659,4730296⟩,
  ⟨4501135,4729795⟩,
  ⟨4500612,4729295⟩,
  ⟨4500089,4728795⟩,
  ⟨4499567,4728296⟩,
  ⟨4499046,4727797⟩,
  ⟨4498525,4727299⟩,
  ⟨4498005,4726802⟩,
  ⟨4497485,4726305⟩,
  ⟨4496966,4725808⟩,
  ⟨4496448,4725312⟩,
  ⟨4495930,4724817⟩,
  ⟨4495412,4724322⟩,
  ⟨4494896,4723828⟩,
  ⟨4494379,4723334⟩,
  ⟨4493864,4722841⟩,
  ⟨4493349,4722348⟩,
  ⟨4492834,4721856⟩,
  ⟨4492320,4721365⟩,
  ⟨4491807,4720874⟩,
  ⟨4491294,4720384⟩,
  ⟨4490782,4719894⟩
]

theorem screenA106600Block00800_00832 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00800 screenA106600Boundary00832 screenA106600Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 800 screenA106600Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00832_00864 : List CellEndpoint := [
  ⟨4490270,4719404⟩,
  ⟨4489759,4718916⟩,
  ⟨4489249,4718428⟩,
  ⟨4488739,4717940⟩,
  ⟨4488229,4717453⟩,
  ⟨4487720,4716966⟩,
  ⟨4487212,4716480⟩,
  ⟨4486704,4715994⟩,
  ⟨4486197,4715509⟩,
  ⟨4485690,4715025⟩,
  ⟨4485184,4714541⟩,
  ⟨4484679,4714058⟩,
  ⟨4484174,4713575⟩,
  ⟨4483669,4713092⟩,
  ⟨4483165,4712610⟩,
  ⟨4482662,4712129⟩,
  ⟨4482159,4711648⟩,
  ⟨4481657,4711168⟩,
  ⟨4481155,4710688⟩,
  ⟨4480654,4710209⟩,
  ⟨4480153,4709730⟩,
  ⟨4479653,4709252⟩,
  ⟨4479153,4708774⟩,
  ⟨4478654,4708297⟩,
  ⟨4478155,4707821⟩,
  ⟨4477657,4707345⟩,
  ⟨4477160,4706869⟩,
  ⟨4476663,4706394⟩,
  ⟨4476166,4705919⟩,
  ⟨4475670,4705445⟩,
  ⟨4475175,4704971⟩,
  ⟨4474680,4704498⟩
]

theorem screenA106600Block00832_00864 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00832 screenA106600Boundary00864 screenA106600Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 832 screenA106600Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00864_00896 : List CellEndpoint := [
  ⟨4474186,4704026⟩,
  ⟨4473692,4703554⟩,
  ⟨4473199,4703082⟩,
  ⟨4472706,4702611⟩,
  ⟨4472214,4702140⟩,
  ⟨4471722,4701670⟩,
  ⟨4471231,4701201⟩,
  ⟨4470740,4700732⟩,
  ⟨4470250,4700263⟩,
  ⟨4469760,4699795⟩,
  ⟨4469271,4699327⟩,
  ⟨4468782,4698860⟩,
  ⟨4468294,4698393⟩,
  ⟨4467806,4697927⟩,
  ⟨4467319,4697462⟩,
  ⟨4466832,4696997⟩,
  ⟨4466346,4696532⟩,
  ⟨4465860,4696068⟩,
  ⟨4465375,4695604⟩,
  ⟨4464891,4695141⟩,
  ⟨4464407,4694678⟩,
  ⟨4463923,4694216⟩,
  ⟨4463440,4693754⟩,
  ⟨4462957,4693293⟩,
  ⟨4462475,4692832⟩,
  ⟨4461993,4692371⟩,
  ⟨4461512,4691912⟩,
  ⟨4461031,4691452⟩,
  ⟨4460551,4690993⟩,
  ⟨4460071,4690535⟩,
  ⟨4459592,4690077⟩,
  ⟨4459114,4689619⟩
]

theorem screenA106600Block00864_00896 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00864 screenA106600Boundary00896 screenA106600Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 864 screenA106600Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00896_00928 : List CellEndpoint := [
  ⟨4458635,4689162⟩,
  ⟨4458158,4688706⟩,
  ⟨4457680,4688250⟩,
  ⟨4457203,4687794⟩,
  ⟨4456727,4687339⟩,
  ⟨4456251,4686884⟩,
  ⟨4455776,4686430⟩,
  ⟨4455301,4685976⟩,
  ⟨4454827,4685523⟩,
  ⟨4454353,4685070⟩,
  ⟨4453879,4684617⟩,
  ⟨4453406,4684165⟩,
  ⟨4452934,4683714⟩,
  ⟨4452462,4683263⟩,
  ⟨4451990,4682812⟩,
  ⟨4451519,4682362⟩,
  ⟨4451049,4681913⟩,
  ⟨4450579,4681463⟩,
  ⟨4450109,4681015⟩,
  ⟨4449640,4680566⟩,
  ⟨4449171,4680118⟩,
  ⟨4448703,4679671⟩,
  ⟨4448235,4679224⟩,
  ⟨4447768,4678778⟩,
  ⟨4447301,4678331⟩,
  ⟨4446835,4677886⟩,
  ⟨4446369,4677441⟩,
  ⟨4445903,4676996⟩,
  ⟨4445438,4676552⟩,
  ⟨4444974,4676108⟩,
  ⟨4444509,4675664⟩,
  ⟨4444046,4675221⟩
]

theorem screenA106600Block00896_00928 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00896 screenA106600Boundary00928 screenA106600Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 896 screenA106600Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00928_00960 : List CellEndpoint := [
  ⟨4443583,4674779⟩,
  ⟨4443120,4674337⟩,
  ⟨4442658,4673895⟩,
  ⟨4442196,4673454⟩,
  ⟨4441734,4673013⟩,
  ⟨4441273,4672573⟩,
  ⟨4440813,4672133⟩,
  ⟨4440353,4671693⟩,
  ⟨4439893,4671254⟩,
  ⟨4439434,4670816⟩,
  ⟨4438975,4670378⟩,
  ⟨4438517,4669940⟩,
  ⟨4438059,4669502⟩,
  ⟨4437602,4669066⟩,
  ⟨4437145,4668629⟩,
  ⟨4436689,4668193⟩,
  ⟨4436233,4667757⟩,
  ⟨4435777,4667322⟩,
  ⟨4435322,4666887⟩,
  ⟨4434867,4666453⟩,
  ⟨4434413,4666019⟩,
  ⟨4433959,4665586⟩,
  ⟨4433506,4665152⟩,
  ⟨4433053,4664720⟩,
  ⟨4432600,4664287⟩,
  ⟨4432148,4663856⟩,
  ⟨4431696,4663424⟩,
  ⟨4431245,4662993⟩,
  ⟨4430794,4662563⟩,
  ⟨4430344,4662132⟩,
  ⟨4429894,4661703⟩,
  ⟨4429444,4661273⟩
]

theorem screenA106600Block00928_00960 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00928 screenA106600Boundary00960 screenA106600Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 928 screenA106600Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00960_00992 : List CellEndpoint := [
  ⟨4428995,4660844⟩,
  ⟨4428546,4660416⟩,
  ⟨4428098,4659988⟩,
  ⟨4427650,4659560⟩,
  ⟨4427203,4659133⟩,
  ⟨4426756,4658706⟩,
  ⟨4426309,4658279⟩,
  ⟨4425863,4657853⟩,
  ⟨4425417,4657427⟩,
  ⟨4424972,4657002⟩,
  ⟨4424527,4656577⟩,
  ⟨4424083,4656153⟩,
  ⟨4423639,4655729⟩,
  ⟨4423195,4655305⟩,
  ⟨4422752,4654882⟩,
  ⟨4422309,4654459⟩,
  ⟨4421866,4654036⟩,
  ⟨4421424,4653614⟩,
  ⟨4420983,4653192⟩,
  ⟨4420542,4652771⟩,
  ⟨4420101,4652350⟩,
  ⟨4419661,4651930⟩,
  ⟨4419221,4651510⟩,
  ⟨4418781,4651090⟩,
  ⟨4418342,4650671⟩,
  ⟨4417903,4650252⟩,
  ⟨4417465,4649833⟩,
  ⟨4417027,4649415⟩,
  ⟨4416589,4648997⟩,
  ⟨4416152,4648580⟩,
  ⟨4415716,4648163⟩,
  ⟨4415279,4647746⟩
]

theorem screenA106600Block00960_00992 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00960 screenA106600Boundary00992 screenA106600Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 960 screenA106600Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00992_01024 : List CellEndpoint := [
  ⟨4414843,4647330⟩,
  ⟨4414408,4646914⟩,
  ⟨4413973,4646499⟩,
  ⟨4413538,4646084⟩,
  ⟨4413104,4645669⟩,
  ⟨4412670,4645255⟩,
  ⟨4412236,4644841⟩,
  ⟨4411803,4644427⟩,
  ⟨4411370,4644014⟩,
  ⟨4410938,4643601⟩,
  ⟨4410506,4643189⟩,
  ⟨4410075,4642777⟩,
  ⟨4409643,4642365⟩,
  ⟨4409213,4641954⟩,
  ⟨4408782,4641543⟩,
  ⟨4408352,4641132⟩,
  ⟨4407923,4640722⟩,
  ⟨4407493,4640312⟩,
  ⟨4407064,4639903⟩,
  ⟨4406636,4639494⟩,
  ⟨4406208,4639085⟩,
  ⟨4405780,4638677⟩,
  ⟨4405353,4638269⟩,
  ⟨4404926,4637861⟩,
  ⟨4404500,4637454⟩,
  ⟨4404073,4637047⟩,
  ⟨4403648,4636641⟩,
  ⟨4403222,4636235⟩,
  ⟨4402797,4635829⟩,
  ⟨4402373,4635424⟩,
  ⟨4401948,4635019⟩,
  ⟨4401524,4634614⟩
]

theorem screenA106600Block00992_01024 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00992 screenA106600Boundary01024 screenA106600Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 79000 100 92 1800000 992 screenA106600Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA106600Rows00512_00576 : List CellEndpoint := screenA106600Rows00512_00544++screenA106600Rows00544_00576
theorem screenA106600Block00512_00576 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00512 screenA106600Boundary00576 screenA106600Rows00512_00576 :=
  screenA106600Block00512_00544.append screenA106600Block00544_00576

def screenA106600Rows00576_00640 : List CellEndpoint := screenA106600Rows00576_00608++screenA106600Rows00608_00640
theorem screenA106600Block00576_00640 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00576 screenA106600Boundary00640 screenA106600Rows00576_00640 :=
  screenA106600Block00576_00608.append screenA106600Block00608_00640

def screenA106600Rows00512_00640 : List CellEndpoint := screenA106600Rows00512_00576++screenA106600Rows00576_00640
theorem screenA106600Block00512_00640 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00512 screenA106600Boundary00640 screenA106600Rows00512_00640 :=
  screenA106600Block00512_00576.append screenA106600Block00576_00640

def screenA106600Rows00640_00704 : List CellEndpoint := screenA106600Rows00640_00672++screenA106600Rows00672_00704
theorem screenA106600Block00640_00704 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00640 screenA106600Boundary00704 screenA106600Rows00640_00704 :=
  screenA106600Block00640_00672.append screenA106600Block00672_00704

def screenA106600Rows00704_00768 : List CellEndpoint := screenA106600Rows00704_00736++screenA106600Rows00736_00768
theorem screenA106600Block00704_00768 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00704 screenA106600Boundary00768 screenA106600Rows00704_00768 :=
  screenA106600Block00704_00736.append screenA106600Block00736_00768

def screenA106600Rows00640_00768 : List CellEndpoint := screenA106600Rows00640_00704++screenA106600Rows00704_00768
theorem screenA106600Block00640_00768 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00640 screenA106600Boundary00768 screenA106600Rows00640_00768 :=
  screenA106600Block00640_00704.append screenA106600Block00704_00768

def screenA106600Rows00512_00768 : List CellEndpoint := screenA106600Rows00512_00640++screenA106600Rows00640_00768
theorem screenA106600Block00512_00768 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00512 screenA106600Boundary00768 screenA106600Rows00512_00768 :=
  screenA106600Block00512_00640.append screenA106600Block00640_00768

def screenA106600Rows00768_00832 : List CellEndpoint := screenA106600Rows00768_00800++screenA106600Rows00800_00832
theorem screenA106600Block00768_00832 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00768 screenA106600Boundary00832 screenA106600Rows00768_00832 :=
  screenA106600Block00768_00800.append screenA106600Block00800_00832

def screenA106600Rows00832_00896 : List CellEndpoint := screenA106600Rows00832_00864++screenA106600Rows00864_00896
theorem screenA106600Block00832_00896 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00832 screenA106600Boundary00896 screenA106600Rows00832_00896 :=
  screenA106600Block00832_00864.append screenA106600Block00864_00896

def screenA106600Rows00768_00896 : List CellEndpoint := screenA106600Rows00768_00832++screenA106600Rows00832_00896
theorem screenA106600Block00768_00896 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00768 screenA106600Boundary00896 screenA106600Rows00768_00896 :=
  screenA106600Block00768_00832.append screenA106600Block00832_00896

def screenA106600Rows00896_00960 : List CellEndpoint := screenA106600Rows00896_00928++screenA106600Rows00928_00960
theorem screenA106600Block00896_00960 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00896 screenA106600Boundary00960 screenA106600Rows00896_00960 :=
  screenA106600Block00896_00928.append screenA106600Block00928_00960

def screenA106600Rows00960_01024 : List CellEndpoint := screenA106600Rows00960_00992++screenA106600Rows00992_01024
theorem screenA106600Block00960_01024 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00960 screenA106600Boundary01024 screenA106600Rows00960_01024 :=
  screenA106600Block00960_00992.append screenA106600Block00992_01024

def screenA106600Rows00896_01024 : List CellEndpoint := screenA106600Rows00896_00960++screenA106600Rows00960_01024
theorem screenA106600Block00896_01024 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00896 screenA106600Boundary01024 screenA106600Rows00896_01024 :=
  screenA106600Block00896_00960.append screenA106600Block00960_01024

def screenA106600Rows00768_01024 : List CellEndpoint := screenA106600Rows00768_00896++screenA106600Rows00896_01024
theorem screenA106600Block00768_01024 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00768 screenA106600Boundary01024 screenA106600Rows00768_01024 :=
  screenA106600Block00768_00896.append screenA106600Block00896_01024

def screenA106600Rows00512_01024 : List CellEndpoint := screenA106600Rows00512_00768++screenA106600Rows00768_01024
theorem screenA106600Block00512_01024 : GridCertificateBlock screenA106600Parameters screenA106600Boundary00512 screenA106600Boundary01024 screenA106600Rows00512_01024 :=
  screenA106600Block00512_00768.append screenA106600Block00768_01024

end V8.RealModel.ScreenGrid
