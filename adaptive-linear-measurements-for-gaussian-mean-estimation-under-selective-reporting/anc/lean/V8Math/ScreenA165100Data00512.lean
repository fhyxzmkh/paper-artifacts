import V8Math.ScreenA165100Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA165100Rows00512_00544 : List CellEndpoint := [
  ⟨4787170,5003966⟩,
  ⟨4786388,5003214⟩,
  ⟨4785607,5002464⟩,
  ⟨4784828,5001715⟩,
  ⟨4784050,5000967⟩,
  ⟨4783273,5000220⟩,
  ⟨4782498,4999475⟩,
  ⟨4781725,4998731⟩,
  ⟨4780952,4997989⟩,
  ⟨4780181,4997248⟩,
  ⟨4779412,4996508⟩,
  ⟨4778644,4995769⟩,
  ⟨4777877,4995032⟩,
  ⟨4777111,4994296⟩,
  ⟨4776347,4993561⟩,
  ⟨4775584,4992828⟩,
  ⟨4774823,4992096⟩,
  ⟨4774062,4991365⟩,
  ⟨4773303,4990636⟩,
  ⟨4772546,4989907⟩,
  ⟨4771790,4989180⟩,
  ⟨4771035,4988455⟩,
  ⟨4770281,4987730⟩,
  ⟨4769529,4987007⟩,
  ⟨4768778,4986285⟩,
  ⟨4768028,4985565⟩,
  ⟨4767279,4984845⟩,
  ⟨4766532,4984127⟩,
  ⟨4765786,4983410⟩,
  ⟨4765042,4982694⟩,
  ⟨4764298,4981980⟩,
  ⟨4763556,4981267⟩
]

theorem screenA165100Block00512_00544 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00512 screenA165100Boundary00544 screenA165100Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 512 screenA165100Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00544_00576 : List CellEndpoint := [
  ⟨4762815,4980555⟩,
  ⟨4762076,4979844⟩,
  ⟨4761337,4979134⟩,
  ⟨4760600,4978426⟩,
  ⟨4759864,4977719⟩,
  ⟨4759130,4977013⟩,
  ⟨4758396,4976308⟩,
  ⟨4757664,4975604⟩,
  ⟨4756933,4974902⟩,
  ⟨4756203,4974200⟩,
  ⟨4755475,4973500⟩,
  ⟨4754747,4972801⟩,
  ⟨4754021,4972104⟩,
  ⟨4753296,4971407⟩,
  ⟨4752572,4970712⟩,
  ⟨4751850,4970017⟩,
  ⟨4751128,4969324⟩,
  ⟨4750408,4968632⟩,
  ⟨4749689,4967941⟩,
  ⟨4748971,4967252⟩,
  ⟨4748255,4966563⟩,
  ⟨4747539,4965876⟩,
  ⟨4746825,4965189⟩,
  ⟨4746112,4964504⟩,
  ⟨4745400,4963820⟩,
  ⟨4744689,4963137⟩,
  ⟨4743979,4962455⟩,
  ⟨4743271,4961774⟩,
  ⟨4742563,4961095⟩,
  ⟨4741857,4960416⟩,
  ⟨4741152,4959739⟩,
  ⟨4740448,4959063⟩
]

theorem screenA165100Block00544_00576 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00544 screenA165100Boundary00576 screenA165100Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 544 screenA165100Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00576_00608 : List CellEndpoint := [
  ⟨4739745,4958387⟩,
  ⟨4739043,4957713⟩,
  ⟨4738342,4957040⟩,
  ⟨4737643,4956368⟩,
  ⟨4736944,4955697⟩,
  ⟨4736247,4955027⟩,
  ⟨4735551,4954358⟩,
  ⟨4734855,4953691⟩,
  ⟨4734161,4953024⟩,
  ⟨4733468,4952358⟩,
  ⟨4732777,4951694⟩,
  ⟨4732086,4951030⟩,
  ⟨4731396,4950368⟩,
  ⟨4730707,4949706⟩,
  ⟨4730020,4949046⟩,
  ⟨4729333,4948387⟩,
  ⟨4728648,4947728⟩,
  ⟨4727964,4947071⟩,
  ⟨4727280,4946415⟩,
  ⟨4726598,4945760⟩,
  ⟨4725917,4945106⟩,
  ⟨4725237,4944452⟩,
  ⟨4724558,4943800⟩,
  ⟨4723880,4943149⟩,
  ⟨4723203,4942499⟩,
  ⟨4722527,4941850⟩,
  ⟨4721852,4941202⟩,
  ⟨4721178,4940554⟩,
  ⟨4720505,4939908⟩,
  ⟨4719833,4939263⟩,
  ⟨4719162,4938619⟩,
  ⟨4718492,4937976⟩
]

theorem screenA165100Block00576_00608 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00576 screenA165100Boundary00608 screenA165100Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 576 screenA165100Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00608_00640 : List CellEndpoint := [
  ⟨4717824,4937333⟩,
  ⟨4717156,4936692⟩,
  ⟨4716489,4936052⟩,
  ⟨4715823,4935413⟩,
  ⟨4715158,4934774⟩,
  ⟨4714495,4934137⟩,
  ⟨4713832,4933500⟩,
  ⟨4713170,4932865⟩,
  ⟨4712509,4932231⟩,
  ⟨4711849,4931597⟩,
  ⟨4711191,4930964⟩,
  ⟨4710533,4930333⟩,
  ⟨4709876,4929702⟩,
  ⟨4709220,4929072⟩,
  ⟨4708565,4928444⟩,
  ⟨4707911,4927816⟩,
  ⟨4707258,4927189⟩,
  ⟨4706606,4926563⟩,
  ⟨4705955,4925938⟩,
  ⟨4705304,4925313⟩,
  ⟨4704655,4924690⟩,
  ⟨4704007,4924068⟩,
  ⟨4703360,4923446⟩,
  ⟨4702713,4922826⟩,
  ⟨4702068,4922206⟩,
  ⟨4701423,4921588⟩,
  ⟨4700780,4920970⟩,
  ⟨4700137,4920353⟩,
  ⟨4699495,4919737⟩,
  ⟨4698855,4919122⟩,
  ⟨4698215,4918508⟩,
  ⟨4697576,4917895⟩
]

theorem screenA165100Block00608_00640 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00608 screenA165100Boundary00640 screenA165100Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 608 screenA165100Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00640_00672 : List CellEndpoint := [
  ⟨4696938,4917282⟩,
  ⟨4696301,4916671⟩,
  ⟨4695665,4916060⟩,
  ⟨4695029,4915450⟩,
  ⟨4694395,4914841⟩,
  ⟨4693761,4914233⟩,
  ⟨4693129,4913626⟩,
  ⟨4692497,4913020⟩,
  ⟨4691866,4912415⟩,
  ⟨4691237,4911810⟩,
  ⟨4690608,4911206⟩,
  ⟨4689979,4910604⟩,
  ⟨4689352,4910002⟩,
  ⟨4688726,4909400⟩,
  ⟨4688100,4908800⟩,
  ⟨4687476,4908201⟩,
  ⟨4686852,4907602⟩,
  ⟨4686229,4907005⟩,
  ⟨4685607,4906408⟩,
  ⟨4684986,4905812⟩,
  ⟨4684366,4905216⟩,
  ⟨4683747,4904622⟩,
  ⟨4683128,4904029⟩,
  ⟨4682511,4903436⟩,
  ⟨4681894,4902844⟩,
  ⟨4681278,4902253⟩,
  ⟨4680663,4901663⟩,
  ⟨4680048,4901073⟩,
  ⟨4679435,4900485⟩,
  ⟨4678822,4899897⟩,
  ⟨4678211,4899310⟩,
  ⟨4677600,4898724⟩
]

theorem screenA165100Block00640_00672 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00640 screenA165100Boundary00672 screenA165100Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 640 screenA165100Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00672_00704 : List CellEndpoint := [
  ⟨4676990,4898139⟩,
  ⟨4676381,4897554⟩,
  ⟨4675772,4896970⟩,
  ⟨4675165,4896387⟩,
  ⟨4674558,4895805⟩,
  ⟨4673952,4895224⟩,
  ⟨4673347,4894643⟩,
  ⟨4672743,4894064⟩,
  ⟨4672139,4893485⟩,
  ⟨4671536,4892906⟩,
  ⟨4670935,4892329⟩,
  ⟨4670334,4891752⟩,
  ⟨4669733,4891177⟩,
  ⟨4669134,4890602⟩,
  ⟨4668535,4890027⟩,
  ⟨4667938,4889454⟩,
  ⟨4667341,4888881⟩,
  ⟨4666744,4888309⟩,
  ⟨4666149,4887738⟩,
  ⟨4665554,4887167⟩,
  ⟨4664960,4886598⟩,
  ⟨4664367,4886029⟩,
  ⟨4663775,4885461⟩,
  ⟨4663184,4884893⟩,
  ⟨4662593,4884327⟩,
  ⟨4662003,4883761⟩,
  ⟨4661414,4883196⟩,
  ⟨4660825,4882631⟩,
  ⟨4660238,4882068⟩,
  ⟨4659651,4881505⟩,
  ⟨4659065,4880943⟩,
  ⟨4658480,4880381⟩
]

theorem screenA165100Block00672_00704 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00672 screenA165100Boundary00704 screenA165100Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 672 screenA165100Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00704_00736 : List CellEndpoint := [
  ⟨4657895,4879821⟩,
  ⟨4657311,4879261⟩,
  ⟨4656728,4878701⟩,
  ⟨4656146,4878143⟩,
  ⟨4655564,4877585⟩,
  ⟨4654984,4877028⟩,
  ⟨4654404,4876472⟩,
  ⟨4653824,4875916⟩,
  ⟨4653246,4875362⟩,
  ⟨4652668,4874807⟩,
  ⟨4652091,4874254⟩,
  ⟨4651515,4873701⟩,
  ⟨4650939,4873149⟩,
  ⟨4650364,4872598⟩,
  ⟨4649790,4872048⟩,
  ⟨4649217,4871498⟩,
  ⟨4648644,4870949⟩,
  ⟨4648072,4870400⟩,
  ⟨4647501,4869852⟩,
  ⟨4646931,4869305⟩,
  ⟨4646361,4868759⟩,
  ⟨4645792,4868214⟩,
  ⟨4645224,4867669⟩,
  ⟨4644656,4867124⟩,
  ⟨4644089,4866581⟩,
  ⟨4643523,4866038⟩,
  ⟨4642958,4865496⟩,
  ⟨4642393,4864954⟩,
  ⟨4641829,4864414⟩,
  ⟨4641266,4863873⟩,
  ⟨4640703,4863334⟩,
  ⟨4640141,4862795⟩
]

theorem screenA165100Block00704_00736 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00704 screenA165100Boundary00736 screenA165100Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 704 screenA165100Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00736_00768 : List CellEndpoint := [
  ⟨4639580,4862257⟩,
  ⟨4639020,4861720⟩,
  ⟨4638460,4861183⟩,
  ⟨4637901,4860647⟩,
  ⟨4637342,4860112⟩,
  ⟨4636785,4859577⟩,
  ⟨4636228,4859043⟩,
  ⟨4635671,4858509⟩,
  ⟨4635116,4857977⟩,
  ⟨4634561,4857445⟩,
  ⟨4634006,4856913⟩,
  ⟨4633453,4856382⟩,
  ⟨4632900,4855852⟩,
  ⟨4632348,4855323⟩,
  ⟨4631796,4854794⟩,
  ⟨4631245,4854266⟩,
  ⟨4630695,4853739⟩,
  ⟨4630145,4853212⟩,
  ⟨4629596,4852686⟩,
  ⟨4629048,4852160⟩,
  ⟨4628501,4851635⟩,
  ⟨4627954,4851111⟩,
  ⟨4627407,4850587⟩,
  ⟨4626862,4850064⟩,
  ⟨4626317,4849542⟩,
  ⟨4625773,4849020⟩,
  ⟨4625229,4848499⟩,
  ⟨4624686,4847979⟩,
  ⟨4624144,4847459⟩,
  ⟨4623602,4846940⟩,
  ⟨4623061,4846421⟩,
  ⟨4622521,4845903⟩
]

theorem screenA165100Block00736_00768 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00736 screenA165100Boundary00768 screenA165100Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 736 screenA165100Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00768_00800 : List CellEndpoint := [
  ⟨4621981,4845386⟩,
  ⟨4621442,4844869⟩,
  ⟨4620904,4844353⟩,
  ⟨4620366,4843838⟩,
  ⟨4619829,4843323⟩,
  ⟨4619292,4842809⟩,
  ⟨4618756,4842295⟩,
  ⟨4618221,4841782⟩,
  ⟨4617686,4841270⟩,
  ⟨4617152,4840758⟩,
  ⟨4616619,4840247⟩,
  ⟨4616086,4839736⟩,
  ⟨4615554,4839226⟩,
  ⟨4615023,4838717⟩,
  ⟨4614492,4838208⟩,
  ⟨4613962,4837700⟩,
  ⟨4613432,4837192⟩,
  ⟨4612903,4836685⟩,
  ⟨4612375,4836179⟩,
  ⟨4611847,4835673⟩,
  ⟨4611320,4835168⟩,
  ⟨4610793,4834664⟩,
  ⟨4610267,4834160⟩,
  ⟨4609742,4833656⟩,
  ⟨4609217,4833153⟩,
  ⟨4608693,4832651⟩,
  ⟨4608170,4832150⟩,
  ⟨4607647,4831649⟩,
  ⟨4607124,4831148⟩,
  ⟨4606603,4830648⟩,
  ⟨4606082,4830149⟩,
  ⟨4605561,4829650⟩
]

theorem screenA165100Block00768_00800 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00768 screenA165100Boundary00800 screenA165100Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 768 screenA165100Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00800_00832 : List CellEndpoint := [
  ⟨4605041,4829152⟩,
  ⟨4604522,4828654⟩,
  ⟨4604003,4828157⟩,
  ⟨4603485,4827661⟩,
  ⟨4602968,4827165⟩,
  ⟨4602451,4826670⟩,
  ⟨4601934,4826175⟩,
  ⟨4601418,4825681⟩,
  ⟨4600903,4825187⟩,
  ⟨4600389,4824694⟩,
  ⟨4599875,4824202⟩,
  ⟨4599361,4823710⟩,
  ⟨4598848,4823219⟩,
  ⟨4598336,4822728⟩,
  ⟨4597824,4822238⟩,
  ⟨4597313,4821748⟩,
  ⟨4596803,4821259⟩,
  ⟨4596293,4820770⟩,
  ⟨4595783,4820282⟩,
  ⟨4595274,4819795⟩,
  ⟨4594766,4819308⟩,
  ⟨4594258,4818821⟩,
  ⟨4593751,4818336⟩,
  ⟨4593245,4817850⟩,
  ⟨4592739,4817366⟩,
  ⟨4592233,4816881⟩,
  ⟨4591728,4816398⟩,
  ⟨4591224,4815915⟩,
  ⟨4590720,4815432⟩,
  ⟨4590217,4814950⟩,
  ⟨4589714,4814468⟩,
  ⟨4589212,4813988⟩
]

theorem screenA165100Block00800_00832 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00800 screenA165100Boundary00832 screenA165100Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 800 screenA165100Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00832_00864 : List CellEndpoint := [
  ⟨4588711,4813507⟩,
  ⟨4588210,4813027⟩,
  ⟨4587709,4812548⟩,
  ⟨4587209,4812069⟩,
  ⟨4586710,4811591⟩,
  ⟨4586211,4811113⟩,
  ⟨4585713,4810636⟩,
  ⟨4585215,4810159⟩,
  ⟨4584718,4809683⟩,
  ⟨4584221,4809207⟩,
  ⟨4583725,4808732⟩,
  ⟨4583230,4808257⟩,
  ⟨4582735,4807783⟩,
  ⟨4582240,4807310⟩,
  ⟨4581746,4806836⟩,
  ⟨4581253,4806364⟩,
  ⟨4580760,4805892⟩,
  ⟨4580268,4805420⟩,
  ⟨4579776,4804949⟩,
  ⟨4579284,4804479⟩,
  ⟨4578794,4804009⟩,
  ⟨4578303,4803539⟩,
  ⟨4577814,4803070⟩,
  ⟨4577325,4802602⟩,
  ⟨4576836,4802134⟩,
  ⟨4576348,4801666⟩,
  ⟨4575860,4801199⟩,
  ⟨4575373,4800733⟩,
  ⟨4574886,4800267⟩,
  ⟨4574400,4799801⟩,
  ⟨4573915,4799336⟩,
  ⟨4573430,4798872⟩
]

theorem screenA165100Block00832_00864 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00832 screenA165100Boundary00864 screenA165100Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 832 screenA165100Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00864_00896 : List CellEndpoint := [
  ⟨4572945,4798408⟩,
  ⟨4572461,4797944⟩,
  ⟨4571978,4797481⟩,
  ⟨4571495,4797019⟩,
  ⟨4571012,4796557⟩,
  ⟨4570530,4796095⟩,
  ⟨4570049,4795634⟩,
  ⟨4569568,4795174⟩,
  ⟨4569087,4794714⟩,
  ⟨4568607,4794254⟩,
  ⟨4568128,4793795⟩,
  ⟨4567649,4793337⟩,
  ⟨4567171,4792879⟩,
  ⟨4566693,4792421⟩,
  ⟨4566215,4791964⟩,
  ⟨4565738,4791507⟩,
  ⟨4565262,4791051⟩,
  ⟨4564786,4790595⟩,
  ⟨4564310,4790140⟩,
  ⟨4563835,4789685⟩,
  ⟨4563361,4789231⟩,
  ⟨4562887,4788777⟩,
  ⟨4562413,4788324⟩,
  ⟨4561940,4787871⟩,
  ⟨4561468,4787419⟩,
  ⟨4560996,4786967⟩,
  ⟨4560524,4786515⟩,
  ⟨4560053,4786064⟩,
  ⟨4559582,4785614⟩,
  ⟨4559112,4785164⟩,
  ⟨4558643,4784714⟩,
  ⟨4558174,4784265⟩
]

theorem screenA165100Block00864_00896 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00864 screenA165100Boundary00896 screenA165100Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 864 screenA165100Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00896_00928 : List CellEndpoint := [
  ⟨4557705,4783816⟩,
  ⟨4557237,4783368⟩,
  ⟨4556769,4782920⟩,
  ⟨4556302,4782473⟩,
  ⟨4555835,4782026⟩,
  ⟨4555369,4781580⟩,
  ⟨4554903,4781134⟩,
  ⟨4554438,4780688⟩,
  ⟨4553973,4780243⟩,
  ⟨4553508,4779799⟩,
  ⟨4553044,4779355⟩,
  ⟨4552581,4778911⟩,
  ⟨4552118,4778468⟩,
  ⟨4551655,4778025⟩,
  ⟨4551193,4777583⟩,
  ⟨4550732,4777141⟩,
  ⟨4550270,4776700⟩,
  ⟨4549810,4776259⟩,
  ⟨4549350,4775818⟩,
  ⟨4548890,4775378⟩,
  ⟨4548430,4774939⟩,
  ⟨4547972,4774499⟩,
  ⟨4547513,4774061⟩,
  ⟨4547055,4773622⟩,
  ⟨4546598,4773184⟩,
  ⟨4546141,4772747⟩,
  ⟨4545684,4772310⟩,
  ⟨4545228,4771874⟩,
  ⟨4544772,4771437⟩,
  ⟨4544317,4771002⟩,
  ⟨4543862,4770567⟩,
  ⟨4543408,4770132⟩
]

theorem screenA165100Block00896_00928 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00896 screenA165100Boundary00928 screenA165100Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 896 screenA165100Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00928_00960 : List CellEndpoint := [
  ⟨4542954,4769697⟩,
  ⟨4542501,4769263⟩,
  ⟨4542048,4768830⟩,
  ⟨4541595,4768397⟩,
  ⟨4541143,4767964⟩,
  ⟨4540692,4767532⟩,
  ⟨4540240,4767100⟩,
  ⟨4539790,4766669⟩,
  ⟨4539339,4766238⟩,
  ⟨4538889,4765807⟩,
  ⟨4538440,4765377⟩,
  ⟨4537991,4764948⟩,
  ⟨4537542,4764518⟩,
  ⟨4537094,4764089⟩,
  ⟨4536646,4763661⟩,
  ⟨4536199,4763233⟩,
  ⟨4535752,4762805⟩,
  ⟨4535306,4762378⟩,
  ⟨4534860,4761952⟩,
  ⟨4534414,4761525⟩,
  ⟨4533969,4761099⟩,
  ⟨4533525,4760674⟩,
  ⟨4533080,4760249⟩,
  ⟨4532637,4759824⟩,
  ⟨4532193,4759400⟩,
  ⟨4531750,4758976⟩,
  ⟨4531308,4758552⟩,
  ⟨4530865,4758129⟩,
  ⟨4530424,4757707⟩,
  ⟨4529982,4757285⟩,
  ⟨4529542,4756863⟩,
  ⟨4529101,4756441⟩
]

theorem screenA165100Block00928_00960 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00928 screenA165100Boundary00960 screenA165100Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 928 screenA165100Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00960_00992 : List CellEndpoint := [
  ⟨4528661,4756020⟩,
  ⟨4528222,4755600⟩,
  ⟨4527782,4755179⟩,
  ⟨4527344,4754760⟩,
  ⟨4526905,4754340⟩,
  ⟨4526467,4753921⟩,
  ⟨4526030,4753503⟩,
  ⟨4525593,4753085⟩,
  ⟨4525156,4752667⟩,
  ⟨4524720,4752249⟩,
  ⟨4524284,4751832⟩,
  ⟨4523848,4751416⟩,
  ⟨4523413,4750999⟩,
  ⟨4522979,4750584⟩,
  ⟨4522544,4750168⟩,
  ⟨4522110,4749753⟩,
  ⟨4521677,4749339⟩,
  ⟨4521244,4748924⟩,
  ⟨4520811,4748510⟩,
  ⟨4520379,4748097⟩,
  ⟨4519947,4747684⟩,
  ⟨4519516,4747271⟩,
  ⟨4519085,4746859⟩,
  ⟨4518654,4746447⟩,
  ⟨4518224,4746035⟩,
  ⟨4517794,4745624⟩,
  ⟨4517365,4745214⟩,
  ⟨4516936,4744803⟩,
  ⟨4516507,4744393⟩,
  ⟨4516079,4743984⟩,
  ⟨4515651,4743574⟩,
  ⟨4515224,4743165⟩
]

theorem screenA165100Block00960_00992 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00960 screenA165100Boundary00992 screenA165100Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 960 screenA165100Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00992_01024 : List CellEndpoint := [
  ⟨4514797,4742757⟩,
  ⟨4514370,4742349⟩,
  ⟨4513944,4741941⟩,
  ⟨4513518,4741534⟩,
  ⟨4513092,4741127⟩,
  ⟨4512667,4740720⟩,
  ⟨4512243,4740314⟩,
  ⟨4511818,4739908⟩,
  ⟨4511394,4739503⟩,
  ⟨4510971,4739098⟩,
  ⟨4510548,4738693⟩,
  ⟨4510125,4738289⟩,
  ⟨4509703,4737885⟩,
  ⟨4509281,4737481⟩,
  ⟨4508859,4737078⟩,
  ⟨4508438,4736675⟩,
  ⟨4508017,4736272⟩,
  ⟨4507596,4735870⟩,
  ⟨4507176,4735469⟩,
  ⟨4506757,4735067⟩,
  ⟨4506337,4734666⟩,
  ⟨4505918,4734265⟩,
  ⟨4505500,4733865⟩,
  ⟨4505082,4733465⟩,
  ⟨4504664,4733066⟩,
  ⟨4504246,4732666⟩,
  ⟨4503829,4732268⟩,
  ⟨4503413,4731869⟩,
  ⟨4502996,4731471⟩,
  ⟨4502580,4731073⟩,
  ⟨4502165,4730676⟩,
  ⟨4501749,4730279⟩
]

theorem screenA165100Block00992_01024 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00992 screenA165100Boundary01024 screenA165100Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 126000 100 92 1900000 992 screenA165100Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA165100Rows00512_00576 : List CellEndpoint := screenA165100Rows00512_00544++screenA165100Rows00544_00576
theorem screenA165100Block00512_00576 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00512 screenA165100Boundary00576 screenA165100Rows00512_00576 :=
  screenA165100Block00512_00544.append screenA165100Block00544_00576

def screenA165100Rows00576_00640 : List CellEndpoint := screenA165100Rows00576_00608++screenA165100Rows00608_00640
theorem screenA165100Block00576_00640 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00576 screenA165100Boundary00640 screenA165100Rows00576_00640 :=
  screenA165100Block00576_00608.append screenA165100Block00608_00640

def screenA165100Rows00512_00640 : List CellEndpoint := screenA165100Rows00512_00576++screenA165100Rows00576_00640
theorem screenA165100Block00512_00640 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00512 screenA165100Boundary00640 screenA165100Rows00512_00640 :=
  screenA165100Block00512_00576.append screenA165100Block00576_00640

def screenA165100Rows00640_00704 : List CellEndpoint := screenA165100Rows00640_00672++screenA165100Rows00672_00704
theorem screenA165100Block00640_00704 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00640 screenA165100Boundary00704 screenA165100Rows00640_00704 :=
  screenA165100Block00640_00672.append screenA165100Block00672_00704

def screenA165100Rows00704_00768 : List CellEndpoint := screenA165100Rows00704_00736++screenA165100Rows00736_00768
theorem screenA165100Block00704_00768 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00704 screenA165100Boundary00768 screenA165100Rows00704_00768 :=
  screenA165100Block00704_00736.append screenA165100Block00736_00768

def screenA165100Rows00640_00768 : List CellEndpoint := screenA165100Rows00640_00704++screenA165100Rows00704_00768
theorem screenA165100Block00640_00768 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00640 screenA165100Boundary00768 screenA165100Rows00640_00768 :=
  screenA165100Block00640_00704.append screenA165100Block00704_00768

def screenA165100Rows00512_00768 : List CellEndpoint := screenA165100Rows00512_00640++screenA165100Rows00640_00768
theorem screenA165100Block00512_00768 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00512 screenA165100Boundary00768 screenA165100Rows00512_00768 :=
  screenA165100Block00512_00640.append screenA165100Block00640_00768

def screenA165100Rows00768_00832 : List CellEndpoint := screenA165100Rows00768_00800++screenA165100Rows00800_00832
theorem screenA165100Block00768_00832 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00768 screenA165100Boundary00832 screenA165100Rows00768_00832 :=
  screenA165100Block00768_00800.append screenA165100Block00800_00832

def screenA165100Rows00832_00896 : List CellEndpoint := screenA165100Rows00832_00864++screenA165100Rows00864_00896
theorem screenA165100Block00832_00896 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00832 screenA165100Boundary00896 screenA165100Rows00832_00896 :=
  screenA165100Block00832_00864.append screenA165100Block00864_00896

def screenA165100Rows00768_00896 : List CellEndpoint := screenA165100Rows00768_00832++screenA165100Rows00832_00896
theorem screenA165100Block00768_00896 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00768 screenA165100Boundary00896 screenA165100Rows00768_00896 :=
  screenA165100Block00768_00832.append screenA165100Block00832_00896

def screenA165100Rows00896_00960 : List CellEndpoint := screenA165100Rows00896_00928++screenA165100Rows00928_00960
theorem screenA165100Block00896_00960 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00896 screenA165100Boundary00960 screenA165100Rows00896_00960 :=
  screenA165100Block00896_00928.append screenA165100Block00928_00960

def screenA165100Rows00960_01024 : List CellEndpoint := screenA165100Rows00960_00992++screenA165100Rows00992_01024
theorem screenA165100Block00960_01024 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00960 screenA165100Boundary01024 screenA165100Rows00960_01024 :=
  screenA165100Block00960_00992.append screenA165100Block00992_01024

def screenA165100Rows00896_01024 : List CellEndpoint := screenA165100Rows00896_00960++screenA165100Rows00960_01024
theorem screenA165100Block00896_01024 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00896 screenA165100Boundary01024 screenA165100Rows00896_01024 :=
  screenA165100Block00896_00960.append screenA165100Block00960_01024

def screenA165100Rows00768_01024 : List CellEndpoint := screenA165100Rows00768_00896++screenA165100Rows00896_01024
theorem screenA165100Block00768_01024 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00768 screenA165100Boundary01024 screenA165100Rows00768_01024 :=
  screenA165100Block00768_00896.append screenA165100Block00896_01024

def screenA165100Rows00512_01024 : List CellEndpoint := screenA165100Rows00512_00768++screenA165100Rows00768_01024
theorem screenA165100Block00512_01024 : GridCertificateBlock screenA165100Parameters screenA165100Boundary00512 screenA165100Boundary01024 screenA165100Rows00512_01024 :=
  screenA165100Block00512_00768.append screenA165100Block00768_01024

end V8.RealModel.ScreenGrid
