import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows00512_00544 : List CellEndpoint := [
  ⟨4906608,5118685⟩,
  ⟨4905844,5117949⟩,
  ⟨4905081,5117214⟩,
  ⟨4904320,5116481⟩,
  ⟨4903559,5115748⟩,
  ⟨4902801,5115018⟩,
  ⟨4902043,5114288⟩,
  ⟨4901287,5113560⟩,
  ⟨4900532,5112833⟩,
  ⟨4899779,5112107⟩,
  ⟨4899026,5111383⟩,
  ⟨4898276,5110660⟩,
  ⟨4897526,5109938⟩,
  ⟨4896778,5109218⟩,
  ⟨4896031,5108498⟩,
  ⟨4895286,5107780⟩,
  ⟨4894542,5107064⟩,
  ⟨4893799,5106348⟩,
  ⟨4893057,5105634⟩,
  ⟨4892317,5104921⟩,
  ⟨4891578,5104210⟩,
  ⟨4890840,5103499⟩,
  ⟨4890103,5102790⟩,
  ⟨4889368,5102082⟩,
  ⟨4888634,5101376⟩,
  ⟨4887901,5100670⟩,
  ⟨4887170,5099966⟩,
  ⟨4886440,5099263⟩,
  ⟨4885711,5098561⟩,
  ⟨4884983,5097860⟩,
  ⟨4884257,5097161⟩,
  ⟨4883532,5096463⟩
]

theorem screenA294200Block00512_00544 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00512 screenA294200Boundary00544 screenA294200Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 512 screenA294200Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00544_00576 : List CellEndpoint := [
  ⟨4882808,5095766⟩,
  ⟨4882085,5095070⟩,
  ⟨4881363,5094375⟩,
  ⟨4880643,5093682⟩,
  ⟨4879924,5092990⟩,
  ⟨4879206,5092299⟩,
  ⟨4878490,5091609⟩,
  ⟨4877774,5090920⟩,
  ⟨4877060,5090232⟩,
  ⟨4876347,5089546⟩,
  ⟨4875635,5088861⟩,
  ⟨4874924,5088176⟩,
  ⟨4874215,5087494⟩,
  ⟨4873506,5086812⟩,
  ⟨4872799,5086131⟩,
  ⟨4872093,5085451⟩,
  ⟨4871388,5084773⟩,
  ⟨4870685,5084096⟩,
  ⟨4869982,5083419⟩,
  ⟨4869281,5082744⟩,
  ⟨4868581,5082070⟩,
  ⟨4867881,5081398⟩,
  ⟨4867184,5080726⟩,
  ⟨4866487,5080055⟩,
  ⟨4865791,5079386⟩,
  ⟨4865097,5078717⟩,
  ⟨4864403,5078050⟩,
  ⟨4863711,5077384⟩,
  ⟨4863020,5076718⟩,
  ⟨4862330,5076054⟩,
  ⟨4861641,5075391⟩,
  ⟨4860953,5074729⟩
]

theorem screenA294200Block00544_00576 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00544 screenA294200Boundary00576 screenA294200Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 544 screenA294200Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00576_00608 : List CellEndpoint := [
  ⟨4860266,5074068⟩,
  ⟨4859580,5073409⟩,
  ⟨4858896,5072750⟩,
  ⟨4858213,5072092⟩,
  ⟨4857530,5071436⟩,
  ⟨4856849,5070780⟩,
  ⟨4856169,5070125⟩,
  ⟨4855490,5069472⟩,
  ⟨4854812,5068819⟩,
  ⟨4854135,5068168⟩,
  ⟨4853459,5067518⟩,
  ⟨4852784,5066868⟩,
  ⟨4852110,5066220⟩,
  ⟨4851437,5065573⟩,
  ⟨4850766,5064926⟩,
  ⟨4850095,5064281⟩,
  ⟨4849425,5063637⟩,
  ⟨4848757,5062994⟩,
  ⟨4848089,5062351⟩,
  ⟨4847423,5061710⟩,
  ⟨4846758,5061070⟩,
  ⟨4846093,5060431⟩,
  ⟨4845430,5059793⟩,
  ⟨4844767,5059155⟩,
  ⟨4844106,5058519⟩,
  ⟨4843446,5057884⟩,
  ⟨4842787,5057250⟩,
  ⟨4842128,5056616⟩,
  ⟨4841471,5055984⟩,
  ⟨4840815,5055353⟩,
  ⟨4840159,5054722⟩,
  ⟨4839505,5054093⟩
]

theorem screenA294200Block00576_00608 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00576 screenA294200Boundary00608 screenA294200Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 576 screenA294200Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00608_00640 : List CellEndpoint := [
  ⟨4838852,5053464⟩,
  ⟨4838199,5052837⟩,
  ⟨4837548,5052210⟩,
  ⟨4836898,5051585⟩,
  ⟨4836248,5050960⟩,
  ⟨4835600,5050336⟩,
  ⟨4834953,5049714⟩,
  ⟨4834306,5049092⟩,
  ⟨4833661,5048471⟩,
  ⟨4833016,5047851⟩,
  ⟨4832373,5047232⟩,
  ⟨4831730,5046614⟩,
  ⟨4831089,5045997⟩,
  ⟨4830448,5045381⟩,
  ⟨4829808,5044765⟩,
  ⟨4829169,5044151⟩,
  ⟨4828532,5043538⟩,
  ⟨4827895,5042925⟩,
  ⟨4827259,5042313⟩,
  ⟨4826624,5041703⟩,
  ⟨4825990,5041093⟩,
  ⟨4825357,5040484⟩,
  ⟨4824724,5039876⟩,
  ⟨4824093,5039269⟩,
  ⟨4823463,5038663⟩,
  ⟨4822833,5038057⟩,
  ⟨4822205,5037453⟩,
  ⟨4821577,5036849⟩,
  ⟨4820950,5036247⟩,
  ⟨4820325,5035645⟩,
  ⟨4819700,5035044⟩,
  ⟨4819076,5034444⟩
]

theorem screenA294200Block00608_00640 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00608 screenA294200Boundary00640 screenA294200Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 608 screenA294200Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00640_00672 : List CellEndpoint := [
  ⟨4818453,5033845⟩,
  ⟨4817830,5033246⟩,
  ⟨4817209,5032649⟩,
  ⟨4816589,5032052⟩,
  ⟨4815969,5031457⟩,
  ⟨4815351,5030862⟩,
  ⟨4814733,5030268⟩,
  ⟨4814116,5029675⟩,
  ⟨4813500,5029082⟩,
  ⟨4812885,5028491⟩,
  ⟨4812271,5027900⟩,
  ⟨4811657,5027310⟩,
  ⟨4811045,5026721⟩,
  ⟨4810433,5026133⟩,
  ⟨4809822,5025546⟩,
  ⟨4809212,5024960⟩,
  ⟨4808603,5024374⟩,
  ⟨4807995,5023789⟩,
  ⟨4807388,5023205⟩,
  ⟨4806781,5022622⟩,
  ⟨4806176,5022040⟩,
  ⟨4805571,5021459⟩,
  ⟨4804967,5020878⟩,
  ⟨4804364,5020298⟩,
  ⟨4803761,5019719⟩,
  ⟨4803160,5019141⟩,
  ⟨4802559,5018563⟩,
  ⟨4801959,5017987⟩,
  ⟨4801361,5017411⟩,
  ⟨4800762,5016836⟩,
  ⟨4800165,5016262⟩,
  ⟨4799569,5015688⟩
]

theorem screenA294200Block00640_00672 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00640 screenA294200Boundary00672 screenA294200Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 640 screenA294200Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00672_00704 : List CellEndpoint := [
  ⟨4798973,5015116⟩,
  ⟨4798378,5014544⟩,
  ⟨4797784,5013973⟩,
  ⟨4797191,5013403⟩,
  ⟨4796598,5012833⟩,
  ⟨4796007,5012265⟩,
  ⟨4795416,5011697⟩,
  ⟨4794826,5011130⟩,
  ⟨4794237,5010563⟩,
  ⟨4793648,5009998⟩,
  ⟨4793061,5009433⟩,
  ⟨4792474,5008869⟩,
  ⟨4791888,5008305⟩,
  ⟨4791302,5007743⟩,
  ⟨4790718,5007181⟩,
  ⟨4790134,5006620⟩,
  ⟨4789551,5006060⟩,
  ⟨4788969,5005500⟩,
  ⟨4788388,5004942⟩,
  ⟨4787807,5004384⟩,
  ⟨4787228,5003827⟩,
  ⟨4786649,5003270⟩,
  ⟨4786070,5002714⟩,
  ⟨4785493,5002159⟩,
  ⟨4784916,5001605⟩,
  ⟨4784340,5001052⟩,
  ⟨4783765,5000499⟩,
  ⟨4783190,4999947⟩,
  ⟨4782617,4999395⟩,
  ⟨4782044,4998845⟩,
  ⟨4781472,4998295⟩,
  ⟨4780900,4997746⟩
]

theorem screenA294200Block00672_00704 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00672 screenA294200Boundary00704 screenA294200Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 672 screenA294200Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00704_00736 : List CellEndpoint := [
  ⟨4780330,4997198⟩,
  ⟨4779760,4996650⟩,
  ⟨4779190,4996103⟩,
  ⟨4778622,4995557⟩,
  ⟨4778054,4995011⟩,
  ⟨4777487,4994466⟩,
  ⟨4776921,4993922⟩,
  ⟨4776356,4993379⟩,
  ⟨4775791,4992836⟩,
  ⟨4775227,4992294⟩,
  ⟨4774663,4991753⟩,
  ⟨4774101,4991212⟩,
  ⟨4773539,4990673⟩,
  ⟨4772978,4990133⟩,
  ⟨4772417,4989595⟩,
  ⟨4771858,4989057⟩,
  ⟨4771299,4988520⟩,
  ⟨4770740,4987984⟩,
  ⟨4770183,4987448⟩,
  ⟨4769626,4986913⟩,
  ⟨4769070,4986379⟩,
  ⟨4768514,4985845⟩,
  ⟨4767960,4985312⟩,
  ⟨4767406,4984780⟩,
  ⟨4766852,4984248⟩,
  ⟨4766300,4983717⟩,
  ⟨4765748,4983187⟩,
  ⟨4765197,4982658⟩,
  ⟨4764646,4982129⟩,
  ⟨4764096,4981600⟩,
  ⟨4763547,4981073⟩,
  ⟨4762999,4980546⟩
]

theorem screenA294200Block00704_00736 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00704 screenA294200Boundary00736 screenA294200Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 704 screenA294200Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00736_00768 : List CellEndpoint := [
  ⟨4762451,4980020⟩,
  ⟨4761904,4979494⟩,
  ⟨4761357,4978969⟩,
  ⟨4760811,4978445⟩,
  ⟨4760266,4977921⟩,
  ⟨4759722,4977398⟩,
  ⟨4759178,4976876⟩,
  ⟨4758635,4976355⟩,
  ⟨4758093,4975834⟩,
  ⟨4757551,4975313⟩,
  ⟨4757010,4974794⟩,
  ⟨4756470,4974275⟩,
  ⟨4755930,4973756⟩,
  ⟨4755391,4973238⟩,
  ⟨4754853,4972721⟩,
  ⟨4754315,4972205⟩,
  ⟨4753778,4971689⟩,
  ⟨4753242,4971174⟩,
  ⟨4752706,4970659⟩,
  ⟨4752171,4970145⟩,
  ⟨4751636,4969632⟩,
  ⟨4751103,4969119⟩,
  ⟨4750569,4968607⟩,
  ⟨4750037,4968096⟩,
  ⟨4749505,4967585⟩,
  ⟨4748974,4967075⟩,
  ⟨4748443,4966565⟩,
  ⟨4747914,4966057⟩,
  ⟨4747384,4965548⟩,
  ⟨4746856,4965041⟩,
  ⟨4746328,4964533⟩,
  ⟨4745800,4964027⟩
]

theorem screenA294200Block00736_00768 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00736 screenA294200Boundary00768 screenA294200Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 736 screenA294200Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00768_00800 : List CellEndpoint := [
  ⟨4745273,4963521⟩,
  ⟨4744747,4963016⟩,
  ⟨4744222,4962511⟩,
  ⟨4743697,4962007⟩,
  ⟨4743173,4961504⟩,
  ⟨4742649,4961001⟩,
  ⟨4742126,4960499⟩,
  ⟨4741604,4959997⟩,
  ⟨4741082,4959496⟩,
  ⟨4740561,4958996⟩,
  ⟨4740041,4958496⟩,
  ⟨4739521,4957997⟩,
  ⟨4739001,4957498⟩,
  ⟨4738483,4957000⟩,
  ⟨4737965,4956503⟩,
  ⟨4737447,4956006⟩,
  ⟨4736930,4955510⟩,
  ⟨4736414,4955014⟩,
  ⟨4735898,4954519⟩,
  ⟨4735383,4954024⟩,
  ⟨4734869,4953530⟩,
  ⟨4734355,4953037⟩,
  ⟨4733842,4952544⟩,
  ⟨4733329,4952052⟩,
  ⟨4732817,4951560⟩,
  ⟨4732306,4951069⟩,
  ⟨4731795,4950579⟩,
  ⟨4731285,4950089⟩,
  ⟨4730775,4949600⟩,
  ⟨4730266,4949111⟩,
  ⟨4729758,4948623⟩,
  ⟨4729250,4948135⟩
]

theorem screenA294200Block00768_00800 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00768 screenA294200Boundary00800 screenA294200Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 768 screenA294200Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00800_00832 : List CellEndpoint := [
  ⟨4728742,4947648⟩,
  ⟨4728236,4947162⟩,
  ⟨4727729,4946676⟩,
  ⟨4727224,4946190⟩,
  ⟨4726719,4945706⟩,
  ⟨4726214,4945221⟩,
  ⟨4725711,4944738⟩,
  ⟨4725207,4944254⟩,
  ⟨4724705,4943772⟩,
  ⟨4724202,4943290⟩,
  ⟨4723701,4942808⟩,
  ⟨4723200,4942327⟩,
  ⟨4722700,4941847⟩,
  ⟨4722200,4941367⟩,
  ⟨4721700,4940888⟩,
  ⟨4721202,4940409⟩,
  ⟨4720704,4939931⟩,
  ⟨4720206,4939453⟩,
  ⟨4719709,4938976⟩,
  ⟨4719212,4938500⟩,
  ⟨4718716,4938024⟩,
  ⟨4718221,4937548⟩,
  ⟨4717726,4937073⟩,
  ⟨4717232,4936599⟩,
  ⟨4716738,4936125⟩,
  ⟨4716245,4935652⟩,
  ⟨4715753,4935179⟩,
  ⟨4715260,4934706⟩,
  ⟨4714769,4934235⟩,
  ⟨4714278,4933763⟩,
  ⟨4713788,4933293⟩,
  ⟨4713298,4932823⟩
]

theorem screenA294200Block00800_00832 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00800 screenA294200Boundary00832 screenA294200Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 800 screenA294200Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00832_00864 : List CellEndpoint := [
  ⟨4712808,4932353⟩,
  ⟨4712319,4931884⟩,
  ⟨4711831,4931415⟩,
  ⟨4711343,4930947⟩,
  ⟨4710856,4930479⟩,
  ⟨4710370,4930012⟩,
  ⟨4709883,4929546⟩,
  ⟨4709398,4929080⟩,
  ⟨4708913,4928614⟩,
  ⟨4708428,4928149⟩,
  ⟨4707944,4927685⟩,
  ⟨4707461,4927221⟩,
  ⟨4706978,4926757⟩,
  ⟨4706495,4926294⟩,
  ⟨4706014,4925832⟩,
  ⟨4705532,4925370⟩,
  ⟨4705051,4924909⟩,
  ⟨4704571,4924448⟩,
  ⟨4704091,4923987⟩,
  ⟨4703612,4923527⟩,
  ⟨4703133,4923068⟩,
  ⟨4702655,4922609⟩,
  ⟨4702177,4922150⟩,
  ⟨4701700,4921692⟩,
  ⟨4701223,4921235⟩,
  ⟨4700747,4920778⟩,
  ⟨4700271,4920322⟩,
  ⟨4699796,4919866⟩,
  ⟨4699321,4919410⟩,
  ⟨4698847,4918955⟩,
  ⟨4698374,4918501⟩,
  ⟨4697900,4918047⟩
]

theorem screenA294200Block00832_00864 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00832 screenA294200Boundary00864 screenA294200Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 832 screenA294200Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00864_00896 : List CellEndpoint := [
  ⟨4697428,4917593⟩,
  ⟨4696956,4917140⟩,
  ⟨4696484,4916688⟩,
  ⟨4696013,4916235⟩,
  ⟨4695542,4915784⟩,
  ⟨4695072,4915333⟩,
  ⟨4694602,4914882⟩,
  ⟨4694133,4914432⟩,
  ⟨4693664,4913982⟩,
  ⟨4693196,4913533⟩,
  ⟨4692729,4913084⟩,
  ⟨4692261,4912636⟩,
  ⟨4691795,4912188⟩,
  ⟨4691328,4911741⟩,
  ⟨4690863,4911294⟩,
  ⟨4690397,4910848⟩,
  ⟨4689933,4910402⟩,
  ⟨4689468,4909957⟩,
  ⟨4689005,4909512⟩,
  ⟨4688541,4909067⟩,
  ⟨4688078,4908623⟩,
  ⟨4687616,4908180⟩,
  ⟨4687154,4907737⟩,
  ⟨4686693,4907294⟩,
  ⟨4686232,4906852⟩,
  ⟨4685772,4906410⟩,
  ⟨4685312,4905969⟩,
  ⟨4684852,4905528⟩,
  ⟨4684393,4905088⟩,
  ⟨4683935,4904648⟩,
  ⟨4683476,4904209⟩,
  ⟨4683019,4903770⟩
]

theorem screenA294200Block00864_00896 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00864 screenA294200Boundary00896 screenA294200Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 864 screenA294200Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00896_00928 : List CellEndpoint := [
  ⟨4682562,4903331⟩,
  ⟨4682105,4902893⟩,
  ⟨4681649,4902455⟩,
  ⟨4681193,4902018⟩,
  ⟨4680738,4901582⟩,
  ⟨4680283,4901145⟩,
  ⟨4679829,4900710⟩,
  ⟨4679375,4900274⟩,
  ⟨4678922,4899839⟩,
  ⟨4678469,4899405⟩,
  ⟨4678016,4898971⟩,
  ⟨4677564,4898537⟩,
  ⟨4677112,4898104⟩,
  ⟨4676661,4897671⟩,
  ⟨4676211,4897239⟩,
  ⟨4675760,4896807⟩,
  ⟨4675311,4896376⟩,
  ⟨4674861,4895945⟩,
  ⟨4674413,4895515⟩,
  ⟨4673964,4895085⟩,
  ⟨4673516,4894655⟩,
  ⟨4673069,4894226⟩,
  ⟨4672622,4893797⟩,
  ⟨4672175,4893369⟩,
  ⟨4671729,4892941⟩,
  ⟨4671283,4892513⟩,
  ⟨4670838,4892086⟩,
  ⟨4670393,4891660⟩,
  ⟨4669949,4891233⟩,
  ⟨4669505,4890808⟩,
  ⟨4669061,4890382⟩,
  ⟨4668618,4889957⟩
]

theorem screenA294200Block00896_00928 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00896 screenA294200Boundary00928 screenA294200Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 896 screenA294200Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00928_00960 : List CellEndpoint := [
  ⟨4668175,4889533⟩,
  ⟨4667733,4889109⟩,
  ⟨4667292,4888685⟩,
  ⟨4666850,4888262⟩,
  ⟨4666409,4887839⟩,
  ⟨4665969,4887417⟩,
  ⟨4665529,4886995⟩,
  ⟨4665089,4886573⟩,
  ⟨4664650,4886152⟩,
  ⟨4664211,4885732⟩,
  ⟨4663773,4885311⟩,
  ⟨4663335,4884891⟩,
  ⟨4662898,4884472⟩,
  ⟨4662461,4884053⟩,
  ⟨4662024,4883634⟩,
  ⟨4661588,4883216⟩,
  ⟨4661152,4882798⟩,
  ⟨4660717,4882381⟩,
  ⟨4660282,4881964⟩,
  ⟨4659848,4881547⟩,
  ⟨4659414,4881131⟩,
  ⟨4658980,4880715⟩,
  ⟨4658547,4880300⟩,
  ⟨4658114,4879885⟩,
  ⟨4657681,4879470⟩,
  ⟨4657250,4879056⟩,
  ⟨4656818,4878642⟩,
  ⟨4656387,4878229⟩,
  ⟨4655956,4877816⟩,
  ⟨4655526,4877403⟩,
  ⟨4655096,4876991⟩,
  ⟨4654666,4876580⟩
]

theorem screenA294200Block00928_00960 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00928 screenA294200Boundary00960 screenA294200Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 928 screenA294200Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00960_00992 : List CellEndpoint := [
  ⟨4654237,4876168⟩,
  ⟨4653809,4875757⟩,
  ⟨4653380,4875347⟩,
  ⟨4652953,4874936⟩,
  ⟨4652525,4874527⟩,
  ⟨4652098,4874117⟩,
  ⟨4651672,4873708⟩,
  ⟨4651245,4873300⟩,
  ⟨4650820,4872891⟩,
  ⟨4650394,4872484⟩,
  ⟨4649969,4872076⟩,
  ⟨4649544,4871669⟩,
  ⟨4649120,4871262⟩,
  ⟨4648696,4870856⟩,
  ⟨4648273,4870450⟩,
  ⟨4647850,4870045⟩,
  ⟨4647427,4869640⟩,
  ⟨4647005,4869235⟩,
  ⟨4646583,4868830⟩,
  ⟨4646162,4868426⟩,
  ⟨4645741,4868023⟩,
  ⟨4645320,4867620⟩,
  ⟨4644900,4867217⟩,
  ⟨4644480,4866814⟩,
  ⟨4644061,4866412⟩,
  ⟨4643642,4866011⟩,
  ⟨4643223,4865609⟩,
  ⟨4642805,4865208⟩,
  ⟨4642387,4864808⟩,
  ⟨4641969,4864408⟩,
  ⟨4641552,4864008⟩,
  ⟨4641135,4863608⟩
]

theorem screenA294200Block00960_00992 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00960 screenA294200Boundary00992 screenA294200Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 960 screenA294200Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00992_01024 : List CellEndpoint := [
  ⟨4640719,4863209⟩,
  ⟨4640303,4862810⟩,
  ⟨4639888,4862412⟩,
  ⟨4639472,4862014⟩,
  ⟨4639058,4861617⟩,
  ⟨4638643,4861219⟩,
  ⟨4638229,4860822⟩,
  ⟨4637815,4860426⟩,
  ⟨4637402,4860030⟩,
  ⟨4636989,4859634⟩,
  ⟨4636577,4859239⟩,
  ⟨4636164,4858844⟩,
  ⟨4635753,4858449⟩,
  ⟨4635341,4858055⟩,
  ⟨4634930,4857661⟩,
  ⟨4634520,4857267⟩,
  ⟨4634109,4856874⟩,
  ⟨4633699,4856481⟩,
  ⟨4633290,4856089⟩,
  ⟨4632881,4855696⟩,
  ⟨4632472,4855305⟩,
  ⟨4632063,4854913⟩,
  ⟨4631655,4854522⟩,
  ⟨4631248,4854131⟩,
  ⟨4630840,4853741⟩,
  ⟨4630433,4853351⟩,
  ⟨4630027,4852961⟩,
  ⟨4629621,4852572⟩,
  ⟨4629215,4852183⟩,
  ⟨4628809,4851795⟩,
  ⟨4628404,4851406⟩,
  ⟨4627999,4851019⟩
]

theorem screenA294200Block00992_01024 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00992 screenA294200Boundary01024 screenA294200Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 992 screenA294200Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows00512_00576 : List CellEndpoint := screenA294200Rows00512_00544++screenA294200Rows00544_00576
theorem screenA294200Block00512_00576 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00512 screenA294200Boundary00576 screenA294200Rows00512_00576 :=
  screenA294200Block00512_00544.append screenA294200Block00544_00576

def screenA294200Rows00576_00640 : List CellEndpoint := screenA294200Rows00576_00608++screenA294200Rows00608_00640
theorem screenA294200Block00576_00640 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00576 screenA294200Boundary00640 screenA294200Rows00576_00640 :=
  screenA294200Block00576_00608.append screenA294200Block00608_00640

def screenA294200Rows00512_00640 : List CellEndpoint := screenA294200Rows00512_00576++screenA294200Rows00576_00640
theorem screenA294200Block00512_00640 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00512 screenA294200Boundary00640 screenA294200Rows00512_00640 :=
  screenA294200Block00512_00576.append screenA294200Block00576_00640

def screenA294200Rows00640_00704 : List CellEndpoint := screenA294200Rows00640_00672++screenA294200Rows00672_00704
theorem screenA294200Block00640_00704 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00640 screenA294200Boundary00704 screenA294200Rows00640_00704 :=
  screenA294200Block00640_00672.append screenA294200Block00672_00704

def screenA294200Rows00704_00768 : List CellEndpoint := screenA294200Rows00704_00736++screenA294200Rows00736_00768
theorem screenA294200Block00704_00768 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00704 screenA294200Boundary00768 screenA294200Rows00704_00768 :=
  screenA294200Block00704_00736.append screenA294200Block00736_00768

def screenA294200Rows00640_00768 : List CellEndpoint := screenA294200Rows00640_00704++screenA294200Rows00704_00768
theorem screenA294200Block00640_00768 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00640 screenA294200Boundary00768 screenA294200Rows00640_00768 :=
  screenA294200Block00640_00704.append screenA294200Block00704_00768

def screenA294200Rows00512_00768 : List CellEndpoint := screenA294200Rows00512_00640++screenA294200Rows00640_00768
theorem screenA294200Block00512_00768 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00512 screenA294200Boundary00768 screenA294200Rows00512_00768 :=
  screenA294200Block00512_00640.append screenA294200Block00640_00768

def screenA294200Rows00768_00832 : List CellEndpoint := screenA294200Rows00768_00800++screenA294200Rows00800_00832
theorem screenA294200Block00768_00832 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00768 screenA294200Boundary00832 screenA294200Rows00768_00832 :=
  screenA294200Block00768_00800.append screenA294200Block00800_00832

def screenA294200Rows00832_00896 : List CellEndpoint := screenA294200Rows00832_00864++screenA294200Rows00864_00896
theorem screenA294200Block00832_00896 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00832 screenA294200Boundary00896 screenA294200Rows00832_00896 :=
  screenA294200Block00832_00864.append screenA294200Block00864_00896

def screenA294200Rows00768_00896 : List CellEndpoint := screenA294200Rows00768_00832++screenA294200Rows00832_00896
theorem screenA294200Block00768_00896 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00768 screenA294200Boundary00896 screenA294200Rows00768_00896 :=
  screenA294200Block00768_00832.append screenA294200Block00832_00896

def screenA294200Rows00896_00960 : List CellEndpoint := screenA294200Rows00896_00928++screenA294200Rows00928_00960
theorem screenA294200Block00896_00960 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00896 screenA294200Boundary00960 screenA294200Rows00896_00960 :=
  screenA294200Block00896_00928.append screenA294200Block00928_00960

def screenA294200Rows00960_01024 : List CellEndpoint := screenA294200Rows00960_00992++screenA294200Rows00992_01024
theorem screenA294200Block00960_01024 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00960 screenA294200Boundary01024 screenA294200Rows00960_01024 :=
  screenA294200Block00960_00992.append screenA294200Block00992_01024

def screenA294200Rows00896_01024 : List CellEndpoint := screenA294200Rows00896_00960++screenA294200Rows00960_01024
theorem screenA294200Block00896_01024 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00896 screenA294200Boundary01024 screenA294200Rows00896_01024 :=
  screenA294200Block00896_00960.append screenA294200Block00960_01024

def screenA294200Rows00768_01024 : List CellEndpoint := screenA294200Rows00768_00896++screenA294200Rows00896_01024
theorem screenA294200Block00768_01024 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00768 screenA294200Boundary01024 screenA294200Rows00768_01024 :=
  screenA294200Block00768_00896.append screenA294200Block00896_01024

def screenA294200Rows00512_01024 : List CellEndpoint := screenA294200Rows00512_00768++screenA294200Rows00768_01024
theorem screenA294200Block00512_01024 : GridCertificateBlock screenA294200Parameters screenA294200Boundary00512 screenA294200Boundary01024 screenA294200Rows00512_01024 :=
  screenA294200Block00512_00768.append screenA294200Block00768_01024

end V8.RealModel.ScreenGrid
