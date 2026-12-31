import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows00256_00288 : List CellEndpoint := [
  ⟨4955124,5166068⟩,
  ⟨4953614,5164609⟩,
  ⟨4952109,5163156⟩,
  ⟨4950609,5161708⟩,
  ⟨4949115,5160266⟩,
  ⟨4947626,5158828⟩,
  ⟨4946142,5157396⟩,
  ⟨4944664,5155969⟩,
  ⟨4943191,5154546⟩,
  ⟨4941723,5153129⟩,
  ⟨4940259,5151717⟩,
  ⟨4938801,5150310⟩,
  ⟨4937348,5148907⟩,
  ⟨4935901,5147510⟩,
  ⟨4934458,5146117⟩,
  ⟨4933019,5144729⟩,
  ⟨4931586,5143346⟩,
  ⟨4930158,5141967⟩,
  ⟨4928734,5140594⟩,
  ⟨4927316,5139225⟩,
  ⟨4925902,5137860⟩,
  ⟨4924492,5136501⟩,
  ⟨4923088,5135145⟩,
  ⟨4921688,5133795⟩,
  ⟨4920293,5132448⟩,
  ⟨4918902,5131107⟩,
  ⟨4917516,5129769⟩,
  ⟨4916134,5128436⟩,
  ⟨4914757,5127108⟩,
  ⟨4913384,5125784⟩,
  ⟨4912016,5124464⟩,
  ⟨4910652,5123148⟩
]

theorem screenExample100000Block00256_00288 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00256 screenExample100000Boundary00288 screenExample100000Rows00256_00288 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 256 screenExample100000Rows00256_00288 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00288_00320 : List CellEndpoint := [
  ⟨4909293,5121837⟩,
  ⟨4907938,5120530⟩,
  ⟨4906587,5119227⟩,
  ⟨4905241,5117928⟩,
  ⟨4903898,5116634⟩,
  ⟨4902560,5115343⟩,
  ⟨4901227,5114057⟩,
  ⟨4899897,5112775⟩,
  ⟨4898571,5111497⟩,
  ⟨4897250,5110222⟩,
  ⟨4895933,5108952⟩,
  ⟨4894620,5107686⟩,
  ⟨4893311,5106424⟩,
  ⟨4892005,5105165⟩,
  ⟨4890704,5103911⟩,
  ⟨4889407,5102660⟩,
  ⟨4888114,5101413⟩,
  ⟨4886825,5100170⟩,
  ⟨4885539,5098931⟩,
  ⟨4884258,5097696⟩,
  ⟨4882980,5096464⟩,
  ⟨4881706,5095236⟩,
  ⟨4880436,5094011⟩,
  ⟨4879170,5092791⟩,
  ⟨4877907,5091574⟩,
  ⟨4876649,5090360⟩,
  ⟨4875393,5089151⟩,
  ⟨4874142,5087944⟩,
  ⟨4872894,5086742⟩,
  ⟨4871650,5085543⟩,
  ⟨4870409,5084347⟩,
  ⟨4869172,5083155⟩
]

theorem screenExample100000Block00288_00320 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00288 screenExample100000Boundary00320 screenExample100000Rows00288_00320 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 288 screenExample100000Rows00288_00320 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00320_00352 : List CellEndpoint := [
  ⟨4867939,5081966⟩,
  ⟨4866709,5080781⟩,
  ⟨4865483,5079599⟩,
  ⟨4864260,5078421⟩,
  ⟨4863041,5077246⟩,
  ⟨4861825,5076075⟩,
  ⟨4860613,5074906⟩,
  ⟨4859404,5073741⟩,
  ⟨4858198,5072580⟩,
  ⟨4856996,5071422⟩,
  ⟨4855797,5070267⟩,
  ⟨4854601,5069115⟩,
  ⟨4853409,5067966⟩,
  ⟨4852220,5066821⟩,
  ⟨4851035,5065679⟩,
  ⟨4849852,5064540⟩,
  ⟨4848673,5063404⟩,
  ⟨4847497,5062271⟩,
  ⟨4846325,5061142⟩,
  ⟨4845155,5060015⟩,
  ⟨4843989,5058892⟩,
  ⟨4842826,5057771⟩,
  ⟨4841666,5056654⟩,
  ⟨4840509,5055540⟩,
  ⟨4839355,5054429⟩,
  ⟨4838205,5053321⟩,
  ⟨4837057,5052215⟩,
  ⟨4835913,5051113⟩,
  ⟨4834771,5050014⟩,
  ⟨4833632,5048917⟩,
  ⟨4832497,5047824⟩,
  ⟨4831364,5046733⟩
]

theorem screenExample100000Block00320_00352 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00320 screenExample100000Boundary00352 screenExample100000Rows00320_00352 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 320 screenExample100000Rows00320_00352 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00352_00384 : List CellEndpoint := [
  ⟨4830235,5045646⟩,
  ⟨4829108,5044561⟩,
  ⟨4827985,5043479⟩,
  ⟨4826864,5042400⟩,
  ⟨4825746,5041323⟩,
  ⟨4824631,5040250⟩,
  ⟨4823519,5039179⟩,
  ⟨4822410,5038111⟩,
  ⟨4821303,5037046⟩,
  ⟨4820200,5035984⟩,
  ⟨4819099,5034924⟩,
  ⟨4818001,5033867⟩,
  ⟨4816906,5032813⟩,
  ⟨4815813,5031761⟩,
  ⟨4814724,5030712⟩,
  ⟨4813637,5029666⟩,
  ⟨4812553,5028622⟩,
  ⟨4811471,5027581⟩,
  ⟨4810392,5026543⟩,
  ⟨4809316,5025507⟩,
  ⟨4808243,5024474⟩,
  ⟨4807172,5023443⟩,
  ⟨4806104,5022415⟩,
  ⟨4805038,5021390⟩,
  ⟨4803975,5020367⟩,
  ⟨4802915,5019346⟩,
  ⟨4801857,5018328⟩,
  ⟨4800802,5017313⟩,
  ⟨4799750,5016300⟩,
  ⟨4798699,5015290⟩,
  ⟨4797652,5014282⟩,
  ⟨4796607,5013276⟩
]

theorem screenExample100000Block00352_00384 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00352 screenExample100000Boundary00384 screenExample100000Rows00352_00384 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 352 screenExample100000Rows00352_00384 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00384_00416 : List CellEndpoint := [
  ⟨4795564,5012273⟩,
  ⟨4794524,5011272⟩,
  ⟨4793487,5010274⟩,
  ⟨4792452,5009278⟩,
  ⟨4791419,5008284⟩,
  ⟨4790389,5007293⟩,
  ⟨4789361,5006305⟩,
  ⟨4788336,5005318⟩,
  ⟨4787313,5004334⟩,
  ⟨4786293,5003352⟩,
  ⟨4785275,5002373⟩,
  ⟨4784259,5001396⟩,
  ⟨4783245,5000421⟩,
  ⟨4782234,4999448⟩,
  ⟨4781226,4998478⟩,
  ⟨4780219,4997510⟩,
  ⟨4779215,4996544⟩,
  ⟨4778214,4995581⟩,
  ⟨4777214,4994619⟩,
  ⟨4776217,4993660⟩,
  ⟨4775222,4992703⟩,
  ⟨4774230,4991749⟩,
  ⟨4773239,4990796⟩,
  ⟨4772251,4989846⟩,
  ⟨4771265,4988898⟩,
  ⟨4770282,4987952⟩,
  ⟨4769300,4987008⟩,
  ⟨4768321,4986066⟩,
  ⟨4767344,4985126⟩,
  ⟨4766369,4984189⟩,
  ⟨4765396,4983253⟩,
  ⟨4764426,4982320⟩
]

theorem screenExample100000Block00384_00416 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00384 screenExample100000Boundary00416 screenExample100000Rows00384_00416 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 384 screenExample100000Rows00384_00416 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00416_00448 : List CellEndpoint := [
  ⟨4763457,4981389⟩,
  ⟨4762491,4980460⟩,
  ⟨4761527,4979533⟩,
  ⟨4760565,4978608⟩,
  ⟨4759605,4977685⟩,
  ⟨4758647,4976764⟩,
  ⟨4757691,4975845⟩,
  ⟨4756737,4974928⟩,
  ⟨4755786,4974013⟩,
  ⟨4754836,4973100⟩,
  ⟨4753889,4972189⟩,
  ⟨4752943,4971280⟩,
  ⟨4752000,4970373⟩,
  ⟨4751059,4969468⟩,
  ⟨4750119,4968565⟩,
  ⟨4749182,4967664⟩,
  ⟨4748246,4966765⟩,
  ⟨4747313,4965868⟩,
  ⟨4746382,4964972⟩,
  ⟨4745452,4964079⟩,
  ⟨4744525,4963187⟩,
  ⟨4743599,4962298⟩,
  ⟨4742676,4961410⟩,
  ⟨4741754,4960524⟩,
  ⟨4740834,4959640⟩,
  ⟨4739917,4958758⟩,
  ⟨4739001,4957878⟩,
  ⟨4738087,4956999⟩,
  ⟨4737175,4956123⟩,
  ⟨4736264,4955248⟩,
  ⟨4735356,4954375⟩,
  ⟨4734450,4953504⟩
]

theorem screenExample100000Block00416_00448 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00416 screenExample100000Boundary00448 screenExample100000Rows00416_00448 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 416 screenExample100000Rows00416_00448 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00448_00480 : List CellEndpoint := [
  ⟨4733545,4952635⟩,
  ⟨4732642,4951767⟩,
  ⟨4731741,4950901⟩,
  ⟨4730842,4950038⟩,
  ⟨4729945,4949175⟩,
  ⟨4729050,4948315⟩,
  ⟨4728156,4947456⟩,
  ⟨4727264,4946599⟩,
  ⟨4726374,4945744⟩,
  ⟨4725486,4944891⟩,
  ⟨4724600,4944039⟩,
  ⟨4723715,4943189⟩,
  ⟨4722832,4942341⟩,
  ⟨4721951,4941494⟩,
  ⟨4721072,4940649⟩,
  ⟨4720194,4939806⟩,
  ⟨4719318,4938965⟩,
  ⟨4718444,4938125⟩,
  ⟨4717572,4937287⟩,
  ⟨4716701,4936450⟩,
  ⟨4715832,4935616⟩,
  ⟨4714965,4934782⟩,
  ⟨4714099,4933951⟩,
  ⟨4713235,4933121⟩,
  ⟨4712373,4932293⟩,
  ⟨4711512,4931466⟩,
  ⟨4710653,4930641⟩,
  ⟨4709796,4929818⟩,
  ⟨4708941,4928996⟩,
  ⟨4708087,4928176⟩,
  ⟨4707234,4927357⟩,
  ⟨4706384,4926540⟩
]

theorem screenExample100000Block00448_00480 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00448 screenExample100000Boundary00480 screenExample100000Rows00448_00480 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 448 screenExample100000Rows00448_00480 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00480_00512 : List CellEndpoint := [
  ⟨4705535,4925725⟩,
  ⟨4704687,4924911⟩,
  ⟨4703842,4924099⟩,
  ⟨4702997,4923288⟩,
  ⟨4702155,4922479⟩,
  ⟨4701314,4921671⟩,
  ⟨4700475,4920865⟩,
  ⟨4699637,4920060⟩,
  ⟨4698801,4919257⟩,
  ⟨4697966,4918456⟩,
  ⟨4697133,4917656⟩,
  ⟨4696301,4916857⟩,
  ⟨4695471,4916060⟩,
  ⟨4694643,4915265⟩,
  ⟨4693816,4914471⟩,
  ⟨4692991,4913678⟩,
  ⟨4692167,4912887⟩,
  ⟨4691345,4912098⟩,
  ⟨4690524,4911310⟩,
  ⟨4689705,4910523⟩,
  ⟨4688887,4909738⟩,
  ⟨4688070,4908954⟩,
  ⟨4687256,4908172⟩,
  ⟨4686442,4907391⟩,
  ⟨4685631,4906612⟩,
  ⟨4684820,4905834⟩,
  ⟨4684011,4905057⟩,
  ⟨4683204,4904282⟩,
  ⟨4682398,4903509⟩,
  ⟨4681594,4902736⟩,
  ⟨4680791,4901965⟩,
  ⟨4679989,4901196⟩
]

theorem screenExample100000Block00480_00512 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00480 screenExample100000Boundary00512 screenExample100000Rows00480_00512 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 480 screenExample100000Rows00480_00512 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows00256_00320 : List CellEndpoint := screenExample100000Rows00256_00288++screenExample100000Rows00288_00320
theorem screenExample100000Block00256_00320 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00256 screenExample100000Boundary00320 screenExample100000Rows00256_00320 :=
  screenExample100000Block00256_00288.append screenExample100000Block00288_00320

def screenExample100000Rows00320_00384 : List CellEndpoint := screenExample100000Rows00320_00352++screenExample100000Rows00352_00384
theorem screenExample100000Block00320_00384 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00320 screenExample100000Boundary00384 screenExample100000Rows00320_00384 :=
  screenExample100000Block00320_00352.append screenExample100000Block00352_00384

def screenExample100000Rows00256_00384 : List CellEndpoint := screenExample100000Rows00256_00320++screenExample100000Rows00320_00384
theorem screenExample100000Block00256_00384 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00256 screenExample100000Boundary00384 screenExample100000Rows00256_00384 :=
  screenExample100000Block00256_00320.append screenExample100000Block00320_00384

def screenExample100000Rows00384_00448 : List CellEndpoint := screenExample100000Rows00384_00416++screenExample100000Rows00416_00448
theorem screenExample100000Block00384_00448 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00384 screenExample100000Boundary00448 screenExample100000Rows00384_00448 :=
  screenExample100000Block00384_00416.append screenExample100000Block00416_00448

def screenExample100000Rows00448_00512 : List CellEndpoint := screenExample100000Rows00448_00480++screenExample100000Rows00480_00512
theorem screenExample100000Block00448_00512 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00448 screenExample100000Boundary00512 screenExample100000Rows00448_00512 :=
  screenExample100000Block00448_00480.append screenExample100000Block00480_00512

def screenExample100000Rows00384_00512 : List CellEndpoint := screenExample100000Rows00384_00448++screenExample100000Rows00448_00512
theorem screenExample100000Block00384_00512 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00384 screenExample100000Boundary00512 screenExample100000Rows00384_00512 :=
  screenExample100000Block00384_00448.append screenExample100000Block00448_00512

def screenExample100000Rows00256_00512 : List CellEndpoint := screenExample100000Rows00256_00384++screenExample100000Rows00384_00512
theorem screenExample100000Block00256_00512 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary00256 screenExample100000Boundary00512 screenExample100000Rows00256_00512 :=
  screenExample100000Block00256_00384.append screenExample100000Block00384_00512

end V8.RealModel.ScreenGrid
