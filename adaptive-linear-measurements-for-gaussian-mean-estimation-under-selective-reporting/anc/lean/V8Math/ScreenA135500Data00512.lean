import V8Math.ScreenA135500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA135500Rows00512_00544 : List CellEndpoint := [
  ⟨4744570,4963099⟩,
  ⟨4743781,4962341⟩,
  ⟨4742994,4961585⟩,
  ⟨4742208,4960830⟩,
  ⟨4741424,4960076⟩,
  ⟨4740641,4959324⟩,
  ⟨4739860,4958573⟩,
  ⟨4739080,4957823⟩,
  ⟨4738301,4957075⟩,
  ⟨4737523,4956328⟩,
  ⟨4736747,4955583⟩,
  ⟨4735973,4954839⟩,
  ⟨4735200,4954096⟩,
  ⟨4734428,4953354⟩,
  ⟨4733657,4952614⟩,
  ⟨4732888,4951875⟩,
  ⟨4732120,4951137⟩,
  ⟨4731353,4950401⟩,
  ⟨4730588,4949665⟩,
  ⟨4729824,4948932⟩,
  ⟨4729062,4948199⟩,
  ⟨4728300,4947468⟩,
  ⟨4727540,4946738⟩,
  ⟨4726782,4946009⟩,
  ⟨4726024,4945282⟩,
  ⟨4725268,4944555⟩,
  ⟨4724514,4943830⟩,
  ⟨4723760,4943107⟩,
  ⟨4723008,4942384⟩,
  ⟨4722257,4941663⟩,
  ⟨4721507,4940943⟩,
  ⟨4720759,4940224⟩
]

theorem screenA135500Block00512_00544 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00512 screenA135500Boundary00544 screenA135500Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 512 screenA135500Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00544_00576 : List CellEndpoint := [
  ⟨4720012,4939507⟩,
  ⟨4719266,4938790⟩,
  ⟨4718522,4938075⟩,
  ⟨4717778,4937361⟩,
  ⟨4717036,4936649⟩,
  ⟨4716295,4935937⟩,
  ⟨4715556,4935227⟩,
  ⟨4714817,4934518⟩,
  ⟨4714080,4933810⟩,
  ⟨4713344,4933103⟩,
  ⟨4712610,4932398⟩,
  ⟨4711876,4931693⟩,
  ⟨4711144,4930990⟩,
  ⟨4710413,4930288⟩,
  ⟨4709683,4929587⟩,
  ⟨4708954,4928888⟩,
  ⟨4708227,4928189⟩,
  ⟨4707501,4927492⟩,
  ⟨4706775,4926795⟩,
  ⟨4706052,4926100⟩,
  ⟨4705329,4925406⟩,
  ⟨4704607,4924714⟩,
  ⟨4703887,4924022⟩,
  ⟨4703168,4923331⟩,
  ⟨4702450,4922642⟩,
  ⟨4701733,4921954⟩,
  ⟨4701017,4921267⟩,
  ⟨4700303,4920581⟩,
  ⟨4699589,4919896⟩,
  ⟨4698877,4919212⟩,
  ⟨4698166,4918529⟩,
  ⟨4697456,4917847⟩
]

theorem screenA135500Block00544_00576 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00544 screenA135500Boundary00576 screenA135500Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 544 screenA135500Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00576_00608 : List CellEndpoint := [
  ⟨4696747,4917167⟩,
  ⟨4696039,4916488⟩,
  ⟨4695333,4915809⟩,
  ⟨4694627,4915132⟩,
  ⟨4693923,4914456⟩,
  ⟨4693219,4913781⟩,
  ⟨4692517,4913107⟩,
  ⟨4691816,4912434⟩,
  ⟨4691116,4911762⟩,
  ⟨4690417,4911091⟩,
  ⟨4689720,4910421⟩,
  ⟨4689023,4909753⟩,
  ⟨4688327,4909085⟩,
  ⟨4687633,4908418⟩,
  ⟨4686940,4907753⟩,
  ⟨4686247,4907088⟩,
  ⟨4685556,4906425⟩,
  ⟨4684866,4905762⟩,
  ⟨4684177,4905101⟩,
  ⟨4683489,4904441⟩,
  ⟨4682802,4903781⟩,
  ⟨4682116,4903123⟩,
  ⟨4681431,4902466⟩,
  ⟨4680747,4901809⟩,
  ⟨4680064,4901154⟩,
  ⟨4679383,4900500⟩,
  ⟨4678702,4899847⟩,
  ⟨4678022,4899194⟩,
  ⟨4677344,4898543⟩,
  ⟨4676666,4897893⟩,
  ⟨4675989,4897244⟩,
  ⟨4675314,4896595⟩
]

theorem screenA135500Block00576_00608 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00576 screenA135500Boundary00608 screenA135500Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 576 screenA135500Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00608_00640 : List CellEndpoint := [
  ⟨4674639,4895948⟩,
  ⟨4673966,4895302⟩,
  ⟨4673293,4894657⟩,
  ⟨4672622,4894012⟩,
  ⟨4671951,4893369⟩,
  ⟨4671282,4892727⟩,
  ⟨4670613,4892085⟩,
  ⟨4669946,4891445⟩,
  ⟨4669279,4890805⟩,
  ⟨4668614,4890167⟩,
  ⟨4667949,4889529⟩,
  ⟨4667286,4888892⟩,
  ⟨4666623,4888257⟩,
  ⟨4665962,4887622⟩,
  ⟨4665301,4886988⟩,
  ⟨4664642,4886355⟩,
  ⟨4663983,4885724⟩,
  ⟨4663325,4885093⟩,
  ⟨4662669,4884463⟩,
  ⟨4662013,4883833⟩,
  ⟨4661358,4883205⟩,
  ⟨4660704,4882578⟩,
  ⟨4660051,4881952⟩,
  ⟨4659400,4881326⟩,
  ⟨4658749,4880702⟩,
  ⟨4658099,4880078⟩,
  ⟨4657449,4879456⟩,
  ⟨4656801,4878834⟩,
  ⟨4656154,4878213⟩,
  ⟨4655508,4877593⟩,
  ⟨4654862,4876974⟩,
  ⟨4654218,4876356⟩
]

theorem screenA135500Block00608_00640 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00608 screenA135500Boundary00640 screenA135500Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 608 screenA135500Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00640_00672 : List CellEndpoint := [
  ⟨4653574,4875739⟩,
  ⟨4652932,4875122⟩,
  ⟨4652290,4874507⟩,
  ⟨4651649,4873892⟩,
  ⟨4651010,4873279⟩,
  ⟨4650371,4872666⟩,
  ⟨4649733,4872054⟩,
  ⟨4649096,4871443⟩,
  ⟨4648459,4870832⟩,
  ⟨4647824,4870223⟩,
  ⟨4647190,4869615⟩,
  ⟨4646556,4869007⟩,
  ⟨4645923,4868400⟩,
  ⟨4645292,4867794⟩,
  ⟨4644661,4867189⟩,
  ⟨4644031,4866585⟩,
  ⟨4643402,4865982⟩,
  ⟨4642774,4865379⟩,
  ⟨4642146,4864778⟩,
  ⟨4641520,4864177⟩,
  ⟨4640894,4863577⟩,
  ⟨4640269,4862978⟩,
  ⟨4639646,4862380⟩,
  ⟨4639023,4861782⟩,
  ⟨4638400,4861186⟩,
  ⟨4637779,4860590⟩,
  ⟨4637159,4859995⟩,
  ⟨4636539,4859401⟩,
  ⟨4635920,4858808⟩,
  ⟨4635303,4858215⟩,
  ⟨4634686,4857624⟩,
  ⟨4634069,4857033⟩
]

theorem screenA135500Block00640_00672 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00640 screenA135500Boundary00672 screenA135500Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 640 screenA135500Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00672_00704 : List CellEndpoint := [
  ⟨4633454,4856443⟩,
  ⟨4632839,4855854⟩,
  ⟨4632226,4855265⟩,
  ⟨4631613,4854678⟩,
  ⟨4631001,4854091⟩,
  ⟨4630390,4853505⟩,
  ⟨4629779,4852920⟩,
  ⟨4629170,4852335⟩,
  ⟨4628561,4851752⟩,
  ⟨4627953,4851169⟩,
  ⟨4627346,4850587⟩,
  ⟨4626740,4850006⟩,
  ⟨4626135,4849425⟩,
  ⟨4625530,4848846⟩,
  ⟨4624926,4848267⟩,
  ⟨4624323,4847689⟩,
  ⟨4623721,4847111⟩,
  ⟨4623119,4846535⟩,
  ⟨4622519,4845959⟩,
  ⟨4621919,4845384⟩,
  ⟨4621320,4844810⟩,
  ⟨4620722,4844236⟩,
  ⟨4620124,4843664⟩,
  ⟨4619528,4843092⟩,
  ⟨4618932,4842521⟩,
  ⟨4618337,4841950⟩,
  ⟨4617742,4841380⟩,
  ⟨4617149,4840812⟩,
  ⟨4616556,4840243⟩,
  ⟨4615964,4839676⟩,
  ⟨4615373,4839109⟩,
  ⟨4614783,4838543⟩
]

theorem screenA135500Block00672_00704 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00672 screenA135500Boundary00704 screenA135500Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 672 screenA135500Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00704_00736 : List CellEndpoint := [
  ⟨4614193,4837978⟩,
  ⟨4613604,4837414⟩,
  ⟨4613016,4836850⟩,
  ⟨4612428,4836287⟩,
  ⟨4611842,4835725⟩,
  ⟨4611256,4835163⟩,
  ⟨4610671,4834603⟩,
  ⟨4610087,4834043⟩,
  ⟨4609503,4833483⟩,
  ⟨4608920,4832925⟩,
  ⟨4608338,4832367⟩,
  ⟨4607757,4831810⟩,
  ⟨4607176,4831253⟩,
  ⟨4606596,4830698⟩,
  ⟨4606017,4830143⟩,
  ⟨4605439,4829588⟩,
  ⟨4604861,4829035⟩,
  ⟨4604284,4828482⟩,
  ⟨4603708,4827930⟩,
  ⟨4603133,4827378⟩,
  ⟨4602558,4826828⟩,
  ⟨4601984,4826278⟩,
  ⟨4601411,4825728⟩,
  ⟨4600838,4825180⟩,
  ⟨4600266,4824632⟩,
  ⟨4599695,4824085⟩,
  ⟨4599125,4823538⟩,
  ⟨4598555,4822992⟩,
  ⟨4597986,4822447⟩,
  ⟨4597418,4821903⟩,
  ⟨4596850,4821359⟩,
  ⟨4596283,4820816⟩
]

theorem screenA135500Block00704_00736 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00704 screenA135500Boundary00736 screenA135500Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 704 screenA135500Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00736_00768 : List CellEndpoint := [
  ⟨4595717,4820273⟩,
  ⟨4595152,4819731⟩,
  ⟨4594587,4819190⟩,
  ⟨4594023,4818650⟩,
  ⟨4593460,4818110⟩,
  ⟨4592897,4817571⟩,
  ⟨4592335,4817033⟩,
  ⟨4591774,4816495⟩,
  ⟨4591213,4815958⟩,
  ⟨4590654,4815422⟩,
  ⟨4590094,4814886⟩,
  ⟨4589536,4814351⟩,
  ⟨4588978,4813817⟩,
  ⟨4588421,4813283⟩,
  ⟨4587864,4812750⟩,
  ⟨4587309,4812217⟩,
  ⟨4586754,4811686⟩,
  ⟨4586199,4811155⟩,
  ⟨4585645,4810624⟩,
  ⟨4585092,4810094⟩,
  ⟨4584540,4809565⟩,
  ⟨4583988,4809037⟩,
  ⟨4583437,4808509⟩,
  ⟨4582887,4807982⟩,
  ⟨4582337,4807455⟩,
  ⟨4581788,4806929⟩,
  ⟨4581239,4806404⟩,
  ⟨4580692,4805879⟩,
  ⟨4580145,4805355⟩,
  ⟨4579598,4804832⟩,
  ⟨4579052,4804309⟩,
  ⟨4578507,4803787⟩
]

theorem screenA135500Block00736_00768 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00736 screenA135500Boundary00768 screenA135500Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 736 screenA135500Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00768_00800 : List CellEndpoint := [
  ⟨4577963,4803265⟩,
  ⟨4577419,4802744⟩,
  ⟨4576876,4802224⟩,
  ⟨4576333,4801704⟩,
  ⟨4575791,4801185⟩,
  ⟨4575250,4800667⟩,
  ⟨4574709,4800149⟩,
  ⟨4574169,4799632⟩,
  ⟨4573630,4799115⟩,
  ⟨4573091,4798599⟩,
  ⟨4572553,4798084⟩,
  ⟨4572016,4797569⟩,
  ⟨4571479,4797055⟩,
  ⟨4570943,4796542⟩,
  ⟨4570407,4796029⟩,
  ⟨4569872,4795517⟩,
  ⟨4569338,4795005⟩,
  ⟨4568804,4794494⟩,
  ⟨4568271,4793983⟩,
  ⟨4567739,4793473⟩,
  ⟨4567207,4792964⟩,
  ⟨4566675,4792455⟩,
  ⟨4566145,4791947⟩,
  ⟨4565615,4791440⟩,
  ⟨4565085,4790933⟩,
  ⟨4564557,4790427⟩,
  ⟨4564029,4789921⟩,
  ⟨4563501,4789416⟩,
  ⟨4562974,4788911⟩,
  ⟨4562448,4788407⟩,
  ⟨4561922,4787904⟩,
  ⟨4561397,4787401⟩
]

theorem screenA135500Block00768_00800 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00768 screenA135500Boundary00800 screenA135500Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 768 screenA135500Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00800_00832 : List CellEndpoint := [
  ⟨4560872,4786899⟩,
  ⟨4560348,4786397⟩,
  ⟨4559825,4785896⟩,
  ⟨4559302,4785396⟩,
  ⟨4558780,4784896⟩,
  ⟨4558259,4784396⟩,
  ⟨4557738,4783897⟩,
  ⟨4557217,4783399⟩,
  ⟨4556697,4782902⟩,
  ⟨4556178,4782405⟩,
  ⟨4555660,4781908⟩,
  ⟨4555142,4781412⟩,
  ⟨4554624,4780917⟩,
  ⟨4554107,4780422⟩,
  ⟨4553591,4779928⟩,
  ⟨4553075,4779434⟩,
  ⟨4552560,4778941⟩,
  ⟨4552046,4778448⟩,
  ⟨4551532,4777956⟩,
  ⟨4551018,4777465⟩,
  ⟨4550505,4776974⟩,
  ⟨4549993,4776483⟩,
  ⟨4549481,4775994⟩,
  ⟨4548970,4775504⟩,
  ⟨4548460,4775016⟩,
  ⟨4547950,4774527⟩,
  ⟨4547440,4774040⟩,
  ⟨4546931,4773553⟩,
  ⟨4546423,4773066⟩,
  ⟨4545915,4772580⟩,
  ⟨4545408,4772095⟩,
  ⟨4544902,4771610⟩
]

theorem screenA135500Block00800_00832 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00800 screenA135500Boundary00832 screenA135500Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 800 screenA135500Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00832_00864 : List CellEndpoint := [
  ⟨4544396,4771125⟩,
  ⟨4543890,4770641⟩,
  ⟨4543385,4770158⟩,
  ⟨4542881,4769675⟩,
  ⟨4542377,4769193⟩,
  ⟨4541874,4768711⟩,
  ⟨4541371,4768230⟩,
  ⟨4540869,4767750⟩,
  ⟨4540367,4767269⟩,
  ⟨4539866,4766790⟩,
  ⟨4539365,4766311⟩,
  ⟨4538865,4765832⟩,
  ⟨4538366,4765354⟩,
  ⟨4537867,4764877⟩,
  ⟨4537368,4764400⟩,
  ⟨4536871,4763923⟩,
  ⟨4536373,4763447⟩,
  ⟨4535876,4762972⟩,
  ⟨4535380,4762497⟩,
  ⟨4534884,4762022⟩,
  ⟨4534389,4761549⟩,
  ⟨4533895,4761075⟩,
  ⟨4533400,4760602⟩,
  ⟨4532907,4760130⟩,
  ⟨4532414,4759658⟩,
  ⟨4531921,4759187⟩,
  ⟨4531429,4758716⟩,
  ⟨4530938,4758246⟩,
  ⟨4530447,4757776⟩,
  ⟨4529956,4757306⟩,
  ⟨4529466,4756838⟩,
  ⟨4528977,4756369⟩
]

theorem screenA135500Block00832_00864 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00832 screenA135500Boundary00864 screenA135500Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 832 screenA135500Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00864_00896 : List CellEndpoint := [
  ⟨4528488,4755902⟩,
  ⟨4528000,4755434⟩,
  ⟨4527512,4754967⟩,
  ⟨4527024,4754501⟩,
  ⟨4526538,4754035⟩,
  ⟨4526051,4753570⟩,
  ⟨4525565,4753105⟩,
  ⟨4525080,4752641⟩,
  ⟨4524595,4752177⟩,
  ⟨4524111,4751713⟩,
  ⟨4523627,4751251⟩,
  ⟨4523144,4750788⟩,
  ⟨4522661,4750326⟩,
  ⟨4522179,4749865⟩,
  ⟨4521697,4749404⟩,
  ⟨4521216,4748943⟩,
  ⟨4520735,4748483⟩,
  ⟨4520255,4748024⟩,
  ⟨4519775,4747565⟩,
  ⟨4519296,4747106⟩,
  ⟨4518817,4746648⟩,
  ⟨4518339,4746191⟩,
  ⟨4517861,4745734⟩,
  ⟨4517383,4745277⟩,
  ⟨4516907,4744821⟩,
  ⟨4516430,4744365⟩,
  ⟨4515954,4743910⟩,
  ⟨4515479,4743455⟩,
  ⟨4515004,4743001⟩,
  ⟨4514530,4742547⟩,
  ⟨4514056,4742094⟩,
  ⟨4513582,4741641⟩
]

theorem screenA135500Block00864_00896 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00864 screenA135500Boundary00896 screenA135500Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 864 screenA135500Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00896_00928 : List CellEndpoint := [
  ⟨4513110,4741189⟩,
  ⟨4512637,4740737⟩,
  ⟨4512165,4740285⟩,
  ⟨4511694,4739834⟩,
  ⟨4511223,4739384⟩,
  ⟨4510752,4738934⟩,
  ⟨4510282,4738484⟩,
  ⟨4509812,4738035⟩,
  ⟨4509343,4737586⟩,
  ⟨4508875,4737138⟩,
  ⟨4508407,4736690⟩,
  ⟨4507939,4736243⟩,
  ⟨4507472,4735796⟩,
  ⟨4507005,4735349⟩,
  ⟨4506539,4734903⟩,
  ⟨4506073,4734458⟩,
  ⟨4505607,4734013⟩,
  ⟨4505143,4733568⟩,
  ⟨4504678,4733124⟩,
  ⟨4504214,4732680⟩,
  ⟨4503751,4732237⟩,
  ⟨4503288,4731794⟩,
  ⟨4502825,4731352⟩,
  ⟨4502363,4730910⟩,
  ⟨4501901,4730468⟩,
  ⟨4501440,4730027⟩,
  ⟨4500979,4729586⟩,
  ⟨4500519,4729146⟩,
  ⟨4500059,4728706⟩,
  ⟨4499600,4728267⟩,
  ⟨4499141,4727828⟩,
  ⟨4498682,4727390⟩
]

theorem screenA135500Block00896_00928 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00896 screenA135500Boundary00928 screenA135500Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 896 screenA135500Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00928_00960 : List CellEndpoint := [
  ⟨4498224,4726952⟩,
  ⟨4497767,4726514⟩,
  ⟨4497310,4726077⟩,
  ⟨4496853,4725640⟩,
  ⟨4496397,4725204⟩,
  ⟨4495941,4724768⟩,
  ⟨4495486,4724333⟩,
  ⟨4495031,4723898⟩,
  ⟨4494576,4723463⟩,
  ⟨4494122,4723029⟩,
  ⟨4493669,4722595⟩,
  ⟨4493216,4722162⟩,
  ⟨4492763,4721729⟩,
  ⟨4492311,4721297⟩,
  ⟨4491859,4720865⟩,
  ⟨4491407,4720433⟩,
  ⟨4490957,4720002⟩,
  ⟨4490506,4719571⟩,
  ⟨4490056,4719141⟩,
  ⟨4489606,4718711⟩,
  ⟨4489157,4718282⟩,
  ⟨4488708,4717852⟩,
  ⟨4488260,4717424⟩,
  ⟨4487812,4716996⟩,
  ⟨4487365,4716568⟩,
  ⟨4486918,4716140⟩,
  ⟨4486471,4715713⟩,
  ⟨4486025,4715287⟩,
  ⟨4485579,4714861⟩,
  ⟨4485134,4714435⟩,
  ⟨4484689,4714009⟩,
  ⟨4484244,4713584⟩
]

theorem screenA135500Block00928_00960 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00928 screenA135500Boundary00960 screenA135500Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 928 screenA135500Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00960_00992 : List CellEndpoint := [
  ⟨4483800,4713160⟩,
  ⟨4483357,4712736⟩,
  ⟨4482913,4712312⟩,
  ⟨4482471,4711889⟩,
  ⟨4482028,4711466⟩,
  ⟨4481586,4711043⟩,
  ⟨4481145,4710621⟩,
  ⟨4480703,4710199⟩,
  ⟨4480263,4709778⟩,
  ⟨4479822,4709357⟩,
  ⟨4479383,4708937⟩,
  ⟨4478943,4708516⟩,
  ⟨4478504,4708097⟩,
  ⟨4478065,4707677⟩,
  ⟨4477627,4707259⟩,
  ⟨4477189,4706840⟩,
  ⟨4476752,4706422⟩,
  ⟨4476315,4706004⟩,
  ⟨4475878,4705587⟩,
  ⟨4475442,4705170⟩,
  ⟨4475006,4704753⟩,
  ⟨4474571,4704337⟩,
  ⟨4474136,4703921⟩,
  ⟨4473701,4703506⟩,
  ⟨4473267,4703091⟩,
  ⟨4472833,4702676⟩,
  ⟨4472400,4702262⟩,
  ⟨4471967,4701848⟩,
  ⟨4471534,4701435⟩,
  ⟨4471102,4701022⟩,
  ⟨4470670,4700609⟩,
  ⟨4470239,4700197⟩
]

theorem screenA135500Block00960_00992 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00960 screenA135500Boundary00992 screenA135500Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 960 screenA135500Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00992_01024 : List CellEndpoint := [
  ⟨4469808,4699785⟩,
  ⟨4469377,4699373⟩,
  ⟨4468947,4698962⟩,
  ⟨4468517,4698551⟩,
  ⟨4468088,4698141⟩,
  ⟨4467659,4697731⟩,
  ⟨4467230,4697321⟩,
  ⟨4466802,4696912⟩,
  ⟨4466374,4696503⟩,
  ⟨4465947,4696094⟩,
  ⟨4465520,4695686⟩,
  ⟨4465093,4695278⟩,
  ⟨4464667,4694871⟩,
  ⟨4464241,4694464⟩,
  ⟨4463815,4694057⟩,
  ⟨4463390,4693651⟩,
  ⟨4462965,4693245⟩,
  ⟨4462541,4692840⟩,
  ⟨4462117,4692434⟩,
  ⟨4461693,4692030⟩,
  ⟨4461270,4691625⟩,
  ⟨4460847,4691221⟩,
  ⟨4460425,4690817⟩,
  ⟨4460003,4690414⟩,
  ⟨4459581,4690011⟩,
  ⟨4459160,4689609⟩,
  ⟨4458739,4689206⟩,
  ⟨4458318,4688804⟩,
  ⟨4457898,4688403⟩,
  ⟨4457478,4688002⟩,
  ⟨4457059,4687601⟩,
  ⟨4456640,4687201⟩
]

theorem screenA135500Block00992_01024 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00992 screenA135500Boundary01024 screenA135500Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 102000 100 92 1850000 992 screenA135500Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA135500Rows00512_00576 : List CellEndpoint := screenA135500Rows00512_00544++screenA135500Rows00544_00576
theorem screenA135500Block00512_00576 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00512 screenA135500Boundary00576 screenA135500Rows00512_00576 :=
  screenA135500Block00512_00544.append screenA135500Block00544_00576

def screenA135500Rows00576_00640 : List CellEndpoint := screenA135500Rows00576_00608++screenA135500Rows00608_00640
theorem screenA135500Block00576_00640 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00576 screenA135500Boundary00640 screenA135500Rows00576_00640 :=
  screenA135500Block00576_00608.append screenA135500Block00608_00640

def screenA135500Rows00512_00640 : List CellEndpoint := screenA135500Rows00512_00576++screenA135500Rows00576_00640
theorem screenA135500Block00512_00640 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00512 screenA135500Boundary00640 screenA135500Rows00512_00640 :=
  screenA135500Block00512_00576.append screenA135500Block00576_00640

def screenA135500Rows00640_00704 : List CellEndpoint := screenA135500Rows00640_00672++screenA135500Rows00672_00704
theorem screenA135500Block00640_00704 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00640 screenA135500Boundary00704 screenA135500Rows00640_00704 :=
  screenA135500Block00640_00672.append screenA135500Block00672_00704

def screenA135500Rows00704_00768 : List CellEndpoint := screenA135500Rows00704_00736++screenA135500Rows00736_00768
theorem screenA135500Block00704_00768 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00704 screenA135500Boundary00768 screenA135500Rows00704_00768 :=
  screenA135500Block00704_00736.append screenA135500Block00736_00768

def screenA135500Rows00640_00768 : List CellEndpoint := screenA135500Rows00640_00704++screenA135500Rows00704_00768
theorem screenA135500Block00640_00768 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00640 screenA135500Boundary00768 screenA135500Rows00640_00768 :=
  screenA135500Block00640_00704.append screenA135500Block00704_00768

def screenA135500Rows00512_00768 : List CellEndpoint := screenA135500Rows00512_00640++screenA135500Rows00640_00768
theorem screenA135500Block00512_00768 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00512 screenA135500Boundary00768 screenA135500Rows00512_00768 :=
  screenA135500Block00512_00640.append screenA135500Block00640_00768

def screenA135500Rows00768_00832 : List CellEndpoint := screenA135500Rows00768_00800++screenA135500Rows00800_00832
theorem screenA135500Block00768_00832 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00768 screenA135500Boundary00832 screenA135500Rows00768_00832 :=
  screenA135500Block00768_00800.append screenA135500Block00800_00832

def screenA135500Rows00832_00896 : List CellEndpoint := screenA135500Rows00832_00864++screenA135500Rows00864_00896
theorem screenA135500Block00832_00896 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00832 screenA135500Boundary00896 screenA135500Rows00832_00896 :=
  screenA135500Block00832_00864.append screenA135500Block00864_00896

def screenA135500Rows00768_00896 : List CellEndpoint := screenA135500Rows00768_00832++screenA135500Rows00832_00896
theorem screenA135500Block00768_00896 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00768 screenA135500Boundary00896 screenA135500Rows00768_00896 :=
  screenA135500Block00768_00832.append screenA135500Block00832_00896

def screenA135500Rows00896_00960 : List CellEndpoint := screenA135500Rows00896_00928++screenA135500Rows00928_00960
theorem screenA135500Block00896_00960 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00896 screenA135500Boundary00960 screenA135500Rows00896_00960 :=
  screenA135500Block00896_00928.append screenA135500Block00928_00960

def screenA135500Rows00960_01024 : List CellEndpoint := screenA135500Rows00960_00992++screenA135500Rows00992_01024
theorem screenA135500Block00960_01024 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00960 screenA135500Boundary01024 screenA135500Rows00960_01024 :=
  screenA135500Block00960_00992.append screenA135500Block00992_01024

def screenA135500Rows00896_01024 : List CellEndpoint := screenA135500Rows00896_00960++screenA135500Rows00960_01024
theorem screenA135500Block00896_01024 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00896 screenA135500Boundary01024 screenA135500Rows00896_01024 :=
  screenA135500Block00896_00960.append screenA135500Block00960_01024

def screenA135500Rows00768_01024 : List CellEndpoint := screenA135500Rows00768_00896++screenA135500Rows00896_01024
theorem screenA135500Block00768_01024 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00768 screenA135500Boundary01024 screenA135500Rows00768_01024 :=
  screenA135500Block00768_00896.append screenA135500Block00896_01024

def screenA135500Rows00512_01024 : List CellEndpoint := screenA135500Rows00512_00768++screenA135500Rows00768_01024
theorem screenA135500Block00512_01024 : GridCertificateBlock screenA135500Parameters screenA135500Boundary00512 screenA135500Boundary01024 screenA135500Rows00512_01024 :=
  screenA135500Block00512_00768.append screenA135500Block00768_01024

end V8.RealModel.ScreenGrid
