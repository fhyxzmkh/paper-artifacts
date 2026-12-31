import V8Math.ScreenB536700Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB536700Rows01024_01056 : List CellEndpoint := [
  ⟨4759767,4977297⟩,
  ⟨4759373,4976919⟩,
  ⟨4758980,4976542⟩,
  ⟨4758587,4976164⟩,
  ⟨4758195,4975787⟩,
  ⟨4757802,4975411⟩,
  ⟨4757410,4975034⟩,
  ⟨4757019,4974658⟩,
  ⟨4756628,4974283⟩,
  ⟨4756237,4973908⟩,
  ⟨4755846,4973533⟩,
  ⟨4755456,4973158⟩,
  ⟨4755066,4972784⟩,
  ⟨4754677,4972410⟩,
  ⟨4754288,4972036⟩,
  ⟨4753899,4971663⟩,
  ⟨4753511,4971290⟩,
  ⟨4753122,4970917⟩,
  ⟨4752735,4970545⟩,
  ⟨4752347,4970173⟩,
  ⟨4751960,4969801⟩,
  ⟨4751574,4969430⟩,
  ⟨4751187,4969059⟩,
  ⟨4750801,4968689⟩,
  ⟨4750416,4968318⟩,
  ⟨4750030,4967948⟩,
  ⟨4749645,4967579⟩,
  ⟨4749260,4967209⟩,
  ⟨4748876,4966840⟩,
  ⟨4748492,4966472⟩,
  ⟨4748108,4966103⟩,
  ⟨4747725,4965735⟩
]

theorem screenB536700Block01024_01056 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01024 screenB536700Boundary01056 screenB536700Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1024 screenB536700Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01056_01088 : List CellEndpoint := [
  ⟨4747342,4965368⟩,
  ⟨4746959,4965000⟩,
  ⟨4746577,4964633⟩,
  ⟨4746195,4964266⟩,
  ⟨4745813,4963900⟩,
  ⟨4745432,4963534⟩,
  ⟨4745051,4963168⟩,
  ⟨4744670,4962803⟩,
  ⟨4744290,4962437⟩,
  ⟨4743910,4962073⟩,
  ⟨4743530,4961708⟩,
  ⟨4743151,4961344⟩,
  ⟨4742772,4960980⟩,
  ⟨4742393,4960617⟩,
  ⟨4742015,4960253⟩,
  ⟨4741637,4959890⟩,
  ⟨4741259,4959528⟩,
  ⟨4740882,4959166⟩,
  ⟨4740505,4958804⟩,
  ⟨4740128,4958442⟩,
  ⟨4739751,4958080⟩,
  ⟨4739375,4957719⟩,
  ⟨4738999,4957359⟩,
  ⟨4738624,4956998⟩,
  ⟨4738249,4956638⟩,
  ⟨4737874,4956278⟩,
  ⟨4737499,4955919⟩,
  ⟨4737125,4955560⟩,
  ⟨4736751,4955201⟩,
  ⟨4736378,4954842⟩,
  ⟨4736004,4954484⟩,
  ⟨4735632,4954126⟩
]

theorem screenB536700Block01056_01088 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01056 screenB536700Boundary01088 screenB536700Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1056 screenB536700Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01088_01120 : List CellEndpoint := [
  ⟨4735259,4953768⟩,
  ⟨4734887,4953411⟩,
  ⟨4734515,4953054⟩,
  ⟨4734143,4952697⟩,
  ⟨4733772,4952341⟩,
  ⟨4733401,4951985⟩,
  ⟨4733030,4951629⟩,
  ⟨4732659,4951273⟩,
  ⟨4732289,4950918⟩,
  ⟨4731919,4950563⟩,
  ⟨4731550,4950208⟩,
  ⟨4731181,4949854⟩,
  ⟨4730812,4949500⟩,
  ⟨4730443,4949146⟩,
  ⟨4730075,4948793⟩,
  ⟨4729707,4948440⟩,
  ⟨4729339,4948087⟩,
  ⟨4728972,4947734⟩,
  ⟨4728605,4947382⟩,
  ⟨4728238,4947030⟩,
  ⟨4727872,4946678⟩,
  ⟨4727506,4946327⟩,
  ⟨4727140,4945976⟩,
  ⟨4726774,4945625⟩,
  ⟨4726409,4945275⟩,
  ⟨4726044,4944924⟩,
  ⟨4725680,4944574⟩,
  ⟨4725315,4944225⟩,
  ⟨4724951,4943876⟩,
  ⟨4724588,4943526⟩,
  ⟨4724224,4943178⟩,
  ⟨4723861,4942829⟩
]

theorem screenB536700Block01088_01120 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01088 screenB536700Boundary01120 screenB536700Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1088 screenB536700Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01120_01152 : List CellEndpoint := [
  ⟨4723498,4942481⟩,
  ⟨4723136,4942133⟩,
  ⟨4722774,4941786⟩,
  ⟨4722412,4941438⟩,
  ⟨4722050,4941091⟩,
  ⟨4721689,4940744⟩,
  ⟨4721328,4940398⟩,
  ⟨4720967,4940052⟩,
  ⟨4720607,4939706⟩,
  ⟨4720246,4939360⟩,
  ⟨4719887,4939015⟩,
  ⟨4719527,4938670⟩,
  ⟨4719168,4938325⟩,
  ⟨4718809,4937981⟩,
  ⟨4718450,4937637⟩,
  ⟨4718092,4937293⟩,
  ⟨4717733,4936949⟩,
  ⟨4717376,4936606⟩,
  ⟨4717018,4936263⟩,
  ⟨4716661,4935920⟩,
  ⟨4716304,4935577⟩,
  ⟨4715947,4935235⟩,
  ⟨4715591,4934893⟩,
  ⟨4715235,4934551⟩,
  ⟨4714879,4934210⟩,
  ⟨4714523,4933869⟩,
  ⟨4714168,4933528⟩,
  ⟨4713813,4933188⟩,
  ⟨4713459,4932847⟩,
  ⟨4713104,4932507⟩,
  ⟨4712750,4932167⟩,
  ⟨4712396,4931828⟩
]

theorem screenB536700Block01120_01152 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01120 screenB536700Boundary01152 screenB536700Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1120 screenB536700Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01152_01184 : List CellEndpoint := [
  ⟨4712043,4931489⟩,
  ⟨4711690,4931150⟩,
  ⟨4711337,4930811⟩,
  ⟨4710984,4930473⟩,
  ⟨4710631,4930135⟩,
  ⟨4710279,4929797⟩,
  ⟨4709927,4929459⟩,
  ⟨4709576,4929122⟩,
  ⟨4709225,4928785⟩,
  ⟨4708874,4928448⟩,
  ⟨4708523,4928112⟩,
  ⟨4708172,4927775⟩,
  ⟨4707822,4927439⟩,
  ⟨4707472,4927104⟩,
  ⟨4707123,4926768⟩,
  ⟨4706773,4926433⟩,
  ⟨4706424,4926098⟩,
  ⟨4706075,4925764⟩,
  ⟨4705727,4925429⟩,
  ⟨4705379,4925095⟩,
  ⟨4705031,4924761⟩,
  ⟨4704683,4924428⟩,
  ⟨4704336,4924094⟩,
  ⟨4703988,4923761⟩,
  ⟨4703641,4923429⟩,
  ⟨4703295,4923096⟩,
  ⟨4702949,4922764⟩,
  ⟨4702602,4922432⟩,
  ⟨4702257,4922100⟩,
  ⟨4701911,4921769⟩,
  ⟨4701566,4921437⟩,
  ⟨4701221,4921106⟩
]

theorem screenB536700Block01152_01184 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01152 screenB536700Boundary01184 screenB536700Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1152 screenB536700Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01184_01216 : List CellEndpoint := [
  ⟨4700876,4920776⟩,
  ⟨4700532,4920445⟩,
  ⟨4700187,4920115⟩,
  ⟨4699843,4919785⟩,
  ⟨4699500,4919456⟩,
  ⟨4699156,4919126⟩,
  ⟨4698813,4918797⟩,
  ⟨4698470,4918468⟩,
  ⟨4698128,4918139⟩,
  ⟨4697785,4917811⟩,
  ⟨4697443,4917483⟩,
  ⟨4697101,4917155⟩,
  ⟨4696760,4916827⟩,
  ⟨4696419,4916500⟩,
  ⟨4696078,4916173⟩,
  ⟨4695737,4915846⟩,
  ⟨4695396,4915519⟩,
  ⟨4695056,4915193⟩,
  ⟨4694716,4914867⟩,
  ⟨4694376,4914541⟩,
  ⟨4694037,4914215⟩,
  ⟨4693698,4913890⟩,
  ⟨4693359,4913565⟩,
  ⟨4693020,4913240⟩,
  ⟨4692682,4912916⟩,
  ⟨4692343,4912591⟩,
  ⟨4692005,4912267⟩,
  ⟨4691668,4911943⟩,
  ⟨4691330,4911620⟩,
  ⟨4690993,4911296⟩,
  ⟨4690656,4910973⟩,
  ⟨4690320,4910650⟩
]

theorem screenB536700Block01184_01216 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01184 screenB536700Boundary01216 screenB536700Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1184 screenB536700Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01216_01248 : List CellEndpoint := [
  ⟨4689983,4910328⟩,
  ⟨4689647,4910005⟩,
  ⟨4689311,4909683⟩,
  ⟨4688976,4909361⟩,
  ⟨4688640,4909039⟩,
  ⟨4688305,4908718⟩,
  ⟨4687970,4908397⟩,
  ⟨4687636,4908076⟩,
  ⟨4687301,4907755⟩,
  ⟨4686967,4907435⟩,
  ⟨4686633,4907115⟩,
  ⟨4686300,4906795⟩,
  ⟨4685966,4906475⟩,
  ⟨4685633,4906156⟩,
  ⟨4685300,4905836⟩,
  ⟨4684968,4905517⟩,
  ⟨4684635,4905199⟩,
  ⟨4684303,4904880⟩,
  ⟨4683971,4904562⟩,
  ⟨4683640,4904244⟩,
  ⟨4683308,4903926⟩,
  ⟨4682977,4903608⟩,
  ⟨4682646,4903291⟩,
  ⟨4682316,4902974⟩,
  ⟨4681985,4902657⟩,
  ⟨4681655,4902341⟩,
  ⟨4681325,4902024⟩,
  ⟨4680995,4901708⟩,
  ⟨4680666,4901392⟩,
  ⟨4680337,4901076⟩,
  ⟨4680008,4900761⟩,
  ⟨4679679,4900446⟩
]

theorem screenB536700Block01216_01248 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01216 screenB536700Boundary01248 screenB536700Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1216 screenB536700Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01248_01280 : List CellEndpoint := [
  ⟨4679351,4900131⟩,
  ⟨4679022,4899816⟩,
  ⟨4678694,4899502⟩,
  ⟨4678367,4899187⟩,
  ⟨4678039,4898873⟩,
  ⟨4677712,4898560⟩,
  ⟨4677385,4898246⟩,
  ⟨4677058,4897933⟩,
  ⟨4676732,4897620⟩,
  ⟨4676405,4897307⟩,
  ⟨4676079,4896994⟩,
  ⟨4675753,4896682⟩,
  ⟨4675428,4896369⟩,
  ⟨4675103,4896057⟩,
  ⟨4674777,4895746⟩,
  ⟨4674453,4895434⟩,
  ⟨4674128,4895123⟩,
  ⟨4673804,4894812⟩,
  ⟨4673479,4894501⟩,
  ⟨4673155,4894190⟩,
  ⟨4672832,4893880⟩,
  ⟨4672508,4893570⟩,
  ⟨4672185,4893260⟩,
  ⟨4671862,4892950⟩,
  ⟨4671539,4892641⟩,
  ⟨4671217,4892332⟩,
  ⟨4670894,4892023⟩,
  ⟨4670572,4891714⟩,
  ⟨4670251,4891405⟩,
  ⟨4669929,4891097⟩,
  ⟨4669608,4890789⟩,
  ⟨4669286,4890481⟩
]

theorem screenB536700Block01248_01280 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01248 screenB536700Boundary01280 screenB536700Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1248 screenB536700Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01280_01312 : List CellEndpoint := [
  ⟨4668966,4890173⟩,
  ⟨4668645,4889866⟩,
  ⟨4668324,4889559⟩,
  ⟨4668004,4889252⟩,
  ⟨4667684,4888945⟩,
  ⟨4667364,4888638⟩,
  ⟨4667045,4888332⟩,
  ⟨4666726,4888026⟩,
  ⟨4666407,4887720⟩,
  ⟨4666088,4887414⟩,
  ⟨4665769,4887109⟩,
  ⟨4665451,4886804⟩,
  ⟨4665132,4886499⟩,
  ⟨4664815,4886194⟩,
  ⟨4664497,4885889⟩,
  ⟨4664179,4885585⟩,
  ⟨4663862,4885281⟩,
  ⟨4663545,4884977⟩,
  ⟨4663228,4884673⟩,
  ⟨4662912,4884369⟩,
  ⟨4662595,4884066⟩,
  ⟨4662279,4883763⟩,
  ⟨4661963,4883460⟩,
  ⟨4661647,4883158⟩,
  ⟨4661332,4882855⟩,
  ⟨4661017,4882553⟩,
  ⟨4660702,4882251⟩,
  ⟨4660387,4881949⟩,
  ⟨4660072,4881648⟩,
  ⟨4659758,4881346⟩,
  ⟨4659444,4881045⟩,
  ⟨4659130,4880744⟩
]

theorem screenB536700Block01280_01312 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01280 screenB536700Boundary01312 screenB536700Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1280 screenB536700Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01312_01344 : List CellEndpoint := [
  ⟨4658816,4880443⟩,
  ⟨4658503,4880143⟩,
  ⟨4658189,4879843⟩,
  ⟨4657876,4879543⟩,
  ⟨4657563,4879243⟩,
  ⟨4657251,4878943⟩,
  ⟨4656938,4878644⟩,
  ⟨4656626,4878344⟩,
  ⟨4656314,4878045⟩,
  ⟨4656002,4877746⟩,
  ⟨4655691,4877448⟩,
  ⟨4655380,4877149⟩,
  ⟨4655068,4876851⟩,
  ⟨4654758,4876553⟩,
  ⟨4654447,4876255⟩,
  ⟨4654136,4875958⟩,
  ⟨4653826,4875661⟩,
  ⟨4653516,4875363⟩,
  ⟨4653206,4875066⟩,
  ⟨4652897,4874770⟩,
  ⟨4652587,4874473⟩,
  ⟨4652278,4874177⟩,
  ⟨4651969,4873881⟩,
  ⟨4651660,4873585⟩,
  ⟨4651352,4873289⟩,
  ⟨4651044,4872994⟩,
  ⟨4650736,4872698⟩,
  ⟨4650428,4872403⟩,
  ⟨4650120,4872108⟩,
  ⟨4649812,4871814⟩,
  ⟨4649505,4871519⟩,
  ⟨4649198,4871225⟩
]

theorem screenB536700Block01312_01344 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01312 screenB536700Boundary01344 screenB536700Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1312 screenB536700Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01344_01376 : List CellEndpoint := [
  ⟨4648891,4870931⟩,
  ⟨4648585,4870637⟩,
  ⟨4648278,4870343⟩,
  ⟨4647972,4870050⟩,
  ⟨4647666,4869756⟩,
  ⟨4647360,4869463⟩,
  ⟨4647055,4869170⟩,
  ⟨4646749,4868878⟩,
  ⟨4646444,4868585⟩,
  ⟨4646139,4868293⟩,
  ⟨4645834,4868001⟩,
  ⟨4645530,4867709⟩,
  ⟨4645225,4867417⟩,
  ⟨4644921,4867126⟩,
  ⟨4644617,4866834⟩,
  ⟨4644313,4866543⟩,
  ⟨4644010,4866253⟩,
  ⟨4643707,4865962⟩,
  ⟨4643403,4865671⟩,
  ⟨4643100,4865381⟩,
  ⟨4642798,4865091⟩,
  ⟨4642495,4864801⟩,
  ⟨4642193,4864511⟩,
  ⟨4641891,4864222⟩,
  ⟨4641589,4863932⟩,
  ⟨4641287,4863643⟩,
  ⟨4640986,4863354⟩,
  ⟨4640684,4863066⟩,
  ⟨4640383,4862777⟩,
  ⟨4640082,4862489⟩,
  ⟨4639782,4862201⟩,
  ⟨4639481,4861913⟩
]

theorem screenB536700Block01344_01376 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01344 screenB536700Boundary01376 screenB536700Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1344 screenB536700Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01376_01408 : List CellEndpoint := [
  ⟨4639181,4861625⟩,
  ⟨4638881,4861337⟩,
  ⟨4638581,4861050⟩,
  ⟨4638281,4860763⟩,
  ⟨4637982,4860476⟩,
  ⟨4637682,4860189⟩,
  ⟨4637383,4859902⟩,
  ⟨4637084,4859616⟩,
  ⟨4636786,4859330⟩,
  ⟨4636487,4859044⟩,
  ⟨4636189,4858758⟩,
  ⟨4635891,4858472⟩,
  ⟨4635593,4858187⟩,
  ⟨4635295,4857902⟩,
  ⟨4634998,4857617⟩,
  ⟨4634700,4857332⟩,
  ⟨4634403,4857047⟩,
  ⟨4634106,4856762⟩,
  ⟨4633809,4856478⟩,
  ⟨4633513,4856194⟩,
  ⟨4633217,4855910⟩,
  ⟨4632920,4855626⟩,
  ⟨4632624,4855343⟩,
  ⟨4632329,4855059⟩,
  ⟨4632033,4854776⟩,
  ⟨4631738,4854493⟩,
  ⟨4631443,4854210⟩,
  ⟨4631148,4853928⟩,
  ⟨4630853,4853645⟩,
  ⟨4630558,4853363⟩,
  ⟨4630264,4853081⟩,
  ⟨4629969,4852799⟩
]

theorem screenB536700Block01376_01408 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01376 screenB536700Boundary01408 screenB536700Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1376 screenB536700Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01408_01440 : List CellEndpoint := [
  ⟨4629675,4852517⟩,
  ⟨4629382,4852236⟩,
  ⟨4629088,4851954⟩,
  ⟨4628794,4851673⟩,
  ⟨4628501,4851392⟩,
  ⟨4628208,4851112⟩,
  ⟨4627915,4850831⟩,
  ⟨4627623,4850550⟩,
  ⟨4627330,4850270⟩,
  ⟨4627038,4849990⟩,
  ⟨4626746,4849710⟩,
  ⟨4626454,4849431⟩,
  ⟨4626162,4849151⟩,
  ⟨4625870,4848872⟩,
  ⟨4625579,4848593⟩,
  ⟨4625288,4848314⟩,
  ⟨4624997,4848035⟩,
  ⟨4624706,4847756⟩,
  ⟨4624415,4847478⟩,
  ⟨4624125,4847200⟩,
  ⟨4623835,4846922⟩,
  ⟨4623545,4846644⟩,
  ⟨4623255,4846366⟩,
  ⟨4622965,4846089⟩,
  ⟨4622675,4845811⟩,
  ⟨4622386,4845534⟩,
  ⟨4622097,4845257⟩,
  ⟨4621808,4844980⟩,
  ⟨4621519,4844704⟩,
  ⟨4621231,4844427⟩,
  ⟨4620942,4844151⟩,
  ⟨4620654,4843875⟩
]

theorem screenB536700Block01408_01440 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01408 screenB536700Boundary01440 screenB536700Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1408 screenB536700Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01440_01472 : List CellEndpoint := [
  ⟨4620366,4843599⟩,
  ⟨4620078,4843323⟩,
  ⟨4619790,4843048⟩,
  ⟨4619503,4842772⟩,
  ⟨4619216,4842497⟩,
  ⟨4618929,4842222⟩,
  ⟨4618642,4841947⟩,
  ⟨4618355,4841672⟩,
  ⟨4618068,4841398⟩,
  ⟨4617782,4841124⟩,
  ⟨4617496,4840849⟩,
  ⟨4617210,4840575⟩,
  ⟨4616924,4840302⟩,
  ⟨4616638,4840028⟩,
  ⟨4616353,4839755⟩,
  ⟨4616067,4839481⟩,
  ⟨4615782,4839208⟩,
  ⟨4615497,4838935⟩,
  ⟨4615212,4838662⟩,
  ⟨4614928,4838390⟩,
  ⟨4614643,4838117⟩,
  ⟨4614359,4837845⟩,
  ⟨4614075,4837573⟩,
  ⟨4613791,4837301⟩,
  ⟨4613508,4837029⟩,
  ⟨4613224,4836758⟩,
  ⟨4612941,4836486⟩,
  ⟨4612658,4836215⟩,
  ⟨4612375,4835944⟩,
  ⟨4612092,4835673⟩,
  ⟨4611809,4835403⟩,
  ⟨4611527,4835132⟩
]

theorem screenB536700Block01440_01472 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01440 screenB536700Boundary01472 screenB536700Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1440 screenB536700Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01472_01504 : List CellEndpoint := [
  ⟨4611244,4834862⟩,
  ⟨4610962,4834592⟩,
  ⟨4610680,4834321⟩,
  ⟨4610398,4834052⟩,
  ⟨4610117,4833782⟩,
  ⟨4609835,4833512⟩,
  ⟨4609554,4833243⟩,
  ⟨4609273,4832974⟩,
  ⟨4608992,4832705⟩,
  ⟨4608712,4832436⟩,
  ⟨4608431,4832167⟩,
  ⟨4608151,4831899⟩,
  ⟨4607870,4831630⟩,
  ⟨4607590,4831362⟩,
  ⟨4607311,4831094⟩,
  ⟨4607031,4830826⟩,
  ⟨4606751,4830559⟩,
  ⟨4606472,4830291⟩,
  ⟨4606193,4830024⟩,
  ⟨4605914,4829757⟩,
  ⟨4605635,4829490⟩,
  ⟨4605356,4829223⟩,
  ⟨4605078,4828956⟩,
  ⟨4604800,4828690⟩,
  ⟨4604521,4828423⟩,
  ⟨4604244,4828157⟩,
  ⟨4603966,4827891⟩,
  ⟨4603688,4827625⟩,
  ⟨4603411,4827359⟩,
  ⟨4603133,4827094⟩,
  ⟨4602856,4826829⟩,
  ⟨4602579,4826563⟩
]

theorem screenB536700Block01472_01504 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01472 screenB536700Boundary01504 screenB536700Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1472 screenB536700Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01504_01536 : List CellEndpoint := [
  ⟨4602302,4826298⟩,
  ⟨4602026,4826033⟩,
  ⟨4601749,4825769⟩,
  ⟨4601473,4825504⟩,
  ⟨4601197,4825240⟩,
  ⟨4600921,4824975⟩,
  ⟨4600645,4824711⟩,
  ⟨4600370,4824447⟩,
  ⟨4600094,4824184⟩,
  ⟨4599819,4823920⟩,
  ⟨4599544,4823657⟩,
  ⟨4599269,4823393⟩,
  ⟨4598994,4823130⟩,
  ⟨4598720,4822867⟩,
  ⟨4598445,4822605⟩,
  ⟨4598171,4822342⟩,
  ⟨4597897,4822079⟩,
  ⟨4597623,4821817⟩,
  ⟨4597349,4821555⟩,
  ⟨4597075,4821293⟩,
  ⟨4596802,4821031⟩,
  ⟨4596529,4820769⟩,
  ⟨4596256,4820508⟩,
  ⟨4595983,4820247⟩,
  ⟨4595710,4819985⟩,
  ⟨4595437,4819724⟩,
  ⟨4595165,4819463⟩,
  ⟨4594892,4819203⟩,
  ⟨4594620,4818942⟩,
  ⟨4594348,4818682⟩,
  ⟨4594076,4818421⟩,
  ⟨4593805,4818161⟩
]

theorem screenB536700Block01504_01536 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01504 screenB536700Boundary01536 screenB536700Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1504 screenB536700Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01536_01568 : List CellEndpoint := [
  ⟨4593533,4817901⟩,
  ⟨4593262,4817642⟩,
  ⟨4592991,4817382⟩,
  ⟨4592720,4817122⟩,
  ⟨4592449,4816863⟩,
  ⟨4592178,4816604⟩,
  ⟨4591908,4816345⟩,
  ⟨4591637,4816086⟩,
  ⟨4591367,4815827⟩,
  ⟨4591097,4815569⟩,
  ⟨4590827,4815310⟩,
  ⟨4590557,4815052⟩,
  ⟨4590288,4814794⟩,
  ⟨4590018,4814536⟩,
  ⟨4589749,4814278⟩,
  ⟨4589480,4814021⟩,
  ⟨4589211,4813763⟩,
  ⟨4588942,4813506⟩,
  ⟨4588674,4813249⟩,
  ⟨4588405,4812992⟩,
  ⟨4588137,4812735⟩,
  ⟨4587869,4812478⟩,
  ⟨4587601,4812222⟩,
  ⟨4587333,4811965⟩,
  ⟨4587065,4811709⟩,
  ⟨4586798,4811453⟩,
  ⟨4586531,4811197⟩,
  ⟨4586263,4810941⟩,
  ⟨4585996,4810686⟩,
  ⟨4585729,4810430⟩,
  ⟨4585463,4810175⟩,
  ⟨4585196,4809920⟩
]

theorem screenB536700Block01536_01568 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01536 screenB536700Boundary01568 screenB536700Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1536 screenB536700Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01568_01600 : List CellEndpoint := [
  ⟨4584930,4809664⟩,
  ⟨4584664,4809410⟩,
  ⟨4584397,4809155⟩,
  ⟨4584131,4808900⟩,
  ⟨4583866,4808646⟩,
  ⟨4583600,4808392⟩,
  ⟨4583335,4808137⟩,
  ⟨4583069,4807883⟩,
  ⟨4582804,4807630⟩,
  ⟨4582539,4807376⟩,
  ⟨4582274,4807122⟩,
  ⟨4582009,4806869⟩,
  ⟨4581745,4806616⟩,
  ⟨4581480,4806362⟩,
  ⟨4581216,4806110⟩,
  ⟨4580952,4805857⟩,
  ⟨4580688,4805604⟩,
  ⟨4580424,4805352⟩,
  ⟨4580161,4805099⟩,
  ⟨4579897,4804847⟩,
  ⟨4579634,4804595⟩,
  ⟨4579371,4804343⟩,
  ⟨4579108,4804091⟩,
  ⟨4578845,4803840⟩,
  ⟨4578582,4803588⟩,
  ⟨4578319,4803337⟩,
  ⟨4578057,4803085⟩,
  ⟨4577795,4802834⟩,
  ⟨4577533,4802583⟩,
  ⟨4577271,4802333⟩,
  ⟨4577009,4802082⟩,
  ⟨4576747,4801832⟩
]

theorem screenB536700Block01568_01600 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01568 screenB536700Boundary01600 screenB536700Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1568 screenB536700Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01600_01632 : List CellEndpoint := [
  ⟨4576486,4801581⟩,
  ⟨4576224,4801331⟩,
  ⟨4575963,4801081⟩,
  ⟨4575702,4800831⟩,
  ⟨4575441,4800581⟩,
  ⟨4575180,4800332⟩,
  ⟨4574919,4800082⟩,
  ⟨4574659,4799833⟩,
  ⟨4574399,4799584⟩,
  ⟨4574138,4799335⟩,
  ⟨4573878,4799086⟩,
  ⟨4573618,4798837⟩,
  ⟨4573359,4798589⟩,
  ⟨4573099,4798340⟩,
  ⟨4572840,4798092⟩,
  ⟨4572580,4797844⟩,
  ⟨4572321,4797595⟩,
  ⟨4572062,4797348⟩,
  ⟨4571803,4797100⟩,
  ⟨4571545,4796852⟩,
  ⟨4571286,4796605⟩,
  ⟨4571028,4796357⟩,
  ⟨4570769,4796110⟩,
  ⟨4570511,4795863⟩,
  ⟨4570253,4795616⟩,
  ⟨4569995,4795369⟩,
  ⟨4569738,4795123⟩,
  ⟨4569480,4794876⟩,
  ⟨4569223,4794630⟩,
  ⟨4568965,4794384⟩,
  ⟨4568708,4794138⟩,
  ⟨4568451,4793892⟩
]

theorem screenB536700Block01600_01632 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01600 screenB536700Boundary01632 screenB536700Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1600 screenB536700Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01632_01664 : List CellEndpoint := [
  ⟨4568194,4793646⟩,
  ⟨4567938,4793400⟩,
  ⟨4567681,4793155⟩,
  ⟨4567425,4792909⟩,
  ⟨4567169,4792664⟩,
  ⟨4566912,4792419⟩,
  ⟨4566656,4792174⟩,
  ⟨4566401,4791929⟩,
  ⟨4566145,4791684⟩,
  ⟨4565889,4791440⟩,
  ⟨4565634,4791196⟩,
  ⟨4565379,4790951⟩,
  ⟨4565124,4790707⟩,
  ⟨4564869,4790463⟩,
  ⟨4564614,4790219⟩,
  ⟨4564359,4789975⟩,
  ⟨4564105,4789732⟩,
  ⟨4563850,4789488⟩,
  ⟨4563596,4789245⟩,
  ⟨4563342,4789002⟩,
  ⟨4563088,4788759⟩,
  ⟨4562834,4788516⟩,
  ⟨4562580,4788273⟩,
  ⟨4562327,4788031⟩,
  ⟨4562073,4787788⟩,
  ⟨4561820,4787546⟩,
  ⟨4561567,4787303⟩,
  ⟨4561314,4787061⟩,
  ⟨4561061,4786819⟩,
  ⟨4560808,4786577⟩,
  ⟨4560556,4786336⟩,
  ⟨4560303,4786094⟩
]

theorem screenB536700Block01632_01664 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01632 screenB536700Boundary01664 screenB536700Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1632 screenB536700Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01664_01696 : List CellEndpoint := [
  ⟨4560051,4785853⟩,
  ⟨4559799,4785611⟩,
  ⟨4559547,4785370⟩,
  ⟨4559295,4785129⟩,
  ⟨4559043,4784888⟩,
  ⟨4558791,4784648⟩,
  ⟨4558540,4784407⟩,
  ⟨4558288,4784166⟩,
  ⟨4558037,4783926⟩,
  ⟨4557786,4783686⟩,
  ⟨4557535,4783446⟩,
  ⟨4557284,4783206⟩,
  ⟨4557034,4782966⟩,
  ⟨4556783,4782726⟩,
  ⟨4556533,4782487⟩,
  ⟨4556283,4782247⟩,
  ⟨4556032,4782008⟩,
  ⟨4555783,4781769⟩,
  ⟨4555533,4781530⟩,
  ⟨4555283,4781291⟩,
  ⟨4555033,4781052⟩,
  ⟨4554784,4780813⟩,
  ⟨4554535,4780575⟩,
  ⟨4554285,4780336⟩,
  ⟨4554036,4780098⟩,
  ⟨4553788,4779860⟩,
  ⟨4553539,4779622⟩,
  ⟨4553290,4779384⟩,
  ⟨4553042,4779146⟩,
  ⟨4552793,4778909⟩,
  ⟨4552545,4778671⟩,
  ⟨4552297,4778434⟩
]

theorem screenB536700Block01664_01696 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01664 screenB536700Boundary01696 screenB536700Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1664 screenB536700Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01696_01728 : List CellEndpoint := [
  ⟨4552049,4778197⟩,
  ⟨4551801,4777959⟩,
  ⟨4551554,4777723⟩,
  ⟨4551306,4777486⟩,
  ⟨4551059,4777249⟩,
  ⟨4550811,4777012⟩,
  ⟨4550564,4776776⟩,
  ⟨4550317,4776540⟩,
  ⟨4550070,4776303⟩,
  ⟨4549823,4776067⟩,
  ⟨4549577,4775831⟩,
  ⟨4549330,4775596⟩,
  ⟨4549084,4775360⟩,
  ⟨4548838,4775124⟩,
  ⟨4548592,4774889⟩,
  ⟨4548346,4774654⟩,
  ⟨4548100,4774418⟩,
  ⟨4547854,4774183⟩,
  ⟨4547609,4773948⟩,
  ⟨4547363,4773714⟩,
  ⟨4547118,4773479⟩,
  ⟨4546873,4773244⟩,
  ⟨4546628,4773010⟩,
  ⟨4546383,4772776⟩,
  ⟨4546138,4772541⟩,
  ⟨4545893,4772307⟩,
  ⟨4545649,4772073⟩,
  ⟨4545404,4771840⟩,
  ⟨4545160,4771606⟩,
  ⟨4544916,4771372⟩,
  ⟨4544672,4771139⟩,
  ⟨4544428,4770906⟩
]

theorem screenB536700Block01696_01728 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01696 screenB536700Boundary01728 screenB536700Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1696 screenB536700Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01728_01760 : List CellEndpoint := [
  ⟨4544184,4770672⟩,
  ⟨4543941,4770439⟩,
  ⟨4543697,4770207⟩,
  ⟨4543454,4769974⟩,
  ⟨4543211,4769741⟩,
  ⟨4542967,4769508⟩,
  ⟨4542724,4769276⟩,
  ⟨4542482,4769044⟩,
  ⟨4542239,4768812⟩,
  ⟨4541996,4768579⟩,
  ⟨4541754,4768348⟩,
  ⟨4541511,4768116⟩,
  ⟨4541269,4767884⟩,
  ⟨4541027,4767652⟩,
  ⟨4540785,4767421⟩,
  ⟨4540543,4767190⟩,
  ⟨4540302,4766958⟩,
  ⟨4540060,4766727⟩,
  ⟨4539819,4766496⟩,
  ⟨4539577,4766266⟩,
  ⟨4539336,4766035⟩,
  ⟨4539095,4765804⟩,
  ⟨4538854,4765574⟩,
  ⟨4538613,4765343⟩,
  ⟨4538373,4765113⟩,
  ⟨4538132,4764883⟩,
  ⟨4537892,4764653⟩,
  ⟨4537651,4764423⟩,
  ⟨4537411,4764194⟩,
  ⟨4537171,4763964⟩,
  ⟨4536931,4763734⟩,
  ⟨4536691,4763505⟩
]

theorem screenB536700Block01728_01760 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01728 screenB536700Boundary01760 screenB536700Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1728 screenB536700Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01760_01792 : List CellEndpoint := [
  ⟨4536451,4763276⟩,
  ⟨4536212,4763047⟩,
  ⟨4535972,4762818⟩,
  ⟨4535733,4762589⟩,
  ⟨4535494,4762360⟩,
  ⟨4535255,4762131⟩,
  ⟨4535016,4761903⟩,
  ⟨4534777,4761674⟩,
  ⟨4534538,4761446⟩,
  ⟨4534300,4761218⟩,
  ⟨4534061,4760990⟩,
  ⟨4533823,4760762⟩,
  ⟨4533585,4760534⟩,
  ⟨4533347,4760306⟩,
  ⟨4533109,4760079⟩,
  ⟨4532871,4759851⟩,
  ⟨4532633,4759624⟩,
  ⟨4532396,4759396⟩,
  ⟨4532158,4759169⟩,
  ⟨4531921,4758942⟩,
  ⟨4531683,4758715⟩,
  ⟨4531446,4758489⟩,
  ⟨4531209,4758262⟩,
  ⟨4530973,4758035⟩,
  ⟨4530736,4757809⟩,
  ⟨4530499,4757583⟩,
  ⟨4530263,4757357⟩,
  ⟨4530026,4757130⟩,
  ⟨4529790,4756905⟩,
  ⟨4529554,4756679⟩,
  ⟨4529318,4756453⟩,
  ⟨4529082,4756227⟩
]

theorem screenB536700Block01760_01792 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01760 screenB536700Boundary01792 screenB536700Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1760 screenB536700Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01792_01824 : List CellEndpoint := [
  ⟨4528846,4756002⟩,
  ⟨4528610,4755777⟩,
  ⟨4528375,4755551⟩,
  ⟨4528140,4755326⟩,
  ⟨4527904,4755101⟩,
  ⟨4527669,4754876⟩,
  ⟨4527434,4754651⟩,
  ⟨4527199,4754427⟩,
  ⟨4526964,4754202⟩,
  ⟨4526729,4753978⟩,
  ⟨4526495,4753753⟩,
  ⟨4526260,4753529⟩,
  ⟨4526026,4753305⟩,
  ⟨4525792,4753081⟩,
  ⟨4525558,4752857⟩,
  ⟨4525324,4752633⟩,
  ⟨4525090,4752410⟩,
  ⟨4524856,4752186⟩,
  ⟨4524622,4751963⟩,
  ⟨4524389,4751739⟩,
  ⟨4524156,4751516⟩,
  ⟨4523922,4751293⟩,
  ⟨4523689,4751070⟩,
  ⟨4523456,4750847⟩,
  ⟨4523223,4750625⟩,
  ⟨4522990,4750402⟩,
  ⟨4522758,4750179⟩,
  ⟨4522525,4749957⟩,
  ⟨4522293,4749735⟩,
  ⟨4522060,4749513⟩,
  ⟨4521828,4749291⟩,
  ⟨4521596,4749069⟩
]

theorem screenB536700Block01792_01824 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01792 screenB536700Boundary01824 screenB536700Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1792 screenB536700Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01824_01856 : List CellEndpoint := [
  ⟨4521364,4748847⟩,
  ⟨4521132,4748625⟩,
  ⟨4520900,4748403⟩,
  ⟨4520669,4748182⟩,
  ⟨4520437,4747960⟩,
  ⟨4520206,4747739⟩,
  ⟨4519974,4747518⟩,
  ⟨4519743,4747297⟩,
  ⟨4519512,4747076⟩,
  ⟨4519281,4746855⟩,
  ⟨4519050,4746634⟩,
  ⟨4518820,4746414⟩,
  ⟨4518589,4746193⟩,
  ⟨4518358,4745973⟩,
  ⟨4518128,4745753⟩,
  ⟨4517898,4745532⟩,
  ⟨4517668,4745312⟩,
  ⟨4517438,4745092⟩,
  ⟨4517208,4744873⟩,
  ⟨4516978,4744653⟩,
  ⟨4516748,4744433⟩,
  ⟨4516519,4744214⟩,
  ⟨4516289,4743994⟩,
  ⟨4516060,4743775⟩,
  ⟨4515830,4743556⟩,
  ⟨4515601,4743337⟩,
  ⟨4515372,4743118⟩,
  ⟨4515143,4742899⟩,
  ⟨4514915,4742680⟩,
  ⟨4514686,4742462⟩,
  ⟨4514457,4742243⟩,
  ⟨4514229,4742025⟩
]

theorem screenB536700Block01824_01856 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01824 screenB536700Boundary01856 screenB536700Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1824 screenB536700Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01856_01888 : List CellEndpoint := [
  ⟨4514001,4741806⟩,
  ⟨4513772,4741588⟩,
  ⟨4513544,4741370⟩,
  ⟨4513316,4741152⟩,
  ⟨4513088,4740934⟩,
  ⟨4512861,4740716⟩,
  ⟨4512633,4740499⟩,
  ⟨4512405,4740281⟩,
  ⟨4512178,4740064⟩,
  ⟨4511951,4739846⟩,
  ⟨4511723,4739629⟩,
  ⟨4511496,4739412⟩,
  ⟨4511269,4739195⟩,
  ⟨4511042,4738978⟩,
  ⟨4510815,4738761⟩,
  ⟨4510589,4738544⟩,
  ⟨4510362,4738328⟩,
  ⟨4510136,4738111⟩,
  ⟨4509909,4737895⟩,
  ⟨4509683,4737679⟩,
  ⟨4509457,4737463⟩,
  ⟨4509231,4737246⟩,
  ⟨4509005,4737031⟩,
  ⟨4508779,4736815⟩,
  ⟨4508554,4736599⟩,
  ⟨4508328,4736383⟩,
  ⟨4508103,4736168⟩,
  ⟨4507877,4735952⟩,
  ⟨4507652,4735737⟩,
  ⟨4507427,4735522⟩,
  ⟨4507202,4735307⟩,
  ⟨4506977,4735092⟩
]

theorem screenB536700Block01856_01888 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01856 screenB536700Boundary01888 screenB536700Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1856 screenB536700Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01888_01920 : List CellEndpoint := [
  ⟨4506752,4734877⟩,
  ⟨4506528,4734662⟩,
  ⟨4506303,4734447⟩,
  ⟨4506078,4734233⟩,
  ⟨4505854,4734018⟩,
  ⟨4505630,4733804⟩,
  ⟨4505406,4733590⟩,
  ⟨4505182,4733375⟩,
  ⟨4504958,4733161⟩,
  ⟨4504734,4732947⟩,
  ⟨4504510,4732733⟩,
  ⟨4504287,4732520⟩,
  ⟨4504063,4732306⟩,
  ⟨4503840,4732092⟩,
  ⟨4503616,4731879⟩,
  ⟨4503393,4731666⟩,
  ⟨4503170,4731452⟩,
  ⟨4502947,4731239⟩,
  ⟨4502724,4731026⟩,
  ⟨4502501,4730813⟩,
  ⟨4502279,4730600⟩,
  ⟨4502056,4730388⟩,
  ⟨4501834,4730175⟩,
  ⟨4501612,4729963⟩,
  ⟨4501389,4729750⟩,
  ⟨4501167,4729538⟩,
  ⟨4500945,4729326⟩,
  ⟨4500723,4729114⟩,
  ⟨4500501,4728902⟩,
  ⟨4500280,4728690⟩,
  ⟨4500058,4728478⟩,
  ⟨4499837,4728266⟩
]

theorem screenB536700Block01888_01920 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01888 screenB536700Boundary01920 screenB536700Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1888 screenB536700Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01920_01952 : List CellEndpoint := [
  ⟨4499615,4728055⟩,
  ⟨4499394,4727843⟩,
  ⟨4499173,4727632⟩,
  ⟨4498952,4727420⟩,
  ⟨4498731,4727209⟩,
  ⟨4498510,4726998⟩,
  ⟨4498289,4726787⟩,
  ⟨4498069,4726576⟩,
  ⟨4497848,4726365⟩,
  ⟨4497628,4726155⟩,
  ⟨4497407,4725944⟩,
  ⟨4497187,4725734⟩,
  ⟨4496967,4725523⟩,
  ⟨4496747,4725313⟩,
  ⟨4496527,4725103⟩,
  ⟨4496307,4724893⟩,
  ⟨4496087,4724683⟩,
  ⟨4495868,4724473⟩,
  ⟨4495648,4724263⟩,
  ⟨4495429,4724053⟩,
  ⟨4495210,4723844⟩,
  ⟨4494990,4723634⟩,
  ⟨4494771,4723425⟩,
  ⟨4494552,4723215⟩,
  ⟨4494333,4723006⟩,
  ⟨4494115,4722797⟩,
  ⟨4493896,4722588⟩,
  ⟨4493677,4722379⟩,
  ⟨4493459,4722170⟩,
  ⟨4493241,4721962⟩,
  ⟨4493022,4721753⟩,
  ⟨4492804,4721545⟩
]

theorem screenB536700Block01920_01952 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01920 screenB536700Boundary01952 screenB536700Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1920 screenB536700Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01952_01984 : List CellEndpoint := [
  ⟨4492586,4721336⟩,
  ⟨4492368,4721128⟩,
  ⟨4492150,4720920⟩,
  ⟨4491932,4720711⟩,
  ⟨4491715,4720503⟩,
  ⟨4491497,4720296⟩,
  ⟨4491280,4720088⟩,
  ⟨4491062,4719880⟩,
  ⟨4490845,4719672⟩,
  ⟨4490628,4719465⟩,
  ⟨4490411,4719257⟩,
  ⟨4490194,4719050⟩,
  ⟨4489977,4718843⟩,
  ⟨4489760,4718636⟩,
  ⟨4489544,4718429⟩,
  ⟨4489327,4718222⟩,
  ⟨4489111,4718015⟩,
  ⟨4488894,4717808⟩,
  ⟨4488678,4717601⟩,
  ⟨4488462,4717395⟩,
  ⟨4488246,4717188⟩,
  ⟨4488030,4716982⟩,
  ⟨4487814,4716776⟩,
  ⟨4487598,4716570⟩,
  ⟨4487383,4716364⟩,
  ⟨4487167,4716158⟩,
  ⟨4486952,4715952⟩,
  ⟨4486736,4715746⟩,
  ⟨4486521,4715540⟩,
  ⟨4486306,4715335⟩,
  ⟨4486091,4715129⟩,
  ⟨4485876,4714924⟩
]

theorem screenB536700Block01952_01984 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01952 screenB536700Boundary01984 screenB536700Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1952 screenB536700Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01984_02016 : List CellEndpoint := [
  ⟨4485661,4714718⟩,
  ⟨4485446,4714513⟩,
  ⟨4485232,4714308⟩,
  ⟨4485017,4714103⟩,
  ⟨4484803,4713898⟩,
  ⟨4484588,4713693⟩,
  ⟨4484374,4713488⟩,
  ⟨4484160,4713284⟩,
  ⟨4483946,4713079⟩,
  ⟨4483732,4712875⟩,
  ⟨4483518,4712670⟩,
  ⟨4483304,4712466⟩,
  ⟨4483091,4712262⟩,
  ⟨4482877,4712058⟩,
  ⟨4482663,4711854⟩,
  ⟨4482450,4711650⟩,
  ⟨4482237,4711446⟩,
  ⟨4482024,4711243⟩,
  ⟨4481811,4711039⟩,
  ⟨4481598,4710835⟩,
  ⟨4481385,4710632⟩,
  ⟨4481172,4710429⟩,
  ⟨4480959,4710225⟩,
  ⟨4480747,4710022⟩,
  ⟨4480534,4709819⟩,
  ⟨4480322,4709616⟩,
  ⟨4480109,4709413⟩,
  ⟨4479897,4709211⟩,
  ⟨4479685,4709008⟩,
  ⟨4479473,4708805⟩,
  ⟨4479261,4708603⟩,
  ⟨4479049,4708400⟩
]

theorem screenB536700Block01984_02016 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01984 screenB536700Boundary02016 screenB536700Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 1984 screenB536700Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows02016_02048 : List CellEndpoint := [
  ⟨4478837,4708198⟩,
  ⟨4478626,4707996⟩,
  ⟨4478414,4707794⟩,
  ⟨4478203,4707592⟩,
  ⟨4477991,4707390⟩,
  ⟨4477780,4707188⟩,
  ⟨4477569,4706986⟩,
  ⟨4477358,4706784⟩,
  ⟨4477147,4706583⟩,
  ⟨4476936,4706381⟩,
  ⟨4476725,4706180⟩,
  ⟨4476515,4705979⟩,
  ⟨4476304,4705778⟩,
  ⟨4476093,4705576⟩,
  ⟨4475883,4705375⟩,
  ⟨4475673,4705174⟩,
  ⟨4475462,4704974⟩,
  ⟨4475252,4704773⟩,
  ⟨4475042,4704572⟩,
  ⟨4474832,4704372⟩,
  ⟨4474623,4704171⟩,
  ⟨4474413,4703971⟩,
  ⟨4474203,4703770⟩,
  ⟨4473994,4703570⟩,
  ⟨4473784,4703370⟩,
  ⟨4473575,4703170⟩,
  ⟨4473365,4702970⟩,
  ⟨4473156,4702770⟩,
  ⟨4472947,4702570⟩,
  ⟨4472738,4702371⟩,
  ⟨4472529,4702171⟩,
  ⟨4472320,4701972⟩
]

theorem screenB536700Block02016_02048 : GridCertificateBlock screenB536700Parameters screenB536700Boundary02016 screenB536700Boundary02048 screenB536700Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 439000 200 184 2200000 2016 screenB536700Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB536700Rows01024_01088 : List CellEndpoint := screenB536700Rows01024_01056++screenB536700Rows01056_01088
theorem screenB536700Block01024_01088 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01024 screenB536700Boundary01088 screenB536700Rows01024_01088 :=
  screenB536700Block01024_01056.append screenB536700Block01056_01088

def screenB536700Rows01088_01152 : List CellEndpoint := screenB536700Rows01088_01120++screenB536700Rows01120_01152
theorem screenB536700Block01088_01152 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01088 screenB536700Boundary01152 screenB536700Rows01088_01152 :=
  screenB536700Block01088_01120.append screenB536700Block01120_01152

def screenB536700Rows01024_01152 : List CellEndpoint := screenB536700Rows01024_01088++screenB536700Rows01088_01152
theorem screenB536700Block01024_01152 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01024 screenB536700Boundary01152 screenB536700Rows01024_01152 :=
  screenB536700Block01024_01088.append screenB536700Block01088_01152

def screenB536700Rows01152_01216 : List CellEndpoint := screenB536700Rows01152_01184++screenB536700Rows01184_01216
theorem screenB536700Block01152_01216 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01152 screenB536700Boundary01216 screenB536700Rows01152_01216 :=
  screenB536700Block01152_01184.append screenB536700Block01184_01216

def screenB536700Rows01216_01280 : List CellEndpoint := screenB536700Rows01216_01248++screenB536700Rows01248_01280
theorem screenB536700Block01216_01280 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01216 screenB536700Boundary01280 screenB536700Rows01216_01280 :=
  screenB536700Block01216_01248.append screenB536700Block01248_01280

def screenB536700Rows01152_01280 : List CellEndpoint := screenB536700Rows01152_01216++screenB536700Rows01216_01280
theorem screenB536700Block01152_01280 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01152 screenB536700Boundary01280 screenB536700Rows01152_01280 :=
  screenB536700Block01152_01216.append screenB536700Block01216_01280

def screenB536700Rows01024_01280 : List CellEndpoint := screenB536700Rows01024_01152++screenB536700Rows01152_01280
theorem screenB536700Block01024_01280 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01024 screenB536700Boundary01280 screenB536700Rows01024_01280 :=
  screenB536700Block01024_01152.append screenB536700Block01152_01280

def screenB536700Rows01280_01344 : List CellEndpoint := screenB536700Rows01280_01312++screenB536700Rows01312_01344
theorem screenB536700Block01280_01344 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01280 screenB536700Boundary01344 screenB536700Rows01280_01344 :=
  screenB536700Block01280_01312.append screenB536700Block01312_01344

def screenB536700Rows01344_01408 : List CellEndpoint := screenB536700Rows01344_01376++screenB536700Rows01376_01408
theorem screenB536700Block01344_01408 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01344 screenB536700Boundary01408 screenB536700Rows01344_01408 :=
  screenB536700Block01344_01376.append screenB536700Block01376_01408

def screenB536700Rows01280_01408 : List CellEndpoint := screenB536700Rows01280_01344++screenB536700Rows01344_01408
theorem screenB536700Block01280_01408 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01280 screenB536700Boundary01408 screenB536700Rows01280_01408 :=
  screenB536700Block01280_01344.append screenB536700Block01344_01408

def screenB536700Rows01408_01472 : List CellEndpoint := screenB536700Rows01408_01440++screenB536700Rows01440_01472
theorem screenB536700Block01408_01472 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01408 screenB536700Boundary01472 screenB536700Rows01408_01472 :=
  screenB536700Block01408_01440.append screenB536700Block01440_01472

def screenB536700Rows01472_01536 : List CellEndpoint := screenB536700Rows01472_01504++screenB536700Rows01504_01536
theorem screenB536700Block01472_01536 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01472 screenB536700Boundary01536 screenB536700Rows01472_01536 :=
  screenB536700Block01472_01504.append screenB536700Block01504_01536

def screenB536700Rows01408_01536 : List CellEndpoint := screenB536700Rows01408_01472++screenB536700Rows01472_01536
theorem screenB536700Block01408_01536 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01408 screenB536700Boundary01536 screenB536700Rows01408_01536 :=
  screenB536700Block01408_01472.append screenB536700Block01472_01536

def screenB536700Rows01280_01536 : List CellEndpoint := screenB536700Rows01280_01408++screenB536700Rows01408_01536
theorem screenB536700Block01280_01536 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01280 screenB536700Boundary01536 screenB536700Rows01280_01536 :=
  screenB536700Block01280_01408.append screenB536700Block01408_01536

def screenB536700Rows01024_01536 : List CellEndpoint := screenB536700Rows01024_01280++screenB536700Rows01280_01536
theorem screenB536700Block01024_01536 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01024 screenB536700Boundary01536 screenB536700Rows01024_01536 :=
  screenB536700Block01024_01280.append screenB536700Block01280_01536

def screenB536700Rows01536_01600 : List CellEndpoint := screenB536700Rows01536_01568++screenB536700Rows01568_01600
theorem screenB536700Block01536_01600 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01536 screenB536700Boundary01600 screenB536700Rows01536_01600 :=
  screenB536700Block01536_01568.append screenB536700Block01568_01600

def screenB536700Rows01600_01664 : List CellEndpoint := screenB536700Rows01600_01632++screenB536700Rows01632_01664
theorem screenB536700Block01600_01664 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01600 screenB536700Boundary01664 screenB536700Rows01600_01664 :=
  screenB536700Block01600_01632.append screenB536700Block01632_01664

def screenB536700Rows01536_01664 : List CellEndpoint := screenB536700Rows01536_01600++screenB536700Rows01600_01664
theorem screenB536700Block01536_01664 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01536 screenB536700Boundary01664 screenB536700Rows01536_01664 :=
  screenB536700Block01536_01600.append screenB536700Block01600_01664

def screenB536700Rows01664_01728 : List CellEndpoint := screenB536700Rows01664_01696++screenB536700Rows01696_01728
theorem screenB536700Block01664_01728 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01664 screenB536700Boundary01728 screenB536700Rows01664_01728 :=
  screenB536700Block01664_01696.append screenB536700Block01696_01728

def screenB536700Rows01728_01792 : List CellEndpoint := screenB536700Rows01728_01760++screenB536700Rows01760_01792
theorem screenB536700Block01728_01792 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01728 screenB536700Boundary01792 screenB536700Rows01728_01792 :=
  screenB536700Block01728_01760.append screenB536700Block01760_01792

def screenB536700Rows01664_01792 : List CellEndpoint := screenB536700Rows01664_01728++screenB536700Rows01728_01792
theorem screenB536700Block01664_01792 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01664 screenB536700Boundary01792 screenB536700Rows01664_01792 :=
  screenB536700Block01664_01728.append screenB536700Block01728_01792

def screenB536700Rows01536_01792 : List CellEndpoint := screenB536700Rows01536_01664++screenB536700Rows01664_01792
theorem screenB536700Block01536_01792 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01536 screenB536700Boundary01792 screenB536700Rows01536_01792 :=
  screenB536700Block01536_01664.append screenB536700Block01664_01792

def screenB536700Rows01792_01856 : List CellEndpoint := screenB536700Rows01792_01824++screenB536700Rows01824_01856
theorem screenB536700Block01792_01856 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01792 screenB536700Boundary01856 screenB536700Rows01792_01856 :=
  screenB536700Block01792_01824.append screenB536700Block01824_01856

def screenB536700Rows01856_01920 : List CellEndpoint := screenB536700Rows01856_01888++screenB536700Rows01888_01920
theorem screenB536700Block01856_01920 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01856 screenB536700Boundary01920 screenB536700Rows01856_01920 :=
  screenB536700Block01856_01888.append screenB536700Block01888_01920

def screenB536700Rows01792_01920 : List CellEndpoint := screenB536700Rows01792_01856++screenB536700Rows01856_01920
theorem screenB536700Block01792_01920 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01792 screenB536700Boundary01920 screenB536700Rows01792_01920 :=
  screenB536700Block01792_01856.append screenB536700Block01856_01920

def screenB536700Rows01920_01984 : List CellEndpoint := screenB536700Rows01920_01952++screenB536700Rows01952_01984
theorem screenB536700Block01920_01984 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01920 screenB536700Boundary01984 screenB536700Rows01920_01984 :=
  screenB536700Block01920_01952.append screenB536700Block01952_01984

def screenB536700Rows01984_02048 : List CellEndpoint := screenB536700Rows01984_02016++screenB536700Rows02016_02048
theorem screenB536700Block01984_02048 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01984 screenB536700Boundary02048 screenB536700Rows01984_02048 :=
  screenB536700Block01984_02016.append screenB536700Block02016_02048

def screenB536700Rows01920_02048 : List CellEndpoint := screenB536700Rows01920_01984++screenB536700Rows01984_02048
theorem screenB536700Block01920_02048 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01920 screenB536700Boundary02048 screenB536700Rows01920_02048 :=
  screenB536700Block01920_01984.append screenB536700Block01984_02048

def screenB536700Rows01792_02048 : List CellEndpoint := screenB536700Rows01792_01920++screenB536700Rows01920_02048
theorem screenB536700Block01792_02048 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01792 screenB536700Boundary02048 screenB536700Rows01792_02048 :=
  screenB536700Block01792_01920.append screenB536700Block01920_02048

def screenB536700Rows01536_02048 : List CellEndpoint := screenB536700Rows01536_01792++screenB536700Rows01792_02048
theorem screenB536700Block01536_02048 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01536 screenB536700Boundary02048 screenB536700Rows01536_02048 :=
  screenB536700Block01536_01792.append screenB536700Block01792_02048

def screenB536700Rows01024_02048 : List CellEndpoint := screenB536700Rows01024_01536++screenB536700Rows01536_02048
theorem screenB536700Block01024_02048 : GridCertificateBlock screenB536700Parameters screenB536700Boundary01024 screenB536700Boundary02048 screenB536700Rows01024_02048 :=
  screenB536700Block01024_01536.append screenB536700Block01536_02048

end V8.RealModel.ScreenGrid
