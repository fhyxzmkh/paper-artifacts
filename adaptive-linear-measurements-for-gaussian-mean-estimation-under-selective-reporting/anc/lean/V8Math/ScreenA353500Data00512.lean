import V8Math.ScreenA353500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA353500Rows00512_00544 : List CellEndpoint := [
  ⟨4945067,5155666⟩,
  ⟨4944309,5154934⟩,
  ⟨4943551,5154204⟩,
  ⟨4942795,5153476⟩,
  ⟨4942040,5152749⟩,
  ⟨4941287,5152023⟩,
  ⟨4940535,5151298⟩,
  ⟨4939784,5150575⟩,
  ⟨4939035,5149853⟩,
  ⟨4938287,5149132⟩,
  ⟨4937541,5148412⟩,
  ⟨4936795,5147694⟩,
  ⟨4936051,5146977⟩,
  ⟨4935308,5146262⟩,
  ⟨4934567,5145547⟩,
  ⟨4933827,5144834⟩,
  ⟨4933088,5144123⟩,
  ⟨4932351,5143412⟩,
  ⟨4931614,5142703⟩,
  ⟨4930879,5141995⟩,
  ⟨4930146,5141288⟩,
  ⟨4929413,5140582⟩,
  ⟨4928682,5139878⟩,
  ⟨4927952,5139175⟩,
  ⟨4927224,5138473⟩,
  ⟨4926496,5137772⟩,
  ⟨4925770,5137072⟩,
  ⟨4925046,5136374⟩,
  ⟨4924322,5135677⟩,
  ⟨4923600,5134981⟩,
  ⟨4922878,5134287⟩,
  ⟨4922158,5133593⟩
]

theorem screenA353500Block00512_00544 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00512 screenA353500Boundary00544 screenA353500Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 512 screenA353500Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00544_00576 : List CellEndpoint := [
  ⟨4921440,5132901⟩,
  ⟨4920722,5132210⟩,
  ⟨4920006,5131520⟩,
  ⟨4919291,5130831⟩,
  ⟨4918577,5130143⟩,
  ⟨4917865,5129457⟩,
  ⟨4917153,5128772⟩,
  ⟨4916443,5128088⟩,
  ⟨4915734,5127405⟩,
  ⟨4915026,5126723⟩,
  ⟨4914319,5126042⟩,
  ⟨4913614,5125363⟩,
  ⟨4912910,5124685⟩,
  ⟨4912206,5124007⟩,
  ⟨4911504,5123331⟩,
  ⟨4910804,5122656⟩,
  ⟨4910104,5121982⟩,
  ⟨4909405,5121310⟩,
  ⟨4908708,5120638⟩,
  ⟨4908012,5119968⟩,
  ⟨4907317,5119298⟩,
  ⟨4906623,5118630⟩,
  ⟨4905930,5117963⟩,
  ⟨4905238,5117297⟩,
  ⟨4904548,5116632⟩,
  ⟨4903858,5115968⟩,
  ⟨4903170,5115305⟩,
  ⟨4902483,5114643⟩,
  ⟨4901797,5113983⟩,
  ⟨4901112,5113323⟩,
  ⟨4900428,5112665⟩,
  ⟨4899745,5112007⟩
]

theorem screenA353500Block00544_00576 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00544 screenA353500Boundary00576 screenA353500Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 544 screenA353500Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00576_00608 : List CellEndpoint := [
  ⟨4899064,5111351⟩,
  ⟨4898383,5110695⟩,
  ⟨4897704,5110041⟩,
  ⟨4897025,5109388⟩,
  ⟨4896348,5108736⟩,
  ⟨4895672,5108085⟩,
  ⟨4894996,5107435⟩,
  ⟨4894322,5106786⟩,
  ⟨4893649,5106138⟩,
  ⟨4892977,5105491⟩,
  ⟨4892306,5104845⟩,
  ⟨4891636,5104200⟩,
  ⟨4890968,5103556⟩,
  ⟨4890300,5102913⟩,
  ⟨4889633,5102271⟩,
  ⟨4888968,5101630⟩,
  ⟨4888303,5100991⟩,
  ⟨4887639,5100352⟩,
  ⟨4886977,5099714⟩,
  ⟨4886315,5099077⟩,
  ⟨4885655,5098441⟩,
  ⟨4884995,5097806⟩,
  ⟨4884337,5097173⟩,
  ⟨4883679,5096540⟩,
  ⟨4883023,5095908⟩,
  ⟨4882368,5095277⟩,
  ⟨4881713,5094647⟩,
  ⟨4881060,5094018⟩,
  ⟨4880407,5093390⟩,
  ⟨4879756,5092763⟩,
  ⟨4879105,5092137⟩,
  ⟨4878456,5091512⟩
]

theorem screenA353500Block00576_00608 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00576 screenA353500Boundary00608 screenA353500Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 576 screenA353500Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00608_00640 : List CellEndpoint := [
  ⟨4877808,5090888⟩,
  ⟨4877160,5090265⟩,
  ⟨4876514,5089642⟩,
  ⟨4875868,5089021⟩,
  ⟨4875224,5088401⟩,
  ⟨4874580,5087781⟩,
  ⟨4873937,5087163⟩,
  ⟨4873296,5086545⟩,
  ⟨4872655,5085929⟩,
  ⟨4872015,5085313⟩,
  ⟨4871377,5084698⟩,
  ⟨4870739,5084085⟩,
  ⟨4870102,5083472⟩,
  ⟨4869466,5082860⟩,
  ⟨4868831,5082249⟩,
  ⟨4868197,5081639⟩,
  ⟨4867564,5081029⟩,
  ⟨4866932,5080421⟩,
  ⟨4866301,5079814⟩,
  ⟨4865671,5079207⟩,
  ⟨4865041,5078601⟩,
  ⟨4864413,5077997⟩,
  ⟨4863785,5077393⟩,
  ⟨4863159,5076790⟩,
  ⟨4862533,5076188⟩,
  ⟨4861908,5075587⟩,
  ⟨4861285,5074986⟩,
  ⟨4860662,5074387⟩,
  ⟨4860040,5073789⟩,
  ⟨4859418,5073191⟩,
  ⟨4858798,5072594⟩,
  ⟨4858179,5071998⟩
]

theorem screenA353500Block00608_00640 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00608 screenA353500Boundary00640 screenA353500Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 608 screenA353500Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00640_00672 : List CellEndpoint := [
  ⟨4857560,5071403⟩,
  ⟨4856943,5070809⟩,
  ⟨4856326,5070216⟩,
  ⟨4855710,5069623⟩,
  ⟨4855096,5069032⟩,
  ⟨4854482,5068441⟩,
  ⟨4853868,5067851⟩,
  ⟨4853256,5067262⟩,
  ⟨4852645,5066674⟩,
  ⟨4852034,5066086⟩,
  ⟨4851425,5065500⟩,
  ⟨4850816,5064914⟩,
  ⟨4850208,5064329⟩,
  ⟨4849601,5063745⟩,
  ⟨4848995,5063162⟩,
  ⟨4848389,5062580⟩,
  ⟨4847785,5061998⟩,
  ⟨4847181,5061418⟩,
  ⟨4846578,5060838⟩,
  ⟨4845976,5060259⟩,
  ⟨4845375,5059681⟩,
  ⟨4844775,5059103⟩,
  ⟨4844176,5058526⟩,
  ⟨4843577,5057951⟩,
  ⟨4842979,5057376⟩,
  ⟨4842382,5056801⟩,
  ⟨4841786,5056228⟩,
  ⟨4841191,5055655⟩,
  ⟨4840597,5055084⟩,
  ⟨4840003,5054513⟩,
  ⟨4839410,5053942⟩,
  ⟨4838818,5053373⟩
]

theorem screenA353500Block00640_00672 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00640 screenA353500Boundary00672 screenA353500Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 640 screenA353500Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00672_00704 : List CellEndpoint := [
  ⟨4838227,5052804⟩,
  ⟨4837636,5052237⟩,
  ⟨4837047,5051670⟩,
  ⟨4836458,5051103⟩,
  ⟨4835870,5050538⟩,
  ⟨4835283,5049973⟩,
  ⟨4834697,5049409⟩,
  ⟨4834111,5048846⟩,
  ⟨4833526,5048283⟩,
  ⟨4832942,5047722⟩,
  ⟨4832359,5047161⟩,
  ⟨4831777,5046601⟩,
  ⟨4831195,5046042⟩,
  ⟨4830614,5045483⟩,
  ⟨4830034,5044925⟩,
  ⟨4829455,5044368⟩,
  ⟨4828876,5043812⟩,
  ⟨4828299,5043256⟩,
  ⟨4827722,5042701⟩,
  ⟨4827146,5042147⟩,
  ⟨4826570,5041594⟩,
  ⟨4825996,5041041⟩,
  ⟨4825422,5040489⟩,
  ⟨4824849,5039938⟩,
  ⟨4824276,5039388⟩,
  ⟨4823705,5038838⟩,
  ⟨4823134,5038289⟩,
  ⟨4822564,5037741⟩,
  ⟨4821994,5037194⟩,
  ⟨4821426,5036647⟩,
  ⟨4820858,5036101⟩,
  ⟨4820291,5035556⟩
]

theorem screenA353500Block00672_00704 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00672 screenA353500Boundary00704 screenA353500Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 672 screenA353500Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00704_00736 : List CellEndpoint := [
  ⟨4819724,5035011⟩,
  ⟨4819159,5034467⟩,
  ⟨4818594,5033924⟩,
  ⟨4818030,5033382⟩,
  ⟨4817466,5032840⟩,
  ⟨4816904,5032299⟩,
  ⟨4816342,5031759⟩,
  ⟨4815781,5031219⟩,
  ⟨4815220,5030681⟩,
  ⟨4814660,5030142⟩,
  ⟨4814101,5029605⟩,
  ⟨4813543,5029068⟩,
  ⟨4812985,5028532⟩,
  ⟨4812429,5027997⟩,
  ⟨4811872,5027462⟩,
  ⟨4811317,5026928⟩,
  ⟨4810762,5026395⟩,
  ⟨4810208,5025862⟩,
  ⟨4809655,5025330⟩,
  ⟨4809102,5024799⟩,
  ⟨4808550,5024268⟩,
  ⟨4807999,5023739⟩,
  ⟨4807449,5023209⟩,
  ⟨4806899,5022681⟩,
  ⟨4806350,5022153⟩,
  ⟨4805801,5021626⟩,
  ⟨4805254,5021099⟩,
  ⟨4804707,5020573⟩,
  ⟨4804160,5020048⟩,
  ⟨4803615,5019524⟩,
  ⟨4803070,5019000⟩,
  ⟨4802525,5018477⟩
]

theorem screenA353500Block00704_00736 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00704 screenA353500Boundary00736 screenA353500Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 704 screenA353500Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00736_00768 : List CellEndpoint := [
  ⟨4801982,5017954⟩,
  ⟨4801439,5017432⟩,
  ⟨4800897,5016911⟩,
  ⟨4800355,5016391⟩,
  ⟨4799814,5015871⟩,
  ⟨4799274,5015351⟩,
  ⟨4798734,5014833⟩,
  ⟨4798195,5014315⟩,
  ⟨4797657,5013798⟩,
  ⟨4797120,5013281⟩,
  ⟨4796583,5012765⟩,
  ⟨4796047,5012250⟩,
  ⟨4795511,5011735⟩,
  ⟨4794976,5011221⟩,
  ⟨4794442,5010707⟩,
  ⟨4793908,5010195⟩,
  ⟨4793375,5009682⟩,
  ⟨4792843,5009171⟩,
  ⟨4792311,5008660⟩,
  ⟨4791780,5008150⟩,
  ⟨4791250,5007640⟩,
  ⟨4790720,5007131⟩,
  ⟨4790191,5006623⟩,
  ⟨4789663,5006115⟩,
  ⟨4789135,5005608⟩,
  ⟨4788608,5005101⟩,
  ⟨4788082,5004595⟩,
  ⟨4787556,5004090⟩,
  ⟨4787031,5003585⟩,
  ⟨4786506,5003081⟩,
  ⟨4785982,5002578⟩,
  ⟨4785459,5002075⟩
]

theorem screenA353500Block00736_00768 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00736 screenA353500Boundary00768 screenA353500Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 736 screenA353500Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00768_00800 : List CellEndpoint := [
  ⟨4784936,5001572⟩,
  ⟨4784414,5001071⟩,
  ⟨4783892,5000570⟩,
  ⟨4783372,5000069⟩,
  ⟨4782851,4999569⟩,
  ⟨4782332,4999070⟩,
  ⟨4781813,4998572⟩,
  ⟨4781295,4998073⟩,
  ⟨4780777,4997576⟩,
  ⟨4780260,4997079⟩,
  ⟨4779743,4996583⟩,
  ⟨4779227,4996087⟩,
  ⟨4778712,4995592⟩,
  ⟨4778197,4995098⟩,
  ⟨4777683,4994604⟩,
  ⟨4777170,4994110⟩,
  ⟨4776657,4993618⟩,
  ⟨4776145,4993126⟩,
  ⟨4775633,4992634⟩,
  ⟨4775122,4992143⟩,
  ⟨4774612,4991653⟩,
  ⟨4774102,4991163⟩,
  ⟨4773593,4990673⟩,
  ⟨4773084,4990185⟩,
  ⟨4772576,4989697⟩,
  ⟨4772068,4989209⟩,
  ⟨4771561,4988722⟩,
  ⟨4771055,4988236⟩,
  ⟨4770549,4987750⟩,
  ⟨4770044,4987265⟩,
  ⟨4769540,4986780⟩,
  ⟨4769036,4986296⟩
]

theorem screenA353500Block00768_00800 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00768 screenA353500Boundary00800 screenA353500Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 768 screenA353500Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00800_00832 : List CellEndpoint := [
  ⟨4768532,4985812⟩,
  ⟨4768029,4985329⟩,
  ⟨4767527,4984847⟩,
  ⟨4767026,4984365⟩,
  ⟨4766524,4983883⟩,
  ⟨4766024,4983403⟩,
  ⟨4765524,4982922⟩,
  ⟨4765025,4982443⟩,
  ⟨4764526,4981964⟩,
  ⟨4764028,4981485⟩,
  ⟨4763530,4981007⟩,
  ⟨4763033,4980530⟩,
  ⟨4762536,4980053⟩,
  ⟨4762040,4979576⟩,
  ⟨4761545,4979100⟩,
  ⟨4761050,4978625⟩,
  ⟨4760556,4978150⟩,
  ⟨4760062,4977676⟩,
  ⟨4759569,4977202⟩,
  ⟨4759076,4976729⟩,
  ⟨4758584,4976257⟩,
  ⟨4758093,4975784⟩,
  ⟨4757602,4975313⟩,
  ⟨4757111,4974842⟩,
  ⟨4756621,4974371⟩,
  ⟨4756132,4973901⟩,
  ⟨4755643,4973432⟩,
  ⟨4755155,4972963⟩,
  ⟨4754667,4972495⟩,
  ⟨4754180,4972027⟩,
  ⟨4753693,4971559⟩,
  ⟨4753207,4971093⟩
]

theorem screenA353500Block00800_00832 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00800 screenA353500Boundary00832 screenA353500Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 800 screenA353500Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00832_00864 : List CellEndpoint := [
  ⟨4752722,4970626⟩,
  ⟨4752237,4970161⟩,
  ⟨4751752,4969695⟩,
  ⟨4751268,4969231⟩,
  ⟨4750785,4968766⟩,
  ⟨4750302,4968303⟩,
  ⟨4749820,4967839⟩,
  ⟨4749338,4967377⟩,
  ⟨4748857,4966915⟩,
  ⟨4748376,4966453⟩,
  ⟨4747896,4965992⟩,
  ⟨4747416,4965531⟩,
  ⟨4746937,4965071⟩,
  ⟨4746458,4964611⟩,
  ⟨4745980,4964152⟩,
  ⟨4745502,4963694⟩,
  ⟨4745025,4963236⟩,
  ⟨4744549,4962778⟩,
  ⟨4744073,4962321⟩,
  ⟨4743597,4961864⟩,
  ⟨4743122,4961408⟩,
  ⟨4742648,4960952⟩,
  ⟨4742174,4960497⟩,
  ⟨4741700,4960043⟩,
  ⟨4741227,4959588⟩,
  ⟨4740755,4959135⟩,
  ⟨4740283,4958682⟩,
  ⟨4739811,4958229⟩,
  ⟨4739340,4957777⟩,
  ⟨4738870,4957325⟩,
  ⟨4738400,4956874⟩,
  ⟨4737930,4956423⟩
]

theorem screenA353500Block00832_00864 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00832 screenA353500Boundary00864 screenA353500Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 832 screenA353500Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00864_00896 : List CellEndpoint := [
  ⟨4737461,4955973⟩,
  ⟨4736993,4955523⟩,
  ⟨4736525,4955074⟩,
  ⟨4736057,4954625⟩,
  ⟨4735590,4954177⟩,
  ⟨4735124,4953729⟩,
  ⟨4734658,4953281⟩,
  ⟨4734192,4952835⟩,
  ⟨4733727,4952388⟩,
  ⟨4733263,4951942⟩,
  ⟨4732799,4951497⟩,
  ⟨4732335,4951052⟩,
  ⟨4731872,4950607⟩,
  ⟨4731410,4950163⟩,
  ⟨4730948,4949720⟩,
  ⟨4730486,4949276⟩,
  ⟨4730025,4948834⟩,
  ⟨4729564,4948392⟩,
  ⟨4729104,4947950⟩,
  ⟨4728644,4947509⟩,
  ⟨4728185,4947068⟩,
  ⟨4727727,4946627⟩,
  ⟨4727268,4946188⟩,
  ⟨4726811,4945748⟩,
  ⟨4726353,4945309⟩,
  ⟨4725896,4944871⟩,
  ⟨4725440,4944433⟩,
  ⟨4724984,4943995⟩,
  ⟨4724529,4943558⟩,
  ⟨4724074,4943121⟩,
  ⟨4723619,4942685⟩,
  ⟨4723165,4942249⟩
]

theorem screenA353500Block00864_00896 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00864 screenA353500Boundary00896 screenA353500Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 864 screenA353500Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00896_00928 : List CellEndpoint := [
  ⟨4722712,4941814⟩,
  ⟨4722259,4941379⟩,
  ⟨4721806,4940945⟩,
  ⟨4721354,4940511⟩,
  ⟨4720902,4940077⟩,
  ⟨4720451,4939644⟩,
  ⟨4720000,4939211⟩,
  ⟨4719550,4938779⟩,
  ⟨4719100,4938347⟩,
  ⟨4718651,4937916⟩,
  ⟨4718202,4937485⟩,
  ⟨4717754,4937055⟩,
  ⟨4717305,4936625⟩,
  ⟨4716858,4936195⟩,
  ⟨4716411,4935766⟩,
  ⟨4715964,4935338⟩,
  ⟨4715518,4934909⟩,
  ⟨4715072,4934482⟩,
  ⟨4714627,4934054⟩,
  ⟨4714182,4933627⟩,
  ⟨4713738,4933201⟩,
  ⟨4713294,4932775⟩,
  ⟨4712850,4932349⟩,
  ⟨4712407,4931924⟩,
  ⟨4711964,4931499⟩,
  ⟨4711522,4931075⟩,
  ⟨4711080,4930651⟩,
  ⟨4710639,4930227⟩,
  ⟨4710198,4929804⟩,
  ⟨4709758,4929382⟩,
  ⟨4709318,4928959⟩,
  ⟨4708878,4928537⟩
]

theorem screenA353500Block00896_00928 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00896 screenA353500Boundary00928 screenA353500Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 896 screenA353500Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00928_00960 : List CellEndpoint := [
  ⟨4708439,4928116⟩,
  ⟨4708000,4927695⟩,
  ⟨4707562,4927275⟩,
  ⟨4707124,4926854⟩,
  ⟨4706687,4926435⟩,
  ⟨4706250,4926015⟩,
  ⟨4705813,4925597⟩,
  ⟨4705377,4925178⟩,
  ⟨4704942,4924760⟩,
  ⟨4704506,4924342⟩,
  ⟨4704072,4923925⟩,
  ⟨4703637,4923508⟩,
  ⟨4703203,4923092⟩,
  ⟨4702770,4922676⟩,
  ⟨4702336,4922260⟩,
  ⟨4701904,4921845⟩,
  ⟨4701471,4921430⟩,
  ⟨4701040,4921016⟩,
  ⟨4700608,4920602⟩,
  ⟨4700177,4920189⟩,
  ⟨4699747,4919775⟩,
  ⟨4699316,4919363⟩,
  ⟨4698887,4918950⟩,
  ⟨4698457,4918538⟩,
  ⟨4698028,4918127⟩,
  ⟨4697600,4917716⟩,
  ⟨4697172,4917305⟩,
  ⟨4696744,4916895⟩,
  ⟨4696317,4916485⟩,
  ⟨4695890,4916075⟩,
  ⟨4695463,4915666⟩,
  ⟨4695037,4915257⟩
]

theorem screenA353500Block00928_00960 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00928 screenA353500Boundary00960 screenA353500Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 928 screenA353500Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00960_00992 : List CellEndpoint := [
  ⟨4694612,4914849⟩,
  ⟨4694186,4914441⟩,
  ⟨4693761,4914033⟩,
  ⟨4693337,4913626⟩,
  ⟨4692913,4913219⟩,
  ⟨4692489,4912813⟩,
  ⟨4692066,4912407⟩,
  ⟨4691643,4912001⟩,
  ⟨4691221,4911596⟩,
  ⟨4690799,4911191⟩,
  ⟨4690377,4910787⟩,
  ⟨4689956,4910383⟩,
  ⟨4689535,4909979⟩,
  ⟨4689115,4909576⟩,
  ⟨4688695,4909173⟩,
  ⟨4688275,4908770⟩,
  ⟨4687856,4908368⟩,
  ⟨4687437,4907966⟩,
  ⟨4687019,4907565⟩,
  ⟨4686600,4907164⟩,
  ⟨4686183,4906763⟩,
  ⟨4685766,4906363⟩,
  ⟨4685349,4905963⟩,
  ⟨4684932,4905564⟩,
  ⟨4684516,4905165⟩,
  ⟨4684100,4904766⟩,
  ⟨4683685,4904367⟩,
  ⟨4683270,4903969⟩,
  ⟨4682855,4903572⟩,
  ⟨4682441,4903175⟩,
  ⟨4682028,4902778⟩,
  ⟨4681614,4902381⟩
]

theorem screenA353500Block00960_00992 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00960 screenA353500Boundary00992 screenA353500Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 960 screenA353500Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00992_01024 : List CellEndpoint := [
  ⟨4681201,4901985⟩,
  ⟨4680788,4901589⟩,
  ⟨4680376,4901194⟩,
  ⟨4679964,4900799⟩,
  ⟨4679553,4900404⟩,
  ⟨4679142,4900010⟩,
  ⟨4678731,4899616⟩,
  ⟨4678321,4899222⟩,
  ⟨4677911,4898829⟩,
  ⟨4677501,4898436⟩,
  ⟨4677092,4898044⟩,
  ⟨4676683,4897652⟩,
  ⟨4676274,4897260⟩,
  ⟨4675866,4896868⟩,
  ⟨4675458,4896477⟩,
  ⟨4675051,4896087⟩,
  ⟨4674644,4895696⟩,
  ⟨4674237,4895306⟩,
  ⟨4673831,4894917⟩,
  ⟨4673425,4894528⟩,
  ⟨4673020,4894139⟩,
  ⟨4672615,4893750⟩,
  ⟨4672210,4893362⟩,
  ⟨4671805,4892974⟩,
  ⟨4671401,4892587⟩,
  ⟨4670998,4892200⟩,
  ⟨4670594,4891813⟩,
  ⟨4670191,4891426⟩,
  ⟨4669789,4891040⟩,
  ⟨4669387,4890655⟩,
  ⟨4668985,4890269⟩,
  ⟨4668583,4889884⟩
]

theorem screenA353500Block00992_01024 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00992 screenA353500Boundary01024 screenA353500Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 280000 150 138 2050000 992 screenA353500Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA353500Rows00512_00576 : List CellEndpoint := screenA353500Rows00512_00544++screenA353500Rows00544_00576
theorem screenA353500Block00512_00576 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00512 screenA353500Boundary00576 screenA353500Rows00512_00576 :=
  screenA353500Block00512_00544.append screenA353500Block00544_00576

def screenA353500Rows00576_00640 : List CellEndpoint := screenA353500Rows00576_00608++screenA353500Rows00608_00640
theorem screenA353500Block00576_00640 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00576 screenA353500Boundary00640 screenA353500Rows00576_00640 :=
  screenA353500Block00576_00608.append screenA353500Block00608_00640

def screenA353500Rows00512_00640 : List CellEndpoint := screenA353500Rows00512_00576++screenA353500Rows00576_00640
theorem screenA353500Block00512_00640 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00512 screenA353500Boundary00640 screenA353500Rows00512_00640 :=
  screenA353500Block00512_00576.append screenA353500Block00576_00640

def screenA353500Rows00640_00704 : List CellEndpoint := screenA353500Rows00640_00672++screenA353500Rows00672_00704
theorem screenA353500Block00640_00704 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00640 screenA353500Boundary00704 screenA353500Rows00640_00704 :=
  screenA353500Block00640_00672.append screenA353500Block00672_00704

def screenA353500Rows00704_00768 : List CellEndpoint := screenA353500Rows00704_00736++screenA353500Rows00736_00768
theorem screenA353500Block00704_00768 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00704 screenA353500Boundary00768 screenA353500Rows00704_00768 :=
  screenA353500Block00704_00736.append screenA353500Block00736_00768

def screenA353500Rows00640_00768 : List CellEndpoint := screenA353500Rows00640_00704++screenA353500Rows00704_00768
theorem screenA353500Block00640_00768 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00640 screenA353500Boundary00768 screenA353500Rows00640_00768 :=
  screenA353500Block00640_00704.append screenA353500Block00704_00768

def screenA353500Rows00512_00768 : List CellEndpoint := screenA353500Rows00512_00640++screenA353500Rows00640_00768
theorem screenA353500Block00512_00768 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00512 screenA353500Boundary00768 screenA353500Rows00512_00768 :=
  screenA353500Block00512_00640.append screenA353500Block00640_00768

def screenA353500Rows00768_00832 : List CellEndpoint := screenA353500Rows00768_00800++screenA353500Rows00800_00832
theorem screenA353500Block00768_00832 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00768 screenA353500Boundary00832 screenA353500Rows00768_00832 :=
  screenA353500Block00768_00800.append screenA353500Block00800_00832

def screenA353500Rows00832_00896 : List CellEndpoint := screenA353500Rows00832_00864++screenA353500Rows00864_00896
theorem screenA353500Block00832_00896 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00832 screenA353500Boundary00896 screenA353500Rows00832_00896 :=
  screenA353500Block00832_00864.append screenA353500Block00864_00896

def screenA353500Rows00768_00896 : List CellEndpoint := screenA353500Rows00768_00832++screenA353500Rows00832_00896
theorem screenA353500Block00768_00896 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00768 screenA353500Boundary00896 screenA353500Rows00768_00896 :=
  screenA353500Block00768_00832.append screenA353500Block00832_00896

def screenA353500Rows00896_00960 : List CellEndpoint := screenA353500Rows00896_00928++screenA353500Rows00928_00960
theorem screenA353500Block00896_00960 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00896 screenA353500Boundary00960 screenA353500Rows00896_00960 :=
  screenA353500Block00896_00928.append screenA353500Block00928_00960

def screenA353500Rows00960_01024 : List CellEndpoint := screenA353500Rows00960_00992++screenA353500Rows00992_01024
theorem screenA353500Block00960_01024 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00960 screenA353500Boundary01024 screenA353500Rows00960_01024 :=
  screenA353500Block00960_00992.append screenA353500Block00992_01024

def screenA353500Rows00896_01024 : List CellEndpoint := screenA353500Rows00896_00960++screenA353500Rows00960_01024
theorem screenA353500Block00896_01024 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00896 screenA353500Boundary01024 screenA353500Rows00896_01024 :=
  screenA353500Block00896_00960.append screenA353500Block00960_01024

def screenA353500Rows00768_01024 : List CellEndpoint := screenA353500Rows00768_00896++screenA353500Rows00896_01024
theorem screenA353500Block00768_01024 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00768 screenA353500Boundary01024 screenA353500Rows00768_01024 :=
  screenA353500Block00768_00896.append screenA353500Block00896_01024

def screenA353500Rows00512_01024 : List CellEndpoint := screenA353500Rows00512_00768++screenA353500Rows00768_01024
theorem screenA353500Block00512_01024 : GridCertificateBlock screenA353500Parameters screenA353500Boundary00512 screenA353500Boundary01024 screenA353500Rows00512_01024 :=
  screenA353500Block00512_00768.append screenA353500Block00768_01024

end V8.RealModel.ScreenGrid
