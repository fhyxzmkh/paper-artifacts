import V8Math.ScreenA268900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA268900Rows00512_00544 : List CellEndpoint := [
  ⟨4888727,5101498⟩,
  ⟨4887960,5100760⟩,
  ⟨4887195,5100022⟩,
  ⟨4886431,5099287⟩,
  ⟨4885668,5098552⟩,
  ⟨4884906,5097819⟩,
  ⟨4884146,5097087⟩,
  ⟨4883388,5096357⟩,
  ⟨4882630,5095627⟩,
  ⟨4881874,5094899⟩,
  ⟨4881120,5094173⟩,
  ⟨4880366,5093448⟩,
  ⟨4879614,5092724⟩,
  ⟨4878863,5092001⟩,
  ⟨4878114,5091279⟩,
  ⟨4877366,5090559⟩,
  ⟨4876619,5089840⟩,
  ⟨4875874,5089122⟩,
  ⟨4875130,5088406⟩,
  ⟨4874387,5087691⟩,
  ⟨4873645,5086977⟩,
  ⟨4872905,5086264⟩,
  ⟨4872166,5085553⟩,
  ⟨4871428,5084843⟩,
  ⟨4870692,5084134⟩,
  ⟨4869956,5083426⟩,
  ⟨4869223,5082720⟩,
  ⟨4868490,5082014⟩,
  ⟨4867758,5081310⟩,
  ⟨4867028,5080608⟩,
  ⟨4866299,5079906⟩,
  ⟨4865572,5079206⟩
]

theorem screenA268900Block00512_00544 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00512 screenA268900Boundary00544 screenA268900Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 512 screenA268900Rows00512_00544 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00544_00576 : List CellEndpoint := [
  ⟨4864845,5078506⟩,
  ⟨4864120,5077808⟩,
  ⟨4863396,5077112⟩,
  ⟨4862673,5076416⟩,
  ⟨4861952,5075721⟩,
  ⟨4861231,5075028⟩,
  ⟨4860512,5074336⟩,
  ⟨4859794,5073645⟩,
  ⟨4859078,5072955⟩,
  ⟨4858362,5072267⟩,
  ⟨4857648,5071579⟩,
  ⟨4856935,5070893⟩,
  ⟨4856223,5070208⟩,
  ⟨4855512,5069524⟩,
  ⟨4854802,5068841⟩,
  ⟨4854094,5068159⟩,
  ⟨4853387,5067478⟩,
  ⟨4852680,5066799⟩,
  ⟨4851976,5066121⟩,
  ⟨4851272,5065443⟩,
  ⟨4850569,5064767⟩,
  ⟨4849868,5064092⟩,
  ⟨4849167,5063418⟩,
  ⟨4848468,5062746⟩,
  ⟨4847770,5062074⟩,
  ⟨4847073,5061403⟩,
  ⟨4846377,5060734⟩,
  ⟨4845683,5060066⟩,
  ⟨4844989,5059398⟩,
  ⟨4844297,5058732⟩,
  ⟨4843605,5058067⟩,
  ⟨4842915,5057403⟩
]

theorem screenA268900Block00544_00576 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00544 screenA268900Boundary00576 screenA268900Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 544 screenA268900Rows00544_00576 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00576_00608 : List CellEndpoint := [
  ⟨4842226,5056740⟩,
  ⟨4841538,5056078⟩,
  ⟨4840851,5055417⟩,
  ⟨4840165,5054757⟩,
  ⟨4839481,5054098⟩,
  ⟨4838797,5053441⟩,
  ⟨4838114,5052784⟩,
  ⟨4837433,5052129⟩,
  ⟨4836753,5051474⟩,
  ⟨4836073,5050821⟩,
  ⟨4835395,5050168⟩,
  ⟨4834718,5049517⟩,
  ⟨4834042,5048866⟩,
  ⟨4833367,5048217⟩,
  ⟨4832693,5047568⟩,
  ⟨4832020,5046921⟩,
  ⟨4831348,5046275⟩,
  ⟨4830677,5045630⟩,
  ⟨4830007,5044985⟩,
  ⟨4829338,5044342⟩,
  ⟨4828671,5043700⟩,
  ⟨4828004,5043058⟩,
  ⟨4827338,5042418⟩,
  ⟨4826674,5041779⟩,
  ⟨4826010,5041141⟩,
  ⟨4825347,5040503⟩,
  ⟨4824686,5039867⟩,
  ⟨4824025,5039232⟩,
  ⟨4823366,5038597⟩,
  ⟨4822707,5037964⟩,
  ⟨4822049,5037331⟩,
  ⟨4821393,5036700⟩
]

theorem screenA268900Block00576_00608 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00576 screenA268900Boundary00608 screenA268900Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 576 screenA268900Rows00576_00608 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00608_00640 : List CellEndpoint := [
  ⟨4820737,5036070⟩,
  ⟨4820083,5035440⟩,
  ⟨4819429,5034811⟩,
  ⟨4818776,5034184⟩,
  ⟨4818125,5033557⟩,
  ⟨4817474,5032931⟩,
  ⟨4816825,5032307⟩,
  ⟨4816176,5031683⟩,
  ⟨4815528,5031060⟩,
  ⟨4814881,5030438⟩,
  ⟨4814236,5029817⟩,
  ⟨4813591,5029197⟩,
  ⟨4812947,5028578⟩,
  ⟨4812304,5027960⟩,
  ⟨4811662,5027342⟩,
  ⟨4811021,5026726⟩,
  ⟨4810381,5026111⟩,
  ⟨4809742,5025496⟩,
  ⟨4809104,5024883⟩,
  ⟨4808467,5024270⟩,
  ⟨4807830,5023658⟩,
  ⟨4807195,5023047⟩,
  ⟨4806560,5022437⟩,
  ⟨4805927,5021828⟩,
  ⟨4805294,5021220⟩,
  ⟨4804663,5020613⟩,
  ⟨4804032,5020006⟩,
  ⟨4803402,5019401⟩,
  ⟨4802773,5018796⟩,
  ⟨4802145,5018192⟩,
  ⟨4801518,5017589⟩,
  ⟨4800892,5016987⟩
]

theorem screenA268900Block00608_00640 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00608 screenA268900Boundary00640 screenA268900Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 608 screenA268900Rows00608_00640 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00640_00672 : List CellEndpoint := [
  ⟨4800267,5016386⟩,
  ⟨4799642,5015786⟩,
  ⟨4799019,5015187⟩,
  ⟨4798396,5014588⟩,
  ⟨4797775,5013990⟩,
  ⟨4797154,5013394⟩,
  ⟨4796534,5012798⟩,
  ⟨4795915,5012203⟩,
  ⟨4795297,5011608⟩,
  ⟨4794679,5011015⟩,
  ⟨4794063,5010423⟩,
  ⟨4793447,5009831⟩,
  ⟨4792833,5009240⟩,
  ⟨4792219,5008650⟩,
  ⟨4791606,5008061⟩,
  ⟨4790994,5007473⟩,
  ⟨4790383,5006885⟩,
  ⟨4789772,5006298⟩,
  ⟨4789163,5005713⟩,
  ⟨4788554,5005128⟩,
  ⟨4787946,5004543⟩,
  ⟨4787339,5003960⟩,
  ⟨4786733,5003377⟩,
  ⟨4786128,5002796⟩,
  ⟨4785524,5002215⟩,
  ⟨4784920,5001635⟩,
  ⟨4784317,5001055⟩,
  ⟨4783715,5000477⟩,
  ⟨4783114,4999899⟩,
  ⟨4782514,4999322⟩,
  ⟨4781915,4998746⟩,
  ⟨4781316,4998171⟩
]

theorem screenA268900Block00640_00672 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00640 screenA268900Boundary00672 screenA268900Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 640 screenA268900Rows00640_00672 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00672_00704 : List CellEndpoint := [
  ⟨4780718,4997597⟩,
  ⟨4780121,4997023⟩,
  ⟨4779525,4996450⟩,
  ⟨4778930,4995878⟩,
  ⟨4778335,4995306⟩,
  ⟨4777741,4994736⟩,
  ⟨4777149,4994166⟩,
  ⟨4776556,4993597⟩,
  ⟨4775965,4993029⟩,
  ⟨4775375,4992462⟩,
  ⟨4774785,4991895⟩,
  ⟨4774196,4991329⟩,
  ⟨4773608,4990764⟩,
  ⟨4773021,4990199⟩,
  ⟨4772434,4989636⟩,
  ⟨4771848,4989073⟩,
  ⟨4771263,4988511⟩,
  ⟨4770679,4987950⟩,
  ⟨4770096,4987389⟩,
  ⟨4769513,4986829⟩,
  ⟨4768931,4986270⟩,
  ⟨4768350,4985712⟩,
  ⟨4767770,4985154⟩,
  ⟨4767190,4984598⟩,
  ⟨4766611,4984042⟩,
  ⟨4766033,4983486⟩,
  ⟨4765456,4982932⟩,
  ⟨4764880,4982378⟩,
  ⟨4764304,4981825⟩,
  ⟨4763729,4981272⟩,
  ⟨4763155,4980721⟩,
  ⟨4762581,4980170⟩
]

theorem screenA268900Block00672_00704 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00672 screenA268900Boundary00704 screenA268900Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 672 screenA268900Rows00672_00704 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00704_00736 : List CellEndpoint := [
  ⟨4762009,4979619⟩,
  ⟨4761437,4979070⟩,
  ⟨4760865,4978521⟩,
  ⟨4760295,4977973⟩,
  ⟨4759725,4977426⟩,
  ⟨4759156,4976879⟩,
  ⟨4758588,4976333⟩,
  ⟨4758020,4975788⟩,
  ⟨4757454,4975244⟩,
  ⟨4756888,4974700⟩,
  ⟨4756322,4974157⟩,
  ⟨4755758,4973615⟩,
  ⟨4755194,4973073⟩,
  ⟨4754631,4972532⟩,
  ⟨4754068,4971992⟩,
  ⟨4753507,4971452⟩,
  ⟨4752946,4970913⟩,
  ⟨4752385,4970375⟩,
  ⟨4751826,4969838⟩,
  ⟨4751267,4969301⟩,
  ⟨4750709,4968765⟩,
  ⟨4750151,4968230⟩,
  ⟨4749595,4967695⟩,
  ⟨4749039,4967161⟩,
  ⟨4748483,4966627⟩,
  ⟨4747929,4966095⟩,
  ⟨4747375,4965563⟩,
  ⟨4746822,4965031⟩,
  ⟨4746269,4964501⟩,
  ⟨4745717,4963971⟩,
  ⟨4745166,4963442⟩,
  ⟨4744616,4962913⟩
]

theorem screenA268900Block00704_00736 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00704 screenA268900Boundary00736 screenA268900Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 704 screenA268900Rows00704_00736 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00736_00768 : List CellEndpoint := [
  ⟨4744066,4962385⟩,
  ⟨4743517,4961858⟩,
  ⟨4742968,4961331⟩,
  ⟨4742421,4960805⟩,
  ⟨4741874,4960280⟩,
  ⟨4741327,4959755⟩,
  ⟨4740782,4959231⟩,
  ⟨4740237,4958708⟩,
  ⟨4739692,4958185⟩,
  ⟨4739149,4957663⟩,
  ⟨4738606,4957142⟩,
  ⟨4738063,4956621⟩,
  ⟨4737522,4956101⟩,
  ⟨4736981,4955581⟩,
  ⟨4736441,4955062⟩,
  ⟨4735901,4954544⟩,
  ⟨4735362,4954027⟩,
  ⟨4734824,4953510⟩,
  ⟨4734286,4952993⟩,
  ⟨4733749,4952478⟩,
  ⟨4733213,4951963⟩,
  ⟨4732677,4951448⟩,
  ⟨4732142,4950935⟩,
  ⟨4731607,4950422⟩,
  ⟨4731074,4949909⟩,
  ⟨4730541,4949397⟩,
  ⟨4730008,4948886⟩,
  ⟨4729476,4948375⟩,
  ⟨4728945,4947865⟩,
  ⟨4728415,4947356⟩,
  ⟨4727885,4946847⟩,
  ⟨4727355,4946339⟩
]

theorem screenA268900Block00736_00768 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00736 screenA268900Boundary00768 screenA268900Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain150 210000 150 138 2000000 736 screenA268900Rows00736_00768 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA268900Rows00512_00576 : List CellEndpoint := screenA268900Rows00512_00544++screenA268900Rows00544_00576
theorem screenA268900Block00512_00576 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00512 screenA268900Boundary00576 screenA268900Rows00512_00576 :=
  screenA268900Block00512_00544.append screenA268900Block00544_00576

def screenA268900Rows00576_00640 : List CellEndpoint := screenA268900Rows00576_00608++screenA268900Rows00608_00640
theorem screenA268900Block00576_00640 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00576 screenA268900Boundary00640 screenA268900Rows00576_00640 :=
  screenA268900Block00576_00608.append screenA268900Block00608_00640

def screenA268900Rows00512_00640 : List CellEndpoint := screenA268900Rows00512_00576++screenA268900Rows00576_00640
theorem screenA268900Block00512_00640 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00512 screenA268900Boundary00640 screenA268900Rows00512_00640 :=
  screenA268900Block00512_00576.append screenA268900Block00576_00640

def screenA268900Rows00640_00704 : List CellEndpoint := screenA268900Rows00640_00672++screenA268900Rows00672_00704
theorem screenA268900Block00640_00704 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00640 screenA268900Boundary00704 screenA268900Rows00640_00704 :=
  screenA268900Block00640_00672.append screenA268900Block00672_00704

def screenA268900Rows00704_00768 : List CellEndpoint := screenA268900Rows00704_00736++screenA268900Rows00736_00768
theorem screenA268900Block00704_00768 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00704 screenA268900Boundary00768 screenA268900Rows00704_00768 :=
  screenA268900Block00704_00736.append screenA268900Block00736_00768

def screenA268900Rows00640_00768 : List CellEndpoint := screenA268900Rows00640_00704++screenA268900Rows00704_00768
theorem screenA268900Block00640_00768 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00640 screenA268900Boundary00768 screenA268900Rows00640_00768 :=
  screenA268900Block00640_00704.append screenA268900Block00704_00768

def screenA268900Rows00512_00768 : List CellEndpoint := screenA268900Rows00512_00640++screenA268900Rows00640_00768
theorem screenA268900Block00512_00768 : GridCertificateBlock screenA268900Parameters screenA268900Boundary00512 screenA268900Boundary00768 screenA268900Rows00512_00768 :=
  screenA268900Block00512_00640.append screenA268900Block00640_00768

end V8.RealModel.ScreenGrid
