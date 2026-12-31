import V8Math.ScreenA111900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA111900Rows00512_00544 : List CellEndpoint := [
  ⟨4702670,4922928⟩,
  ⟨4701875,4922164⟩,
  ⟨4701081,4921402⟩,
  ⟨4700289,4920642⟩,
  ⟨4699498,4919882⟩,
  ⟨4698709,4919124⟩,
  ⟨4697921,4918368⟩,
  ⟨4697134,4917613⟩,
  ⟨4696349,4916859⟩,
  ⟨4695565,4916106⟩,
  ⟨4694783,4915355⟩,
  ⟨4694002,4914605⟩,
  ⟨4693222,4913856⟩,
  ⟨4692444,4913109⟩,
  ⟨4691667,4912363⟩,
  ⟨4690891,4911618⟩,
  ⟨4690117,4910875⟩,
  ⟨4689344,4910133⟩,
  ⟨4688572,4909392⟩,
  ⟨4687802,4908653⟩,
  ⟨4687033,4907915⟩,
  ⟨4686266,4907178⟩,
  ⟨4685499,4906442⟩,
  ⟨4684734,4905708⟩,
  ⟨4683971,4904975⟩,
  ⟨4683208,4904243⟩,
  ⟨4682447,4903513⟩,
  ⟨4681688,4902783⟩,
  ⟨4680929,4902055⟩,
  ⟨4680172,4901329⟩,
  ⟨4679416,4900603⟩,
  ⟨4678662,4899879⟩
]

theorem screenA111900Block00512_00544 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00512 screenA111900Boundary00544 screenA111900Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 512 screenA111900Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00544_00576 : List CellEndpoint := [
  ⟨4677908,4899156⟩,
  ⟨4677156,4898434⟩,
  ⟨4676405,4897713⟩,
  ⟨4675656,4896994⟩,
  ⟨4674908,4896276⟩,
  ⟨4674161,4895559⟩,
  ⟨4673415,4894843⟩,
  ⟨4672670,4894129⟩,
  ⟨4671927,4893415⟩,
  ⟨4671185,4892703⟩,
  ⟨4670444,4891992⟩,
  ⟨4669705,4891283⟩,
  ⟨4668966,4890574⟩,
  ⟨4668229,4889867⟩,
  ⟨4667493,4889160⟩,
  ⟨4666758,4888455⟩,
  ⟨4666025,4887751⟩,
  ⟨4665293,4887049⟩,
  ⟨4664561,4886347⟩,
  ⟨4663831,4885647⟩,
  ⟨4663103,4884947⟩,
  ⟨4662375,4884249⟩,
  ⟨4661649,4883552⟩,
  ⟨4660923,4882856⟩,
  ⟨4660199,4882162⟩,
  ⟨4659477,4881468⟩,
  ⟨4658755,4880776⟩,
  ⟨4658034,4880084⟩,
  ⟨4657315,4879394⟩,
  ⟨4656597,4878705⟩,
  ⟨4655879,4878017⟩,
  ⟨4655164,4877330⟩
]

theorem screenA111900Block00544_00576 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00544 screenA111900Boundary00576 screenA111900Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 544 screenA111900Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00576_00608 : List CellEndpoint := [
  ⟨4654449,4876644⟩,
  ⟨4653735,4875960⟩,
  ⟨4653022,4875276⟩,
  ⟨4652311,4874594⟩,
  ⟨4651601,4873912⟩,
  ⟨4650892,4873232⟩,
  ⟨4650184,4872553⟩,
  ⟨4649477,4871874⟩,
  ⟨4648771,4871197⟩,
  ⟨4648066,4870521⟩,
  ⟨4647362,4869846⟩,
  ⟨4646660,4869173⟩,
  ⟨4645958,4868500⟩,
  ⟨4645258,4867828⟩,
  ⟨4644559,4867157⟩,
  ⟨4643861,4866488⟩,
  ⟨4643164,4865819⟩,
  ⟨4642468,4865151⟩,
  ⟨4641773,4864485⟩,
  ⟨4641079,4863819⟩,
  ⟨4640386,4863155⟩,
  ⟨4639694,4862492⟩,
  ⟨4639004,4861829⟩,
  ⟨4638314,4861168⟩,
  ⟨4637626,4860507⟩,
  ⟨4636938,4859848⟩,
  ⟨4636252,4859190⟩,
  ⟨4635566,4858532⟩,
  ⟨4634882,4857876⟩,
  ⟨4634199,4857221⟩,
  ⟨4633516,4856567⟩,
  ⟨4632835,4855913⟩
]

theorem screenA111900Block00576_00608 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00576 screenA111900Boundary00608 screenA111900Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 576 screenA111900Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00608_00640 : List CellEndpoint := [
  ⟨4632155,4855261⟩,
  ⟨4631476,4854610⟩,
  ⟨4630797,4853959⟩,
  ⟨4630120,4853310⟩,
  ⟨4629444,4852662⟩,
  ⟨4628769,4852014⟩,
  ⟨4628095,4851368⟩,
  ⟨4627422,4850722⟩,
  ⟨4626749,4850078⟩,
  ⟨4626078,4849434⟩,
  ⟨4625408,4848792⟩,
  ⟨4624739,4848150⟩,
  ⟨4624071,4847510⟩,
  ⟨4623404,4846870⟩,
  ⟨4622737,4846231⟩,
  ⟨4622072,4845593⟩,
  ⟨4621408,4844957⟩,
  ⟨4620745,4844321⟩,
  ⟨4620082,4843686⟩,
  ⟨4619421,4843052⟩,
  ⟨4618761,4842419⟩,
  ⟨4618101,4841786⟩,
  ⟨4617443,4841155⟩,
  ⟨4616785,4840525⟩,
  ⟨4616129,4839896⟩,
  ⟨4615473,4839267⟩,
  ⟨4614819,4838640⟩,
  ⟨4614165,4838013⟩,
  ⟨4613512,4837387⟩,
  ⟨4612861,4836762⟩,
  ⟨4612210,4836139⟩,
  ⟨4611560,4835516⟩
]

theorem screenA111900Block00608_00640 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00608 screenA111900Boundary00640 screenA111900Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 608 screenA111900Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00640_00672 : List CellEndpoint := [
  ⟨4610911,4834893⟩,
  ⟨4610263,4834272⟩,
  ⟨4609615,4833652⟩,
  ⟨4608969,4833032⟩,
  ⟨4608324,4832414⟩,
  ⟨4607680,4831796⟩,
  ⟨4607036,4831180⟩,
  ⟨4606394,4830564⟩,
  ⟨4605752,4829949⟩,
  ⟨4605111,4829335⟩,
  ⟨4604471,4828721⟩,
  ⟨4603832,4828109⟩,
  ⟨4603194,4827497⟩,
  ⟨4602557,4826887⟩,
  ⟨4601921,4826277⟩,
  ⟨4601285,4825668⟩,
  ⟨4600651,4825060⟩,
  ⟨4600017,4824453⟩,
  ⟨4599385,4823846⟩,
  ⟨4598753,4823241⟩,
  ⟨4598122,4822636⟩,
  ⟨4597492,4822032⟩,
  ⟨4596863,4821430⟩,
  ⟨4596234,4820827⟩,
  ⟨4595607,4820226⟩,
  ⟨4594980,4819626⟩,
  ⟨4594354,4819026⟩,
  ⟨4593729,4818427⟩,
  ⟨4593105,4817829⟩,
  ⟨4592482,4817232⟩,
  ⟨4591860,4816636⟩,
  ⟨4591238,4816040⟩
]

theorem screenA111900Block00640_00672 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00640 screenA111900Boundary00672 screenA111900Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 640 screenA111900Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00672_00704 : List CellEndpoint := [
  ⟨4590618,4815446⟩,
  ⟨4589998,4814852⟩,
  ⟨4589379,4814259⟩,
  ⟨4588761,4813667⟩,
  ⟨4588144,4813075⟩,
  ⟨4587527,4812484⟩,
  ⟨4586911,4811895⟩,
  ⟨4586297,4811306⟩,
  ⟨4585683,4810717⟩,
  ⟨4585070,4810130⟩,
  ⟨4584457,4809543⟩,
  ⟨4583846,4808958⟩,
  ⟨4583235,4808373⟩,
  ⟨4582625,4807788⟩,
  ⟨4582016,4807205⟩,
  ⟨4581408,4806622⟩,
  ⟨4580801,4806040⟩,
  ⟨4580194,4805459⟩,
  ⟨4579588,4804879⟩,
  ⟨4578983,4804299⟩,
  ⟨4578379,4803721⟩,
  ⟨4577776,4803142⟩,
  ⟨4577173,4802565⟩,
  ⟨4576571,4801989⟩,
  ⟨4575970,4801413⟩,
  ⟨4575370,4800838⟩,
  ⟨4574770,4800264⟩,
  ⟨4574172,4799690⟩,
  ⟨4573574,4799118⟩,
  ⟨4572977,4798546⟩,
  ⟨4572381,4797975⟩,
  ⟨4571785,4797404⟩
]

theorem screenA111900Block00672_00704 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00672 screenA111900Boundary00704 screenA111900Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 672 screenA111900Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00704_00736 : List CellEndpoint := [
  ⟨4571190,4796835⟩,
  ⟨4570596,4796266⟩,
  ⟨4570003,4795698⟩,
  ⟨4569410,4795130⟩,
  ⟨4568819,4794563⟩,
  ⟨4568228,4793997⟩,
  ⟨4567638,4793432⟩,
  ⟨4567048,4792868⟩,
  ⟨4566460,4792304⟩,
  ⟨4565872,4791741⟩,
  ⟨4565285,4791179⟩,
  ⟨4564698,4790617⟩,
  ⟨4564113,4790056⟩,
  ⟨4563528,4789496⟩,
  ⟨4562943,4788937⟩,
  ⟨4562360,4788378⟩,
  ⟨4561777,4787820⟩,
  ⟨4561195,4787263⟩,
  ⟨4560614,4786706⟩,
  ⟨4560034,4786150⟩,
  ⟨4559454,4785595⟩,
  ⟨4558875,4785041⟩,
  ⟨4558297,4784487⟩,
  ⟨4557719,4783934⟩,
  ⟨4557142,4783382⟩,
  ⟨4556566,4782830⟩,
  ⟨4555991,4782279⟩,
  ⟨4555416,4781729⟩,
  ⟨4554842,4781179⟩,
  ⟨4554269,4780631⟩,
  ⟨4553697,4780082⟩,
  ⟨4553125,4779535⟩
]

theorem screenA111900Block00704_00736 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00704 screenA111900Boundary00736 screenA111900Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 704 screenA111900Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00736_00768 : List CellEndpoint := [
  ⟨4552554,4778988⟩,
  ⟨4551983,4778442⟩,
  ⟨4551414,4777897⟩,
  ⟨4550845,4777352⟩,
  ⟨4550277,4776808⟩,
  ⟨4549709,4776265⟩,
  ⟨4549142,4775722⟩,
  ⟨4548576,4775180⟩,
  ⟨4548011,4774639⟩,
  ⟨4547446,4774098⟩,
  ⟨4546882,4773558⟩,
  ⟨4546318,4773019⟩,
  ⟨4545756,4772480⟩,
  ⟨4545194,4771942⟩,
  ⟨4544632,4771405⟩,
  ⟨4544072,4770868⟩,
  ⟨4543512,4770332⟩,
  ⟨4542952,4769796⟩,
  ⟨4542394,4769262⟩,
  ⟨4541836,4768728⟩,
  ⟨4541279,4768194⟩,
  ⟨4540722,4767661⟩,
  ⟨4540166,4767129⟩,
  ⟨4539611,4766598⟩,
  ⟨4539056,4766067⟩,
  ⟨4538502,4765537⟩,
  ⟨4537949,4765007⟩,
  ⟨4537397,4764478⟩,
  ⟨4536845,4763950⟩,
  ⟨4536293,4763423⟩,
  ⟨4535743,4762896⟩,
  ⟨4535193,4762369⟩
]

theorem screenA111900Block00736_00768 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00736 screenA111900Boundary00768 screenA111900Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 736 screenA111900Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00768_00800 : List CellEndpoint := [
  ⟨4534644,4761843⟩,
  ⟨4534095,4761318⟩,
  ⟨4533547,4760794⟩,
  ⟨4533000,4760270⟩,
  ⟨4532453,4759747⟩,
  ⟨4531907,4759224⟩,
  ⟨4531362,4758702⟩,
  ⟨4530817,4758181⟩,
  ⟨4530273,4757660⟩,
  ⟨4529729,4757140⟩,
  ⟨4529186,4756621⟩,
  ⟨4528644,4756102⟩,
  ⟨4528103,4755583⟩,
  ⟨4527562,4755066⟩,
  ⟨4527021,4754549⟩,
  ⟨4526482,4754032⟩,
  ⟨4525943,4753517⟩,
  ⟨4525404,4753001⟩,
  ⟨4524866,4752487⟩,
  ⟨4524329,4751973⟩,
  ⟨4523793,4751459⟩,
  ⟨4523257,4750946⟩,
  ⟨4522722,4750434⟩,
  ⟨4522187,4749923⟩,
  ⟨4521653,4749412⟩,
  ⟨4521119,4748901⟩,
  ⟨4520587,4748391⟩,
  ⟨4520054,4747882⟩,
  ⟨4519523,4747373⟩,
  ⟨4518992,4746865⟩,
  ⟨4518461,4746358⟩,
  ⟨4517932,4745851⟩
]

theorem screenA111900Block00768_00800 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00768 screenA111900Boundary00800 screenA111900Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 768 screenA111900Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00800_00832 : List CellEndpoint := [
  ⟨4517402,4745345⟩,
  ⟨4516874,4744839⟩,
  ⟨4516346,4744334⟩,
  ⟨4515818,4743829⟩,
  ⟨4515292,4743325⟩,
  ⟨4514765,4742822⟩,
  ⟨4514240,4742319⟩,
  ⟨4513715,4741817⟩,
  ⟨4513190,4741315⟩,
  ⟨4512667,4740814⟩,
  ⟨4512143,4740313⟩,
  ⟨4511621,4739813⟩,
  ⟨4511099,4739314⟩,
  ⟨4510577,4738815⟩,
  ⟨4510056,4738317⟩,
  ⟨4509536,4737819⟩,
  ⟨4509016,4737322⟩,
  ⟨4508497,4736825⟩,
  ⟨4507979,4736329⟩,
  ⟨4507461,4735834⟩,
  ⟨4506943,4735339⟩,
  ⟨4506427,4734845⟩,
  ⟨4505910,4734351⟩,
  ⟨4505395,4733858⟩,
  ⟨4504880,4733365⟩,
  ⟨4504365,4732873⟩,
  ⟨4503851,4732381⟩,
  ⟨4503338,4731890⟩,
  ⟨4502825,4731400⟩,
  ⟨4502313,4730910⟩,
  ⟨4501801,4730420⟩,
  ⟨4501290,4729931⟩
]

theorem screenA111900Block00800_00832 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00800 screenA111900Boundary00832 screenA111900Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 800 screenA111900Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00832_00864 : List CellEndpoint := [
  ⟨4500779,4729443⟩,
  ⟨4500269,4728955⟩,
  ⟨4499760,4728468⟩,
  ⟨4499251,4727981⟩,
  ⟨4498743,4727495⟩,
  ⟨4498235,4727009⟩,
  ⟨4497728,4726524⟩,
  ⟨4497221,4726040⟩,
  ⟨4496715,4725556⟩,
  ⟨4496209,4725072⟩,
  ⟨4495704,4724589⟩,
  ⟨4495200,4724107⟩,
  ⟨4494696,4723625⟩,
  ⟨4494192,4723143⟩,
  ⟨4493689,4722662⟩,
  ⟨4493187,4722182⟩,
  ⟨4492685,4721702⟩,
  ⟨4492184,4721223⟩,
  ⟨4491683,4720744⟩,
  ⟨4491183,4720266⟩,
  ⟨4490684,4719788⟩,
  ⟨4490185,4719311⟩,
  ⟨4489686,4718834⟩,
  ⟨4489188,4718358⟩,
  ⟨4488690,4717882⟩,
  ⟨4488194,4717407⟩,
  ⟨4487697,4716932⟩,
  ⟨4487201,4716458⟩,
  ⟨4486706,4715984⟩,
  ⟨4486211,4715511⟩,
  ⟨4485717,4715038⟩,
  ⟨4485223,4714566⟩
]

theorem screenA111900Block00832_00864 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00832 screenA111900Boundary00864 screenA111900Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 832 screenA111900Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00864_00896 : List CellEndpoint := [
  ⟨4484729,4714094⟩,
  ⟨4484237,4713623⟩,
  ⟨4483744,4713153⟩,
  ⟨4483253,4712682⟩,
  ⟨4482762,4712213⟩,
  ⟨4482271,4711744⟩,
  ⟨4481781,4711275⟩,
  ⟨4481291,4710807⟩,
  ⟨4480802,4710339⟩,
  ⟨4480313,4709872⟩,
  ⟨4479825,4709405⟩,
  ⟨4479337,4708939⟩,
  ⟨4478850,4708473⟩,
  ⟨4478364,4708008⟩,
  ⟨4477878,4707543⟩,
  ⟨4477392,4707079⟩,
  ⟨4476907,4706615⟩,
  ⟨4476422,4706152⟩,
  ⟨4475938,4705689⟩,
  ⟨4475454,4705227⟩,
  ⟨4474971,4704765⟩,
  ⟨4474489,4704304⟩,
  ⟨4474007,4703843⟩,
  ⟨4473525,4703383⟩,
  ⟨4473044,4702923⟩,
  ⟨4472563,4702463⟩,
  ⟨4472083,4702004⟩,
  ⟨4471604,4701546⟩,
  ⟨4471124,4701088⟩,
  ⟨4470646,4700630⟩,
  ⟨4470168,4700173⟩,
  ⟨4469690,4699717⟩
]

theorem screenA111900Block00864_00896 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00864 screenA111900Boundary00896 screenA111900Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 864 screenA111900Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00896_00928 : List CellEndpoint := [
  ⟨4469213,4699260⟩,
  ⟨4468736,4698805⟩,
  ⟨4468260,4698350⟩,
  ⟨4467784,4697895⟩,
  ⟨4467309,4697441⟩,
  ⟨4466834,4696987⟩,
  ⟨4466360,4696533⟩,
  ⟨4465886,4696080⟩,
  ⟨4465412,4695628⟩,
  ⟨4464940,4695176⟩,
  ⟨4464467,4694725⟩,
  ⟨4463995,4694274⟩,
  ⟨4463524,4693823⟩,
  ⟨4463053,4693373⟩,
  ⟨4462582,4692923⟩,
  ⟨4462112,4692474⟩,
  ⟨4461643,4692025⟩,
  ⟨4461174,4691577⟩,
  ⟨4460705,4691129⟩,
  ⟨4460237,4690682⟩,
  ⟨4459769,4690235⟩,
  ⟨4459302,4689788⟩,
  ⟨4458835,4689342⟩,
  ⟨4458369,4688896⟩,
  ⟨4457903,4688451⟩,
  ⟨4457438,4688007⟩,
  ⟨4456973,4687562⟩,
  ⟨4456508,4687118⟩,
  ⟨4456044,4686675⟩,
  ⟨4455581,4686232⟩,
  ⟨4455118,4685789⟩,
  ⟨4454655,4685347⟩
]

theorem screenA111900Block00896_00928 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00896 screenA111900Boundary00928 screenA111900Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 896 screenA111900Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00928_00960 : List CellEndpoint := [
  ⟨4454193,4684906⟩,
  ⟨4453731,4684465⟩,
  ⟨4453270,4684024⟩,
  ⟨4452809,4683583⟩,
  ⟨4452349,4683144⟩,
  ⟨4451889,4682704⟩,
  ⟨4451429,4682265⟩,
  ⟨4450970,4681826⟩,
  ⟨4450512,4681388⟩,
  ⟨4450053,4680951⟩,
  ⟨4449596,4680513⟩,
  ⟨4449138,4680076⟩,
  ⟨4448682,4679640⟩,
  ⟨4448225,4679204⟩,
  ⟨4447769,4678768⟩,
  ⟨4447314,4678333⟩,
  ⟨4446859,4677898⟩,
  ⟨4446404,4677464⟩,
  ⟨4445950,4677030⟩,
  ⟨4445496,4676597⟩,
  ⟨4445043,4676163⟩,
  ⟨4444590,4675731⟩,
  ⟨4444138,4675299⟩,
  ⟨4443686,4674867⟩,
  ⟨4443234,4674435⟩,
  ⟨4442783,4674004⟩,
  ⟨4442332,4673574⟩,
  ⟨4441882,4673144⟩,
  ⟨4441432,4672714⟩,
  ⟨4440983,4672285⟩,
  ⟨4440534,4671856⟩,
  ⟨4440085,4671427⟩
]

theorem screenA111900Block00928_00960 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00928 screenA111900Boundary00960 screenA111900Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 928 screenA111900Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00960_00992 : List CellEndpoint := [
  ⟨4439637,4670999⟩,
  ⟨4439190,4670571⟩,
  ⟨4438742,4670144⟩,
  ⟨4438295,4669717⟩,
  ⟨4437849,4669291⟩,
  ⟨4437403,4668865⟩,
  ⟨4436957,4668439⟩,
  ⟨4436512,4668014⟩,
  ⟨4436067,4667589⟩,
  ⟨4435623,4667165⟩,
  ⟨4435179,4666741⟩,
  ⟨4434736,4666317⟩,
  ⟨4434293,4665894⟩,
  ⟨4433850,4665471⟩,
  ⟨4433408,4665048⟩,
  ⟨4432966,4664626⟩,
  ⟨4432524,4664205⟩,
  ⟨4432083,4663783⟩,
  ⟨4431643,4663363⟩,
  ⟨4431203,4662942⟩,
  ⟨4430763,4662522⟩,
  ⟨4430323,4662102⟩,
  ⟨4429884,4661683⟩,
  ⟨4429446,4661264⟩,
  ⟨4429008,4660846⟩,
  ⟨4428570,4660428⟩,
  ⟨4428133,4660010⟩,
  ⟨4427696,4659593⟩,
  ⟨4427259,4659176⟩,
  ⟨4426823,4658759⟩,
  ⟨4426387,4658343⟩,
  ⟨4425952,4657927⟩
]

theorem screenA111900Block00960_00992 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00960 screenA111900Boundary00992 screenA111900Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 960 screenA111900Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00992_01024 : List CellEndpoint := [
  ⟨4425517,4657512⟩,
  ⟨4425082,4657097⟩,
  ⟨4424648,4656682⟩,
  ⟨4424214,4656268⟩,
  ⟨4423781,4655854⟩,
  ⟨4423348,4655441⟩,
  ⟨4422915,4655028⟩,
  ⟨4422483,4654615⟩,
  ⟨4422051,4654203⟩,
  ⟨4421620,4653791⟩,
  ⟨4421189,4653379⟩,
  ⟨4420759,4652968⟩,
  ⟨4420328,4652557⟩,
  ⟨4419898,4652147⟩,
  ⟨4419469,4651737⟩,
  ⟨4419040,4651327⟩,
  ⟨4418611,4650918⟩,
  ⟨4418183,4650509⟩,
  ⟨4417755,4650100⟩,
  ⟨4417328,4649692⟩,
  ⟨4416901,4649284⟩,
  ⟨4416474,4648876⟩,
  ⟨4416047,4648469⟩,
  ⟨4415621,4648063⟩,
  ⟨4415196,4647656⟩,
  ⟨4414771,4647250⟩,
  ⟨4414346,4646845⟩,
  ⟨4413921,4646439⟩,
  ⟨4413497,4646034⟩,
  ⟨4413074,4645630⟩,
  ⟨4412650,4645226⟩,
  ⟨4412227,4644822⟩
]

theorem screenA111900Block00992_01024 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00992 screenA111900Boundary01024 screenA111900Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 83000 100 92 1800000 992 screenA111900Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA111900Rows00512_00576 : List CellEndpoint := screenA111900Rows00512_00544++screenA111900Rows00544_00576
theorem screenA111900Block00512_00576 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00512 screenA111900Boundary00576 screenA111900Rows00512_00576 :=
  screenA111900Block00512_00544.append screenA111900Block00544_00576

def screenA111900Rows00576_00640 : List CellEndpoint := screenA111900Rows00576_00608++screenA111900Rows00608_00640
theorem screenA111900Block00576_00640 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00576 screenA111900Boundary00640 screenA111900Rows00576_00640 :=
  screenA111900Block00576_00608.append screenA111900Block00608_00640

def screenA111900Rows00512_00640 : List CellEndpoint := screenA111900Rows00512_00576++screenA111900Rows00576_00640
theorem screenA111900Block00512_00640 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00512 screenA111900Boundary00640 screenA111900Rows00512_00640 :=
  screenA111900Block00512_00576.append screenA111900Block00576_00640

def screenA111900Rows00640_00704 : List CellEndpoint := screenA111900Rows00640_00672++screenA111900Rows00672_00704
theorem screenA111900Block00640_00704 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00640 screenA111900Boundary00704 screenA111900Rows00640_00704 :=
  screenA111900Block00640_00672.append screenA111900Block00672_00704

def screenA111900Rows00704_00768 : List CellEndpoint := screenA111900Rows00704_00736++screenA111900Rows00736_00768
theorem screenA111900Block00704_00768 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00704 screenA111900Boundary00768 screenA111900Rows00704_00768 :=
  screenA111900Block00704_00736.append screenA111900Block00736_00768

def screenA111900Rows00640_00768 : List CellEndpoint := screenA111900Rows00640_00704++screenA111900Rows00704_00768
theorem screenA111900Block00640_00768 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00640 screenA111900Boundary00768 screenA111900Rows00640_00768 :=
  screenA111900Block00640_00704.append screenA111900Block00704_00768

def screenA111900Rows00512_00768 : List CellEndpoint := screenA111900Rows00512_00640++screenA111900Rows00640_00768
theorem screenA111900Block00512_00768 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00512 screenA111900Boundary00768 screenA111900Rows00512_00768 :=
  screenA111900Block00512_00640.append screenA111900Block00640_00768

def screenA111900Rows00768_00832 : List CellEndpoint := screenA111900Rows00768_00800++screenA111900Rows00800_00832
theorem screenA111900Block00768_00832 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00768 screenA111900Boundary00832 screenA111900Rows00768_00832 :=
  screenA111900Block00768_00800.append screenA111900Block00800_00832

def screenA111900Rows00832_00896 : List CellEndpoint := screenA111900Rows00832_00864++screenA111900Rows00864_00896
theorem screenA111900Block00832_00896 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00832 screenA111900Boundary00896 screenA111900Rows00832_00896 :=
  screenA111900Block00832_00864.append screenA111900Block00864_00896

def screenA111900Rows00768_00896 : List CellEndpoint := screenA111900Rows00768_00832++screenA111900Rows00832_00896
theorem screenA111900Block00768_00896 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00768 screenA111900Boundary00896 screenA111900Rows00768_00896 :=
  screenA111900Block00768_00832.append screenA111900Block00832_00896

def screenA111900Rows00896_00960 : List CellEndpoint := screenA111900Rows00896_00928++screenA111900Rows00928_00960
theorem screenA111900Block00896_00960 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00896 screenA111900Boundary00960 screenA111900Rows00896_00960 :=
  screenA111900Block00896_00928.append screenA111900Block00928_00960

def screenA111900Rows00960_01024 : List CellEndpoint := screenA111900Rows00960_00992++screenA111900Rows00992_01024
theorem screenA111900Block00960_01024 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00960 screenA111900Boundary01024 screenA111900Rows00960_01024 :=
  screenA111900Block00960_00992.append screenA111900Block00992_01024

def screenA111900Rows00896_01024 : List CellEndpoint := screenA111900Rows00896_00960++screenA111900Rows00960_01024
theorem screenA111900Block00896_01024 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00896 screenA111900Boundary01024 screenA111900Rows00896_01024 :=
  screenA111900Block00896_00960.append screenA111900Block00960_01024

def screenA111900Rows00768_01024 : List CellEndpoint := screenA111900Rows00768_00896++screenA111900Rows00896_01024
theorem screenA111900Block00768_01024 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00768 screenA111900Boundary01024 screenA111900Rows00768_01024 :=
  screenA111900Block00768_00896.append screenA111900Block00896_01024

def screenA111900Rows00512_01024 : List CellEndpoint := screenA111900Rows00512_00768++screenA111900Rows00768_01024
theorem screenA111900Block00512_01024 : GridCertificateBlock screenA111900Parameters screenA111900Boundary00512 screenA111900Boundary01024 screenA111900Rows00512_01024 :=
  screenA111900Block00512_00768.append screenA111900Block00768_01024

end V8.RealModel.ScreenGrid
