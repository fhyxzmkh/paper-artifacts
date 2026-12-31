import V8Math.ScreenA433200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA433200Rows01024_01056 : List CellEndpoint := [
  ⟨4713832,4933246⟩,
  ⟨4713435,4932865⟩,
  ⟨4713038,4932484⟩,
  ⟨4712641,4932104⟩,
  ⟨4712245,4931724⟩,
  ⟨4711849,4931344⟩,
  ⟨4711454,4930964⟩,
  ⟨4711059,4930585⟩,
  ⟨4710664,4930207⟩,
  ⟨4710270,4929828⟩,
  ⟨4709876,4929450⟩,
  ⟨4709482,4929072⟩,
  ⟨4709089,4928695⟩,
  ⟨4708696,4928318⟩,
  ⟨4708303,4927941⟩,
  ⟨4707911,4927565⟩,
  ⟨4707519,4927189⟩,
  ⟨4707127,4926813⟩,
  ⟨4706736,4926438⟩,
  ⟨4706345,4926063⟩,
  ⟨4705955,4925688⟩,
  ⟨4705564,4925313⟩,
  ⟨4705175,4924939⟩,
  ⟨4704785,4924566⟩,
  ⟨4704396,4924192⟩,
  ⟨4704007,4923819⟩,
  ⟨4703618,4923446⟩,
  ⟨4703230,4923074⟩,
  ⟨4702842,4922702⟩,
  ⟨4702455,4922330⟩,
  ⟨4702068,4921959⟩,
  ⟨4701681,4921588⟩
]

theorem screenA433200Block01024_01056 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01024 screenA433200Boundary01056 screenA433200Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1024 screenA433200Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01056_01088 : List CellEndpoint := [
  ⟨4701295,4921217⟩,
  ⟨4700908,4920846⟩,
  ⟨4700523,4920476⟩,
  ⟨4700137,4920107⟩,
  ⟨4699752,4919737⟩,
  ⟨4699367,4919368⟩,
  ⟨4698983,4918999⟩,
  ⟨4698599,4918631⟩,
  ⟨4698215,4918262⟩,
  ⟨4697831,4917895⟩,
  ⟨4697448,4917527⟩,
  ⟨4697065,4917160⟩,
  ⟨4696683,4916793⟩,
  ⟨4696301,4916426⟩,
  ⟨4695919,4916060⟩,
  ⟨4695537,4915694⟩,
  ⟨4695156,4915328⟩,
  ⟨4694775,4914963⟩,
  ⟨4694395,4914598⟩,
  ⟨4694015,4914233⟩,
  ⟨4693635,4913869⟩,
  ⟨4693255,4913505⟩,
  ⟨4692876,4913141⟩,
  ⟨4692497,4912778⟩,
  ⟨4692119,4912415⟩,
  ⟨4691740,4912052⟩,
  ⟨4691362,4911689⟩,
  ⟨4690985,4911327⟩,
  ⟨4690608,4910965⟩,
  ⟨4690231,4910604⟩,
  ⟨4689854,4910242⟩,
  ⟨4689478,4909881⟩
]

theorem screenA433200Block01056_01088 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01056 screenA433200Boundary01088 screenA433200Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1056 screenA433200Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01088_01120 : List CellEndpoint := [
  ⟨4689102,4909521⟩,
  ⟨4688726,4909160⟩,
  ⟨4688351,4908800⟩,
  ⟨4687975,4908440⟩,
  ⟨4687601,4908081⟩,
  ⟨4687226,4907722⟩,
  ⟨4686852,4907363⟩,
  ⟨4686478,4907005⟩,
  ⟨4686105,4906646⟩,
  ⟨4685732,4906288⟩,
  ⟨4685359,4905931⟩,
  ⟨4684986,4905573⟩,
  ⟨4684614,4905216⟩,
  ⟨4684242,4904860⟩,
  ⟨4683871,4904503⟩,
  ⟨4683499,4904147⟩,
  ⟨4683128,4903791⟩,
  ⟨4682757,4903436⟩,
  ⟨4682387,4903081⟩,
  ⟨4682017,4902726⟩,
  ⟨4681647,4902371⟩,
  ⟨4681278,4902017⟩,
  ⟨4680909,4901663⟩,
  ⟨4680540,4901309⟩,
  ⟨4680171,4900956⟩,
  ⟨4679803,4900602⟩,
  ⟨4679435,4900250⟩,
  ⟨4679067,4899897⟩,
  ⟨4678700,4899545⟩,
  ⟨4678333,4899193⟩,
  ⟨4677966,4898841⟩,
  ⟨4677600,4898490⟩
]

theorem screenA433200Block01088_01120 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01088 screenA433200Boundary01120 screenA433200Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1088 screenA433200Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01120_01152 : List CellEndpoint := [
  ⟨4677234,4898139⟩,
  ⟨4676868,4897788⟩,
  ⟨4676502,4897437⟩,
  ⟨4676137,4897087⟩,
  ⟨4675772,4896737⟩,
  ⟨4675408,4896387⟩,
  ⟨4675043,4896038⟩,
  ⟨4674679,4895689⟩,
  ⟨4674315,4895340⟩,
  ⟨4673952,4894992⟩,
  ⟨4673589,4894643⟩,
  ⟨4673226,4894295⟩,
  ⟨4672863,4893948⟩,
  ⟨4672501,4893600⟩,
  ⟨4672139,4893253⟩,
  ⟨4671777,4892906⟩,
  ⟨4671416,4892560⟩,
  ⟨4671055,4892214⟩,
  ⟨4670694,4891868⟩,
  ⟨4670334,4891522⟩,
  ⟨4669973,4891177⟩,
  ⟨4669613,4890831⟩,
  ⟨4669254,4890487⟩,
  ⟨4668894,4890142⟩,
  ⟨4668535,4889798⟩,
  ⟨4668177,4889454⟩,
  ⟨4667818,4889110⟩,
  ⟨4667460,4888767⟩,
  ⟨4667102,4888423⟩,
  ⟨4666744,4888080⟩,
  ⟨4666387,4887738⟩,
  ⟨4666030,4887396⟩
]

theorem screenA433200Block01120_01152 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01120 screenA433200Boundary01152 screenA433200Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1120 screenA433200Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01152_01184 : List CellEndpoint := [
  ⟨4665673,4887053⟩,
  ⟨4665317,4886712⟩,
  ⟨4664960,4886370⟩,
  ⟨4664604,4886029⟩,
  ⟨4664249,4885688⟩,
  ⟨4663893,4885347⟩,
  ⟨4663538,4885007⟩,
  ⟨4663184,4884667⟩,
  ⟨4662829,4884327⟩,
  ⟨4662475,4883987⟩,
  ⟨4662121,4883648⟩,
  ⟨4661767,4883309⟩,
  ⟨4661414,4882970⟩,
  ⟨4661061,4882631⟩,
  ⟨4660708,4882293⟩,
  ⟨4660355,4881955⟩,
  ⟨4660003,4881617⟩,
  ⟨4659651,4881280⟩,
  ⟨4659299,4880943⟩,
  ⟨4658948,4880606⟩,
  ⟨4658597,4880269⟩,
  ⟨4658246,4879933⟩,
  ⟨4657895,4879597⟩,
  ⟨4657545,4879261⟩,
  ⟨4657195,4878925⟩,
  ⟨4656845,4878590⟩,
  ⟨4656495,4878255⟩,
  ⟨4656146,4877920⟩,
  ⟨4655797,4877585⟩,
  ⟨4655448,4877251⟩,
  ⟨4655100,4876917⟩,
  ⟨4654752,4876583⟩
]

theorem screenA433200Block01152_01184 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01152 screenA433200Boundary01184 screenA433200Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1152 screenA433200Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01184_01216 : List CellEndpoint := [
  ⟨4654404,4876250⟩,
  ⟨4654056,4875916⟩,
  ⟨4653709,4875583⟩,
  ⟨4653361,4875251⟩,
  ⟨4653015,4874918⟩,
  ⟨4652668,4874586⟩,
  ⟨4652322,4874254⟩,
  ⟨4651976,4873922⟩,
  ⟨4651630,4873591⟩,
  ⟨4651284,4873260⟩,
  ⟨4650939,4872929⟩,
  ⟨4650594,4872598⟩,
  ⟨4650249,4872268⟩,
  ⟨4649905,4871938⟩,
  ⟨4649561,4871608⟩,
  ⟨4649217,4871278⟩,
  ⟨4648873,4870949⟩,
  ⟨4648530,4870619⟩,
  ⟨4648187,4870291⟩,
  ⟨4647844,4869962⟩,
  ⟨4647501,4869634⟩,
  ⟨4647159,4869305⟩,
  ⟨4646817,4868978⟩,
  ⟨4646475,4868650⟩,
  ⟨4646133,4868323⟩,
  ⟨4645792,4867995⟩,
  ⟨4645451,4867669⟩,
  ⟨4645110,4867342⟩,
  ⟨4644770,4867016⟩,
  ⟨4644429,4866689⟩,
  ⟨4644089,4866364⟩,
  ⟨4643750,4866038⟩
]

theorem screenA433200Block01184_01216 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01184 screenA433200Boundary01216 screenA433200Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1184 screenA433200Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01216_01248 : List CellEndpoint := [
  ⟨4643410,4865713⟩,
  ⟨4643071,4865387⟩,
  ⟨4642732,4865063⟩,
  ⟨4642393,4864738⟩,
  ⟨4642055,4864414⟩,
  ⟨4641716,4864089⟩,
  ⟨4641378,4863765⟩,
  ⟨4641041,4863442⟩,
  ⟨4640703,4863118⟩,
  ⟨4640366,4862795⟩,
  ⟨4640029,4862472⟩,
  ⟨4639692,4862150⟩,
  ⟨4639356,4861827⟩,
  ⟨4639020,4861505⟩,
  ⟨4638684,4861183⟩,
  ⟨4638348,4860861⟩,
  ⟨4638012,4860540⟩,
  ⟨4637677,4860219⟩,
  ⟨4637342,4859898⟩,
  ⟨4637008,4859577⟩,
  ⟨4636673,4859256⟩,
  ⟨4636339,4858936⟩,
  ⟨4636005,4858616⟩,
  ⟨4635671,4858296⟩,
  ⟨4635338,4857977⟩,
  ⟨4635005,4857657⟩,
  ⟨4634672,4857338⟩,
  ⟨4634339,4857019⟩,
  ⟨4634006,4856701⟩,
  ⟨4633674,4856382⟩,
  ⟨4633342,4856064⟩,
  ⟨4633010,4855746⟩
]

theorem screenA433200Block01216_01248 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01216 screenA433200Boundary01248 screenA433200Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1216 screenA433200Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01248_01280 : List CellEndpoint := [
  ⟨4632679,4855429⟩,
  ⟨4632348,4855111⟩,
  ⟨4632016,4854794⟩,
  ⟨4631686,4854477⟩,
  ⟨4631355,4854161⟩,
  ⟨4631025,4853844⟩,
  ⟨4630695,4853528⟩,
  ⟨4630365,4853212⟩,
  ⟨4630035,4852896⟩,
  ⟨4629706,4852580⟩,
  ⟨4629377,4852265⟩,
  ⟨4629048,4851950⟩,
  ⟨4628719,4851635⟩,
  ⟨4628391,4851320⟩,
  ⟨4628063,4851006⟩,
  ⟨4627735,4850692⟩,
  ⟨4627407,4850378⟩,
  ⟨4627080,4850064⟩,
  ⟨4626753,4849751⟩,
  ⟨4626426,4849438⟩,
  ⟨4626099,4849125⟩,
  ⟨4625773,4848812⟩,
  ⟨4625446,4848499⟩,
  ⟨4625120,4848187⟩,
  ⟨4624795,4847875⟩,
  ⟨4624469,4847563⟩,
  ⟨4624144,4847251⟩,
  ⟨4623819,4846940⟩,
  ⟨4623494,4846628⟩,
  ⟨4623169,4846317⟩,
  ⟨4622845,4846007⟩,
  ⟨4622521,4845696⟩
]

theorem screenA433200Block01248_01280 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01248 screenA433200Boundary01280 screenA433200Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1248 screenA433200Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01280_01312 : List CellEndpoint := [
  ⟨4622197,4845386⟩,
  ⟨4621873,4845076⟩,
  ⟨4621550,4844766⟩,
  ⟨4621226,4844456⟩,
  ⟨4620904,4844147⟩,
  ⟨4620581,4843838⟩,
  ⟨4620258,4843529⟩,
  ⟨4619936,4843220⟩,
  ⟨4619614,4842911⟩,
  ⟨4619292,4842603⟩,
  ⟨4618970,4842295⟩,
  ⟨4618649,4841987⟩,
  ⟨4618328,4841680⟩,
  ⟨4618007,4841372⟩,
  ⟨4617686,4841065⟩,
  ⟨4617366,4840758⟩,
  ⟨4617046,4840451⟩,
  ⟨4616726,4840145⟩,
  ⟨4616406,4839838⟩,
  ⟨4616086,4839532⟩,
  ⟨4615767,4839226⟩,
  ⟨4615448,4838921⟩,
  ⟨4615129,4838615⟩,
  ⟨4614810,4838310⟩,
  ⟨4614492,4838005⟩,
  ⟨4614174,4837700⟩,
  ⟨4613856,4837395⟩,
  ⟨4613538,4837091⟩,
  ⟨4613220,4836787⟩,
  ⟨4612903,4836483⟩,
  ⟨4612586,4836179⟩,
  ⟨4612269,4835876⟩
]

theorem screenA433200Block01280_01312 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01280 screenA433200Boundary01312 screenA433200Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1280 screenA433200Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01312_01344 : List CellEndpoint := [
  ⟨4611952,4835572⟩,
  ⟨4611636,4835269⟩,
  ⟨4611320,4834966⟩,
  ⟨4611004,4834664⟩,
  ⟨4610688,4834361⟩,
  ⟨4610372,4834059⟩,
  ⟨4610057,4833757⟩,
  ⟨4609742,4833455⟩,
  ⟨4609427,4833153⟩,
  ⟨4609112,4832852⟩,
  ⟨4608798,4832551⟩,
  ⟨4608484,4832250⟩,
  ⟨4608170,4831949⟩,
  ⟨4607856,4831649⟩,
  ⟨4607542,4831348⟩,
  ⟨4607229,4831048⟩,
  ⟨4606916,4830748⟩,
  ⟨4606603,4830448⟩,
  ⟨4606290,4830149⟩,
  ⟨4605977,4829850⟩,
  ⟨4605665,4829550⟩,
  ⟨4605353,4829252⟩,
  ⟨4605041,4828953⟩,
  ⟨4604730,4828654⟩,
  ⟨4604418,4828356⟩,
  ⟨4604107,4828058⟩,
  ⟨4603796,4827760⟩,
  ⟨4603485,4827463⟩,
  ⟨4603174,4827165⟩,
  ⟨4602864,4826868⟩,
  ⟨4602554,4826571⟩,
  ⟨4602244,4826274⟩
]

theorem screenA433200Block01312_01344 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01312 screenA433200Boundary01344 screenA433200Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1312 screenA433200Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01344_01376 : List CellEndpoint := [
  ⟨4601934,4825977⟩,
  ⟨4601625,4825681⟩,
  ⟨4601315,4825385⟩,
  ⟨4601006,4825089⟩,
  ⟨4600697,4824793⟩,
  ⟨4600389,4824497⟩,
  ⟨4600080,4824202⟩,
  ⟨4599772,4823907⟩,
  ⟨4599464,4823612⟩,
  ⟨4599156,4823317⟩,
  ⟨4598848,4823022⟩,
  ⟨4598541,4822728⟩,
  ⟨4598234,4822434⟩,
  ⟨4597927,4822140⟩,
  ⟨4597620,4821846⟩,
  ⟨4597313,4821552⟩,
  ⟨4597007,4821259⟩,
  ⟨4596701,4820966⟩,
  ⟨4596395,4820673⟩,
  ⟨4596089,4820380⟩,
  ⟨4595783,4820087⟩,
  ⟨4595478,4819795⟩,
  ⟨4595173,4819502⟩,
  ⟨4594868,4819210⟩,
  ⟨4594563,4818919⟩,
  ⟨4594258,4818627⟩,
  ⟨4593954,4818336⟩,
  ⟨4593650,4818044⟩,
  ⟨4593346,4817753⟩,
  ⟨4593042,4817462⟩,
  ⟨4592739,4817172⟩,
  ⟨4592435,4816881⟩
]

theorem screenA433200Block01344_01376 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01344 screenA433200Boundary01376 screenA433200Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1344 screenA433200Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01376_01408 : List CellEndpoint := [
  ⟨4592132,4816591⟩,
  ⟨4591829,4816301⟩,
  ⟨4591527,4816011⟩,
  ⟨4591224,4815721⟩,
  ⟨4590922,4815432⟩,
  ⟨4590620,4815143⟩,
  ⟨4590318,4814854⟩,
  ⟨4590016,4814565⟩,
  ⟨4589714,4814276⟩,
  ⟨4589413,4813988⟩,
  ⟨4589112,4813699⟩,
  ⟨4588811,4813411⟩,
  ⟨4588510,4813123⟩,
  ⟨4588210,4812835⟩,
  ⟨4587909,4812548⟩,
  ⟨4587609,4812260⟩,
  ⟨4587309,4811973⟩,
  ⟨4587010,4811686⟩,
  ⟨4586710,4811399⟩,
  ⟨4586411,4811113⟩,
  ⟨4586112,4810826⟩,
  ⟨4585813,4810540⟩,
  ⟨4585514,4810254⟩,
  ⟨4585215,4809968⟩,
  ⟨4584917,4809683⟩,
  ⟨4584619,4809397⟩,
  ⟨4584321,4809112⟩,
  ⟨4584023,4808827⟩,
  ⟨4583725,4808542⟩,
  ⟨4583428,4808257⟩,
  ⟨4583131,4807973⟩,
  ⟨4582834,4807688⟩
]

theorem screenA433200Block01376_01408 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01376 screenA433200Boundary01408 screenA433200Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1376 screenA433200Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01408_01440 : List CellEndpoint := [
  ⟨4582537,4807404⟩,
  ⟨4582240,4807120⟩,
  ⟨4581944,4806836⟩,
  ⟨4581648,4806553⟩,
  ⟨4581351,4806269⟩,
  ⟨4581056,4805986⟩,
  ⟨4580760,4805703⟩,
  ⟨4580464,4805420⟩,
  ⟨4580169,4805138⟩,
  ⟨4579874,4804855⟩,
  ⟨4579579,4804573⟩,
  ⟨4579284,4804291⟩,
  ⟨4578990,4804009⟩,
  ⟨4578696,4803727⟩,
  ⟨4578401,4803445⟩,
  ⟨4578108,4803164⟩,
  ⟨4577814,4802883⟩,
  ⟨4577520,4802602⟩,
  ⟨4577227,4802321⟩,
  ⟨4576934,4802040⟩,
  ⟨4576641,4801760⟩,
  ⟨4576348,4801479⟩,
  ⟨4576055,4801199⟩,
  ⟨4575763,4800919⟩,
  ⟨4575470,4800640⟩,
  ⟨4575178,4800360⟩,
  ⟨4574886,4800081⟩,
  ⟨4574595,4799801⟩,
  ⟨4574303,4799522⟩,
  ⟨4574012,4799243⟩,
  ⟨4573721,4798965⟩,
  ⟨4573430,4798686⟩
]

theorem screenA433200Block01408_01440 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01408 screenA433200Boundary01440 screenA433200Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1408 screenA433200Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01440_01472 : List CellEndpoint := [
  ⟨4573139,4798408⟩,
  ⟨4572848,4798130⟩,
  ⟨4572558,4797852⟩,
  ⟨4572268,4797574⟩,
  ⟨4571978,4797296⟩,
  ⟨4571688,4797019⟩,
  ⟨4571398,4796742⟩,
  ⟨4571109,4796465⟩,
  ⟨4570819,4796188⟩,
  ⟨4570530,4795911⟩,
  ⟨4570241,4795634⟩,
  ⟨4569953,4795358⟩,
  ⟨4569664,4795082⟩,
  ⟨4569376,4794806⟩,
  ⟨4569087,4794530⟩,
  ⟨4568799,4794254⟩,
  ⟨4568511,4793979⟩,
  ⟨4568224,4793703⟩,
  ⟨4567936,4793428⟩,
  ⟨4567649,4793153⟩,
  ⟨4567362,4792879⟩,
  ⟨4567075,4792604⟩,
  ⟨4566788,4792329⟩,
  ⟨4566502,4792055⟩,
  ⟨4566215,4791781⟩,
  ⟨4565929,4791507⟩,
  ⟨4565643,4791233⟩,
  ⟨4565357,4790960⟩,
  ⟨4565071,4790686⟩,
  ⟨4564786,4790413⟩,
  ⟨4564500,4790140⟩,
  ⟨4564215,4789867⟩
]

theorem screenA433200Block01440_01472 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01440 screenA433200Boundary01472 screenA433200Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1440 screenA433200Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01472_01504 : List CellEndpoint := [
  ⟨4563930,4789594⟩,
  ⟨4563645,4789322⟩,
  ⟨4563361,4789049⟩,
  ⟨4563076,4788777⟩,
  ⟨4562792,4788505⟩,
  ⟨4562508,4788233⟩,
  ⟨4562224,4787961⟩,
  ⟨4561940,4787690⟩,
  ⟨4561657,4787419⟩,
  ⟨4561373,4787147⟩,
  ⟨4561090,4786876⟩,
  ⟨4560807,4786605⟩,
  ⟨4560524,4786335⟩,
  ⟨4560241,4786064⟩,
  ⟨4559959,4785794⟩,
  ⟨4559677,4785524⟩,
  ⟨4559394,4785254⟩,
  ⟨4559112,4784984⟩,
  ⟨4558831,4784714⟩,
  ⟨4558549,4784444⟩,
  ⟨4558267,4784175⟩,
  ⟨4557986,4783906⟩,
  ⟨4557705,4783637⟩,
  ⟨4557424,4783368⟩,
  ⟨4557143,4783099⟩,
  ⟨4556863,4782831⟩,
  ⟨4556582,4782562⟩,
  ⟨4556302,4782294⟩,
  ⟨4556022,4782026⟩,
  ⟨4555742,4781758⟩,
  ⟨4555462,4781491⟩,
  ⟨4555182,4781223⟩
]

theorem screenA433200Block01472_01504 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01472 screenA433200Boundary01504 screenA433200Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1472 screenA433200Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01504_01536 : List CellEndpoint := [
  ⟨4554903,4780956⟩,
  ⟨4554624,4780688⟩,
  ⟨4554345,4780421⟩,
  ⟨4554066,4780155⟩,
  ⟨4553787,4779888⟩,
  ⟨4553508,4779621⟩,
  ⟨4553230,4779355⟩,
  ⟨4552952,4779089⟩,
  ⟨4552673,4778822⟩,
  ⟨4552396,4778557⟩,
  ⟨4552118,4778291⟩,
  ⟨4551840,4778025⟩,
  ⟨4551563,4777760⟩,
  ⟨4551286,4777495⟩,
  ⟨4551009,4777229⟩,
  ⟨4550732,4776964⟩,
  ⟨4550455,4776700⟩,
  ⟨4550178,4776435⟩,
  ⟨4549902,4776171⟩,
  ⟨4549626,4775906⟩,
  ⟨4549350,4775642⟩,
  ⟨4549074,4775378⟩,
  ⟨4548798,4775114⟩,
  ⟨4548522,4774851⟩,
  ⟨4548247,4774587⟩,
  ⟨4547972,4774324⟩,
  ⟨4547697,4774061⟩,
  ⟨4547422,4773798⟩,
  ⟨4547147,4773535⟩,
  ⟨4546872,4773272⟩,
  ⟨4546598,4773009⟩,
  ⟨4546324,4772747⟩
]

theorem screenA433200Block01504_01536 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01504 screenA433200Boundary01536 screenA433200Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 350000 200 184 2150000 1504 screenA433200Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA433200Rows01024_01088 : List CellEndpoint := screenA433200Rows01024_01056++screenA433200Rows01056_01088
theorem screenA433200Block01024_01088 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01024 screenA433200Boundary01088 screenA433200Rows01024_01088 :=
  screenA433200Block01024_01056.append screenA433200Block01056_01088

def screenA433200Rows01088_01152 : List CellEndpoint := screenA433200Rows01088_01120++screenA433200Rows01120_01152
theorem screenA433200Block01088_01152 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01088 screenA433200Boundary01152 screenA433200Rows01088_01152 :=
  screenA433200Block01088_01120.append screenA433200Block01120_01152

def screenA433200Rows01024_01152 : List CellEndpoint := screenA433200Rows01024_01088++screenA433200Rows01088_01152
theorem screenA433200Block01024_01152 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01024 screenA433200Boundary01152 screenA433200Rows01024_01152 :=
  screenA433200Block01024_01088.append screenA433200Block01088_01152

def screenA433200Rows01152_01216 : List CellEndpoint := screenA433200Rows01152_01184++screenA433200Rows01184_01216
theorem screenA433200Block01152_01216 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01152 screenA433200Boundary01216 screenA433200Rows01152_01216 :=
  screenA433200Block01152_01184.append screenA433200Block01184_01216

def screenA433200Rows01216_01280 : List CellEndpoint := screenA433200Rows01216_01248++screenA433200Rows01248_01280
theorem screenA433200Block01216_01280 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01216 screenA433200Boundary01280 screenA433200Rows01216_01280 :=
  screenA433200Block01216_01248.append screenA433200Block01248_01280

def screenA433200Rows01152_01280 : List CellEndpoint := screenA433200Rows01152_01216++screenA433200Rows01216_01280
theorem screenA433200Block01152_01280 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01152 screenA433200Boundary01280 screenA433200Rows01152_01280 :=
  screenA433200Block01152_01216.append screenA433200Block01216_01280

def screenA433200Rows01024_01280 : List CellEndpoint := screenA433200Rows01024_01152++screenA433200Rows01152_01280
theorem screenA433200Block01024_01280 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01024 screenA433200Boundary01280 screenA433200Rows01024_01280 :=
  screenA433200Block01024_01152.append screenA433200Block01152_01280

def screenA433200Rows01280_01344 : List CellEndpoint := screenA433200Rows01280_01312++screenA433200Rows01312_01344
theorem screenA433200Block01280_01344 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01280 screenA433200Boundary01344 screenA433200Rows01280_01344 :=
  screenA433200Block01280_01312.append screenA433200Block01312_01344

def screenA433200Rows01344_01408 : List CellEndpoint := screenA433200Rows01344_01376++screenA433200Rows01376_01408
theorem screenA433200Block01344_01408 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01344 screenA433200Boundary01408 screenA433200Rows01344_01408 :=
  screenA433200Block01344_01376.append screenA433200Block01376_01408

def screenA433200Rows01280_01408 : List CellEndpoint := screenA433200Rows01280_01344++screenA433200Rows01344_01408
theorem screenA433200Block01280_01408 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01280 screenA433200Boundary01408 screenA433200Rows01280_01408 :=
  screenA433200Block01280_01344.append screenA433200Block01344_01408

def screenA433200Rows01408_01472 : List CellEndpoint := screenA433200Rows01408_01440++screenA433200Rows01440_01472
theorem screenA433200Block01408_01472 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01408 screenA433200Boundary01472 screenA433200Rows01408_01472 :=
  screenA433200Block01408_01440.append screenA433200Block01440_01472

def screenA433200Rows01472_01536 : List CellEndpoint := screenA433200Rows01472_01504++screenA433200Rows01504_01536
theorem screenA433200Block01472_01536 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01472 screenA433200Boundary01536 screenA433200Rows01472_01536 :=
  screenA433200Block01472_01504.append screenA433200Block01504_01536

def screenA433200Rows01408_01536 : List CellEndpoint := screenA433200Rows01408_01472++screenA433200Rows01472_01536
theorem screenA433200Block01408_01536 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01408 screenA433200Boundary01536 screenA433200Rows01408_01536 :=
  screenA433200Block01408_01472.append screenA433200Block01472_01536

def screenA433200Rows01280_01536 : List CellEndpoint := screenA433200Rows01280_01408++screenA433200Rows01408_01536
theorem screenA433200Block01280_01536 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01280 screenA433200Boundary01536 screenA433200Rows01280_01536 :=
  screenA433200Block01280_01408.append screenA433200Block01408_01536

def screenA433200Rows01024_01536 : List CellEndpoint := screenA433200Rows01024_01280++screenA433200Rows01280_01536
theorem screenA433200Block01024_01536 : GridCertificateBlock screenA433200Parameters screenA433200Boundary01024 screenA433200Boundary01536 screenA433200Rows01024_01536 :=
  screenA433200Block01024_01280.append screenA433200Block01280_01536

end V8.RealModel.ScreenGrid
