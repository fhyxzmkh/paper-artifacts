import V8Math.ScreenB552400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB552400Rows01024_01056 : List CellEndpoint := [
  ⟨4765654,4982945⟩,
  ⟨4765261,4982567⟩,
  ⟨4764868,4982190⟩,
  ⟨4764475,4981813⟩,
  ⟨4764083,4981437⟩,
  ⟨4763691,4981060⟩,
  ⟨4763300,4980684⟩,
  ⟨4762909,4980309⟩,
  ⟨4762518,4979934⟩,
  ⟨4762128,4979559⟩,
  ⟨4761738,4979184⟩,
  ⟨4761348,4978810⟩,
  ⟨4760959,4978436⟩,
  ⟨4760570,4978063⟩,
  ⟨4760181,4977689⟩,
  ⟨4759793,4977316⟩,
  ⟨4759405,4976944⟩,
  ⟨4759017,4976572⟩,
  ⟨4758630,4976200⟩,
  ⟨4758243,4975828⟩,
  ⟨4757856,4975457⟩,
  ⟨4757470,4975086⟩,
  ⟨4757084,4974716⟩,
  ⟨4756698,4974345⟩,
  ⟨4756313,4973975⟩,
  ⟨4755928,4973606⟩,
  ⟨4755544,4973237⟩,
  ⟨4755159,4972868⟩,
  ⟨4754775,4972499⟩,
  ⟨4754392,4972131⟩,
  ⟨4754009,4971763⟩,
  ⟨4753626,4971395⟩
]

theorem screenB552400Block01024_01056 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01024 screenB552400Boundary01056 screenB552400Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1024 screenB552400Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01056_01088 : List CellEndpoint := [
  ⟨4753243,4971028⟩,
  ⟨4752861,4970661⟩,
  ⟨4752479,4970294⟩,
  ⟨4752098,4969928⟩,
  ⟨4751716,4969562⟩,
  ⟨4751335,4969196⟩,
  ⟨4750955,4968831⟩,
  ⟨4750575,4968466⟩,
  ⟨4750195,4968101⟩,
  ⟨4749815,4967736⟩,
  ⟨4749436,4967372⟩,
  ⟨4749057,4967009⟩,
  ⟨4748678,4966645⟩,
  ⟨4748300,4966282⟩,
  ⟨4747922,4965919⟩,
  ⟨4747544,4965556⟩,
  ⟨4747167,4965194⟩,
  ⟨4746790,4964832⟩,
  ⟨4746414,4964471⟩,
  ⟨4746037,4964109⟩,
  ⟨4745661,4963748⟩,
  ⟨4745285,4963388⟩,
  ⟨4744910,4963027⟩,
  ⟨4744535,4962667⟩,
  ⟨4744160,4962308⟩,
  ⟨4743786,4961948⟩,
  ⟨4743412,4961589⟩,
  ⟨4743038,4961230⟩,
  ⟨4742665,4960872⟩,
  ⟨4742291,4960514⟩,
  ⟨4741919,4960156⟩,
  ⟨4741546,4959798⟩
]

theorem screenB552400Block01056_01088 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01056 screenB552400Boundary01088 screenB552400Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1056 screenB552400Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01088_01120 : List CellEndpoint := [
  ⟨4741174,4959441⟩,
  ⟨4740802,4959084⟩,
  ⟨4740431,4958727⟩,
  ⟨4740059,4958371⟩,
  ⟨4739688,4958015⟩,
  ⟨4739318,4957659⟩,
  ⟨4738947,4957304⟩,
  ⟨4738577,4956948⟩,
  ⟨4738208,4956594⟩,
  ⟨4737838,4956239⟩,
  ⟨4737469,4955885⟩,
  ⟨4737101,4955531⟩,
  ⟨4736732,4955177⟩,
  ⟨4736364,4954824⟩,
  ⟨4735996,4954471⟩,
  ⟨4735629,4954118⟩,
  ⟨4735261,4953765⟩,
  ⟨4734894,4953413⟩,
  ⟨4734528,4953061⟩,
  ⟨4734161,4952710⟩,
  ⟨4733795,4952358⟩,
  ⟨4733430,4952007⟩,
  ⟨4733064,4951657⟩,
  ⟨4732699,4951306⟩,
  ⟨4732335,4950956⟩,
  ⟨4731970,4950606⟩,
  ⟨4731606,4950257⟩,
  ⟨4731242,4949908⟩,
  ⟨4730878,4949559⟩,
  ⟨4730515,4949210⟩,
  ⟨4730152,4948862⟩,
  ⟨4729789,4948513⟩
]

theorem screenB552400Block01088_01120 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01088 screenB552400Boundary01120 screenB552400Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1088 screenB552400Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01120_01152 : List CellEndpoint := [
  ⟨4729427,4948166⟩,
  ⟨4729065,4947818⟩,
  ⟨4728703,4947471⟩,
  ⟨4728342,4947124⟩,
  ⟨4727980,4946777⟩,
  ⟨4727619,4946431⟩,
  ⟨4727259,4946085⟩,
  ⟨4726899,4945739⟩,
  ⟨4726539,4945394⟩,
  ⟨4726179,4945048⟩,
  ⟨4725819,4944703⟩,
  ⟨4725460,4944359⟩,
  ⟨4725101,4944014⟩,
  ⟨4724743,4943670⟩,
  ⟨4724385,4943326⟩,
  ⟨4724027,4942983⟩,
  ⟨4723669,4942640⟩,
  ⟨4723311,4942297⟩,
  ⟨4722954,4941954⟩,
  ⟨4722597,4941612⟩,
  ⟨4722241,4941269⟩,
  ⟨4721885,4940928⟩,
  ⟨4721529,4940586⟩,
  ⟨4721173,4940245⟩,
  ⟨4720818,4939904⟩,
  ⟨4720463,4939563⟩,
  ⟨4720108,4939222⟩,
  ⟨4719753,4938882⟩,
  ⟨4719399,4938542⟩,
  ⟨4719045,4938203⟩,
  ⟨4718691,4937863⟩,
  ⟨4718338,4937524⟩
]

theorem screenB552400Block01120_01152 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01120 screenB552400Boundary01152 screenB552400Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1120 screenB552400Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01152_01184 : List CellEndpoint := [
  ⟨4717985,4937185⟩,
  ⟨4717632,4936847⟩,
  ⟨4717279,4936508⟩,
  ⟨4716927,4936170⟩,
  ⟨4716575,4935833⟩,
  ⟨4716223,4935495⟩,
  ⟨4715872,4935158⟩,
  ⟨4715521,4934821⟩,
  ⟨4715170,4934484⟩,
  ⟨4714819,4934148⟩,
  ⟨4714469,4933812⟩,
  ⟨4714119,4933476⟩,
  ⟨4713769,4933140⟩,
  ⟨4713420,4932805⟩,
  ⟨4713070,4932470⟩,
  ⟨4712721,4932135⟩,
  ⟨4712373,4931800⟩,
  ⟨4712024,4931466⟩,
  ⟨4711676,4931132⟩,
  ⟨4711328,4930798⟩,
  ⟨4710981,4930465⟩,
  ⟨4710634,4930132⟩,
  ⟨4710287,4929799⟩,
  ⟨4709940,4929466⟩,
  ⟨4709593,4929134⟩,
  ⟨4709247,4928802⟩,
  ⟨4708901,4928470⟩,
  ⟨4708555,4928138⟩,
  ⟨4708210,4927807⟩,
  ⟨4707865,4927476⟩,
  ⟨4707520,4927145⟩,
  ⟨4707175,4926814⟩
]

theorem screenB552400Block01152_01184 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01152 screenB552400Boundary01184 screenB552400Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1152 screenB552400Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01184_01216 : List CellEndpoint := [
  ⟨4706831,4926484⟩,
  ⟨4706487,4926154⟩,
  ⟨4706143,4925824⟩,
  ⟨4705800,4925494⟩,
  ⟨4705456,4925165⟩,
  ⟨4705113,4924836⟩,
  ⟨4704771,4924507⟩,
  ⟨4704428,4924178⟩,
  ⟨4704086,4923850⟩,
  ⟨4703744,4923522⟩,
  ⟨4703402,4923194⟩,
  ⟨4703061,4922867⟩,
  ⟨4702720,4922540⟩,
  ⟨4702379,4922213⟩,
  ⟨4702038,4921886⟩,
  ⟨4701698,4921559⟩,
  ⟨4701358,4921233⟩,
  ⟨4701018,4920907⟩,
  ⟨4700678,4920581⟩,
  ⟨4700339,4920256⟩,
  ⟨4700000,4919930⟩,
  ⟨4699661,4919605⟩,
  ⟨4699323,4919281⟩,
  ⟨4698984,4918956⟩,
  ⟨4698646,4918632⟩,
  ⟨4698308,4918308⟩,
  ⟨4697971,4917984⟩,
  ⟨4697634,4917661⟩,
  ⟨4697297,4917337⟩,
  ⟨4696960,4917014⟩,
  ⟨4696623,4916692⟩,
  ⟨4696287,4916369⟩
]

theorem screenB552400Block01184_01216 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01184 screenB552400Boundary01216 screenB552400Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1184 screenB552400Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01216_01248 : List CellEndpoint := [
  ⟨4695951,4916047⟩,
  ⟨4695615,4915725⟩,
  ⟨4695280,4915403⟩,
  ⟨4694945,4915081⟩,
  ⟨4694610,4914760⟩,
  ⟨4694275,4914439⟩,
  ⟨4693940,4914118⟩,
  ⟨4693606,4913798⟩,
  ⟨4693272,4913477⟩,
  ⟨4692938,4913157⟩,
  ⟨4692605,4912837⟩,
  ⟨4692272,4912518⟩,
  ⟨4691939,4912198⟩,
  ⟨4691606,4911879⟩,
  ⟨4691274,4911560⟩,
  ⟨4690941,4911242⟩,
  ⟨4690609,4910923⟩,
  ⟨4690278,4910605⟩,
  ⟨4689946,4910287⟩,
  ⟨4689615,4909970⟩,
  ⟨4689284,4909652⟩,
  ⟨4688953,4909335⟩,
  ⟨4688623,4909018⟩,
  ⟨4688292,4908701⟩,
  ⟨4687962,4908385⟩,
  ⟨4687633,4908068⟩,
  ⟨4687303,4907752⟩,
  ⟨4686974,4907437⟩,
  ⟨4686645,4907121⟩,
  ⟨4686316,4906806⟩,
  ⟨4685987,4906491⟩,
  ⟨4685659,4906176⟩
]

theorem screenB552400Block01216_01248 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01216 screenB552400Boundary01248 screenB552400Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1216 screenB552400Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01248_01280 : List CellEndpoint := [
  ⟨4685331,4905861⟩,
  ⟨4685003,4905547⟩,
  ⟨4684676,4905233⟩,
  ⟨4684348,4904919⟩,
  ⟨4684021,4904605⟩,
  ⟨4683694,4904292⟩,
  ⟨4683368,4903978⟩,
  ⟨4683041,4903665⟩,
  ⟨4682715,4903353⟩,
  ⟨4682389,4903040⟩,
  ⟨4682063,4902728⟩,
  ⟨4681738,4902416⟩,
  ⟨4681413,4902104⟩,
  ⟨4681088,4901792⟩,
  ⟨4680763,4901481⟩,
  ⟨4680439,4901170⟩,
  ⟨4680114,4900859⟩,
  ⟨4679790,4900548⟩,
  ⟨4679467,4900237⟩,
  ⟨4679143,4899927⟩,
  ⟨4678820,4899617⟩,
  ⟨4678497,4899307⟩,
  ⟨4678174,4898998⟩,
  ⟨4677851,4898688⟩,
  ⟨4677529,4898379⟩,
  ⟨4677207,4898070⟩,
  ⟨4676885,4897762⟩,
  ⟨4676563,4897453⟩,
  ⟨4676242,4897145⟩,
  ⟨4675920,4896837⟩,
  ⟨4675599,4896529⟩,
  ⟨4675279,4896222⟩
]

theorem screenB552400Block01248_01280 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01248 screenB552400Boundary01280 screenB552400Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1248 screenB552400Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01280_01312 : List CellEndpoint := [
  ⟨4674958,4895914⟩,
  ⟨4674638,4895607⟩,
  ⟨4674318,4895300⟩,
  ⟨4673998,4894994⟩,
  ⟨4673678,4894687⟩,
  ⟨4673359,4894381⟩,
  ⟨4673040,4894075⟩,
  ⟨4672721,4893769⟩,
  ⟨4672402,4893464⟩,
  ⟨4672084,4893158⟩,
  ⟨4671765,4892853⟩,
  ⟨4671447,4892548⟩,
  ⟨4671130,4892244⟩,
  ⟨4670812,4891939⟩,
  ⟨4670495,4891635⟩,
  ⟨4670178,4891331⟩,
  ⟨4669861,4891027⟩,
  ⟨4669544,4890723⟩,
  ⟨4669228,4890420⟩,
  ⟨4668911,4890117⟩,
  ⟨4668595,4889814⟩,
  ⟨4668280,4889511⟩,
  ⟨4667964,4889209⟩,
  ⟨4667649,4888906⟩,
  ⟨4667334,4888604⟩,
  ⟨4667019,4888302⟩,
  ⟨4666704,4888001⟩,
  ⟨4666390,4887699⟩,
  ⟨4666075,4887398⟩,
  ⟨4665761,4887097⟩,
  ⟨4665448,4886796⟩,
  ⟨4665134,4886496⟩
]

theorem screenB552400Block01280_01312 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01280 screenB552400Boundary01312 screenB552400Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1280 screenB552400Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01312_01344 : List CellEndpoint := [
  ⟨4664821,4886195⟩,
  ⟨4664508,4885895⟩,
  ⟨4664195,4885595⟩,
  ⟨4663882,4885295⟩,
  ⟨4663570,4884996⟩,
  ⟨4663257,4884696⟩,
  ⟨4662945,4884397⟩,
  ⟨4662633,4884098⟩,
  ⟨4662322,4883800⟩,
  ⟨4662010,4883501⟩,
  ⟨4661699,4883203⟩,
  ⟨4661388,4882905⟩,
  ⟨4661078,4882607⟩,
  ⟨4660767,4882309⟩,
  ⟨4660457,4882012⟩,
  ⟨4660147,4881715⟩,
  ⟨4659837,4881418⟩,
  ⟨4659527,4881121⟩,
  ⟨4659218,4880824⟩,
  ⟨4658908,4880528⟩,
  ⟨4658599,4880231⟩,
  ⟨4658291,4879935⟩,
  ⟨4657982,4879640⟩,
  ⟨4657674,4879344⟩,
  ⟨4657365,4879049⟩,
  ⟨4657058,4878753⟩,
  ⟨4656750,4878458⟩,
  ⟨4656442,4878164⟩,
  ⟨4656135,4877869⟩,
  ⟨4655828,4877575⟩,
  ⟨4655521,4877281⟩,
  ⟨4655214,4876987⟩
]

theorem screenB552400Block01312_01344 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01312 screenB552400Boundary01344 screenB552400Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1312 screenB552400Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01344_01376 : List CellEndpoint := [
  ⟨4654908,4876693⟩,
  ⟨4654601,4876399⟩,
  ⟨4654295,4876106⟩,
  ⟨4653989,4875813⟩,
  ⟨4653684,4875520⟩,
  ⟨4653378,4875227⟩,
  ⟨4653073,4874934⟩,
  ⟨4652768,4874642⟩,
  ⟨4652463,4874350⟩,
  ⟨4652159,4874058⟩,
  ⟨4651854,4873766⟩,
  ⟨4651550,4873475⟩,
  ⟨4651246,4873183⟩,
  ⟨4650942,4872892⟩,
  ⟨4650639,4872601⟩,
  ⟨4650335,4872310⟩,
  ⟨4650032,4872020⟩,
  ⟨4649729,4871729⟩,
  ⟨4649426,4871439⟩,
  ⟨4649124,4871149⟩,
  ⟨4648821,4870860⟩,
  ⟨4648519,4870570⟩,
  ⟨4648217,4870281⟩,
  ⟨4647916,4869991⟩,
  ⟨4647614,4869702⟩,
  ⟨4647313,4869414⟩,
  ⟨4647012,4869125⟩,
  ⟨4646711,4868837⟩,
  ⟨4646410,4868548⟩,
  ⟨4646109,4868260⟩,
  ⟨4645809,4867972⟩,
  ⟨4645509,4867685⟩
]

theorem screenB552400Block01344_01376 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01344 screenB552400Boundary01376 screenB552400Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1344 screenB552400Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01376_01408 : List CellEndpoint := [
  ⟨4645209,4867397⟩,
  ⟨4644909,4867110⟩,
  ⟨4644610,4866823⟩,
  ⟨4644310,4866536⟩,
  ⟨4644011,4866250⟩,
  ⟨4643712,4865963⟩,
  ⟨4643414,4865677⟩,
  ⟨4643115,4865391⟩,
  ⟨4642817,4865105⟩,
  ⟨4642518,4864819⟩,
  ⟨4642221,4864534⟩,
  ⟨4641923,4864248⟩,
  ⟨4641625,4863963⟩,
  ⟨4641328,4863678⟩,
  ⟨4641031,4863393⟩,
  ⟨4640734,4863109⟩,
  ⟨4640437,4862824⟩,
  ⟨4640140,4862540⟩,
  ⟨4639844,4862256⟩,
  ⟨4639548,4861972⟩,
  ⟨4639252,4861689⟩,
  ⟨4638956,4861405⟩,
  ⟨4638660,4861122⟩,
  ⟨4638365,4860839⟩,
  ⟨4638070,4860556⟩,
  ⟨4637775,4860273⟩,
  ⟨4637480,4859991⟩,
  ⟨4637185,4859709⟩,
  ⟨4636891,4859426⟩,
  ⟨4636597,4859144⟩,
  ⟨4636302,4858863⟩,
  ⟨4636009,4858581⟩
]

theorem screenB552400Block01376_01408 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01376 screenB552400Boundary01408 screenB552400Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1376 screenB552400Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01408_01440 : List CellEndpoint := [
  ⟨4635715,4858300⟩,
  ⟨4635421,4858019⟩,
  ⟨4635128,4857738⟩,
  ⟨4634835,4857457⟩,
  ⟨4634542,4857176⟩,
  ⟨4634249,4856896⟩,
  ⟨4633957,4856615⟩,
  ⟨4633665,4856335⟩,
  ⟨4633372,4856055⟩,
  ⟨4633080,4855775⟩,
  ⟨4632789,4855496⟩,
  ⟨4632497,4855217⟩,
  ⟨4632206,4854937⟩,
  ⟨4631914,4854658⟩,
  ⟨4631623,4854379⟩,
  ⟨4631333,4854101⟩,
  ⟨4631042,4853822⟩,
  ⟨4630751,4853544⟩,
  ⟨4630461,4853266⟩,
  ⟨4630171,4852988⟩,
  ⟨4629881,4852710⟩,
  ⟨4629591,4852433⟩,
  ⟨4629302,4852155⟩,
  ⟨4629013,4851878⟩,
  ⟨4628723,4851601⟩,
  ⟨4628434,4851324⟩,
  ⟨4628146,4851048⟩,
  ⟨4627857,4850771⟩,
  ⟨4627569,4850495⟩,
  ⟨4627280,4850219⟩,
  ⟨4626992,4849943⟩,
  ⟨4626704,4849667⟩
]

theorem screenB552400Block01408_01440 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01408 screenB552400Boundary01440 screenB552400Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1408 screenB552400Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01440_01472 : List CellEndpoint := [
  ⟨4626417,4849391⟩,
  ⟨4626129,4849116⟩,
  ⟨4625842,4848841⟩,
  ⟨4625555,4848565⟩,
  ⟨4625268,4848291⟩,
  ⟨4624981,4848016⟩,
  ⟨4624694,4847741⟩,
  ⟨4624408,4847467⟩,
  ⟨4624122,4847193⟩,
  ⟨4623836,4846919⟩,
  ⟨4623550,4846645⟩,
  ⟨4623264,4846371⟩,
  ⟨4622979,4846098⟩,
  ⟨4622693,4845824⟩,
  ⟨4622408,4845551⟩,
  ⟨4622123,4845278⟩,
  ⟨4621838,4845005⟩,
  ⟨4621554,4844733⟩,
  ⟨4621269,4844460⟩,
  ⟨4620985,4844188⟩,
  ⟨4620701,4843916⟩,
  ⟨4620417,4843644⟩,
  ⟨4620133,4843372⟩,
  ⟨4619850,4843101⟩,
  ⟨4619567,4842829⟩,
  ⟨4619283,4842558⟩,
  ⟨4619000,4842287⟩,
  ⟨4618718,4842016⟩,
  ⟨4618435,4841745⟩,
  ⟨4618152,4841474⟩,
  ⟨4617870,4841204⟩,
  ⟨4617588,4840934⟩
]

theorem screenB552400Block01440_01472 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01440 screenB552400Boundary01472 screenB552400Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1440 screenB552400Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01472_01504 : List CellEndpoint := [
  ⟨4617306,4840664⟩,
  ⟨4617024,4840394⟩,
  ⟨4616743,4840124⟩,
  ⟨4616461,4839855⟩,
  ⟨4616180,4839585⟩,
  ⟨4615899,4839316⟩,
  ⟨4615618,4839047⟩,
  ⟨4615337,4838778⟩,
  ⟨4615057,4838509⟩,
  ⟨4614776,4838241⟩,
  ⟨4614496,4837972⟩,
  ⟨4614216,4837704⟩,
  ⟨4613936,4837436⟩,
  ⟨4613657,4837168⟩,
  ⟨4613377,4836901⟩,
  ⟨4613098,4836633⟩,
  ⟨4612819,4836366⟩,
  ⟨4612540,4836098⟩,
  ⟨4612261,4835831⟩,
  ⟨4611982,4835564⟩,
  ⟨4611704,4835298⟩,
  ⟨4611425,4835031⟩,
  ⟨4611147,4834765⟩,
  ⟨4610869,4834499⟩,
  ⟨4610591,4834232⟩,
  ⟨4610314,4833967⟩,
  ⟨4610036,4833701⟩,
  ⟨4609759,4833435⟩,
  ⟨4609482,4833170⟩,
  ⟨4609205,4832905⟩,
  ⟨4608928,4832640⟩,
  ⟨4608652,4832375⟩
]

theorem screenB552400Block01472_01504 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01472 screenB552400Boundary01504 screenB552400Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1472 screenB552400Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01504_01536 : List CellEndpoint := [
  ⟨4608375,4832110⟩,
  ⟨4608099,4831845⟩,
  ⟨4607823,4831581⟩,
  ⟨4607547,4831317⟩,
  ⟨4607271,4831052⟩,
  ⟨4606995,4830789⟩,
  ⟨4606720,4830525⟩,
  ⟨4606445,4830261⟩,
  ⟨4606170,4829998⟩,
  ⟨4605895,4829734⟩,
  ⟨4605620,4829471⟩,
  ⟨4605345,4829208⟩,
  ⟨4605071,4828945⟩,
  ⟨4604797,4828683⟩,
  ⟨4604522,4828420⟩,
  ⟨4604248,4828158⟩,
  ⟨4603975,4827896⟩,
  ⟨4603701,4827634⟩,
  ⟨4603428,4827372⟩,
  ⟨4603154,4827110⟩,
  ⟨4602881,4826849⟩,
  ⟨4602608,4826587⟩,
  ⟨4602335,4826326⟩,
  ⟨4602063,4826065⟩,
  ⟨4601790,4825804⟩,
  ⟨4601518,4825543⟩,
  ⟨4601246,4825283⟩,
  ⟨4600974,4825022⟩,
  ⟨4600702,4824762⟩,
  ⟨4600431,4824502⟩,
  ⟨4600159,4824242⟩,
  ⟨4599888,4823982⟩
]

theorem screenB552400Block01504_01536 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01504 screenB552400Boundary01536 screenB552400Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1504 screenB552400Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01536_01568 : List CellEndpoint := [
  ⟨4599617,4823722⟩,
  ⟨4599346,4823463⟩,
  ⟨4599075,4823204⟩,
  ⟨4598804,4822944⟩,
  ⟨4598534,4822685⟩,
  ⟨4598263,4822426⟩,
  ⟨4597993,4822168⟩,
  ⟨4597723,4821909⟩,
  ⟨4597453,4821651⟩,
  ⟨4597183,4821392⟩,
  ⟨4596914,4821134⟩,
  ⟨4596644,4820876⟩,
  ⟨4596375,4820619⟩,
  ⟨4596106,4820361⟩,
  ⟨4595837,4820104⟩,
  ⟨4595568,4819846⟩,
  ⟨4595300,4819589⟩,
  ⟨4595031,4819332⟩,
  ⟨4594763,4819075⟩,
  ⟨4594495,4818818⟩,
  ⟨4594227,4818562⟩,
  ⟨4593959,4818305⟩,
  ⟨4593691,4818049⟩,
  ⟨4593424,4817793⟩,
  ⟨4593157,4817537⟩,
  ⟨4592889,4817281⟩,
  ⟨4592622,4817026⟩,
  ⟨4592356,4816770⟩,
  ⟨4592089,4816515⟩,
  ⟨4591822,4816259⟩,
  ⟨4591556,4816004⟩,
  ⟨4591290,4815749⟩
]

theorem screenB552400Block01536_01568 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01536 screenB552400Boundary01568 screenB552400Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1536 screenB552400Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01568_01600 : List CellEndpoint := [
  ⟨4591024,4815495⟩,
  ⟨4590758,4815240⟩,
  ⟨4590492,4814986⟩,
  ⟨4590226,4814731⟩,
  ⟨4589961,4814477⟩,
  ⟨4589695,4814223⟩,
  ⟨4589430,4813969⟩,
  ⟨4589165,4813716⟩,
  ⟨4588900,4813462⟩,
  ⟨4588636,4813209⟩,
  ⟨4588371,4812955⟩,
  ⟨4588107,4812702⟩,
  ⟨4587843,4812449⟩,
  ⟨4587578,4812196⟩,
  ⟨4587315,4811944⟩,
  ⟨4587051,4811691⟩,
  ⟨4586787,4811439⟩,
  ⟨4586524,4811187⟩,
  ⟨4586260,4810935⟩,
  ⟨4585997,4810683⟩,
  ⟨4585734,4810431⟩,
  ⟨4585471,4810179⟩,
  ⟨4585209,4809928⟩,
  ⟨4584946,4809676⟩,
  ⟨4584684,4809425⟩,
  ⟨4584421,4809174⟩,
  ⟨4584159,4808923⟩,
  ⟨4583897,4808672⟩,
  ⟨4583635,4808422⟩,
  ⟨4583374,4808171⟩,
  ⟨4583112,4807921⟩,
  ⟨4582851,4807671⟩
]

theorem screenB552400Block01568_01600 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01568 screenB552400Boundary01600 screenB552400Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1568 screenB552400Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01600_01632 : List CellEndpoint := [
  ⟨4582590,4807421⟩,
  ⟨4582329,4807171⟩,
  ⟨4582068,4806921⟩,
  ⟨4581807,4806671⟩,
  ⟨4581546,4806422⟩,
  ⟨4581286,4806173⟩,
  ⟨4581026,4805923⟩,
  ⟨4580765,4805674⟩,
  ⟨4580505,4805425⟩,
  ⟨4580245,4805177⟩,
  ⟨4579986,4804928⟩,
  ⟨4579726,4804680⟩,
  ⟨4579467,4804431⟩,
  ⟨4579207,4804183⟩,
  ⟨4578948,4803935⟩,
  ⟨4578689,4803687⟩,
  ⟨4578430,4803439⟩,
  ⟨4578172,4803192⟩,
  ⟨4577913,4802944⟩,
  ⟨4577655,4802697⟩,
  ⟨4577397,4802450⟩,
  ⟨4577138,4802203⟩,
  ⟨4576880,4801956⟩,
  ⟨4576623,4801709⟩,
  ⟨4576365,4801462⟩,
  ⟨4576107,4801216⟩,
  ⟨4575850,4800969⟩,
  ⟨4575593,4800723⟩,
  ⟨4575336,4800477⟩,
  ⟨4575079,4800231⟩,
  ⟨4574822,4799985⟩,
  ⟨4574565,4799740⟩
]

theorem screenB552400Block01600_01632 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01600 screenB552400Boundary01632 screenB552400Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1600 screenB552400Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01632_01664 : List CellEndpoint := [
  ⟨4574309,4799494⟩,
  ⟨4574052,4799249⟩,
  ⟨4573796,4799004⟩,
  ⟨4573540,4798758⟩,
  ⟨4573284,4798513⟩,
  ⟨4573028,4798269⟩,
  ⟨4572773,4798024⟩,
  ⟨4572517,4797779⟩,
  ⟨4572262,4797535⟩,
  ⟨4572007,4797291⟩,
  ⟨4571751,4797047⟩,
  ⟨4571496,4796803⟩,
  ⟨4571242,4796559⟩,
  ⟨4570987,4796315⟩,
  ⟨4570733,4796071⟩,
  ⟨4570478,4795828⟩,
  ⟨4570224,4795585⟩,
  ⟨4569970,4795341⟩,
  ⟨4569716,4795098⟩,
  ⟨4569462,4794855⟩,
  ⟨4569208,4794613⟩,
  ⟨4568955,4794370⟩,
  ⟨4568701,4794128⟩,
  ⟨4568448,4793885⟩,
  ⟨4568195,4793643⟩,
  ⟨4567942,4793401⟩,
  ⟨4567689,4793159⟩,
  ⟨4567437,4792917⟩,
  ⟨4567184,4792675⟩,
  ⟨4566932,4792434⟩,
  ⟨4566679,4792192⟩,
  ⟨4566427,4791951⟩
]

theorem screenB552400Block01632_01664 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01632 screenB552400Boundary01664 screenB552400Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1632 screenB552400Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01664_01696 : List CellEndpoint := [
  ⟨4566175,4791710⟩,
  ⟨4565923,4791469⟩,
  ⟨4565672,4791228⟩,
  ⟨4565420,4790987⟩,
  ⟨4565169,4790747⟩,
  ⟨4564917,4790506⟩,
  ⟨4564666,4790266⟩,
  ⟨4564415,4790025⟩,
  ⟨4564164,4789785⟩,
  ⟨4563913,4789545⟩,
  ⟨4563663,4789306⟩,
  ⟨4563412,4789066⟩,
  ⟨4563162,4788826⟩,
  ⟨4562912,4788587⟩,
  ⟨4562662,4788348⟩,
  ⟨4562412,4788108⟩,
  ⟨4562162,4787869⟩,
  ⟨4561912,4787630⟩,
  ⟨4561663,4787392⟩,
  ⟨4561413,4787153⟩,
  ⟨4561164,4786914⟩,
  ⟨4560915,4786676⟩,
  ⟨4560666,4786438⟩,
  ⟨4560417,4786200⟩,
  ⟨4560168,4785962⟩,
  ⟨4559920,4785724⟩,
  ⟨4559671,4785486⟩,
  ⟨4559423,4785249⟩,
  ⟨4559175,4785011⟩,
  ⟨4558927,4784774⟩,
  ⟨4558679,4784536⟩,
  ⟨4558431,4784299⟩
]

theorem screenB552400Block01664_01696 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01664 screenB552400Boundary01696 screenB552400Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1664 screenB552400Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01696_01728 : List CellEndpoint := [
  ⟨4558183,4784062⟩,
  ⟨4557936,4783826⟩,
  ⟨4557688,4783589⟩,
  ⟨4557441,4783352⟩,
  ⟨4557194,4783116⟩,
  ⟨4556947,4782880⟩,
  ⟨4556700,4782643⟩,
  ⟨4556454,4782407⟩,
  ⟨4556207,4782171⟩,
  ⟨4555961,4781936⟩,
  ⟨4555714,4781700⟩,
  ⟨4555468,4781464⟩,
  ⟨4555222,4781229⟩,
  ⟨4554976,4780994⟩,
  ⟨4554730,4780758⟩,
  ⟨4554485,4780523⟩,
  ⟨4554239,4780288⟩,
  ⟨4553994,4780054⟩,
  ⟨4553748,4779819⟩,
  ⟨4553503,4779584⟩,
  ⟨4553258,4779350⟩,
  ⟨4553013,4779116⟩,
  ⟨4552769,4778882⟩,
  ⟨4552524,4778648⟩,
  ⟨4552280,4778414⟩,
  ⟨4552035,4778180⟩,
  ⟨4551791,4777946⟩,
  ⟨4551547,4777713⟩,
  ⟨4551303,4777479⟩,
  ⟨4551059,4777246⟩,
  ⟨4550815,4777013⟩,
  ⟨4550572,4776780⟩
]

theorem screenB552400Block01696_01728 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01696 screenB552400Boundary01728 screenB552400Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1696 screenB552400Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01728_01760 : List CellEndpoint := [
  ⟨4550328,4776547⟩,
  ⟨4550085,4776314⟩,
  ⟨4549842,4776081⟩,
  ⟨4549599,4775849⟩,
  ⟨4549356,4775616⟩,
  ⟨4549113,4775384⟩,
  ⟨4548870,4775152⟩,
  ⟨4548628,4774920⟩,
  ⟨4548385,4774688⟩,
  ⟨4548143,4774456⟩,
  ⟨4547901,4774225⟩,
  ⟨4547659,4773993⟩,
  ⟨4547417,4773762⟩,
  ⟨4547175,4773530⟩,
  ⟨4546933,4773299⟩,
  ⟨4546692,4773068⟩,
  ⟨4546451,4772837⟩,
  ⟨4546209,4772606⟩,
  ⟨4545968,4772376⟩,
  ⟨4545727,4772145⟩,
  ⟨4545486,4771915⟩,
  ⟨4545245,4771684⟩,
  ⟨4545005,4771454⟩,
  ⟨4544764,4771224⟩,
  ⟨4544524,4770994⟩,
  ⟨4544284,4770764⟩,
  ⟨4544043,4770534⟩,
  ⟨4543803,4770305⟩,
  ⟨4543564,4770075⟩,
  ⟨4543324,4769846⟩,
  ⟨4543084,4769617⟩,
  ⟨4542845,4769388⟩
]

theorem screenB552400Block01728_01760 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01728 screenB552400Boundary01760 screenB552400Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1728 screenB552400Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01760_01792 : List CellEndpoint := [
  ⟨4542605,4769159⟩,
  ⟨4542366,4768930⟩,
  ⟨4542127,4768701⟩,
  ⟨4541888,4768472⟩,
  ⟨4541649,4768244⟩,
  ⟨4541410,4768015⟩,
  ⟨4541171,4767787⟩,
  ⟨4540933,4767559⟩,
  ⟨4540694,4767331⟩,
  ⟨4540456,4767103⟩,
  ⟨4540218,4766875⟩,
  ⟨4539980,4766647⟩,
  ⟨4539742,4766420⟩,
  ⟨4539504,4766192⟩,
  ⟨4539267,4765965⟩,
  ⟨4539029,4765738⟩,
  ⟨4538792,4765511⟩,
  ⟨4538554,4765284⟩,
  ⟨4538317,4765057⟩,
  ⟨4538080,4764830⟩,
  ⟨4537843,4764603⟩,
  ⟨4537606,4764377⟩,
  ⟨4537370,4764151⟩,
  ⟨4537133,4763924⟩,
  ⟨4536897,4763698⟩,
  ⟨4536660,4763472⟩,
  ⟨4536424,4763246⟩,
  ⟨4536188,4763020⟩,
  ⟨4535952,4762795⟩,
  ⟨4535716,4762569⟩,
  ⟨4535480,4762344⟩,
  ⟨4535245,4762118⟩
]

theorem screenB552400Block01760_01792 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01760 screenB552400Boundary01792 screenB552400Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1760 screenB552400Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01792_01824 : List CellEndpoint := [
  ⟨4535009,4761893⟩,
  ⟨4534774,4761668⟩,
  ⟨4534539,4761443⟩,
  ⟨4534304,4761218⟩,
  ⟨4534069,4760993⟩,
  ⟨4533834,4760769⟩,
  ⟨4533599,4760544⟩,
  ⟨4533364,4760320⟩,
  ⟨4533130,4760095⟩,
  ⟨4532895,4759871⟩,
  ⟨4532661,4759647⟩,
  ⟨4532427,4759423⟩,
  ⟨4532193,4759199⟩,
  ⟨4531959,4758976⟩,
  ⟨4531725,4758752⟩,
  ⟨4531491,4758528⟩,
  ⟨4531258,4758305⟩,
  ⟨4531024,4758082⟩,
  ⟨4530791,4757859⟩,
  ⟨4530558,4757636⟩,
  ⟨4530325,4757413⟩,
  ⟨4530092,4757190⟩,
  ⟨4529859,4756967⟩,
  ⟨4529626,4756744⟩,
  ⟨4529393,4756522⟩,
  ⟨4529161,4756300⟩,
  ⟨4528928,4756077⟩,
  ⟨4528696,4755855⟩,
  ⟨4528464,4755633⟩,
  ⟨4528232,4755411⟩,
  ⟨4528000,4755189⟩,
  ⟨4527768,4754968⟩
]

theorem screenB552400Block01792_01824 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01792 screenB552400Boundary01824 screenB552400Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1792 screenB552400Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01824_01856 : List CellEndpoint := [
  ⟨4527536,4754746⟩,
  ⟨4527305,4754525⟩,
  ⟨4527073,4754303⟩,
  ⟨4526842,4754082⟩,
  ⟨4526611,4753861⟩,
  ⟨4526380,4753640⟩,
  ⟨4526149,4753419⟩,
  ⟨4525918,4753198⟩,
  ⟨4525687,4752977⟩,
  ⟨4525456,4752757⟩,
  ⟨4525226,4752536⟩,
  ⟨4524995,4752316⟩,
  ⟨4524765,4752096⟩,
  ⟨4524535,4751876⟩,
  ⟨4524305,4751656⟩,
  ⟨4524075,4751436⟩,
  ⟨4523845,4751216⟩,
  ⟨4523615,4750996⟩,
  ⟨4523385,4750777⟩,
  ⟨4523156,4750557⟩,
  ⟨4522926,4750338⟩,
  ⟨4522697,4750118⟩,
  ⟨4522468,4749899⟩,
  ⟨4522239,4749680⟩,
  ⟨4522010,4749461⟩,
  ⟨4521781,4749242⟩,
  ⟨4521552,4749024⟩,
  ⟨4521324,4748805⟩,
  ⟨4521095,4748587⟩,
  ⟨4520867,4748368⟩,
  ⟨4520639,4748150⟩,
  ⟨4520410,4747932⟩
]

theorem screenB552400Block01824_01856 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01824 screenB552400Boundary01856 screenB552400Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1824 screenB552400Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01856_01888 : List CellEndpoint := [
  ⟨4520182,4747714⟩,
  ⟨4519954,4747496⟩,
  ⟨4519727,4747278⟩,
  ⟨4519499,4747060⟩,
  ⟨4519271,4746843⟩,
  ⟨4519044,4746625⟩,
  ⟨4518816,4746408⟩,
  ⟨4518589,4746190⟩,
  ⟨4518362,4745973⟩,
  ⟨4518135,4745756⟩,
  ⟨4517908,4745539⟩,
  ⟨4517681,4745322⟩,
  ⟨4517454,4745105⟩,
  ⟨4517228,4744889⟩,
  ⟨4517001,4744672⟩,
  ⟨4516775,4744456⟩,
  ⟨4516549,4744239⟩,
  ⟨4516322,4744023⟩,
  ⟨4516096,4743807⟩,
  ⟨4515870,4743591⟩,
  ⟨4515645,4743375⟩,
  ⟨4515419,4743159⟩,
  ⟨4515193,4742944⟩,
  ⟨4514968,4742728⟩,
  ⟨4514742,4742512⟩,
  ⟨4514517,4742297⟩,
  ⟨4514292,4742082⟩,
  ⟨4514067,4741867⟩,
  ⟨4513842,4741651⟩,
  ⟨4513617,4741437⟩,
  ⟨4513392,4741222⟩,
  ⟨4513168,4741007⟩
]

theorem screenB552400Block01856_01888 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01856 screenB552400Boundary01888 screenB552400Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1856 screenB552400Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01888_01920 : List CellEndpoint := [
  ⟨4512943,4740792⟩,
  ⟨4512719,4740578⟩,
  ⟨4512494,4740363⟩,
  ⟨4512270,4740149⟩,
  ⟨4512046,4739935⟩,
  ⟨4511822,4739721⟩,
  ⟨4511598,4739506⟩,
  ⟨4511375,4739293⟩,
  ⟨4511151,4739079⟩,
  ⟨4510927,4738865⟩,
  ⟨4510704,4738651⟩,
  ⟨4510481,4738438⟩,
  ⟨4510257,4738224⟩,
  ⟨4510034,4738011⟩,
  ⟨4509811,4737798⟩,
  ⟨4509588,4737585⟩,
  ⟨4509366,4737372⟩,
  ⟨4509143,4737159⟩,
  ⟨4508920,4736946⟩,
  ⟨4508698,4736733⟩,
  ⟨4508475,4736521⟩,
  ⟨4508253,4736308⟩,
  ⟨4508031,4736096⟩,
  ⟨4507809,4735884⟩,
  ⟨4507587,4735672⟩,
  ⟨4507365,4735460⟩,
  ⟨4507143,4735248⟩,
  ⟨4506922,4735036⟩,
  ⟨4506700,4734824⟩,
  ⟨4506479,4734612⟩,
  ⟨4506258,4734401⟩,
  ⟨4506036,4734189⟩
]

theorem screenB552400Block01888_01920 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01888 screenB552400Boundary01920 screenB552400Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1888 screenB552400Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01920_01952 : List CellEndpoint := [
  ⟨4505815,4733978⟩,
  ⟨4505594,4733767⟩,
  ⟨4505373,4733555⟩,
  ⟨4505153,4733344⟩,
  ⟨4504932,4733133⟩,
  ⟨4504711,4732923⟩,
  ⟨4504491,4732712⟩,
  ⟨4504270,4732501⟩,
  ⟨4504050,4732291⟩,
  ⟨4503830,4732080⟩,
  ⟨4503610,4731870⟩,
  ⟨4503390,4731660⟩,
  ⟨4503170,4731449⟩,
  ⟨4502950,4731239⟩,
  ⟨4502731,4731029⟩,
  ⟨4502511,4730820⟩,
  ⟨4502292,4730610⟩,
  ⟨4502072,4730400⟩,
  ⟨4501853,4730191⟩,
  ⟨4501634,4729981⟩,
  ⟨4501415,4729772⟩,
  ⟨4501196,4729563⟩,
  ⟨4500977,4729353⟩,
  ⟨4500759,4729144⟩,
  ⟨4500540,4728935⟩,
  ⟨4500322,4728727⟩,
  ⟨4500103,4728518⟩,
  ⟨4499885,4728309⟩,
  ⟨4499667,4728101⟩,
  ⟨4499449,4727892⟩,
  ⟨4499231,4727684⟩,
  ⟨4499013,4727475⟩
]

theorem screenB552400Block01920_01952 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01920 screenB552400Boundary01952 screenB552400Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1920 screenB552400Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01952_01984 : List CellEndpoint := [
  ⟨4498795,4727267⟩,
  ⟨4498577,4727059⟩,
  ⟨4498360,4726851⟩,
  ⟨4498142,4726643⟩,
  ⟨4497925,4726436⟩,
  ⟨4497707,4726228⟩,
  ⟨4497490,4726020⟩,
  ⟨4497273,4725813⟩,
  ⟨4497056,4725605⟩,
  ⟨4496839,4725398⟩,
  ⟨4496623,4725191⟩,
  ⟨4496406,4724984⟩,
  ⟨4496189,4724777⟩,
  ⟨4495973,4724570⟩,
  ⟨4495756,4724363⟩,
  ⟨4495540,4724157⟩,
  ⟨4495324,4723950⟩,
  ⟨4495108,4723743⟩,
  ⟨4494892,4723537⟩,
  ⟨4494676,4723331⟩,
  ⟨4494460,4723124⟩,
  ⟨4494245,4722918⟩,
  ⟨4494029,4722712⟩,
  ⟨4493814,4722506⟩,
  ⟨4493598,4722300⟩,
  ⟨4493383,4722095⟩,
  ⟨4493168,4721889⟩,
  ⟨4492953,4721684⟩,
  ⟨4492738,4721478⟩,
  ⟨4492523,4721273⟩,
  ⟨4492308,4721067⟩,
  ⟨4492093,4720862⟩
]

theorem screenB552400Block01952_01984 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01952 screenB552400Boundary01984 screenB552400Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1952 screenB552400Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01984_02016 : List CellEndpoint := [
  ⟨4491879,4720657⟩,
  ⟨4491664,4720452⟩,
  ⟨4491450,4720247⟩,
  ⟨4491236,4720043⟩,
  ⟨4491021,4719838⟩,
  ⟨4490807,4719633⟩,
  ⟨4490593,4719429⟩,
  ⟨4490379,4719224⟩,
  ⟨4490166,4719020⟩,
  ⟨4489952,4718816⟩,
  ⟨4489738,4718612⟩,
  ⟨4489525,4718408⟩,
  ⟨4489311,4718204⟩,
  ⟨4489098,4718000⟩,
  ⟨4488885,4717796⟩,
  ⟨4488672,4717592⟩,
  ⟨4488459,4717389⟩,
  ⟨4488246,4717185⟩,
  ⟨4488033,4716982⟩,
  ⟨4487820,4716779⟩,
  ⟨4487608,4716576⟩,
  ⟨4487395,4716372⟩,
  ⟨4487183,4716169⟩,
  ⟨4486970,4715967⟩,
  ⟨4486758,4715764⟩,
  ⟨4486546,4715561⟩,
  ⟨4486334,4715358⟩,
  ⟨4486122,4715156⟩,
  ⟨4485910,4714953⟩,
  ⟨4485698,4714751⟩,
  ⟨4485487,4714549⟩,
  ⟨4485275,4714347⟩
]

theorem screenB552400Block01984_02016 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01984 screenB552400Boundary02016 screenB552400Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 1984 screenB552400Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows02016_02048 : List CellEndpoint := [
  ⟨4485064,4714145⟩,
  ⟨4484852,4713943⟩,
  ⟨4484641,4713741⟩,
  ⟨4484430,4713539⟩,
  ⟨4484219,4713337⟩,
  ⟨4484008,4713136⟩,
  ⟨4483797,4712934⟩,
  ⟨4483586,4712733⟩,
  ⟨4483375,4712531⟩,
  ⟨4483165,4712330⟩,
  ⟨4482954,4712129⟩,
  ⟨4482744,4711928⟩,
  ⟨4482533,4711727⟩,
  ⟨4482323,4711526⟩,
  ⟨4482113,4711325⟩,
  ⟨4481903,4711124⟩,
  ⟨4481693,4710924⟩,
  ⟨4481483,4710723⟩,
  ⟨4481273,4710523⟩,
  ⟨4481064,4710322⟩,
  ⟨4480854,4710122⟩,
  ⟨4480645,4709922⟩,
  ⟨4480435,4709722⟩,
  ⟨4480226,4709522⟩,
  ⟨4480017,4709322⟩,
  ⟨4479808,4709122⟩,
  ⟨4479599,4708923⟩,
  ⟨4479390,4708723⟩,
  ⟨4479181,4708524⟩,
  ⟨4478972,4708324⟩,
  ⟨4478764,4708125⟩,
  ⟨4478555,4707925⟩
]

theorem screenB552400Block02016_02048 : GridCertificateBlock screenB552400Parameters screenB552400Boundary02016 screenB552400Boundary02048 screenB552400Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 452000 200 184 2200000 2016 screenB552400Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB552400Rows01024_01088 : List CellEndpoint := screenB552400Rows01024_01056++screenB552400Rows01056_01088
theorem screenB552400Block01024_01088 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01024 screenB552400Boundary01088 screenB552400Rows01024_01088 :=
  screenB552400Block01024_01056.append screenB552400Block01056_01088

def screenB552400Rows01088_01152 : List CellEndpoint := screenB552400Rows01088_01120++screenB552400Rows01120_01152
theorem screenB552400Block01088_01152 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01088 screenB552400Boundary01152 screenB552400Rows01088_01152 :=
  screenB552400Block01088_01120.append screenB552400Block01120_01152

def screenB552400Rows01024_01152 : List CellEndpoint := screenB552400Rows01024_01088++screenB552400Rows01088_01152
theorem screenB552400Block01024_01152 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01024 screenB552400Boundary01152 screenB552400Rows01024_01152 :=
  screenB552400Block01024_01088.append screenB552400Block01088_01152

def screenB552400Rows01152_01216 : List CellEndpoint := screenB552400Rows01152_01184++screenB552400Rows01184_01216
theorem screenB552400Block01152_01216 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01152 screenB552400Boundary01216 screenB552400Rows01152_01216 :=
  screenB552400Block01152_01184.append screenB552400Block01184_01216

def screenB552400Rows01216_01280 : List CellEndpoint := screenB552400Rows01216_01248++screenB552400Rows01248_01280
theorem screenB552400Block01216_01280 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01216 screenB552400Boundary01280 screenB552400Rows01216_01280 :=
  screenB552400Block01216_01248.append screenB552400Block01248_01280

def screenB552400Rows01152_01280 : List CellEndpoint := screenB552400Rows01152_01216++screenB552400Rows01216_01280
theorem screenB552400Block01152_01280 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01152 screenB552400Boundary01280 screenB552400Rows01152_01280 :=
  screenB552400Block01152_01216.append screenB552400Block01216_01280

def screenB552400Rows01024_01280 : List CellEndpoint := screenB552400Rows01024_01152++screenB552400Rows01152_01280
theorem screenB552400Block01024_01280 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01024 screenB552400Boundary01280 screenB552400Rows01024_01280 :=
  screenB552400Block01024_01152.append screenB552400Block01152_01280

def screenB552400Rows01280_01344 : List CellEndpoint := screenB552400Rows01280_01312++screenB552400Rows01312_01344
theorem screenB552400Block01280_01344 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01280 screenB552400Boundary01344 screenB552400Rows01280_01344 :=
  screenB552400Block01280_01312.append screenB552400Block01312_01344

def screenB552400Rows01344_01408 : List CellEndpoint := screenB552400Rows01344_01376++screenB552400Rows01376_01408
theorem screenB552400Block01344_01408 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01344 screenB552400Boundary01408 screenB552400Rows01344_01408 :=
  screenB552400Block01344_01376.append screenB552400Block01376_01408

def screenB552400Rows01280_01408 : List CellEndpoint := screenB552400Rows01280_01344++screenB552400Rows01344_01408
theorem screenB552400Block01280_01408 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01280 screenB552400Boundary01408 screenB552400Rows01280_01408 :=
  screenB552400Block01280_01344.append screenB552400Block01344_01408

def screenB552400Rows01408_01472 : List CellEndpoint := screenB552400Rows01408_01440++screenB552400Rows01440_01472
theorem screenB552400Block01408_01472 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01408 screenB552400Boundary01472 screenB552400Rows01408_01472 :=
  screenB552400Block01408_01440.append screenB552400Block01440_01472

def screenB552400Rows01472_01536 : List CellEndpoint := screenB552400Rows01472_01504++screenB552400Rows01504_01536
theorem screenB552400Block01472_01536 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01472 screenB552400Boundary01536 screenB552400Rows01472_01536 :=
  screenB552400Block01472_01504.append screenB552400Block01504_01536

def screenB552400Rows01408_01536 : List CellEndpoint := screenB552400Rows01408_01472++screenB552400Rows01472_01536
theorem screenB552400Block01408_01536 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01408 screenB552400Boundary01536 screenB552400Rows01408_01536 :=
  screenB552400Block01408_01472.append screenB552400Block01472_01536

def screenB552400Rows01280_01536 : List CellEndpoint := screenB552400Rows01280_01408++screenB552400Rows01408_01536
theorem screenB552400Block01280_01536 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01280 screenB552400Boundary01536 screenB552400Rows01280_01536 :=
  screenB552400Block01280_01408.append screenB552400Block01408_01536

def screenB552400Rows01024_01536 : List CellEndpoint := screenB552400Rows01024_01280++screenB552400Rows01280_01536
theorem screenB552400Block01024_01536 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01024 screenB552400Boundary01536 screenB552400Rows01024_01536 :=
  screenB552400Block01024_01280.append screenB552400Block01280_01536

def screenB552400Rows01536_01600 : List CellEndpoint := screenB552400Rows01536_01568++screenB552400Rows01568_01600
theorem screenB552400Block01536_01600 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01536 screenB552400Boundary01600 screenB552400Rows01536_01600 :=
  screenB552400Block01536_01568.append screenB552400Block01568_01600

def screenB552400Rows01600_01664 : List CellEndpoint := screenB552400Rows01600_01632++screenB552400Rows01632_01664
theorem screenB552400Block01600_01664 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01600 screenB552400Boundary01664 screenB552400Rows01600_01664 :=
  screenB552400Block01600_01632.append screenB552400Block01632_01664

def screenB552400Rows01536_01664 : List CellEndpoint := screenB552400Rows01536_01600++screenB552400Rows01600_01664
theorem screenB552400Block01536_01664 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01536 screenB552400Boundary01664 screenB552400Rows01536_01664 :=
  screenB552400Block01536_01600.append screenB552400Block01600_01664

def screenB552400Rows01664_01728 : List CellEndpoint := screenB552400Rows01664_01696++screenB552400Rows01696_01728
theorem screenB552400Block01664_01728 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01664 screenB552400Boundary01728 screenB552400Rows01664_01728 :=
  screenB552400Block01664_01696.append screenB552400Block01696_01728

def screenB552400Rows01728_01792 : List CellEndpoint := screenB552400Rows01728_01760++screenB552400Rows01760_01792
theorem screenB552400Block01728_01792 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01728 screenB552400Boundary01792 screenB552400Rows01728_01792 :=
  screenB552400Block01728_01760.append screenB552400Block01760_01792

def screenB552400Rows01664_01792 : List CellEndpoint := screenB552400Rows01664_01728++screenB552400Rows01728_01792
theorem screenB552400Block01664_01792 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01664 screenB552400Boundary01792 screenB552400Rows01664_01792 :=
  screenB552400Block01664_01728.append screenB552400Block01728_01792

def screenB552400Rows01536_01792 : List CellEndpoint := screenB552400Rows01536_01664++screenB552400Rows01664_01792
theorem screenB552400Block01536_01792 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01536 screenB552400Boundary01792 screenB552400Rows01536_01792 :=
  screenB552400Block01536_01664.append screenB552400Block01664_01792

def screenB552400Rows01792_01856 : List CellEndpoint := screenB552400Rows01792_01824++screenB552400Rows01824_01856
theorem screenB552400Block01792_01856 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01792 screenB552400Boundary01856 screenB552400Rows01792_01856 :=
  screenB552400Block01792_01824.append screenB552400Block01824_01856

def screenB552400Rows01856_01920 : List CellEndpoint := screenB552400Rows01856_01888++screenB552400Rows01888_01920
theorem screenB552400Block01856_01920 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01856 screenB552400Boundary01920 screenB552400Rows01856_01920 :=
  screenB552400Block01856_01888.append screenB552400Block01888_01920

def screenB552400Rows01792_01920 : List CellEndpoint := screenB552400Rows01792_01856++screenB552400Rows01856_01920
theorem screenB552400Block01792_01920 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01792 screenB552400Boundary01920 screenB552400Rows01792_01920 :=
  screenB552400Block01792_01856.append screenB552400Block01856_01920

def screenB552400Rows01920_01984 : List CellEndpoint := screenB552400Rows01920_01952++screenB552400Rows01952_01984
theorem screenB552400Block01920_01984 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01920 screenB552400Boundary01984 screenB552400Rows01920_01984 :=
  screenB552400Block01920_01952.append screenB552400Block01952_01984

def screenB552400Rows01984_02048 : List CellEndpoint := screenB552400Rows01984_02016++screenB552400Rows02016_02048
theorem screenB552400Block01984_02048 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01984 screenB552400Boundary02048 screenB552400Rows01984_02048 :=
  screenB552400Block01984_02016.append screenB552400Block02016_02048

def screenB552400Rows01920_02048 : List CellEndpoint := screenB552400Rows01920_01984++screenB552400Rows01984_02048
theorem screenB552400Block01920_02048 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01920 screenB552400Boundary02048 screenB552400Rows01920_02048 :=
  screenB552400Block01920_01984.append screenB552400Block01984_02048

def screenB552400Rows01792_02048 : List CellEndpoint := screenB552400Rows01792_01920++screenB552400Rows01920_02048
theorem screenB552400Block01792_02048 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01792 screenB552400Boundary02048 screenB552400Rows01792_02048 :=
  screenB552400Block01792_01920.append screenB552400Block01920_02048

def screenB552400Rows01536_02048 : List CellEndpoint := screenB552400Rows01536_01792++screenB552400Rows01792_02048
theorem screenB552400Block01536_02048 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01536 screenB552400Boundary02048 screenB552400Rows01536_02048 :=
  screenB552400Block01536_01792.append screenB552400Block01792_02048

def screenB552400Rows01024_02048 : List CellEndpoint := screenB552400Rows01024_01536++screenB552400Rows01536_02048
theorem screenB552400Block01024_02048 : GridCertificateBlock screenB552400Parameters screenB552400Boundary01024 screenB552400Boundary02048 screenB552400Rows01024_02048 :=
  screenB552400Block01024_01536.append screenB552400Block01536_02048

end V8.RealModel.ScreenGrid
