import V8Math.ScreenB546400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenB546400Rows01024_01056 : List CellEndpoint := [
  ⟨4763411,4980793⟩,
  ⟨4763017,4980415⟩,
  ⟨4762624,4980038⟩,
  ⟨4762232,4979661⟩,
  ⟨4761839,4979284⟩,
  ⟨4761447,4978908⟩,
  ⟨4761056,4978532⟩,
  ⟨4760665,4978156⟩,
  ⟨4760274,4977780⟩,
  ⟨4759883,4977405⟩,
  ⟨4759493,4977031⟩,
  ⟨4759103,4976656⟩,
  ⟨4758713,4976282⟩,
  ⟨4758324,4975909⟩,
  ⟨4757935,4975535⟩,
  ⟨4757547,4975162⟩,
  ⟨4757159,4974789⟩,
  ⟨4756771,4974417⟩,
  ⟨4756384,4974045⟩,
  ⟨4755996,4973673⟩,
  ⟨4755610,4973302⟩,
  ⟨4755223,4972931⟩,
  ⟨4754837,4972560⟩,
  ⟨4754451,4972190⟩,
  ⟨4754066,4971820⟩,
  ⟨4753681,4971450⟩,
  ⟨4753296,4971081⟩,
  ⟨4752912,4970712⟩,
  ⟨4752528,4970343⟩,
  ⟨4752144,4969974⟩,
  ⟨4751760,4969606⟩,
  ⟨4751377,4969238⟩
]

theorem screenB546400Block01024_01056 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01024 screenB546400Boundary01056 screenB546400Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1024 screenB546400Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01056_01088 : List CellEndpoint := [
  ⟨4750995,4968871⟩,
  ⟨4750612,4968504⟩,
  ⟨4750230,4968137⟩,
  ⟨4749848,4967771⟩,
  ⟨4749467,4967404⟩,
  ⟨4749086,4967039⟩,
  ⟨4748705,4966673⟩,
  ⟨4748325,4966308⟩,
  ⟨4747945,4965943⟩,
  ⟨4747565,4965578⟩,
  ⟨4747186,4965214⟩,
  ⟨4746807,4964850⟩,
  ⟨4746428,4964486⟩,
  ⟨4746049,4964123⟩,
  ⟨4745671,4963760⟩,
  ⟨4745293,4963397⟩,
  ⟨4744916,4963035⟩,
  ⟨4744539,4962673⟩,
  ⟨4744162,4962311⟩,
  ⟨4743785,4961950⟩,
  ⟨4743409,4961589⟩,
  ⟨4743033,4961228⟩,
  ⟨4742658,4960867⟩,
  ⟨4742283,4960507⟩,
  ⟨4741908,4960147⟩,
  ⟨4741533,4959788⟩,
  ⟨4741159,4959429⟩,
  ⟨4740785,4959070⟩,
  ⟨4740411,4958711⟩,
  ⟨4740038,4958353⟩,
  ⟨4739665,4957995⟩,
  ⟨4739292,4957637⟩
]

theorem screenB546400Block01056_01088 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01056 screenB546400Boundary01088 screenB546400Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1056 screenB546400Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01088_01120 : List CellEndpoint := [
  ⟨4738920,4957279⟩,
  ⟨4738548,4956922⟩,
  ⟨4738176,4956565⟩,
  ⟨4737805,4956209⟩,
  ⟨4737434,4955853⟩,
  ⟨4737063,4955497⟩,
  ⟨4736693,4955141⟩,
  ⟨4736322,4954786⟩,
  ⟨4735953,4954431⟩,
  ⟨4735583,4954076⟩,
  ⟨4735214,4953722⟩,
  ⟨4734845,4953368⟩,
  ⟨4734476,4953014⟩,
  ⟨4734108,4952660⟩,
  ⟨4733740,4952307⟩,
  ⟨4733372,4951954⟩,
  ⟨4733005,4951602⟩,
  ⟨4732638,4951249⟩,
  ⟨4732271,4950897⟩,
  ⟨4731905,4950546⟩,
  ⟨4731538,4950194⟩,
  ⟨4731173,4949843⟩,
  ⟨4730807,4949492⟩,
  ⟨4730442,4949142⟩,
  ⟨4730077,4948791⟩,
  ⟨4729712,4948441⟩,
  ⟨4729348,4948092⟩,
  ⟨4728984,4947742⟩,
  ⟨4728620,4947393⟩,
  ⟨4728257,4947044⟩,
  ⟨4727893,4946696⟩,
  ⟨4727531,4946348⟩
]

theorem screenB546400Block01088_01120 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01088 screenB546400Boundary01120 screenB546400Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1088 screenB546400Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01120_01152 : List CellEndpoint := [
  ⟨4727168,4946000⟩,
  ⟨4726806,4945652⟩,
  ⟨4726444,4945305⟩,
  ⟨4726082,4944957⟩,
  ⟨4725721,4944611⟩,
  ⟨4725360,4944264⟩,
  ⟨4724999,4943918⟩,
  ⟨4724638,4943572⟩,
  ⟨4724278,4943226⟩,
  ⟨4723918,4942881⟩,
  ⟨4723559,4942536⟩,
  ⟨4723199,4942191⟩,
  ⟨4722840,4941847⟩,
  ⟨4722482,4941502⟩,
  ⟨4722123,4941158⟩,
  ⟨4721765,4940815⟩,
  ⟨4721407,4940471⟩,
  ⟨4721050,4940128⟩,
  ⟨4720692,4939785⟩,
  ⟨4720335,4939443⟩,
  ⟨4719979,4939100⟩,
  ⟨4719622,4938758⟩,
  ⟨4719266,4938417⟩,
  ⟨4718910,4938075⟩,
  ⟨4718555,4937734⟩,
  ⟨4718200,4937393⟩,
  ⟨4717845,4937053⟩,
  ⟨4717490,4936712⟩,
  ⟨4717135,4936372⟩,
  ⟨4716781,4936032⟩,
  ⟨4716428,4935693⟩,
  ⟨4716074,4935354⟩
]

theorem screenB546400Block01120_01152 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01120 screenB546400Boundary01152 screenB546400Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1120 screenB546400Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01152_01184 : List CellEndpoint := [
  ⟨4715721,4935015⟩,
  ⟨4715368,4934676⟩,
  ⟨4715015,4934337⟩,
  ⟨4714663,4933999⟩,
  ⟨4714310,4933661⟩,
  ⟨4713958,4933324⟩,
  ⟨4713607,4932986⟩,
  ⟨4713256,4932649⟩,
  ⟨4712905,4932313⟩,
  ⟨4712554,4931976⟩,
  ⟨4712203,4931640⟩,
  ⟨4711853,4931304⟩,
  ⟨4711503,4930968⟩,
  ⟨4711154,4930633⟩,
  ⟨4710804,4930297⟩,
  ⟨4710455,4929962⟩,
  ⟨4710106,4929628⟩,
  ⟨4709758,4929293⟩,
  ⟨4709409,4928959⟩,
  ⟨4709061,4928625⟩,
  ⟨4708714,4928292⟩,
  ⟨4708366,4927958⟩,
  ⟨4708019,4927625⟩,
  ⟨4707672,4927292⟩,
  ⟨4707325,4926960⟩,
  ⟨4706979,4926628⟩,
  ⟨4706633,4926296⟩,
  ⟨4706287,4925964⟩,
  ⟨4705942,4925632⟩,
  ⟨4705596,4925301⟩,
  ⟨4705251,4924970⟩,
  ⟨4704907,4924639⟩
]

theorem screenB546400Block01152_01184 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01152 screenB546400Boundary01184 screenB546400Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1152 screenB546400Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01184_01216 : List CellEndpoint := [
  ⟨4704562,4924309⟩,
  ⟨4704218,4923979⟩,
  ⟨4703874,4923649⟩,
  ⟨4703530,4923319⟩,
  ⟨4703187,4922989⟩,
  ⟨4702844,4922660⟩,
  ⟨4702501,4922331⟩,
  ⟨4702158,4922003⟩,
  ⟨4701816,4921674⟩,
  ⟨4701474,4921346⟩,
  ⟨4701132,4921018⟩,
  ⟨4700790,4920690⟩,
  ⟨4700449,4920363⟩,
  ⟨4700108,4920036⟩,
  ⟨4699767,4919709⟩,
  ⟨4699427,4919382⟩,
  ⟨4699086,4919056⟩,
  ⟨4698746,4918730⟩,
  ⟨4698406,4918404⟩,
  ⟨4698067,4918078⟩,
  ⟨4697728,4917753⟩,
  ⟨4697389,4917428⟩,
  ⟨4697050,4917103⟩,
  ⟨4696712,4916778⟩,
  ⟨4696373,4916454⟩,
  ⟨4696036,4916130⟩,
  ⟨4695698,4915806⟩,
  ⟨4695360,4915482⟩,
  ⟨4695023,4915159⟩,
  ⟨4694686,4914836⟩,
  ⟨4694350,4914513⟩,
  ⟨4694013,4914190⟩
]

theorem screenB546400Block01184_01216 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01184 screenB546400Boundary01216 screenB546400Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1184 screenB546400Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01216_01248 : List CellEndpoint := [
  ⟨4693677,4913868⟩,
  ⟨4693341,4913545⟩,
  ⟨4693006,4913223⟩,
  ⟨4692670,4912902⟩,
  ⟨4692335,4912580⟩,
  ⟨4692000,4912259⟩,
  ⟨4691666,4911938⟩,
  ⟨4691331,4911617⟩,
  ⟨4690997,4911297⟩,
  ⟨4690663,4910977⟩,
  ⟨4690330,4910657⟩,
  ⟨4689996,4910337⟩,
  ⟨4689663,4910018⟩,
  ⟨4689330,4909698⟩,
  ⟨4688998,4909379⟩,
  ⟨4688665,4909061⟩,
  ⟨4688333,4908742⟩,
  ⟨4688001,4908424⟩,
  ⟨4687670,4908106⟩,
  ⟨4687338,4907788⟩,
  ⟨4687007,4907470⟩,
  ⟨4686676,4907153⟩,
  ⟨4686345,4906836⟩,
  ⟨4686015,4906519⟩,
  ⟨4685685,4906202⟩,
  ⟨4685355,4905886⟩,
  ⟨4685025,4905570⟩,
  ⟨4684696,4905254⟩,
  ⟨4684367,4904938⟩,
  ⟨4684038,4904623⟩,
  ⟨4683709,4904307⟩,
  ⟨4683381,4903992⟩
]

theorem screenB546400Block01216_01248 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01216 screenB546400Boundary01248 screenB546400Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1216 screenB546400Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01248_01280 : List CellEndpoint := [
  ⟨4683052,4903678⟩,
  ⟨4682724,4903363⟩,
  ⟨4682397,4903049⟩,
  ⟨4682069,4902735⟩,
  ⟨4681742,4902421⟩,
  ⟨4681415,4902107⟩,
  ⟨4681088,4901794⟩,
  ⟨4680762,4901481⟩,
  ⟨4680435,4901168⟩,
  ⟨4680109,4900855⟩,
  ⟨4679783,4900543⟩,
  ⟨4679458,4900231⟩,
  ⟨4679132,4899919⟩,
  ⟨4678807,4899607⟩,
  ⟨4678482,4899295⟩,
  ⟨4678158,4898984⟩,
  ⟨4677833,4898673⟩,
  ⟨4677509,4898362⟩,
  ⟨4677185,4898052⟩,
  ⟨4676862,4897741⟩,
  ⟨4676538,4897431⟩,
  ⟨4676215,4897121⟩,
  ⟨4675892,4896812⟩,
  ⟨4675569,4896502⟩,
  ⟨4675247,4896193⟩,
  ⟨4674924,4895884⟩,
  ⟨4674602,4895575⟩,
  ⟨4674280,4895266⟩,
  ⟨4673959,4894958⟩,
  ⟨4673637,4894650⟩,
  ⟨4673316,4894342⟩,
  ⟨4672995,4894034⟩
]

theorem screenB546400Block01248_01280 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01248 screenB546400Boundary01280 screenB546400Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1248 screenB546400Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01280_01312 : List CellEndpoint := [
  ⟨4672675,4893727⟩,
  ⟨4672354,4893420⟩,
  ⟨4672034,4893113⟩,
  ⟨4671714,4892806⟩,
  ⟨4671394,4892499⟩,
  ⟨4671075,4892193⟩,
  ⟨4670756,4891887⟩,
  ⟨4670436,4891581⟩,
  ⟨4670118,4891275⟩,
  ⟨4669799,4890970⟩,
  ⟨4669481,4890664⟩,
  ⟨4669162,4890359⟩,
  ⟨4668845,4890055⟩,
  ⟨4668527,4889750⟩,
  ⟨4668209,4889446⟩,
  ⟨4667892,4889141⟩,
  ⟨4667575,4888837⟩,
  ⟨4667258,4888534⟩,
  ⟨4666942,4888230⟩,
  ⟨4666625,4887927⟩,
  ⟨4666309,4887624⟩,
  ⟨4665993,4887321⟩,
  ⟨4665678,4887018⟩,
  ⟨4665362,4886716⟩,
  ⟨4665047,4886414⟩,
  ⟨4664732,4886112⟩,
  ⟨4664417,4885810⟩,
  ⟨4664102,4885508⟩,
  ⟨4663788,4885207⟩,
  ⟨4663474,4884906⟩,
  ⟨4663160,4884605⟩,
  ⟨4662846,4884304⟩
]

theorem screenB546400Block01280_01312 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01280 screenB546400Boundary01312 screenB546400Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1280 screenB546400Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01312_01344 : List CellEndpoint := [
  ⟨4662533,4884004⟩,
  ⟨4662219,4883703⟩,
  ⟨4661906,4883403⟩,
  ⟨4661594,4883103⟩,
  ⟨4661281,4882804⟩,
  ⟨4660969,4882504⟩,
  ⟨4660656,4882205⟩,
  ⟨4660344,4881906⟩,
  ⟨4660033,4881607⟩,
  ⟨4659721,4881308⟩,
  ⟨4659410,4881010⟩,
  ⟨4659099,4880712⟩,
  ⟨4658788,4880414⟩,
  ⟨4658477,4880116⟩,
  ⟨4658167,4879818⟩,
  ⟨4657857,4879521⟩,
  ⟨4657547,4879224⟩,
  ⟨4657237,4878927⟩,
  ⟨4656927,4878630⟩,
  ⟨4656618,4878334⟩,
  ⟨4656309,4878037⟩,
  ⟨4656000,4877741⟩,
  ⟨4655691,4877445⟩,
  ⟨4655382,4877150⟩,
  ⟨4655074,4876854⟩,
  ⟨4654766,4876559⟩,
  ⟨4654458,4876264⟩,
  ⟨4654150,4875969⟩,
  ⟨4653843,4875674⟩,
  ⟨4653536,4875379⟩,
  ⟨4653229,4875085⟩,
  ⟨4652922,4874791⟩
]

theorem screenB546400Block01312_01344 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01312 screenB546400Boundary01344 screenB546400Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1312 screenB546400Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01344_01376 : List CellEndpoint := [
  ⟨4652615,4874497⟩,
  ⟨4652309,4874204⟩,
  ⟨4652003,4873910⟩,
  ⟨4651697,4873617⟩,
  ⟨4651391,4873324⟩,
  ⟨4651085,4873031⟩,
  ⟨4650780,4872738⟩,
  ⟨4650475,4872446⟩,
  ⟨4650170,4872153⟩,
  ⟨4649865,4871861⟩,
  ⟨4649560,4871569⟩,
  ⟨4649256,4871278⟩,
  ⟨4648952,4870986⟩,
  ⟨4648648,4870695⟩,
  ⟨4648344,4870404⟩,
  ⟨4648041,4870113⟩,
  ⟨4647737,4869822⟩,
  ⟨4647434,4869532⟩,
  ⟨4647131,4869241⟩,
  ⟨4646829,4868951⟩,
  ⟨4646526,4868661⟩,
  ⟨4646224,4868372⟩,
  ⟨4645922,4868082⟩,
  ⟨4645620,4867793⟩,
  ⟨4645318,4867504⟩,
  ⟨4645017,4867215⟩,
  ⟨4644716,4866926⟩,
  ⟨4644414,4866638⟩,
  ⟨4644114,4866349⟩,
  ⟨4643813,4866061⟩,
  ⟨4643512,4865773⟩,
  ⟨4643212,4865485⟩
]

theorem screenB546400Block01344_01376 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01344 screenB546400Boundary01376 screenB546400Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1344 screenB546400Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01376_01408 : List CellEndpoint := [
  ⟨4642912,4865198⟩,
  ⟨4642612,4864911⟩,
  ⟨4642313,4864623⟩,
  ⟨4642013,4864336⟩,
  ⟨4641714,4864050⟩,
  ⟨4641415,4863763⟩,
  ⟨4641116,4863477⟩,
  ⟨4640817,4863190⟩,
  ⟨4640519,4862904⟩,
  ⟨4640220,4862618⟩,
  ⟨4639922,4862333⟩,
  ⟨4639624,4862047⟩,
  ⟨4639327,4861762⟩,
  ⟨4639029,4861477⟩,
  ⟨4638732,4861192⟩,
  ⟨4638435,4860907⟩,
  ⟨4638138,4860623⟩,
  ⟨4637841,4860339⟩,
  ⟨4637545,4860055⟩,
  ⟨4637248,4859771⟩,
  ⟨4636952,4859487⟩,
  ⟨4636656,4859203⟩,
  ⟨4636360,4858920⟩,
  ⟨4636065,4858637⟩,
  ⟨4635770,4858354⟩,
  ⟨4635474,4858071⟩,
  ⟨4635179,4857788⟩,
  ⟨4634885,4857506⟩,
  ⟨4634590,4857224⟩,
  ⟨4634296,4856941⟩,
  ⟨4634002,4856660⟩,
  ⟨4633708,4856378⟩
]

theorem screenB546400Block01376_01408 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01376 screenB546400Boundary01408 screenB546400Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1376 screenB546400Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01408_01440 : List CellEndpoint := [
  ⟨4633414,4856096⟩,
  ⟨4633120,4855815⟩,
  ⟨4632827,4855534⟩,
  ⟨4632533,4855253⟩,
  ⟨4632240,4854972⟩,
  ⟨4631947,4854692⟩,
  ⟨4631655,4854411⟩,
  ⟨4631362,4854131⟩,
  ⟨4631070,4853851⟩,
  ⟨4630778,4853571⟩,
  ⟨4630486,4853291⟩,
  ⟨4630194,4853012⟩,
  ⟨4629903,4852733⟩,
  ⟨4629611,4852453⟩,
  ⟨4629320,4852174⟩,
  ⟨4629029,4851896⟩,
  ⟨4628739,4851617⟩,
  ⟨4628448,4851339⟩,
  ⟨4628158,4851060⟩,
  ⟨4627867,4850782⟩,
  ⟨4627577,4850505⟩,
  ⟨4627287,4850227⟩,
  ⟨4626998,4849949⟩,
  ⟨4626708,4849672⟩,
  ⟨4626419,4849395⟩,
  ⟨4626130,4849118⟩,
  ⟨4625841,4848841⟩,
  ⟨4625552,4848565⟩,
  ⟨4625264,4848288⟩,
  ⟨4624975,4848012⟩,
  ⟨4624687,4847736⟩,
  ⟨4624399,4847460⟩
]

theorem screenB546400Block01408_01440 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01408 screenB546400Boundary01440 screenB546400Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1408 screenB546400Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01440_01472 : List CellEndpoint := [
  ⟨4624111,4847184⟩,
  ⟨4623824,4846909⟩,
  ⟨4623536,4846633⟩,
  ⟨4623249,4846358⟩,
  ⟨4622962,4846083⟩,
  ⟨4622675,4845808⟩,
  ⟨4622388,4845533⟩,
  ⟨4622102,4845259⟩,
  ⟨4621815,4844985⟩,
  ⟨4621529,4844711⟩,
  ⟨4621243,4844437⟩,
  ⟨4620957,4844163⟩,
  ⟨4620672,4843889⟩,
  ⟨4620386,4843616⟩,
  ⟨4620101,4843342⟩,
  ⟨4619816,4843069⟩,
  ⟨4619531,4842796⟩,
  ⟨4619246,4842524⟩,
  ⟨4618962,4842251⟩,
  ⟨4618677,4841979⟩,
  ⟨4618393,4841706⟩,
  ⟨4618109,4841434⟩,
  ⟨4617825,4841162⟩,
  ⟨4617541,4840891⟩,
  ⟨4617258,4840619⟩,
  ⟨4616975,4840348⟩,
  ⟨4616691,4840077⟩,
  ⟨4616409,4839806⟩,
  ⟨4616126,4839535⟩,
  ⟨4615843,4839264⟩,
  ⟨4615561,4838993⟩,
  ⟨4615278,4838723⟩
]

theorem screenB546400Block01440_01472 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01440 screenB546400Boundary01472 screenB546400Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1440 screenB546400Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01472_01504 : List CellEndpoint := [
  ⟨4614996,4838453⟩,
  ⟨4614714,4838183⟩,
  ⟨4614433,4837913⟩,
  ⟨4614151,4837643⟩,
  ⟨4613870,4837374⟩,
  ⟨4613589,4837105⟩,
  ⟨4613308,4836835⟩,
  ⟨4613027,4836566⟩,
  ⟨4612746,4836298⟩,
  ⟨4612466,4836029⟩,
  ⟨4612185,4835760⟩,
  ⟨4611905,4835492⟩,
  ⟨4611625,4835224⟩,
  ⟨4611345,4834956⟩,
  ⟨4611066,4834688⟩,
  ⟨4610786,4834420⟩,
  ⟨4610507,4834153⟩,
  ⟨4610228,4833886⟩,
  ⟨4609949,4833618⟩,
  ⟨4609670,4833351⟩,
  ⟨4609391,4833085⟩,
  ⟨4609113,4832818⟩,
  ⟨4608835,4832551⟩,
  ⟨4608557,4832285⟩,
  ⟨4608279,4832019⟩,
  ⟨4608001,4831753⟩,
  ⟨4607723,4831487⟩,
  ⟨4607446,4831221⟩,
  ⟨4607169,4830956⟩,
  ⟨4606891,4830691⟩,
  ⟨4606615,4830425⟩,
  ⟨4606338,4830160⟩
]

theorem screenB546400Block01472_01504 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01472 screenB546400Boundary01504 screenB546400Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1472 screenB546400Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01504_01536 : List CellEndpoint := [
  ⟨4606061,4829895⟩,
  ⟨4605785,4829631⟩,
  ⟨4605509,4829366⟩,
  ⟨4605233,4829102⟩,
  ⟨4604957,4828838⟩,
  ⟨4604681,4828574⟩,
  ⟨4604405,4828310⟩,
  ⟨4604130,4828046⟩,
  ⟨4603855,4827782⟩,
  ⟨4603580,4827519⟩,
  ⟨4603305,4827256⟩,
  ⟨4603030,4826993⟩,
  ⟨4602755,4826730⟩,
  ⟨4602481,4826467⟩,
  ⟨4602207,4826204⟩,
  ⟨4601933,4825942⟩,
  ⟨4601659,4825680⟩,
  ⟨4601385,4825417⟩,
  ⟨4601112,4825155⟩,
  ⟨4600838,4824894⟩,
  ⟨4600565,4824632⟩,
  ⟨4600292,4824370⟩,
  ⟨4600019,4824109⟩,
  ⟨4599746,4823848⟩,
  ⟨4599474,4823587⟩,
  ⟨4599201,4823326⟩,
  ⟨4598929,4823065⟩,
  ⟨4598657,4822805⟩,
  ⟨4598385,4822544⟩,
  ⟨4598113,4822284⟩,
  ⟨4597841,4822024⟩,
  ⟨4597570,4821764⟩
]

theorem screenB546400Block01504_01536 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01504 screenB546400Boundary01536 screenB546400Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1504 screenB546400Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01536_01568 : List CellEndpoint := [
  ⟨4597299,4821504⟩,
  ⟨4597028,4821245⟩,
  ⟨4596757,4820985⟩,
  ⟨4596486,4820726⟩,
  ⟨4596215,4820467⟩,
  ⟨4595945,4820208⟩,
  ⟨4595674,4819949⟩,
  ⟨4595404,4819690⟩,
  ⟨4595134,4819432⟩,
  ⟨4594864,4819173⟩,
  ⟨4594595,4818915⟩,
  ⟨4594325,4818657⟩,
  ⟨4594056,4818399⟩,
  ⟨4593787,4818142⟩,
  ⟨4593517,4817884⟩,
  ⟨4593249,4817626⟩,
  ⟨4592980,4817369⟩,
  ⟨4592711,4817112⟩,
  ⟨4592443,4816855⟩,
  ⟨4592175,4816598⟩,
  ⟨4591907,4816342⟩,
  ⟨4591639,4816085⟩,
  ⟨4591371,4815829⟩,
  ⟨4591103,4815572⟩,
  ⟨4590836,4815316⟩,
  ⟨4590568,4815060⟩,
  ⟨4590301,4814805⟩,
  ⟨4590034,4814549⟩,
  ⟨4589767,4814294⟩,
  ⟨4589501,4814038⟩,
  ⟨4589234,4813783⟩,
  ⟨4588968,4813528⟩
]

theorem screenB546400Block01536_01568 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01536 screenB546400Boundary01568 screenB546400Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1536 screenB546400Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01568_01600 : List CellEndpoint := [
  ⟨4588702,4813273⟩,
  ⟨4588436,4813018⟩,
  ⟨4588170,4812764⟩,
  ⟨4587904,4812509⟩,
  ⟨4587638,4812255⟩,
  ⟨4587373,4812001⟩,
  ⟨4587108,4811747⟩,
  ⟨4586843,4811493⟩,
  ⟨4586578,4811240⟩,
  ⟨4586313,4810986⟩,
  ⟨4586048,4810733⟩,
  ⟨4585784,4810480⟩,
  ⟨4585519,4810226⟩,
  ⟨4585255,4809974⟩,
  ⟨4584991,4809721⟩,
  ⟨4584727,4809468⟩,
  ⟨4584463,4809216⟩,
  ⟨4584200,4808963⟩,
  ⟨4583936,4808711⟩,
  ⟨4583673,4808459⟩,
  ⟨4583410,4808207⟩,
  ⟨4583147,4807955⟩,
  ⟨4582884,4807704⟩,
  ⟨4582621,4807452⟩,
  ⟨4582359,4807201⟩,
  ⟨4582096,4806950⟩,
  ⟨4581834,4806699⟩,
  ⟨4581572,4806448⟩,
  ⟨4581310,4806197⟩,
  ⟨4581048,4805947⟩,
  ⟨4580787,4805696⟩,
  ⟨4580525,4805446⟩
]

theorem screenB546400Block01568_01600 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01568 screenB546400Boundary01600 screenB546400Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1568 screenB546400Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01600_01632 : List CellEndpoint := [
  ⟨4580264,4805196⟩,
  ⟨4580003,4804946⟩,
  ⟨4579742,4804696⟩,
  ⟨4579481,4804446⟩,
  ⟨4579220,4804196⟩,
  ⟨4578959,4803947⟩,
  ⟨4578699,4803698⟩,
  ⟨4578439,4803449⟩,
  ⟨4578179,4803200⟩,
  ⟨4577919,4802951⟩,
  ⟨4577659,4802702⟩,
  ⟨4577399,4802453⟩,
  ⟨4577139,4802205⟩,
  ⟨4576880,4801957⟩,
  ⟨4576621,4801708⟩,
  ⟨4576362,4801460⟩,
  ⟨4576103,4801213⟩,
  ⟨4575844,4800965⟩,
  ⟨4575585,4800717⟩,
  ⟨4575327,4800470⟩,
  ⟨4575068,4800223⟩,
  ⟨4574810,4799975⟩,
  ⟨4574552,4799728⟩,
  ⟨4574294,4799481⟩,
  ⟨4574036,4799235⟩,
  ⟨4573779,4798988⟩,
  ⟨4573521,4798742⟩,
  ⟨4573264,4798495⟩,
  ⟨4573006,4798249⟩,
  ⟨4572749,4798003⟩,
  ⟨4572492,4797757⟩,
  ⟨4572236,4797511⟩
]

theorem screenB546400Block01600_01632 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01600 screenB546400Boundary01632 screenB546400Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1600 screenB546400Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01632_01664 : List CellEndpoint := [
  ⟨4571979,4797266⟩,
  ⟨4571723,4797020⟩,
  ⟨4571466,4796775⟩,
  ⟨4571210,4796530⟩,
  ⟨4570954,4796285⟩,
  ⟨4570698,4796040⟩,
  ⟨4570442,4795795⟩,
  ⟨4570187,4795550⟩,
  ⟨4569931,4795306⟩,
  ⟨4569676,4795061⟩,
  ⟨4569421,4794817⟩,
  ⟨4569165,4794573⟩,
  ⟨4568911,4794329⟩,
  ⟨4568656,4794085⟩,
  ⟨4568401,4793841⟩,
  ⟨4568147,4793598⟩,
  ⟨4567892,4793355⟩,
  ⟨4567638,4793111⟩,
  ⟨4567384,4792868⟩,
  ⟨4567130,4792625⟩,
  ⟨4566876,4792382⟩,
  ⟨4566623,4792139⟩,
  ⟨4566369,4791897⟩,
  ⟨4566116,4791654⟩,
  ⟨4565862,4791412⟩,
  ⟨4565609,4791170⟩,
  ⟨4565356,4790928⟩,
  ⟨4565104,4790686⟩,
  ⟨4564851,4790444⟩,
  ⟨4564598,4790202⟩,
  ⟨4564346,4789961⟩,
  ⟨4564094,4789719⟩
]

theorem screenB546400Block01632_01664 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01632 screenB546400Boundary01664 screenB546400Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1632 screenB546400Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01664_01696 : List CellEndpoint := [
  ⟨4563842,4789478⟩,
  ⟨4563590,4789237⟩,
  ⟨4563338,4788996⟩,
  ⟨4563086,4788755⟩,
  ⟨4562835,4788514⟩,
  ⟨4562583,4788274⟩,
  ⟨4562332,4788033⟩,
  ⟨4562081,4787793⟩,
  ⟨4561830,4787553⟩,
  ⟨4561579,4787313⟩,
  ⟨4561328,4787073⟩,
  ⟨4561077,4786833⟩,
  ⟨4560827,4786593⟩,
  ⟨4560577,4786354⟩,
  ⟨4560326,4786114⟩,
  ⟨4560076,4785875⟩,
  ⟨4559826,4785636⟩,
  ⟨4559577,4785397⟩,
  ⟨4559327,4785158⟩,
  ⟨4559077,4784919⟩,
  ⟨4558828,4784681⟩,
  ⟨4558579,4784442⟩,
  ⟨4558330,4784204⟩,
  ⟨4558081,4783966⟩,
  ⟨4557832,4783727⟩,
  ⟨4557583,4783489⟩,
  ⟨4557335,4783252⟩,
  ⟨4557086,4783014⟩,
  ⟨4556838,4782776⟩,
  ⟨4556590,4782539⟩,
  ⟨4556342,4782302⟩,
  ⟨4556094,4782064⟩
]

theorem screenB546400Block01664_01696 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01664 screenB546400Boundary01696 screenB546400Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1664 screenB546400Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01696_01728 : List CellEndpoint := [
  ⟨4555846,4781827⟩,
  ⟨4555598,4781590⟩,
  ⟨4555351,4781354⟩,
  ⟨4555104,4781117⟩,
  ⟨4554856,4780880⟩,
  ⟨4554609,4780644⟩,
  ⟨4554362,4780408⟩,
  ⟨4554115,4780171⟩,
  ⟨4553869,4779935⟩,
  ⟨4553622,4779700⟩,
  ⟨4553376,4779464⟩,
  ⟨4553129,4779228⟩,
  ⟨4552883,4778993⟩,
  ⟨4552637,4778757⟩,
  ⟨4552391,4778522⟩,
  ⟨4552146,4778287⟩,
  ⟨4551900,4778052⟩,
  ⟨4551654,4777817⟩,
  ⟨4551409,4777582⟩,
  ⟨4551164,4777347⟩,
  ⟨4550919,4777113⟩,
  ⟨4550674,4776879⟩,
  ⟨4550429,4776644⟩,
  ⟨4550184,4776410⟩,
  ⟨4549939,4776176⟩,
  ⟨4549695,4775942⟩,
  ⟨4549451,4775708⟩,
  ⟨4549206,4775475⟩,
  ⟨4548962,4775241⟩,
  ⟨4548718,4775008⟩,
  ⟨4548475,4774775⟩,
  ⟨4548231,4774542⟩
]

theorem screenB546400Block01696_01728 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01696 screenB546400Boundary01728 screenB546400Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1696 screenB546400Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01728_01760 : List CellEndpoint := [
  ⟨4547987,4774309⟩,
  ⟨4547744,4774076⟩,
  ⟨4547501,4773843⟩,
  ⟨4547257,4773610⟩,
  ⟨4547014,4773378⟩,
  ⟨4546771,4773145⟩,
  ⟨4546529,4772913⟩,
  ⟨4546286,4772681⟩,
  ⟨4546043,4772449⟩,
  ⟨4545801,4772217⟩,
  ⟨4545559,4771985⟩,
  ⟨4545317,4771754⟩,
  ⟨4545075,4771522⟩,
  ⟨4544833,4771291⟩,
  ⟨4544591,4771059⟩,
  ⟨4544349,4770828⟩,
  ⟨4544108,4770597⟩,
  ⟨4543866,4770366⟩,
  ⟨4543625,4770135⟩,
  ⟨4543384,4769905⟩,
  ⟨4543143,4769674⟩,
  ⟨4542902,4769444⟩,
  ⟨4542661,4769213⟩,
  ⟨4542421,4768983⟩,
  ⟨4542180,4768753⟩,
  ⟨4541940,4768523⟩,
  ⟨4541699,4768293⟩,
  ⟨4541459,4768064⟩,
  ⟨4541219,4767834⟩,
  ⟨4540979,4767605⟩,
  ⟨4540740,4767375⟩,
  ⟨4540500,4767146⟩
]

theorem screenB546400Block01728_01760 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01728 screenB546400Boundary01760 screenB546400Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1728 screenB546400Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01760_01792 : List CellEndpoint := [
  ⟨4540260,4766917⟩,
  ⟨4540021,4766688⟩,
  ⟨4539782,4766459⟩,
  ⟨4539543,4766230⟩,
  ⟨4539304,4766002⟩,
  ⟨4539065,4765773⟩,
  ⟨4538826,4765545⟩,
  ⟨4538587,4765317⟩,
  ⟨4538349,4765088⟩,
  ⟨4538110,4764860⟩,
  ⟨4537872,4764633⟩,
  ⟨4537634,4764405⟩,
  ⟨4537396,4764177⟩,
  ⟨4537158,4763950⟩,
  ⟨4536920,4763722⟩,
  ⟨4536683,4763495⟩,
  ⟨4536445,4763268⟩,
  ⟨4536208,4763040⟩,
  ⟨4535970,4762814⟩,
  ⟨4535733,4762587⟩,
  ⟨4535496,4762360⟩,
  ⟨4535259,4762133⟩,
  ⟨4535022,4761907⟩,
  ⟨4534786,4761680⟩,
  ⟨4534549,4761454⟩,
  ⟨4534313,4761228⟩,
  ⟨4534076,4761002⟩,
  ⟨4533840,4760776⟩,
  ⟨4533604,4760550⟩,
  ⟨4533368,4760325⟩,
  ⟨4533132,4760099⟩,
  ⟨4532897,4759874⟩
]

theorem screenB546400Block01760_01792 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01760 screenB546400Boundary01792 screenB546400Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1760 screenB546400Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01792_01824 : List CellEndpoint := [
  ⟨4532661,4759648⟩,
  ⟨4532426,4759423⟩,
  ⟨4532190,4759198⟩,
  ⟨4531955,4758973⟩,
  ⟨4531720,4758748⟩,
  ⟨4531485,4758523⟩,
  ⟨4531250,4758299⟩,
  ⟨4531015,4758074⟩,
  ⟨4530781,4757850⟩,
  ⟨4530546,4757626⟩,
  ⟨4530312,4757401⟩,
  ⟨4530077,4757177⟩,
  ⟨4529843,4756953⟩,
  ⟨4529609,4756730⟩,
  ⟨4529375,4756506⟩,
  ⟨4529141,4756282⟩,
  ⟨4528908,4756059⟩,
  ⟨4528674,4755835⟩,
  ⟨4528441,4755612⟩,
  ⟨4528207,4755389⟩,
  ⟨4527974,4755166⟩,
  ⟨4527741,4754943⟩,
  ⟨4527508,4754720⟩,
  ⟨4527275,4754497⟩,
  ⟨4527042,4754275⟩,
  ⟨4526810,4754052⟩,
  ⟨4526577,4753830⟩,
  ⟨4526345,4753608⟩,
  ⟨4526113,4753386⟩,
  ⟨4525880,4753164⟩,
  ⟨4525648,4752942⟩,
  ⟨4525416,4752720⟩
]

theorem screenB546400Block01792_01824 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01792 screenB546400Boundary01824 screenB546400Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1792 screenB546400Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01824_01856 : List CellEndpoint := [
  ⟨4525185,4752498⟩,
  ⟨4524953,4752277⟩,
  ⟨4524721,4752055⟩,
  ⟨4524490,4751834⟩,
  ⟨4524258,4751613⟩,
  ⟨4524027,4751392⟩,
  ⟨4523796,4751170⟩,
  ⟨4523565,4750950⟩,
  ⟨4523334,4750729⟩,
  ⟨4523103,4750508⟩,
  ⟨4522873,4750288⟩,
  ⟨4522642,4750067⟩,
  ⟨4522412,4749847⟩,
  ⟨4522181,4749626⟩,
  ⟨4521951,4749406⟩,
  ⟨4521721,4749186⟩,
  ⟨4521491,4748966⟩,
  ⟨4521261,4748747⟩,
  ⟨4521032,4748527⟩,
  ⟨4520802,4748307⟩,
  ⟨4520572,4748088⟩,
  ⟨4520343,4747869⟩,
  ⟨4520114,4747649⟩,
  ⟨4519884,4747430⟩,
  ⟨4519655,4747211⟩,
  ⟨4519426,4746992⟩,
  ⟨4519198,4746773⟩,
  ⟨4518969,4746555⟩,
  ⟨4518740,4746336⟩,
  ⟨4518512,4746118⟩,
  ⟨4518283,4745899⟩,
  ⟨4518055,4745681⟩
]

theorem screenB546400Block01824_01856 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01824 screenB546400Boundary01856 screenB546400Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1824 screenB546400Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01856_01888 : List CellEndpoint := [
  ⟨4517827,4745463⟩,
  ⟨4517599,4745245⟩,
  ⟨4517371,4745027⟩,
  ⟨4517143,4744809⟩,
  ⟨4516915,4744591⟩,
  ⟨4516688,4744374⟩,
  ⟨4516460,4744156⟩,
  ⟨4516233,4743939⟩,
  ⟨4516006,4743721⟩,
  ⟨4515779,4743504⟩,
  ⟨4515551,4743287⟩,
  ⟨4515325,4743070⟩,
  ⟨4515098,4742853⟩,
  ⟨4514871,4742637⟩,
  ⟨4514644,4742420⟩,
  ⟨4514418,4742203⟩,
  ⟨4514192,4741987⟩,
  ⟨4513965,4741771⟩,
  ⟨4513739,4741554⟩,
  ⟨4513513,4741338⟩,
  ⟨4513287,4741122⟩,
  ⟨4513061,4740906⟩,
  ⟨4512836,4740690⟩,
  ⟨4512610,4740475⟩,
  ⟨4512384,4740259⟩,
  ⟨4512159,4740044⟩,
  ⟨4511934,4739828⟩,
  ⟨4511709,4739613⟩,
  ⟨4511483,4739398⟩,
  ⟨4511259,4739183⟩,
  ⟨4511034,4738968⟩,
  ⟨4510809,4738753⟩
]

theorem screenB546400Block01856_01888 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01856 screenB546400Boundary01888 screenB546400Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1856 screenB546400Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01888_01920 : List CellEndpoint := [
  ⟨4510584,4738538⟩,
  ⟨4510360,4738324⟩,
  ⟨4510135,4738109⟩,
  ⟨4509911,4737895⟩,
  ⟨4509687,4737680⟩,
  ⟨4509463,4737466⟩,
  ⟨4509239,4737252⟩,
  ⟨4509015,4737038⟩,
  ⟨4508791,4736824⟩,
  ⟨4508568,4736610⟩,
  ⟨4508344,4736396⟩,
  ⟨4508121,4736183⟩,
  ⟨4507897,4735969⟩,
  ⟨4507674,4735756⟩,
  ⟨4507451,4735543⟩,
  ⟨4507228,4735329⟩,
  ⟨4507005,4735116⟩,
  ⟨4506782,4734903⟩,
  ⟨4506559,4734690⟩,
  ⟨4506337,4734478⟩,
  ⟨4506114,4734265⟩,
  ⟨4505892,4734052⟩,
  ⟨4505670,4733840⟩,
  ⟨4505448,4733628⟩,
  ⟨4505226,4733415⟩,
  ⟨4505004,4733203⟩,
  ⟨4504782,4732991⟩,
  ⟨4504560,4732779⟩,
  ⟨4504338,4732567⟩,
  ⟨4504117,4732356⟩,
  ⟨4503895,4732144⟩,
  ⟨4503674,4731932⟩
]

theorem screenB546400Block01888_01920 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01888 screenB546400Boundary01920 screenB546400Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1888 screenB546400Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01920_01952 : List CellEndpoint := [
  ⟨4503453,4731721⟩,
  ⟨4503232,4731510⟩,
  ⟨4503011,4731298⟩,
  ⟨4502790,4731087⟩,
  ⟨4502569,4730876⟩,
  ⟨4502348,4730665⟩,
  ⟨4502128,4730454⟩,
  ⟨4501907,4730244⟩,
  ⟨4501687,4730033⟩,
  ⟨4501467,4729822⟩,
  ⟨4501247,4729612⟩,
  ⟨4501027,4729402⟩,
  ⟨4500807,4729191⟩,
  ⟨4500587,4728981⟩,
  ⟨4500367,4728771⟩,
  ⟨4500147,4728561⟩,
  ⟨4499928,4728351⟩,
  ⟨4499708,4728142⟩,
  ⟨4499489,4727932⟩,
  ⟨4499270,4727722⟩,
  ⟨4499051,4727513⟩,
  ⟨4498832,4727304⟩,
  ⟨4498613,4727094⟩,
  ⟨4498394,4726885⟩,
  ⟨4498175,4726676⟩,
  ⟨4497957,4726467⟩,
  ⟨4497738,4726258⟩,
  ⟨4497520,4726050⟩,
  ⟨4497301,4725841⟩,
  ⟨4497083,4725632⟩,
  ⟨4496865,4725424⟩,
  ⟨4496647,4725216⟩
]

theorem screenB546400Block01920_01952 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01920 screenB546400Boundary01952 screenB546400Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1920 screenB546400Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01952_01984 : List CellEndpoint := [
  ⟨4496429,4725007⟩,
  ⟨4496211,4724799⟩,
  ⟨4495994,4724591⟩,
  ⟨4495776,4724383⟩,
  ⟨4495559,4724175⟩,
  ⟨4495341,4723968⟩,
  ⟨4495124,4723760⟩,
  ⟨4494907,4723552⟩,
  ⟨4494690,4723345⟩,
  ⟨4494473,4723137⟩,
  ⟨4494256,4722930⟩,
  ⟨4494039,4722723⟩,
  ⟨4493822,4722516⟩,
  ⟨4493606,4722309⟩,
  ⟨4493389,4722102⟩,
  ⟨4493173,4721895⟩,
  ⟨4492957,4721688⟩,
  ⟨4492740,4721482⟩,
  ⟨4492524,4721275⟩,
  ⟨4492308,4721069⟩,
  ⟨4492093,4720863⟩,
  ⟨4491877,4720656⟩,
  ⟨4491661,4720450⟩,
  ⟨4491445,4720244⟩,
  ⟨4491230,4720038⟩,
  ⟨4491015,4719832⟩,
  ⟨4490799,4719627⟩,
  ⟨4490584,4719421⟩,
  ⟨4490369,4719216⟩,
  ⟨4490154,4719010⟩,
  ⟨4489939,4718805⟩,
  ⟨4489724,4718599⟩
]

theorem screenB546400Block01952_01984 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01952 screenB546400Boundary01984 screenB546400Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1952 screenB546400Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01984_02016 : List CellEndpoint := [
  ⟨4489510,4718394⟩,
  ⟨4489295,4718189⟩,
  ⟨4489081,4717984⟩,
  ⟨4488866,4717779⟩,
  ⟨4488652,4717575⟩,
  ⟨4488438,4717370⟩,
  ⟨4488224,4717165⟩,
  ⟨4488010,4716961⟩,
  ⟨4487796,4716756⟩,
  ⟨4487582,4716552⟩,
  ⟨4487368,4716348⟩,
  ⟨4487155,4716144⟩,
  ⟨4486941,4715940⟩,
  ⟨4486728,4715736⟩,
  ⟨4486514,4715532⟩,
  ⟨4486301,4715328⟩,
  ⟨4486088,4715125⟩,
  ⟨4485875,4714921⟩,
  ⟨4485662,4714718⟩,
  ⟨4485449,4714514⟩,
  ⟨4485237,4714311⟩,
  ⟨4485024,4714108⟩,
  ⟨4484811,4713905⟩,
  ⟨4484599,4713702⟩,
  ⟨4484387,4713499⟩,
  ⟨4484174,4713296⟩,
  ⟨4483962,4713093⟩,
  ⟨4483750,4712891⟩,
  ⟨4483538,4712688⟩,
  ⟨4483326,4712486⟩,
  ⟨4483115,4712283⟩,
  ⟨4482903,4712081⟩
]

theorem screenB546400Block01984_02016 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01984 screenB546400Boundary02016 screenB546400Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 1984 screenB546400Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows02016_02048 : List CellEndpoint := [
  ⟨4482691,4711879⟩,
  ⟨4482480,4711677⟩,
  ⟨4482269,4711475⟩,
  ⟨4482057,4711273⟩,
  ⟨4481846,4711071⟩,
  ⟨4481635,4710869⟩,
  ⟨4481424,4710668⟩,
  ⟨4481213,4710466⟩,
  ⟨4481002,4710265⟩,
  ⟨4480791,4710063⟩,
  ⟨4480581,4709862⟩,
  ⟨4480370,4709661⟩,
  ⟨4480160,4709460⟩,
  ⟨4479950,4709259⟩,
  ⟨4479739,4709058⟩,
  ⟨4479529,4708857⟩,
  ⟨4479319,4708657⟩,
  ⟨4479109,4708456⟩,
  ⟨4478899,4708255⟩,
  ⟨4478690,4708055⟩,
  ⟨4478480,4707855⟩,
  ⟨4478270,4707654⟩,
  ⟨4478061,4707454⟩,
  ⟨4477851,4707254⟩,
  ⟨4477642,4707054⟩,
  ⟨4477433,4706854⟩,
  ⟨4477224,4706655⟩,
  ⟨4477015,4706455⟩,
  ⟨4476806,4706255⟩,
  ⟨4476597,4706056⟩,
  ⟨4476388,4705856⟩,
  ⟨4476180,4705657⟩
]

theorem screenB546400Block02016_02048 : GridCertificateBlock screenB546400Parameters screenB546400Boundary02016 screenB546400Boundary02048 screenB546400Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 447000 200 184 2200000 2016 screenB546400Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenB546400Rows01024_01088 : List CellEndpoint := screenB546400Rows01024_01056++screenB546400Rows01056_01088
theorem screenB546400Block01024_01088 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01024 screenB546400Boundary01088 screenB546400Rows01024_01088 :=
  screenB546400Block01024_01056.append screenB546400Block01056_01088

def screenB546400Rows01088_01152 : List CellEndpoint := screenB546400Rows01088_01120++screenB546400Rows01120_01152
theorem screenB546400Block01088_01152 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01088 screenB546400Boundary01152 screenB546400Rows01088_01152 :=
  screenB546400Block01088_01120.append screenB546400Block01120_01152

def screenB546400Rows01024_01152 : List CellEndpoint := screenB546400Rows01024_01088++screenB546400Rows01088_01152
theorem screenB546400Block01024_01152 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01024 screenB546400Boundary01152 screenB546400Rows01024_01152 :=
  screenB546400Block01024_01088.append screenB546400Block01088_01152

def screenB546400Rows01152_01216 : List CellEndpoint := screenB546400Rows01152_01184++screenB546400Rows01184_01216
theorem screenB546400Block01152_01216 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01152 screenB546400Boundary01216 screenB546400Rows01152_01216 :=
  screenB546400Block01152_01184.append screenB546400Block01184_01216

def screenB546400Rows01216_01280 : List CellEndpoint := screenB546400Rows01216_01248++screenB546400Rows01248_01280
theorem screenB546400Block01216_01280 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01216 screenB546400Boundary01280 screenB546400Rows01216_01280 :=
  screenB546400Block01216_01248.append screenB546400Block01248_01280

def screenB546400Rows01152_01280 : List CellEndpoint := screenB546400Rows01152_01216++screenB546400Rows01216_01280
theorem screenB546400Block01152_01280 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01152 screenB546400Boundary01280 screenB546400Rows01152_01280 :=
  screenB546400Block01152_01216.append screenB546400Block01216_01280

def screenB546400Rows01024_01280 : List CellEndpoint := screenB546400Rows01024_01152++screenB546400Rows01152_01280
theorem screenB546400Block01024_01280 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01024 screenB546400Boundary01280 screenB546400Rows01024_01280 :=
  screenB546400Block01024_01152.append screenB546400Block01152_01280

def screenB546400Rows01280_01344 : List CellEndpoint := screenB546400Rows01280_01312++screenB546400Rows01312_01344
theorem screenB546400Block01280_01344 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01280 screenB546400Boundary01344 screenB546400Rows01280_01344 :=
  screenB546400Block01280_01312.append screenB546400Block01312_01344

def screenB546400Rows01344_01408 : List CellEndpoint := screenB546400Rows01344_01376++screenB546400Rows01376_01408
theorem screenB546400Block01344_01408 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01344 screenB546400Boundary01408 screenB546400Rows01344_01408 :=
  screenB546400Block01344_01376.append screenB546400Block01376_01408

def screenB546400Rows01280_01408 : List CellEndpoint := screenB546400Rows01280_01344++screenB546400Rows01344_01408
theorem screenB546400Block01280_01408 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01280 screenB546400Boundary01408 screenB546400Rows01280_01408 :=
  screenB546400Block01280_01344.append screenB546400Block01344_01408

def screenB546400Rows01408_01472 : List CellEndpoint := screenB546400Rows01408_01440++screenB546400Rows01440_01472
theorem screenB546400Block01408_01472 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01408 screenB546400Boundary01472 screenB546400Rows01408_01472 :=
  screenB546400Block01408_01440.append screenB546400Block01440_01472

def screenB546400Rows01472_01536 : List CellEndpoint := screenB546400Rows01472_01504++screenB546400Rows01504_01536
theorem screenB546400Block01472_01536 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01472 screenB546400Boundary01536 screenB546400Rows01472_01536 :=
  screenB546400Block01472_01504.append screenB546400Block01504_01536

def screenB546400Rows01408_01536 : List CellEndpoint := screenB546400Rows01408_01472++screenB546400Rows01472_01536
theorem screenB546400Block01408_01536 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01408 screenB546400Boundary01536 screenB546400Rows01408_01536 :=
  screenB546400Block01408_01472.append screenB546400Block01472_01536

def screenB546400Rows01280_01536 : List CellEndpoint := screenB546400Rows01280_01408++screenB546400Rows01408_01536
theorem screenB546400Block01280_01536 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01280 screenB546400Boundary01536 screenB546400Rows01280_01536 :=
  screenB546400Block01280_01408.append screenB546400Block01408_01536

def screenB546400Rows01024_01536 : List CellEndpoint := screenB546400Rows01024_01280++screenB546400Rows01280_01536
theorem screenB546400Block01024_01536 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01024 screenB546400Boundary01536 screenB546400Rows01024_01536 :=
  screenB546400Block01024_01280.append screenB546400Block01280_01536

def screenB546400Rows01536_01600 : List CellEndpoint := screenB546400Rows01536_01568++screenB546400Rows01568_01600
theorem screenB546400Block01536_01600 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01536 screenB546400Boundary01600 screenB546400Rows01536_01600 :=
  screenB546400Block01536_01568.append screenB546400Block01568_01600

def screenB546400Rows01600_01664 : List CellEndpoint := screenB546400Rows01600_01632++screenB546400Rows01632_01664
theorem screenB546400Block01600_01664 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01600 screenB546400Boundary01664 screenB546400Rows01600_01664 :=
  screenB546400Block01600_01632.append screenB546400Block01632_01664

def screenB546400Rows01536_01664 : List CellEndpoint := screenB546400Rows01536_01600++screenB546400Rows01600_01664
theorem screenB546400Block01536_01664 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01536 screenB546400Boundary01664 screenB546400Rows01536_01664 :=
  screenB546400Block01536_01600.append screenB546400Block01600_01664

def screenB546400Rows01664_01728 : List CellEndpoint := screenB546400Rows01664_01696++screenB546400Rows01696_01728
theorem screenB546400Block01664_01728 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01664 screenB546400Boundary01728 screenB546400Rows01664_01728 :=
  screenB546400Block01664_01696.append screenB546400Block01696_01728

def screenB546400Rows01728_01792 : List CellEndpoint := screenB546400Rows01728_01760++screenB546400Rows01760_01792
theorem screenB546400Block01728_01792 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01728 screenB546400Boundary01792 screenB546400Rows01728_01792 :=
  screenB546400Block01728_01760.append screenB546400Block01760_01792

def screenB546400Rows01664_01792 : List CellEndpoint := screenB546400Rows01664_01728++screenB546400Rows01728_01792
theorem screenB546400Block01664_01792 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01664 screenB546400Boundary01792 screenB546400Rows01664_01792 :=
  screenB546400Block01664_01728.append screenB546400Block01728_01792

def screenB546400Rows01536_01792 : List CellEndpoint := screenB546400Rows01536_01664++screenB546400Rows01664_01792
theorem screenB546400Block01536_01792 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01536 screenB546400Boundary01792 screenB546400Rows01536_01792 :=
  screenB546400Block01536_01664.append screenB546400Block01664_01792

def screenB546400Rows01792_01856 : List CellEndpoint := screenB546400Rows01792_01824++screenB546400Rows01824_01856
theorem screenB546400Block01792_01856 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01792 screenB546400Boundary01856 screenB546400Rows01792_01856 :=
  screenB546400Block01792_01824.append screenB546400Block01824_01856

def screenB546400Rows01856_01920 : List CellEndpoint := screenB546400Rows01856_01888++screenB546400Rows01888_01920
theorem screenB546400Block01856_01920 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01856 screenB546400Boundary01920 screenB546400Rows01856_01920 :=
  screenB546400Block01856_01888.append screenB546400Block01888_01920

def screenB546400Rows01792_01920 : List CellEndpoint := screenB546400Rows01792_01856++screenB546400Rows01856_01920
theorem screenB546400Block01792_01920 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01792 screenB546400Boundary01920 screenB546400Rows01792_01920 :=
  screenB546400Block01792_01856.append screenB546400Block01856_01920

def screenB546400Rows01920_01984 : List CellEndpoint := screenB546400Rows01920_01952++screenB546400Rows01952_01984
theorem screenB546400Block01920_01984 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01920 screenB546400Boundary01984 screenB546400Rows01920_01984 :=
  screenB546400Block01920_01952.append screenB546400Block01952_01984

def screenB546400Rows01984_02048 : List CellEndpoint := screenB546400Rows01984_02016++screenB546400Rows02016_02048
theorem screenB546400Block01984_02048 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01984 screenB546400Boundary02048 screenB546400Rows01984_02048 :=
  screenB546400Block01984_02016.append screenB546400Block02016_02048

def screenB546400Rows01920_02048 : List CellEndpoint := screenB546400Rows01920_01984++screenB546400Rows01984_02048
theorem screenB546400Block01920_02048 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01920 screenB546400Boundary02048 screenB546400Rows01920_02048 :=
  screenB546400Block01920_01984.append screenB546400Block01984_02048

def screenB546400Rows01792_02048 : List CellEndpoint := screenB546400Rows01792_01920++screenB546400Rows01920_02048
theorem screenB546400Block01792_02048 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01792 screenB546400Boundary02048 screenB546400Rows01792_02048 :=
  screenB546400Block01792_01920.append screenB546400Block01920_02048

def screenB546400Rows01536_02048 : List CellEndpoint := screenB546400Rows01536_01792++screenB546400Rows01792_02048
theorem screenB546400Block01536_02048 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01536 screenB546400Boundary02048 screenB546400Rows01536_02048 :=
  screenB546400Block01536_01792.append screenB546400Block01792_02048

def screenB546400Rows01024_02048 : List CellEndpoint := screenB546400Rows01024_01536++screenB546400Rows01536_02048
theorem screenB546400Block01024_02048 : GridCertificateBlock screenB546400Parameters screenB546400Boundary01024 screenB546400Boundary02048 screenB546400Rows01024_02048 :=
  screenB546400Block01024_01536.append screenB546400Block01536_02048

end V8.RealModel.ScreenGrid
