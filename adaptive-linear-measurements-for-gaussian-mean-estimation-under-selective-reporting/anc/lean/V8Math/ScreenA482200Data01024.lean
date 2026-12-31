import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows01024_01056 : List CellEndpoint := [
  ⟨4735823,4954332⟩,
  ⟨4735428,4953952⟩,
  ⟨4735032,4953573⟩,
  ⟨4734638,4953194⟩,
  ⟨4734243,4952815⟩,
  ⟨4733849,4952437⟩,
  ⟨4733455,4952059⟩,
  ⟨4733062,4951681⟩,
  ⟨4732669,4951304⟩,
  ⟨4732276,4950927⟩,
  ⟨4731884,4950551⟩,
  ⟨4731492,4950174⟩,
  ⟨4731100,4949798⟩,
  ⟨4730709,4949423⟩,
  ⟨4730318,4949048⟩,
  ⟨4729928,4948673⟩,
  ⟨4729537,4948298⟩,
  ⟨4729147,4947924⟩,
  ⟨4728758,4947550⟩,
  ⟨4728369,4947176⟩,
  ⟨4727980,4946803⟩,
  ⟨4727591,4946430⟩,
  ⟨4727203,4946058⟩,
  ⟨4726815,4945686⟩,
  ⟨4726428,4945314⟩,
  ⟨4726041,4944942⟩,
  ⟨4725654,4944571⟩,
  ⟨4725267,4944200⟩,
  ⟨4724881,4943829⟩,
  ⟨4724495,4943459⟩,
  ⟨4724110,4943089⟩,
  ⟨4723725,4942719⟩
]

theorem screenA482200Block01024_01056 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01024 screenA482200Boundary01056 screenA482200Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1024 screenA482200Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01056_01088 : List CellEndpoint := [
  ⟨4723340,4942350⟩,
  ⟨4722955,4941981⟩,
  ⟨4722571,4941613⟩,
  ⟨4722187,4941244⟩,
  ⟨4721804,4940876⟩,
  ⟨4721421,4940509⟩,
  ⟨4721038,4940141⟩,
  ⟨4720656,4939774⟩,
  ⟨4720273,4939407⟩,
  ⟨4719892,4939041⟩,
  ⟨4719510,4938675⟩,
  ⟨4719129,4938309⟩,
  ⟨4718748,4937944⟩,
  ⟨4718368,4937579⟩,
  ⟨4717987,4937214⟩,
  ⟨4717608,4936849⟩,
  ⟨4717228,4936485⟩,
  ⟨4716849,4936121⟩,
  ⟨4716470,4935758⟩,
  ⟨4716092,4935394⟩,
  ⟨4715713,4935031⟩,
  ⟨4715335,4934669⟩,
  ⟨4714958,4934307⟩,
  ⟨4714581,4933945⟩,
  ⟨4714204,4933583⟩,
  ⟨4713827,4933221⟩,
  ⟨4713451,4932860⟩,
  ⟨4713075,4932500⟩,
  ⟨4712699,4932139⟩,
  ⟨4712324,4931779⟩,
  ⟨4711949,4931419⟩,
  ⟨4711574,4931060⟩
]

theorem screenA482200Block01056_01088 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01056 screenA482200Boundary01088 screenA482200Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1056 screenA482200Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01088_01120 : List CellEndpoint := [
  ⟨4711200,4930701⟩,
  ⟨4710826,4930342⟩,
  ⟨4710452,4929983⟩,
  ⟨4710078,4929625⟩,
  ⟨4709705,4929267⟩,
  ⟨4709333,4928909⟩,
  ⟨4708960,4928552⟩,
  ⟨4708588,4928195⟩,
  ⟨4708216,4927838⟩,
  ⟨4707844,4927481⟩,
  ⟨4707473,4927125⟩,
  ⟨4707102,4926769⟩,
  ⟨4706732,4926414⟩,
  ⟨4706361,4926058⟩,
  ⟨4705991,4925703⟩,
  ⟨4705622,4925349⟩,
  ⟨4705252,4924994⟩,
  ⟨4704883,4924640⟩,
  ⟨4704514,4924286⟩,
  ⟨4704146,4923933⟩,
  ⟨4703778,4923580⟩,
  ⟨4703410,4923227⟩,
  ⟨4703042,4922874⟩,
  ⟨4702675,4922522⟩,
  ⟨4702308,4922170⟩,
  ⟨4701941,4921818⟩,
  ⟨4701575,4921467⟩,
  ⟨4701209,4921115⟩,
  ⟨4700843,4920765⟩,
  ⟨4700478,4920414⟩,
  ⟨4700113,4920064⟩,
  ⟨4699748,4919714⟩
]

theorem screenA482200Block01088_01120 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01088 screenA482200Boundary01120 screenA482200Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1088 screenA482200Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01120_01152 : List CellEndpoint := [
  ⟨4699383,4919364⟩,
  ⟨4699019,4919015⟩,
  ⟨4698655,4918665⟩,
  ⟨4698292,4918317⟩,
  ⟨4697928,4917968⟩,
  ⟨4697565,4917620⟩,
  ⟨4697202,4917272⟩,
  ⟨4696840,4916924⟩,
  ⟨4696478,4916577⟩,
  ⟨4696116,4916230⟩,
  ⟨4695754,4915883⟩,
  ⟨4695393,4915536⟩,
  ⟨4695032,4915190⟩,
  ⟨4694671,4914844⟩,
  ⟨4694311,4914498⟩,
  ⟨4693951,4914153⟩,
  ⟨4693591,4913808⟩,
  ⟨4693232,4913463⟩,
  ⟨4692872,4913118⟩,
  ⟨4692513,4912774⟩,
  ⟨4692155,4912430⟩,
  ⟨4691796,4912086⟩,
  ⟨4691438,4911743⟩,
  ⟨4691081,4911400⟩,
  ⟨4690723,4911057⟩,
  ⟨4690366,4910714⟩,
  ⟨4690009,4910372⟩,
  ⟨4689652,4910030⟩,
  ⟨4689296,4909688⟩,
  ⟨4688940,4909346⟩,
  ⟨4688584,4909005⟩,
  ⟨4688229,4908664⟩
]

theorem screenA482200Block01120_01152 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01120 screenA482200Boundary01152 screenA482200Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1120 screenA482200Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01152_01184 : List CellEndpoint := [
  ⟨4687873,4908324⟩,
  ⟨4687518,4907983⟩,
  ⟨4687164,4907643⟩,
  ⟨4686809,4907303⟩,
  ⟨4686455,4906963⟩,
  ⟨4686101,4906624⟩,
  ⟨4685748,4906285⟩,
  ⟨4685395,4905946⟩,
  ⟨4685042,4905608⟩,
  ⟨4684689,4905270⟩,
  ⟨4684337,4904932⟩,
  ⟨4683984,4904594⟩,
  ⟨4683633,4904256⟩,
  ⟨4683281,4903919⟩,
  ⟨4682930,4903582⟩,
  ⟨4682579,4903246⟩,
  ⟨4682228,4902909⟩,
  ⟨4681878,4902573⟩,
  ⟨4681527,4902237⟩,
  ⟨4681177,4901902⟩,
  ⟨4680828,4901567⟩,
  ⟨4680478,4901231⟩,
  ⟨4680129,4900897⟩,
  ⟨4679780,4900562⟩,
  ⟨4679432,4900228⟩,
  ⟨4679084,4899894⟩,
  ⟨4678736,4899560⟩,
  ⟨4678388,4899227⟩,
  ⟨4678040,4898894⟩,
  ⟨4677693,4898561⟩,
  ⟨4677346,4898228⟩,
  ⟨4677000,4897896⟩
]

theorem screenA482200Block01152_01184 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01152 screenA482200Boundary01184 screenA482200Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1152 screenA482200Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01184_01216 : List CellEndpoint := [
  ⟨4676653,4897563⟩,
  ⟨4676307,4897231⟩,
  ⟨4675961,4896900⟩,
  ⟨4675616,4896568⟩,
  ⟨4675270,4896237⟩,
  ⟨4674925,4895906⟩,
  ⟨4674581,4895576⟩,
  ⟨4674236,4895246⟩,
  ⟨4673892,4894915⟩,
  ⟨4673548,4894586⟩,
  ⟨4673204,4894256⟩,
  ⟨4672861,4893927⟩,
  ⟨4672517,4893598⟩,
  ⟨4672174,4893269⟩,
  ⟨4671832,4892940⟩,
  ⟨4671489,4892612⟩,
  ⟨4671147,4892284⟩,
  ⟨4670805,4891956⟩,
  ⟨4670464,4891628⟩,
  ⟨4670122,4891301⟩,
  ⟨4669781,4890974⟩,
  ⟨4669440,4890647⟩,
  ⟨4669100,4890321⟩,
  ⟨4668759,4889994⟩,
  ⟨4668419,4889668⟩,
  ⟨4668080,4889343⟩,
  ⟨4667740,4889017⟩,
  ⟨4667401,4888692⟩,
  ⟨4667062,4888367⟩,
  ⟨4666723,4888042⟩,
  ⟨4666384,4887717⟩,
  ⟨4666046,4887393⟩
]

theorem screenA482200Block01184_01216 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01184 screenA482200Boundary01216 screenA482200Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1184 screenA482200Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01216_01248 : List CellEndpoint := [
  ⟨4665708,4887069⟩,
  ⟨4665370,4886745⟩,
  ⟨4665033,4886422⟩,
  ⟨4664696,4886098⟩,
  ⟨4664359,4885775⟩,
  ⟨4664022,4885452⟩,
  ⟨4663685,4885130⟩,
  ⟨4663349,4884807⟩,
  ⟨4663013,4884485⟩,
  ⟨4662678,4884164⟩,
  ⟨4662342,4883842⟩,
  ⟨4662007,4883521⟩,
  ⟨4661672,4883199⟩,
  ⟨4661337,4882879⟩,
  ⟨4661003,4882558⟩,
  ⟨4660668,4882237⟩,
  ⟨4660334,4881917⟩,
  ⟨4660001,4881597⟩,
  ⟨4659667,4881278⟩,
  ⟨4659334,4880958⟩,
  ⟨4659001,4880639⟩,
  ⟨4658668,4880320⟩,
  ⟨4658336,4880001⟩,
  ⟨4658004,4879683⟩,
  ⟨4657672,4879365⟩,
  ⟨4657340,4879047⟩,
  ⟨4657008,4878729⟩,
  ⟨4656677,4878411⟩,
  ⟨4656346,4878094⟩,
  ⟨4656015,4877777⟩,
  ⟨4655685,4877460⟩,
  ⟨4655354,4877143⟩
]

theorem screenA482200Block01216_01248 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01216 screenA482200Boundary01248 screenA482200Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1216 screenA482200Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01248_01280 : List CellEndpoint := [
  ⟨4655024,4876827⟩,
  ⟨4654695,4876511⟩,
  ⟨4654365,4876195⟩,
  ⟨4654036,4875879⟩,
  ⟨4653707,4875564⟩,
  ⟨4653378,4875249⟩,
  ⟨4653049,4874934⟩,
  ⟨4652721,4874619⟩,
  ⟨4652393,4874305⟩,
  ⟨4652065,4873990⟩,
  ⟨4651737,4873676⟩,
  ⟨4651410,4873362⟩,
  ⟨4651083,4873049⟩,
  ⟨4650756,4872736⟩,
  ⟨4650429,4872422⟩,
  ⟨4650103,4872110⟩,
  ⟨4649776,4871797⟩,
  ⟨4649450,4871484⟩,
  ⟨4649125,4871172⟩,
  ⟨4648799,4870860⟩,
  ⟨4648474,4870549⟩,
  ⟨4648149,4870237⟩,
  ⟨4647824,4869926⟩,
  ⟨4647500,4869615⟩,
  ⟨4647175,4869304⟩,
  ⟨4646851,4868993⟩,
  ⟨4646527,4868683⟩,
  ⟨4646204,4868373⟩,
  ⟨4645880,4868063⟩,
  ⟨4645557,4867753⟩,
  ⟨4645234,4867444⟩,
  ⟨4644911,4867134⟩
]

theorem screenA482200Block01248_01280 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01248 screenA482200Boundary01280 screenA482200Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1248 screenA482200Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01280_01312 : List CellEndpoint := [
  ⟨4644589,4866825⟩,
  ⟨4644267,4866516⟩,
  ⟨4643945,4866208⟩,
  ⟨4643623,4865899⟩,
  ⟨4643301,4865591⟩,
  ⟨4642980,4865283⟩,
  ⟨4642659,4864976⟩,
  ⟨4642338,4864668⟩,
  ⟨4642018,4864361⟩,
  ⟨4641697,4864054⟩,
  ⟨4641377,4863747⟩,
  ⟨4641057,4863440⟩,
  ⟨4640737,4863134⟩,
  ⟨4640418,4862828⟩,
  ⟨4640099,4862522⟩,
  ⟨4639780,4862216⟩,
  ⟨4639461,4861911⟩,
  ⟨4639142,4861605⟩,
  ⟨4638824,4861300⟩,
  ⟨4638506,4860995⟩,
  ⟨4638188,4860691⟩,
  ⟨4637870,4860386⟩,
  ⟨4637553,4860082⟩,
  ⟨4637235,4859778⟩,
  ⟨4636918,4859474⟩,
  ⟨4636602,4859171⟩,
  ⟨4636285,4858867⟩,
  ⟨4635969,4858564⟩,
  ⟨4635652,4858261⟩,
  ⟨4635337,4857959⟩,
  ⟨4635021,4857656⟩,
  ⟨4634705,4857354⟩
]

theorem screenA482200Block01280_01312 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01280 screenA482200Boundary01312 screenA482200Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1280 screenA482200Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01312_01344 : List CellEndpoint := [
  ⟨4634390,4857052⟩,
  ⟨4634075,4856750⟩,
  ⟨4633760,4856448⟩,
  ⟨4633446,4856147⟩,
  ⟨4633131,4855846⟩,
  ⟨4632817,4855545⟩,
  ⟨4632503,4855244⟩,
  ⟨4632190,4854943⟩,
  ⟨4631876,4854643⟩,
  ⟨4631563,4854343⟩,
  ⟨4631250,4854043⟩,
  ⟨4630937,4853743⟩,
  ⟨4630624,4853444⟩,
  ⟨4630312,4853144⟩,
  ⟨4630000,4852845⟩,
  ⟨4629688,4852546⟩,
  ⟨4629376,4852248⟩,
  ⟨4629064,4851949⟩,
  ⟨4628753,4851651⟩,
  ⟨4628442,4851353⟩,
  ⟨4628131,4851055⟩,
  ⟨4627820,4850757⟩,
  ⟨4627510,4850460⟩,
  ⟨4627200,4850162⟩,
  ⟨4626890,4849865⟩,
  ⟨4626580,4849569⟩,
  ⟨4626270,4849272⟩,
  ⟨4625961,4848976⟩,
  ⟨4625652,4848679⟩,
  ⟨4625343,4848383⟩,
  ⟨4625034,4848087⟩,
  ⟨4624725,4847792⟩
]

theorem screenA482200Block01312_01344 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01312 screenA482200Boundary01344 screenA482200Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1312 screenA482200Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01344_01376 : List CellEndpoint := [
  ⟨4624417,4847496⟩,
  ⟨4624109,4847201⟩,
  ⟨4623801,4846906⟩,
  ⟨4623493,4846611⟩,
  ⟨4623186,4846317⟩,
  ⟨4622878,4846022⟩,
  ⟨4622571,4845728⟩,
  ⟨4622264,4845434⟩,
  ⟨4621958,4845140⟩,
  ⟨4621651,4844847⟩,
  ⟨4621345,4844553⟩,
  ⟨4621039,4844260⟩,
  ⟨4620733,4843967⟩,
  ⟨4620427,4843674⟩,
  ⟨4620122,4843382⟩,
  ⟨4619817,4843089⟩,
  ⟨4619512,4842797⟩,
  ⟨4619207,4842505⟩,
  ⟨4618902,4842214⟩,
  ⟨4618598,4841922⟩,
  ⟨4618294,4841630⟩,
  ⟨4617990,4841339⟩,
  ⟨4617686,4841048⟩,
  ⟨4617382,4840757⟩,
  ⟨4617079,4840467⟩,
  ⟨4616776,4840176⟩,
  ⟨4616473,4839886⟩,
  ⟨4616170,4839596⟩,
  ⟨4615867,4839306⟩,
  ⟨4615565,4839017⟩,
  ⟨4615263,4838727⟩,
  ⟨4614961,4838438⟩
]

theorem screenA482200Block01344_01376 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01344 screenA482200Boundary01376 screenA482200Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1344 screenA482200Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01376_01408 : List CellEndpoint := [
  ⟨4614659,4838149⟩,
  ⟨4614357,4837860⟩,
  ⟨4614056,4837571⟩,
  ⟨4613755,4837283⟩,
  ⟨4613454,4836995⟩,
  ⟨4613153,4836707⟩,
  ⟨4612853,4836419⟩,
  ⟨4612552,4836131⟩,
  ⟨4612252,4835843⟩,
  ⟨4611952,4835556⟩,
  ⟨4611652,4835269⟩,
  ⟨4611353,4834982⟩,
  ⟨4611053,4834695⟩,
  ⟨4610754,4834409⟩,
  ⟨4610455,4834122⟩,
  ⟨4610156,4833836⟩,
  ⟨4609858,4833550⟩,
  ⟨4609559,4833264⟩,
  ⟨4609261,4832979⟩,
  ⟨4608963,4832693⟩,
  ⟨4608665,4832408⟩,
  ⟨4608368,4832123⟩,
  ⟨4608070,4831838⟩,
  ⟨4607773,4831554⟩,
  ⟨4607476,4831269⟩,
  ⟨4607179,4830985⟩,
  ⟨4606883,4830701⟩,
  ⟨4606586,4830417⟩,
  ⟨4606290,4830133⟩,
  ⟨4605994,4829850⟩,
  ⟨4605698,4829566⟩,
  ⟨4605402,4829283⟩
]

theorem screenA482200Block01376_01408 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01376 screenA482200Boundary01408 screenA482200Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1376 screenA482200Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01408_01440 : List CellEndpoint := [
  ⟨4605107,4829000⟩,
  ⟨4604812,4828717⟩,
  ⟨4604517,4828435⟩,
  ⟨4604222,4828152⟩,
  ⟨4603927,4827870⟩,
  ⟨4603632,4827588⟩,
  ⟨4603338,4827306⟩,
  ⟨4603044,4827024⟩,
  ⟨4602750,4826743⟩,
  ⟨4602456,4826462⟩,
  ⟨4602163,4826180⟩,
  ⟨4601869,4825900⟩,
  ⟨4601576,4825619⟩,
  ⟨4601283,4825338⟩,
  ⟨4600990,4825058⟩,
  ⟨4600698,4824778⟩,
  ⟨4600405,4824497⟩,
  ⟨4600113,4824218⟩,
  ⟨4599821,4823938⟩,
  ⟨4599529,4823658⟩,
  ⟨4599237,4823379⟩,
  ⟨4598946,4823100⟩,
  ⟨4598655,4822821⟩,
  ⟨4598363,4822542⟩,
  ⟨4598072,4822264⟩,
  ⟨4597782,4821985⟩,
  ⟨4597491,4821707⟩,
  ⟨4597201,4821429⟩,
  ⟨4596911,4821151⟩,
  ⟨4596621,4820873⟩,
  ⟨4596331,4820596⟩,
  ⟨4596041,4820318⟩
]

theorem screenA482200Block01408_01440 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01408 screenA482200Boundary01440 screenA482200Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1408 screenA482200Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01440_01472 : List CellEndpoint := [
  ⟨4595752,4820041⟩,
  ⟨4595462,4819764⟩,
  ⟨4595173,4819488⟩,
  ⟨4594884,4819211⟩,
  ⟨4594596,4818934⟩,
  ⟨4594307,4818658⟩,
  ⟨4594019,4818382⟩,
  ⟨4593731,4818106⟩,
  ⟨4593443,4817830⟩,
  ⟨4593155,4817555⟩,
  ⟨4592867,4817279⟩,
  ⟨4592580,4817004⟩,
  ⟨4592292,4816729⟩,
  ⟨4592005,4816454⟩,
  ⟨4591718,4816179⟩,
  ⟨4591432,4815905⟩,
  ⟨4591145,4815631⟩,
  ⟨4590859,4815356⟩,
  ⟨4590573,4815082⟩,
  ⟨4590287,4814809⟩,
  ⟨4590001,4814535⟩,
  ⟨4589715,4814261⟩,
  ⟨4589430,4813988⟩,
  ⟨4589144,4813715⟩,
  ⟨4588859,4813442⟩,
  ⟨4588574,4813169⟩,
  ⟨4588290,4812897⟩,
  ⟨4588005,4812624⟩,
  ⟨4587721,4812352⟩,
  ⟨4587436,4812080⟩,
  ⟨4587152,4811808⟩,
  ⟨4586868,4811536⟩
]

theorem screenA482200Block01440_01472 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01440 screenA482200Boundary01472 screenA482200Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1440 screenA482200Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01472_01504 : List CellEndpoint := [
  ⟨4586585,4811264⟩,
  ⟨4586301,4810993⟩,
  ⟨4586018,4810722⟩,
  ⟨4585735,4810451⟩,
  ⟨4585452,4810180⟩,
  ⟨4585169,4809909⟩,
  ⟨4584886,4809638⟩,
  ⟨4584604,4809368⟩,
  ⟨4584322,4809098⟩,
  ⟨4584039,4808828⟩,
  ⟨4583757,4808558⟩,
  ⟨4583476,4808288⟩,
  ⟨4583194,4808018⟩,
  ⟨4582913,4807749⟩,
  ⟨4582631,4807480⟩,
  ⟨4582350,4807211⟩,
  ⟨4582070,4806942⟩,
  ⟨4581789,4806673⟩,
  ⟨4581508,4806405⟩,
  ⟨4581228,4806136⟩,
  ⟨4580948,4805868⟩,
  ⟨4580668,4805600⟩,
  ⟨4580388,4805332⟩,
  ⟨4580108,4805064⟩,
  ⟨4579829,4804797⟩,
  ⟨4579549,4804529⟩,
  ⟨4579270,4804262⟩,
  ⟨4578991,4803995⟩,
  ⟨4578712,4803728⟩,
  ⟨4578434,4803461⟩,
  ⟨4578155,4803195⟩,
  ⟨4577877,4802928⟩
]

theorem screenA482200Block01472_01504 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01472 screenA482200Boundary01504 screenA482200Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1472 screenA482200Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01504_01536 : List CellEndpoint := [
  ⟨4577599,4802662⟩,
  ⟨4577321,4802396⟩,
  ⟨4577043,4802130⟩,
  ⟨4576765,4801864⟩,
  ⟨4576488,4801599⟩,
  ⟨4576210,4801333⟩,
  ⟨4575933,4801068⟩,
  ⟨4575656,4800803⟩,
  ⟨4575379,4800538⟩,
  ⟨4575103,4800273⟩,
  ⟨4574826,4800008⟩,
  ⟨4574550,4799744⟩,
  ⟨4574274,4799479⟩,
  ⟨4573998,4799215⟩,
  ⟨4573722,4798951⟩,
  ⟨4573446,4798687⟩,
  ⟨4573171,4798424⟩,
  ⟨4572896,4798160⟩,
  ⟨4572620,4797897⟩,
  ⟨4572345,4797634⟩,
  ⟨4572071,4797371⟩,
  ⟨4571796,4797108⟩,
  ⟨4571521,4796845⟩,
  ⟨4571247,4796583⟩,
  ⟨4570973,4796320⟩,
  ⟨4570699,4796058⟩,
  ⟨4570425,4795796⟩,
  ⟨4570151,4795534⟩,
  ⟨4569878,4795272⟩,
  ⟨4569605,4795011⟩,
  ⟨4569331,4794749⟩,
  ⟨4569058,4794488⟩
]

theorem screenA482200Block01504_01536 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01504 screenA482200Boundary01536 screenA482200Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 1504 screenA482200Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows01024_01088 : List CellEndpoint := screenA482200Rows01024_01056++screenA482200Rows01056_01088
theorem screenA482200Block01024_01088 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01024 screenA482200Boundary01088 screenA482200Rows01024_01088 :=
  screenA482200Block01024_01056.append screenA482200Block01056_01088

def screenA482200Rows01088_01152 : List CellEndpoint := screenA482200Rows01088_01120++screenA482200Rows01120_01152
theorem screenA482200Block01088_01152 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01088 screenA482200Boundary01152 screenA482200Rows01088_01152 :=
  screenA482200Block01088_01120.append screenA482200Block01120_01152

def screenA482200Rows01024_01152 : List CellEndpoint := screenA482200Rows01024_01088++screenA482200Rows01088_01152
theorem screenA482200Block01024_01152 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01024 screenA482200Boundary01152 screenA482200Rows01024_01152 :=
  screenA482200Block01024_01088.append screenA482200Block01088_01152

def screenA482200Rows01152_01216 : List CellEndpoint := screenA482200Rows01152_01184++screenA482200Rows01184_01216
theorem screenA482200Block01152_01216 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01152 screenA482200Boundary01216 screenA482200Rows01152_01216 :=
  screenA482200Block01152_01184.append screenA482200Block01184_01216

def screenA482200Rows01216_01280 : List CellEndpoint := screenA482200Rows01216_01248++screenA482200Rows01248_01280
theorem screenA482200Block01216_01280 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01216 screenA482200Boundary01280 screenA482200Rows01216_01280 :=
  screenA482200Block01216_01248.append screenA482200Block01248_01280

def screenA482200Rows01152_01280 : List CellEndpoint := screenA482200Rows01152_01216++screenA482200Rows01216_01280
theorem screenA482200Block01152_01280 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01152 screenA482200Boundary01280 screenA482200Rows01152_01280 :=
  screenA482200Block01152_01216.append screenA482200Block01216_01280

def screenA482200Rows01024_01280 : List CellEndpoint := screenA482200Rows01024_01152++screenA482200Rows01152_01280
theorem screenA482200Block01024_01280 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01024 screenA482200Boundary01280 screenA482200Rows01024_01280 :=
  screenA482200Block01024_01152.append screenA482200Block01152_01280

def screenA482200Rows01280_01344 : List CellEndpoint := screenA482200Rows01280_01312++screenA482200Rows01312_01344
theorem screenA482200Block01280_01344 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01280 screenA482200Boundary01344 screenA482200Rows01280_01344 :=
  screenA482200Block01280_01312.append screenA482200Block01312_01344

def screenA482200Rows01344_01408 : List CellEndpoint := screenA482200Rows01344_01376++screenA482200Rows01376_01408
theorem screenA482200Block01344_01408 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01344 screenA482200Boundary01408 screenA482200Rows01344_01408 :=
  screenA482200Block01344_01376.append screenA482200Block01376_01408

def screenA482200Rows01280_01408 : List CellEndpoint := screenA482200Rows01280_01344++screenA482200Rows01344_01408
theorem screenA482200Block01280_01408 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01280 screenA482200Boundary01408 screenA482200Rows01280_01408 :=
  screenA482200Block01280_01344.append screenA482200Block01344_01408

def screenA482200Rows01408_01472 : List CellEndpoint := screenA482200Rows01408_01440++screenA482200Rows01440_01472
theorem screenA482200Block01408_01472 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01408 screenA482200Boundary01472 screenA482200Rows01408_01472 :=
  screenA482200Block01408_01440.append screenA482200Block01440_01472

def screenA482200Rows01472_01536 : List CellEndpoint := screenA482200Rows01472_01504++screenA482200Rows01504_01536
theorem screenA482200Block01472_01536 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01472 screenA482200Boundary01536 screenA482200Rows01472_01536 :=
  screenA482200Block01472_01504.append screenA482200Block01504_01536

def screenA482200Rows01408_01536 : List CellEndpoint := screenA482200Rows01408_01472++screenA482200Rows01472_01536
theorem screenA482200Block01408_01536 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01408 screenA482200Boundary01536 screenA482200Rows01408_01536 :=
  screenA482200Block01408_01472.append screenA482200Block01472_01536

def screenA482200Rows01280_01536 : List CellEndpoint := screenA482200Rows01280_01408++screenA482200Rows01408_01536
theorem screenA482200Block01280_01536 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01280 screenA482200Boundary01536 screenA482200Rows01280_01536 :=
  screenA482200Block01280_01408.append screenA482200Block01408_01536

def screenA482200Rows01024_01536 : List CellEndpoint := screenA482200Rows01024_01280++screenA482200Rows01280_01536
theorem screenA482200Block01024_01536 : GridCertificateBlock screenA482200Parameters screenA482200Boundary01024 screenA482200Boundary01536 screenA482200Rows01024_01536 :=
  screenA482200Block01024_01280.append screenA482200Block01280_01536

end V8.RealModel.ScreenGrid
