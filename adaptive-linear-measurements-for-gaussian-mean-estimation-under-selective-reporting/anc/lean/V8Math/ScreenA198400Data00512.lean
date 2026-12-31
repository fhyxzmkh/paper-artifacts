import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows00512_00544 : List CellEndpoint := [
  ⟨4826004,5041244⟩,
  ⟨4825227,5040497⟩,
  ⟨4824453,5039752⟩,
  ⟨4823679,5039008⟩,
  ⟨4822907,5038265⟩,
  ⟨4822137,5037524⟩,
  ⟨4821367,5036784⟩,
  ⟨4820599,5036045⟩,
  ⟨4819833,5035308⟩,
  ⟨4819068,5034572⟩,
  ⟨4818304,5033837⟩,
  ⟨4817541,5033103⟩,
  ⟨4816780,5032371⟩,
  ⟨4816021,5031640⟩,
  ⟨4815262,5030911⟩,
  ⟨4814505,5030183⟩,
  ⟨4813749,5029456⟩,
  ⟨4812995,5028730⟩,
  ⟨4812241,5028006⟩,
  ⟨4811490,5027282⟩,
  ⟨4810739,5026560⟩,
  ⟨4809990,5025840⟩,
  ⟨4809242,5025120⟩,
  ⟨4808495,5024402⟩,
  ⟨4807750,5023685⟩,
  ⟨4807005,5022970⟩,
  ⟨4806263,5022255⟩,
  ⟨4805521,5021542⟩,
  ⟨4804781,5020830⟩,
  ⟨4804042,5020119⟩,
  ⟨4803304,5019410⟩,
  ⟨4802567,5018702⟩
]

theorem screenA198400Block00512_00544 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00512 screenA198400Boundary00544 screenA198400Rows00512_00544 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 512 screenA198400Rows00512_00544 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00544_00576 : List CellEndpoint := [
  ⟨4801832,5017995⟩,
  ⟨4801098,5017289⟩,
  ⟨4800365,5016584⟩,
  ⟨4799634,5015881⟩,
  ⟨4798903,5015178⟩,
  ⟨4798174,5014477⟩,
  ⟨4797446,5013777⟩,
  ⟨4796720,5013079⟩,
  ⟨4795994,5012381⟩,
  ⟨4795270,5011685⟩,
  ⟨4794547,5010989⟩,
  ⟨4793825,5010295⟩,
  ⟨4793104,5009602⟩,
  ⟨4792385,5008911⟩,
  ⟨4791667,5008220⟩,
  ⟨4790949,5007531⟩,
  ⟨4790234,5006842⟩,
  ⟨4789519,5006155⟩,
  ⟨4788805,5005469⟩,
  ⟨4788093,5004784⟩,
  ⟨4787382,5004101⟩,
  ⟨4786672,5003418⟩,
  ⟨4785963,5002736⟩,
  ⟨4785255,5002056⟩,
  ⟨4784548,5001377⟩,
  ⟨4783843,5000699⟩,
  ⟨4783138,5000021⟩,
  ⟨4782435,4999346⟩,
  ⟨4781733,4998671⟩,
  ⟨4781032,4997997⟩,
  ⟨4780332,4997324⟩,
  ⟨4779634,4996653⟩
]

theorem screenA198400Block00544_00576 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00544 screenA198400Boundary00576 screenA198400Rows00544_00576 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 544 screenA198400Rows00544_00576 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00576_00608 : List CellEndpoint := [
  ⟨4778936,4995982⟩,
  ⟨4778240,4995313⟩,
  ⟨4777544,4994644⟩,
  ⟨4776850,4993977⟩,
  ⟨4776157,4993311⟩,
  ⟨4775465,4992646⟩,
  ⟨4774774,4991982⟩,
  ⟨4774084,4991318⟩,
  ⟨4773395,4990657⟩,
  ⟨4772708,4989996⟩,
  ⟨4772021,4989336⟩,
  ⟨4771336,4988677⟩,
  ⟨4770651,4988019⟩,
  ⟨4769968,4987362⟩,
  ⟨4769285,4986707⟩,
  ⟨4768604,4986052⟩,
  ⟨4767924,4985398⟩,
  ⟨4767245,4984746⟩,
  ⟨4766567,4984094⟩,
  ⟨4765890,4983443⟩,
  ⟨4765214,4982794⟩,
  ⟨4764539,4982145⟩,
  ⟨4763865,4981498⟩,
  ⟨4763192,4980851⟩,
  ⟨4762520,4980205⟩,
  ⟨4761849,4979561⟩,
  ⟨4761180,4978917⟩,
  ⟨4760511,4978275⟩,
  ⟨4759843,4977633⟩,
  ⟨4759176,4976992⟩,
  ⟨4758511,4976353⟩,
  ⟨4757846,4975714⟩
]

theorem screenA198400Block00576_00608 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00576 screenA198400Boundary00608 screenA198400Rows00576_00608 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 576 screenA198400Rows00576_00608 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00608_00640 : List CellEndpoint := [
  ⟨4757182,4975076⟩,
  ⟨4756520,4974440⟩,
  ⟨4755858,4973804⟩,
  ⟨4755197,4973169⟩,
  ⟨4754538,4972535⟩,
  ⟨4753879,4971903⟩,
  ⟨4753221,4971271⟩,
  ⟨4752564,4970640⟩,
  ⟨4751909,4970010⟩,
  ⟨4751254,4969381⟩,
  ⟨4750600,4968753⟩,
  ⟨4749947,4968125⟩,
  ⟨4749295,4967499⟩,
  ⟨4748645,4966874⟩,
  ⟨4747995,4966250⟩,
  ⟨4747346,4965626⟩,
  ⟨4746698,4965004⟩,
  ⟨4746051,4964382⟩,
  ⟨4745405,4963761⟩,
  ⟨4744759,4963142⟩,
  ⟨4744115,4962523⟩,
  ⟨4743472,4961905⟩,
  ⟨4742830,4961288⟩,
  ⟨4742188,4960672⟩,
  ⟨4741548,4960057⟩,
  ⟨4740908,4959442⟩,
  ⟨4740270,4958829⟩,
  ⟨4739632,4958217⟩,
  ⟨4738995,4957605⟩,
  ⟨4738359,4956994⟩,
  ⟨4737724,4956384⟩,
  ⟨4737090,4955775⟩
]

theorem screenA198400Block00608_00640 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00608 screenA198400Boundary00640 screenA198400Rows00608_00640 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 608 screenA198400Rows00608_00640 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00640_00672 : List CellEndpoint := [
  ⟨4736457,4955167⟩,
  ⟨4735825,4954560⟩,
  ⟨4735194,4953954⟩,
  ⟨4734564,4953349⟩,
  ⟨4733934,4952744⟩,
  ⟨4733305,4952140⟩,
  ⟨4732678,4951538⟩,
  ⟨4732051,4950936⟩,
  ⟨4731425,4950335⟩,
  ⟨4730800,4949734⟩,
  ⟨4730176,4949135⟩,
  ⟨4729553,4948536⟩,
  ⟨4728930,4947939⟩,
  ⟨4728309,4947342⟩,
  ⟨4727688,4946746⟩,
  ⟨4727069,4946151⟩,
  ⟨4726450,4945557⟩,
  ⟨4725832,4944963⟩,
  ⟨4725215,4944371⟩,
  ⟨4724598,4943779⟩,
  ⟨4723983,4943188⟩,
  ⟨4723368,4942598⟩,
  ⟨4722755,4942008⟩,
  ⟨4722142,4941420⟩,
  ⟨4721530,4940832⟩,
  ⟨4720919,4940246⟩,
  ⟨4720308,4939660⟩,
  ⟨4719699,4939074⟩,
  ⟨4719090,4938490⟩,
  ⟨4718482,4937906⟩,
  ⟨4717875,4937324⟩,
  ⟨4717269,4936742⟩
]

theorem screenA198400Block00640_00672 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00640 screenA198400Boundary00672 screenA198400Rows00640_00672 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 640 screenA198400Rows00640_00672 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00672_00704 : List CellEndpoint := [
  ⟨4716664,4936161⟩,
  ⟨4716059,4935580⟩,
  ⟨4715456,4935001⟩,
  ⟨4714853,4934422⟩,
  ⟨4714251,4933844⟩,
  ⟨4713650,4933267⟩,
  ⟨4713049,4932690⟩,
  ⟨4712450,4932115⟩,
  ⟨4711851,4931540⟩,
  ⟨4711253,4930966⟩,
  ⟨4710656,4930393⟩,
  ⟨4710060,4929820⟩,
  ⟨4709464,4929249⟩,
  ⟨4708869,4928678⟩,
  ⟨4708275,4928108⟩,
  ⟨4707682,4927538⟩,
  ⟨4707090,4926970⟩,
  ⟨4706498,4926402⟩,
  ⟨4705908,4925835⟩,
  ⟨4705318,4925268⟩,
  ⟨4704728,4924703⟩,
  ⟨4704140,4924138⟩,
  ⟨4703552,4923574⟩,
  ⟨4702965,4923011⟩,
  ⟨4702379,4922448⟩,
  ⟨4701794,4921886⟩,
  ⟨4701209,4921325⟩,
  ⟨4700626,4920765⟩,
  ⟨4700043,4920205⟩,
  ⟨4699460,4919647⟩,
  ⟨4698879,4919088⟩,
  ⟨4698298,4918531⟩
]

theorem screenA198400Block00672_00704 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00672 screenA198400Boundary00704 screenA198400Rows00672_00704 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 672 screenA198400Rows00672_00704 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00704_00736 : List CellEndpoint := [
  ⟨4697718,4917974⟩,
  ⟨4697139,4917419⟩,
  ⟨4696561,4916863⟩,
  ⟨4695983,4916309⟩,
  ⟨4695406,4915755⟩,
  ⟨4694830,4915202⟩,
  ⟨4694254,4914650⟩,
  ⟨4693680,4914098⟩,
  ⟨4693106,4913548⟩,
  ⟨4692532,4912998⟩,
  ⟨4691960,4912448⟩,
  ⟨4691388,4911899⟩,
  ⟨4690817,4911351⟩,
  ⟨4690247,4910804⟩,
  ⟨4689677,4910258⟩,
  ⟨4689108,4909712⟩,
  ⟨4688540,4909167⟩,
  ⟨4687973,4908622⟩,
  ⟨4687406,4908078⟩,
  ⟨4686840,4907535⟩,
  ⟨4686275,4906993⟩,
  ⟨4685710,4906451⟩,
  ⟨4685147,4905910⟩,
  ⟨4684584,4905370⟩,
  ⟨4684021,4904830⟩,
  ⟨4683459,4904292⟩,
  ⟨4682899,4903753⟩,
  ⟨4682338,4903216⟩,
  ⟨4681779,4902679⟩,
  ⟨4681220,4902143⟩,
  ⟨4680662,4901607⟩,
  ⟨4680104,4901072⟩
]

theorem screenA198400Block00704_00736 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00704 screenA198400Boundary00736 screenA198400Rows00704_00736 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 704 screenA198400Rows00704_00736 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00736_00768 : List CellEndpoint := [
  ⟨4679547,4900538⟩,
  ⟨4678991,4900005⟩,
  ⟨4678436,4899472⟩,
  ⟨4677881,4898940⟩,
  ⟨4677327,4898408⟩,
  ⟨4676774,4897877⟩,
  ⟨4676221,4897347⟩,
  ⟨4675669,4896818⟩,
  ⟨4675118,4896289⟩,
  ⟨4674568,4895761⟩,
  ⟨4674018,4895233⟩,
  ⟨4673468,4894706⟩,
  ⟨4672920,4894180⟩,
  ⟨4672372,4893654⟩,
  ⟨4671825,4893130⟩,
  ⟨4671278,4892605⟩,
  ⟨4670732,4892082⟩,
  ⟨4670187,4891559⟩,
  ⟨4669643,4891036⟩,
  ⟨4669099,4890515⟩,
  ⟨4668556,4889993⟩,
  ⟨4668013,4889473⟩,
  ⟨4667471,4888953⟩,
  ⟨4666930,4888434⟩,
  ⟨4666389,4887916⟩,
  ⟨4665849,4887398⟩,
  ⟨4665310,4886880⟩,
  ⟨4664771,4886364⟩,
  ⟨4664233,4885848⟩,
  ⟨4663696,4885332⟩,
  ⟨4663159,4884818⟩,
  ⟨4662623,4884303⟩
]

theorem screenA198400Block00736_00768 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00736 screenA198400Boundary00768 screenA198400Rows00736_00768 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 736 screenA198400Rows00736_00768 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00768_00800 : List CellEndpoint := [
  ⟨4662088,4883790⟩,
  ⟨4661553,4883277⟩,
  ⟨4661019,4882765⟩,
  ⟨4660485,4882253⟩,
  ⟨4659952,4881742⟩,
  ⟨4659420,4881231⟩,
  ⟨4658889,4880722⟩,
  ⟨4658358,4880212⟩,
  ⟨4657827,4879704⟩,
  ⟨4657297,4879196⟩,
  ⟨4656768,4878688⟩,
  ⟨4656240,4878182⟩,
  ⟨4655712,4877675⟩,
  ⟨4655185,4877170⟩,
  ⟨4654658,4876665⟩,
  ⟨4654132,4876160⟩,
  ⟨4653607,4875656⟩,
  ⟨4653082,4875153⟩,
  ⟨4652558,4874651⟩,
  ⟨4652034,4874149⟩,
  ⟨4651511,4873647⟩,
  ⟨4650989,4873146⟩,
  ⟨4650467,4872646⟩,
  ⟨4649946,4872146⟩,
  ⟨4649426,4871647⟩,
  ⟨4648906,4871149⟩,
  ⟨4648386,4870651⟩,
  ⟨4647868,4870153⟩,
  ⟨4647350,4869656⟩,
  ⟨4646832,4869160⟩,
  ⟨4646315,4868665⟩,
  ⟨4645799,4868170⟩
]

theorem screenA198400Block00768_00800 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00768 screenA198400Boundary00800 screenA198400Rows00768_00800 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 768 screenA198400Rows00768_00800 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00800_00832 : List CellEndpoint := [
  ⟨4645283,4867675⟩,
  ⟨4644768,4867181⟩,
  ⟨4644253,4866688⟩,
  ⟨4643739,4866195⟩,
  ⟨4643226,4865703⟩,
  ⟨4642713,4865211⟩,
  ⟨4642201,4864720⟩,
  ⟨4641689,4864229⟩,
  ⟨4641178,4863740⟩,
  ⟨4640668,4863250⟩,
  ⟨4640158,4862761⟩,
  ⟨4639649,4862273⟩,
  ⟨4639140,4861785⟩,
  ⟨4638632,4861298⟩,
  ⟨4638124,4860811⟩,
  ⟨4637617,4860325⟩,
  ⟨4637111,4859840⟩,
  ⟨4636605,4859355⟩,
  ⟨4636099,4858870⟩,
  ⟨4635595,4858387⟩,
  ⟨4635090,4857903⟩,
  ⟨4634587,4857421⟩,
  ⟨4634084,4856938⟩,
  ⟨4633581,4856457⟩,
  ⟨4633079,4855975⟩,
  ⟨4632578,4855495⟩,
  ⟨4632077,4855015⟩,
  ⟨4631577,4854535⟩,
  ⟨4631077,4854056⟩,
  ⟨4630578,4853578⟩,
  ⟨4630079,4853100⟩,
  ⟨4629581,4852622⟩
]

theorem screenA198400Block00800_00832 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00800 screenA198400Boundary00832 screenA198400Rows00800_00832 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 800 screenA198400Rows00800_00832 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00832_00864 : List CellEndpoint := [
  ⟨4629084,4852145⟩,
  ⟨4628587,4851669⟩,
  ⟨4628090,4851193⟩,
  ⟨4627594,4850718⟩,
  ⟨4627099,4850243⟩,
  ⟨4626604,4849769⟩,
  ⟨4626110,4849295⟩,
  ⟨4625616,4848822⟩,
  ⟨4625123,4848349⟩,
  ⟨4624630,4847877⟩,
  ⟨4624138,4847406⟩,
  ⟨4623647,4846934⟩,
  ⟨4623156,4846464⟩,
  ⟨4622665,4845994⟩,
  ⟨4622175,4845524⟩,
  ⟨4621686,4845055⟩,
  ⟨4621197,4844587⟩,
  ⟨4620709,4844119⟩,
  ⟨4620221,4843651⟩,
  ⟨4619733,4843184⟩,
  ⟨4619247,4842717⟩,
  ⟨4618760,4842251⟩,
  ⟨4618274,4841786⟩,
  ⟨4617789,4841321⟩,
  ⟨4617305,4840856⟩,
  ⟨4616820,4840392⟩,
  ⟨4616337,4839929⟩,
  ⟨4615853,4839466⟩,
  ⟨4615371,4839003⟩,
  ⟨4614889,4838541⟩,
  ⟨4614407,4838080⟩,
  ⟨4613926,4837619⟩
]

theorem screenA198400Block00832_00864 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00832 screenA198400Boundary00864 screenA198400Rows00832_00864 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 832 screenA198400Rows00832_00864 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00864_00896 : List CellEndpoint := [
  ⟨4613445,4837158⟩,
  ⟨4612965,4836698⟩,
  ⟨4612486,4836239⟩,
  ⟨4612007,4835780⟩,
  ⟨4611528,4835321⟩,
  ⟨4611050,4834863⟩,
  ⟨4610572,4834405⟩,
  ⟨4610095,4833948⟩,
  ⟨4609619,4833492⟩,
  ⟨4609143,4833036⟩,
  ⟨4608667,4832580⟩,
  ⟨4608192,4832125⟩,
  ⟨4607717,4831670⟩,
  ⟨4607243,4831216⟩,
  ⟨4606770,4830762⟩,
  ⟨4606297,4830309⟩,
  ⟨4605824,4829856⟩,
  ⟨4605352,4829404⟩,
  ⟨4604880,4828952⟩,
  ⟨4604409,4828501⟩,
  ⟨4603939,4828050⟩,
  ⟨4603469,4827599⟩,
  ⟨4602999,4827149⟩,
  ⟨4602530,4826700⟩,
  ⟨4602061,4826251⟩,
  ⟨4601593,4825802⟩,
  ⟨4601125,4825354⟩,
  ⟨4600658,4824907⟩,
  ⟨4600191,4824459⟩,
  ⟨4599725,4824013⟩,
  ⟨4599259,4823567⟩,
  ⟨4598794,4823121⟩
]

theorem screenA198400Block00864_00896 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00864 screenA198400Boundary00896 screenA198400Rows00864_00896 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 864 screenA198400Rows00864_00896 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00896_00928 : List CellEndpoint := [
  ⟨4598329,4822675⟩,
  ⟨4597864,4822231⟩,
  ⟨4597401,4821786⟩,
  ⟨4596937,4821342⟩,
  ⟨4596474,4820899⟩,
  ⟨4596012,4820456⟩,
  ⟨4595550,4820013⟩,
  ⟨4595088,4819571⟩,
  ⟨4594627,4819129⟩,
  ⟨4594166,4818688⟩,
  ⟨4593706,4818247⟩,
  ⟨4593247,4817807⟩,
  ⟨4592787,4817367⟩,
  ⟨4592329,4816928⟩,
  ⟨4591870,4816489⟩,
  ⟨4591412,4816050⟩,
  ⟨4590955,4815612⟩,
  ⟨4590498,4815175⟩,
  ⟨4590042,4814737⟩,
  ⟨4589586,4814301⟩,
  ⟨4589130,4813864⟩,
  ⟨4588675,4813428⟩,
  ⟨4588220,4812993⟩,
  ⟨4587766,4812558⟩,
  ⟨4587312,4812123⟩,
  ⟨4586859,4811689⟩,
  ⟨4586406,4811256⟩,
  ⟨4585954,4810822⟩,
  ⟨4585502,4810389⟩,
  ⟨4585050,4809957⟩,
  ⟨4584599,4809525⟩,
  ⟨4584149,4809094⟩
]

theorem screenA198400Block00896_00928 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00896 screenA198400Boundary00928 screenA198400Rows00896_00928 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 896 screenA198400Rows00896_00928 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00928_00960 : List CellEndpoint := [
  ⟨4583699,4808662⟩,
  ⟨4583249,4808232⟩,
  ⟨4582800,4807801⟩,
  ⟨4582351,4807372⟩,
  ⟨4581902,4806942⟩,
  ⟨4581454,4806513⟩,
  ⟨4581007,4806085⟩,
  ⟨4580560,4805657⟩,
  ⟨4580113,4805229⟩,
  ⟨4579667,4804802⟩,
  ⟨4579221,4804375⟩,
  ⟨4578776,4803948⟩,
  ⟨4578331,4803522⟩,
  ⟨4577887,4803097⟩,
  ⟨4577443,4802671⟩,
  ⟨4576999,4802247⟩,
  ⟨4576556,4801822⟩,
  ⟨4576113,4801398⟩,
  ⟨4575671,4800975⟩,
  ⟨4575229,4800552⟩,
  ⟨4574787,4800129⟩,
  ⟨4574346,4799707⟩,
  ⟨4573906,4799285⟩,
  ⟨4573466,4798863⟩,
  ⟨4573026,4798442⟩,
  ⟨4572587,4798022⟩,
  ⟨4572148,4797601⟩,
  ⟨4571709,4797182⟩,
  ⟨4571271,4796762⟩,
  ⟨4570833,4796343⟩,
  ⟨4570396,4795924⟩,
  ⟨4569959,4795506⟩
]

theorem screenA198400Block00928_00960 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00928 screenA198400Boundary00960 screenA198400Rows00928_00960 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 928 screenA198400Rows00928_00960 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00960_00992 : List CellEndpoint := [
  ⟨4569523,4795088⟩,
  ⟨4569087,4794671⟩,
  ⟨4568651,4794254⟩,
  ⟨4568216,4793837⟩,
  ⟨4567782,4793421⟩,
  ⟨4567347,4793005⟩,
  ⟨4566913,4792590⟩,
  ⟨4566480,4792175⟩,
  ⟨4566047,4791760⟩,
  ⟨4565614,4791346⟩,
  ⟨4565182,4790932⟩,
  ⟨4564750,4790519⟩,
  ⟨4564318,4790106⟩,
  ⟨4563887,4789693⟩,
  ⟨4563457,4789281⟩,
  ⟨4563026,4788869⟩,
  ⟨4562596,4788457⟩,
  ⟨4562167,4788046⟩,
  ⟨4561738,4787635⟩,
  ⟨4561309,4787225⟩,
  ⟨4560881,4786815⟩,
  ⟨4560453,4786406⟩,
  ⟨4560026,4785996⟩,
  ⟨4559599,4785588⟩,
  ⟨4559172,4785179⟩,
  ⟨4558746,4784771⟩,
  ⟨4558320,4784363⟩,
  ⟨4557894,4783956⟩,
  ⟨4557469,4783549⟩,
  ⟨4557045,4783143⟩,
  ⟨4556620,4782737⟩,
  ⟨4556197,4782331⟩
]

theorem screenA198400Block00960_00992 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00960 screenA198400Boundary00992 screenA198400Rows00960_00992 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 960 screenA198400Rows00960_00992 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00992_01024 : List CellEndpoint := [
  ⟨4555773,4781926⟩,
  ⟨4555350,4781521⟩,
  ⟨4554927,4781116⟩,
  ⟨4554505,4780712⟩,
  ⟨4554083,4780308⟩,
  ⟨4553661,4779904⟩,
  ⟨4553240,4779501⟩,
  ⟨4552819,4779098⟩,
  ⟨4552399,4778696⟩,
  ⟨4551979,4778294⟩,
  ⟨4551559,4777892⟩,
  ⟨4551140,4777491⟩,
  ⟨4550721,4777090⟩,
  ⟨4550303,4776690⟩,
  ⟨4549885,4776290⟩,
  ⟨4549467,4775890⟩,
  ⟨4549049,4775490⟩,
  ⟨4548632,4775091⟩,
  ⟨4548216,4774693⟩,
  ⟨4547800,4774294⟩,
  ⟨4547384,4773896⟩,
  ⟨4546968,4773499⟩,
  ⟨4546553,4773101⟩,
  ⟨4546139,4772704⟩,
  ⟨4545724,4772308⟩,
  ⟨4545310,4771912⟩,
  ⟨4544897,4771516⟩,
  ⟨4544483,4771120⟩,
  ⟨4544070,4770725⟩,
  ⟨4543658,4770331⟩,
  ⟨4543246,4769936⟩,
  ⟨4542834,4769542⟩
]

theorem screenA198400Block00992_01024 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00992 screenA198400Boundary01024 screenA198400Rows00992_01024 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 992 screenA198400Rows00992_01024 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows00512_00576 : List CellEndpoint := screenA198400Rows00512_00544++screenA198400Rows00544_00576
theorem screenA198400Block00512_00576 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00512 screenA198400Boundary00576 screenA198400Rows00512_00576 :=
  screenA198400Block00512_00544.append screenA198400Block00544_00576

def screenA198400Rows00576_00640 : List CellEndpoint := screenA198400Rows00576_00608++screenA198400Rows00608_00640
theorem screenA198400Block00576_00640 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00576 screenA198400Boundary00640 screenA198400Rows00576_00640 :=
  screenA198400Block00576_00608.append screenA198400Block00608_00640

def screenA198400Rows00512_00640 : List CellEndpoint := screenA198400Rows00512_00576++screenA198400Rows00576_00640
theorem screenA198400Block00512_00640 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00512 screenA198400Boundary00640 screenA198400Rows00512_00640 :=
  screenA198400Block00512_00576.append screenA198400Block00576_00640

def screenA198400Rows00640_00704 : List CellEndpoint := screenA198400Rows00640_00672++screenA198400Rows00672_00704
theorem screenA198400Block00640_00704 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00640 screenA198400Boundary00704 screenA198400Rows00640_00704 :=
  screenA198400Block00640_00672.append screenA198400Block00672_00704

def screenA198400Rows00704_00768 : List CellEndpoint := screenA198400Rows00704_00736++screenA198400Rows00736_00768
theorem screenA198400Block00704_00768 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00704 screenA198400Boundary00768 screenA198400Rows00704_00768 :=
  screenA198400Block00704_00736.append screenA198400Block00736_00768

def screenA198400Rows00640_00768 : List CellEndpoint := screenA198400Rows00640_00704++screenA198400Rows00704_00768
theorem screenA198400Block00640_00768 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00640 screenA198400Boundary00768 screenA198400Rows00640_00768 :=
  screenA198400Block00640_00704.append screenA198400Block00704_00768

def screenA198400Rows00512_00768 : List CellEndpoint := screenA198400Rows00512_00640++screenA198400Rows00640_00768
theorem screenA198400Block00512_00768 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00512 screenA198400Boundary00768 screenA198400Rows00512_00768 :=
  screenA198400Block00512_00640.append screenA198400Block00640_00768

def screenA198400Rows00768_00832 : List CellEndpoint := screenA198400Rows00768_00800++screenA198400Rows00800_00832
theorem screenA198400Block00768_00832 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00768 screenA198400Boundary00832 screenA198400Rows00768_00832 :=
  screenA198400Block00768_00800.append screenA198400Block00800_00832

def screenA198400Rows00832_00896 : List CellEndpoint := screenA198400Rows00832_00864++screenA198400Rows00864_00896
theorem screenA198400Block00832_00896 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00832 screenA198400Boundary00896 screenA198400Rows00832_00896 :=
  screenA198400Block00832_00864.append screenA198400Block00864_00896

def screenA198400Rows00768_00896 : List CellEndpoint := screenA198400Rows00768_00832++screenA198400Rows00832_00896
theorem screenA198400Block00768_00896 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00768 screenA198400Boundary00896 screenA198400Rows00768_00896 :=
  screenA198400Block00768_00832.append screenA198400Block00832_00896

def screenA198400Rows00896_00960 : List CellEndpoint := screenA198400Rows00896_00928++screenA198400Rows00928_00960
theorem screenA198400Block00896_00960 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00896 screenA198400Boundary00960 screenA198400Rows00896_00960 :=
  screenA198400Block00896_00928.append screenA198400Block00928_00960

def screenA198400Rows00960_01024 : List CellEndpoint := screenA198400Rows00960_00992++screenA198400Rows00992_01024
theorem screenA198400Block00960_01024 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00960 screenA198400Boundary01024 screenA198400Rows00960_01024 :=
  screenA198400Block00960_00992.append screenA198400Block00992_01024

def screenA198400Rows00896_01024 : List CellEndpoint := screenA198400Rows00896_00960++screenA198400Rows00960_01024
theorem screenA198400Block00896_01024 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00896 screenA198400Boundary01024 screenA198400Rows00896_01024 :=
  screenA198400Block00896_00960.append screenA198400Block00960_01024

def screenA198400Rows00768_01024 : List CellEndpoint := screenA198400Rows00768_00896++screenA198400Rows00896_01024
theorem screenA198400Block00768_01024 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00768 screenA198400Boundary01024 screenA198400Rows00768_01024 :=
  screenA198400Block00768_00896.append screenA198400Block00896_01024

def screenA198400Rows00512_01024 : List CellEndpoint := screenA198400Rows00512_00768++screenA198400Rows00768_01024
theorem screenA198400Block00512_01024 : GridCertificateBlock screenA198400Parameters screenA198400Boundary00512 screenA198400Boundary01024 screenA198400Rows00512_01024 :=
  screenA198400Block00512_00768.append screenA198400Block00768_01024

end V8.RealModel.ScreenGrid
