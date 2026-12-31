import V8Math.ScreenA247400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA247400Rows01024_01056 : List CellEndpoint := [
  ⟨4591128,4815730⟩,
  ⟨4590721,4815340⟩,
  ⟨4590314,4814950⟩,
  ⟨4589908,4814561⟩,
  ⟨4589502,4814173⟩,
  ⟨4589096,4813784⟩,
  ⟨4588691,4813396⟩,
  ⟨4588286,4813009⟩,
  ⟨4587882,4812621⟩,
  ⟨4587478,4812234⟩,
  ⟨4587074,4811848⟩,
  ⟨4586671,4811461⟩,
  ⟨4586268,4811075⟩,
  ⟨4585865,4810690⟩,
  ⟨4585463,4810304⟩,
  ⟨4585061,4809919⟩,
  ⟨4584659,4809535⟩,
  ⟨4584258,4809151⟩,
  ⟨4583857,4808767⟩,
  ⟨4583456,4808383⟩,
  ⟨4583056,4808000⟩,
  ⟨4582656,4807617⟩,
  ⟨4582257,4807234⟩,
  ⟨4581857,4806852⟩,
  ⟨4581459,4806470⟩,
  ⟨4581060,4806089⟩,
  ⟨4580662,4805707⟩,
  ⟨4580264,4805327⟩,
  ⟨4579867,4804946⟩,
  ⟨4579470,4804566⟩,
  ⟨4579073,4804186⟩,
  ⟨4578677,4803806⟩
]

theorem screenA247400Block01024_01056 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01024 screenA247400Boundary01056 screenA247400Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1024 screenA247400Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01056_01088 : List CellEndpoint := [
  ⟨4578281,4803427⟩,
  ⟨4577885,4803048⟩,
  ⟨4577490,4802670⟩,
  ⟨4577095,4802292⟩,
  ⟨4576700,4801914⟩,
  ⟨4576305,4801536⟩,
  ⟨4575911,4801159⟩,
  ⟨4575518,4800782⟩,
  ⟨4575124,4800405⟩,
  ⟨4574731,4800029⟩,
  ⟨4574339,4799653⟩,
  ⟨4573947,4799278⟩,
  ⟨4573555,4798902⟩,
  ⟨4573163,4798527⟩,
  ⟨4572772,4798153⟩,
  ⟨4572381,4797778⟩,
  ⟨4571990,4797404⟩,
  ⟨4571600,4797031⟩,
  ⟨4571210,4796657⟩,
  ⟨4570820,4796284⟩,
  ⟨4570431,4795912⟩,
  ⟨4570042,4795539⟩,
  ⟨4569653,4795167⟩,
  ⟨4569265,4794796⟩,
  ⟨4568877,4794424⟩,
  ⟨4568489,4794053⟩,
  ⟨4568102,4793682⟩,
  ⟨4567715,4793312⟩,
  ⟨4567328,4792942⟩,
  ⟨4566942,4792572⟩,
  ⟨4566556,4792202⟩,
  ⟨4566170,4791833⟩
]

theorem screenA247400Block01056_01088 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01056 screenA247400Boundary01088 screenA247400Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1056 screenA247400Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01088_01120 : List CellEndpoint := [
  ⟨4565785,4791464⟩,
  ⟨4565400,4791095⟩,
  ⟨4565015,4790727⟩,
  ⟨4564631,4790359⟩,
  ⟨4564246,4789992⟩,
  ⟨4563863,4789624⟩,
  ⟨4563479,4789257⟩,
  ⟨4563096,4788890⟩,
  ⟨4562713,4788524⟩,
  ⟨4562331,4788158⟩,
  ⟨4561949,4787792⟩,
  ⟨4561567,4787427⟩,
  ⟨4561185,4787061⟩,
  ⟨4560804,4786696⟩,
  ⟨4560423,4786332⟩,
  ⟨4560043,4785968⟩,
  ⟨4559662,4785604⟩,
  ⟨4559282,4785240⟩,
  ⟨4558903,4784877⟩,
  ⟨4558523,4784514⟩,
  ⟨4558144,4784151⟩,
  ⟨4557766,4783788⟩,
  ⟨4557387,4783426⟩,
  ⟨4557009,4783064⟩,
  ⟨4556631,4782703⟩,
  ⟨4556254,4782342⟩,
  ⟨4555877,4781981⟩,
  ⟨4555500,4781620⟩,
  ⟨4555124,4781260⟩,
  ⟨4554747,4780899⟩,
  ⟨4554371,4780540⟩,
  ⟨4553996,4780180⟩
]

theorem screenA247400Block01088_01120 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01088 screenA247400Boundary01120 screenA247400Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1088 screenA247400Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01120_01152 : List CellEndpoint := [
  ⟨4553621,4779821⟩,
  ⟨4553246,4779462⟩,
  ⟨4552871,4779104⟩,
  ⟨4552496,4778745⟩,
  ⟨4552122,4778387⟩,
  ⟨4551749,4778030⟩,
  ⟨4551375,4777672⟩,
  ⟨4551002,4777315⟩,
  ⟨4550629,4776958⟩,
  ⟨4550257,4776602⟩,
  ⟨4549884,4776246⟩,
  ⟨4549512,4775890⟩,
  ⟨4549141,4775534⟩,
  ⟨4548769,4775179⟩,
  ⟨4548398,4774823⟩,
  ⟨4548028,4774469⟩,
  ⟨4547657,4774114⟩,
  ⟨4547287,4773760⟩,
  ⟨4546917,4773406⟩,
  ⟨4546548,4773052⟩,
  ⟨4546178,4772699⟩,
  ⟨4545809,4772346⟩,
  ⟨4545441,4771993⟩,
  ⟨4545072,4771641⟩,
  ⟨4544704,4771288⟩,
  ⟨4544336,4770937⟩,
  ⟨4543969,4770585⟩,
  ⟨4543602,4770233⟩,
  ⟨4543235,4769882⟩,
  ⟨4542868,4769532⟩,
  ⟨4542502,4769181⟩,
  ⟨4542136,4768831⟩
]

theorem screenA247400Block01120_01152 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01120 screenA247400Boundary01152 screenA247400Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1120 screenA247400Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01152_01184 : List CellEndpoint := [
  ⟨4541770,4768481⟩,
  ⟨4541405,4768131⟩,
  ⟨4541039,4767782⟩,
  ⟨4540674,4767433⟩,
  ⟨4540310,4767084⟩,
  ⟨4539946,4766735⟩,
  ⟨4539582,4766387⟩,
  ⟨4539218,4766039⟩,
  ⟨4538854,4765691⟩,
  ⟨4538491,4765344⟩,
  ⟨4538128,4764997⟩,
  ⟨4537766,4764650⟩,
  ⟨4537403,4764303⟩,
  ⟨4537041,4763957⟩,
  ⟨4536680,4763611⟩,
  ⟨4536318,4763265⟩,
  ⟨4535957,4762919⟩,
  ⟨4535596,4762574⟩,
  ⟨4535236,4762229⟩,
  ⟨4534875,4761884⟩,
  ⟨4534515,4761540⟩,
  ⟨4534156,4761196⟩,
  ⟨4533796,4760852⟩,
  ⟨4533437,4760508⟩,
  ⟨4533078,4760165⟩,
  ⟨4532719,4759822⟩,
  ⟨4532361,4759479⟩,
  ⟨4532003,4759136⟩,
  ⟨4531645,4758794⟩,
  ⟨4531287,4758452⟩,
  ⟨4530930,4758110⟩,
  ⟨4530573,4757769⟩
]

theorem screenA247400Block01152_01184 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01152 screenA247400Boundary01184 screenA247400Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1152 screenA247400Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01184_01216 : List CellEndpoint := [
  ⟨4530217,4757427⟩,
  ⟨4529860,4757086⟩,
  ⟨4529504,4756746⟩,
  ⟨4529148,4756405⟩,
  ⟨4528792,4756065⟩,
  ⟨4528437,4755725⟩,
  ⟨4528082,4755386⟩,
  ⟨4527727,4755046⟩,
  ⟨4527373,4754707⟩,
  ⟨4527019,4754368⟩,
  ⟨4526665,4754030⟩,
  ⟨4526311,4753691⟩,
  ⟨4525957,4753353⟩,
  ⟨4525604,4753015⟩,
  ⟨4525251,4752678⟩,
  ⟨4524899,4752341⟩,
  ⟨4524546,4752003⟩,
  ⟨4524194,4751667⟩,
  ⟨4523842,4751330⟩,
  ⟨4523491,4750994⟩,
  ⟨4523140,4750658⟩,
  ⟨4522789,4750322⟩,
  ⟨4522438,4749987⟩,
  ⟨4522087,4749651⟩,
  ⟨4521737,4749316⟩,
  ⟨4521387,4748982⟩,
  ⟨4521037,4748647⟩,
  ⟨4520688,4748313⟩,
  ⟨4520339,4747979⟩,
  ⟨4519990,4747645⟩,
  ⟨4519641,4747312⟩,
  ⟨4519293,4746979⟩
]

theorem screenA247400Block01184_01216 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01184 screenA247400Boundary01216 screenA247400Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1184 screenA247400Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01216_01248 : List CellEndpoint := [
  ⟨4518945,4746646⟩,
  ⟨4518597,4746313⟩,
  ⟨4518249,4745981⟩,
  ⟨4517902,4745648⟩,
  ⟨4517555,4745317⟩,
  ⟨4517208,4744985⟩,
  ⟨4516862,4744653⟩,
  ⟨4516515,4744322⟩,
  ⟨4516169,4743991⟩,
  ⟨4515823,4743661⟩,
  ⟨4515478,4743330⟩,
  ⟨4515133,4743000⟩,
  ⟨4514788,4742670⟩,
  ⟨4514443,4742340⟩,
  ⟨4514098,4742011⟩,
  ⟨4513754,4741682⟩,
  ⟨4513410,4741353⟩,
  ⟨4513066,4741024⟩,
  ⟨4512723,4740695⟩,
  ⟨4512380,4740367⟩,
  ⟨4512037,4740039⟩,
  ⟨4511694,4739711⟩,
  ⟨4511352,4739384⟩,
  ⟨4511009,4739057⟩,
  ⟨4510667,4738730⟩,
  ⟨4510326,4738403⟩,
  ⟨4509984,4738076⟩,
  ⟨4509643,4737750⟩,
  ⟨4509302,4737424⟩,
  ⟨4508961,4737098⟩,
  ⟨4508621,4736773⟩,
  ⟨4508281,4736447⟩
]

theorem screenA247400Block01216_01248 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01216 screenA247400Boundary01248 screenA247400Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1216 screenA247400Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01248_01280 : List CellEndpoint := [
  ⟨4507941,4736122⟩,
  ⟨4507601,4735798⟩,
  ⟨4507262,4735473⟩,
  ⟨4506922,4735149⟩,
  ⟨4506583,4734824⟩,
  ⟨4506245,4734501⟩,
  ⟨4505906,4734177⟩,
  ⟨4505568,4733854⟩,
  ⟨4505230,4733530⟩,
  ⟨4504892,4733207⟩,
  ⟨4504555,4732885⟩,
  ⟨4504218,4732562⟩,
  ⟨4503881,4732240⟩,
  ⟨4503544,4731918⟩,
  ⟨4503207,4731596⟩,
  ⟨4502871,4731275⟩,
  ⟨4502535,4730954⟩,
  ⟨4502199,4730633⟩,
  ⟨4501864,4730312⟩,
  ⟨4501528,4729991⟩,
  ⟨4501193,4729671⟩,
  ⟨4500858,4729351⟩,
  ⟨4500524,4729031⟩,
  ⟨4500190,4728711⟩,
  ⟨4499855,4728392⟩,
  ⟨4499522,4728072⟩,
  ⟨4499188,4727754⟩,
  ⟨4498855,4727435⟩,
  ⟨4498521,4727116⟩,
  ⟨4498189,4726798⟩,
  ⟨4497856,4726480⟩,
  ⟨4497523,4726162⟩
]

theorem screenA247400Block01248_01280 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01248 screenA247400Boundary01280 screenA247400Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1248 screenA247400Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01280_01312 : List CellEndpoint := [
  ⟨4497191,4725845⟩,
  ⟨4496859,4725527⟩,
  ⟨4496528,4725210⟩,
  ⟨4496196,4724893⟩,
  ⟨4495865,4724577⟩,
  ⟨4495534,4724260⟩,
  ⟨4495203,4723944⟩,
  ⟨4494873,4723628⟩,
  ⟨4494542,4723312⟩,
  ⟨4494212,4722997⟩,
  ⟨4493882,4722681⟩,
  ⟨4493553,4722366⟩,
  ⟨4493223,4722051⟩,
  ⟨4492894,4721737⟩,
  ⟨4492565,4721422⟩,
  ⟨4492237,4721108⟩,
  ⟨4491908,4720794⟩,
  ⟨4491580,4720480⟩,
  ⟨4491252,4720167⟩,
  ⟨4490924,4719853⟩,
  ⟨4490597,4719540⟩,
  ⟨4490269,4719228⟩,
  ⟨4489942,4718915⟩,
  ⟨4489615,4718602⟩,
  ⟨4489289,4718290⟩,
  ⟨4488963,4717978⟩,
  ⟨4488636,4717667⟩,
  ⟨4488310,4717355⟩,
  ⟨4487985,4717044⟩,
  ⟨4487659,4716733⟩,
  ⟨4487334,4716422⟩,
  ⟨4487009,4716111⟩
]

theorem screenA247400Block01280_01312 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01280 screenA247400Boundary01312 screenA247400Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1280 screenA247400Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01312_01344 : List CellEndpoint := [
  ⟨4486684,4715801⟩,
  ⟨4486360,4715490⟩,
  ⟨4486035,4715180⟩,
  ⟨4485711,4714871⟩,
  ⟨4485387,4714561⟩,
  ⟨4485064,4714252⟩,
  ⟨4484740,4713942⟩,
  ⟨4484417,4713634⟩,
  ⟨4484094,4713325⟩,
  ⟨4483771,4713016⟩,
  ⟨4483449,4712708⟩,
  ⟨4483126,4712400⟩,
  ⟨4482804,4712092⟩,
  ⟨4482482,4711784⟩,
  ⟨4482161,4711477⟩,
  ⟨4481839,4711170⟩,
  ⟨4481518,4710863⟩,
  ⟨4481197,4710556⟩,
  ⟨4480876,4710249⟩,
  ⟨4480556,4709943⟩,
  ⟨4480235,4709637⟩,
  ⟨4479915,4709331⟩,
  ⟨4479595,4709025⟩,
  ⟨4479276,4708720⟩,
  ⟨4478956,4708414⟩,
  ⟨4478637,4708109⟩,
  ⟨4478318,4707804⟩,
  ⟨4477999,4707500⟩,
  ⟨4477681,4707195⟩,
  ⟨4477362,4706891⟩,
  ⟨4477044,4706587⟩,
  ⟨4476726,4706283⟩
]

theorem screenA247400Block01312_01344 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01312 screenA247400Boundary01344 screenA247400Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1312 screenA247400Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01344_01376 : List CellEndpoint := [
  ⟨4476408,4705980⟩,
  ⟨4476091,4705676⟩,
  ⟨4475774,4705373⟩,
  ⟨4475456,4705070⟩,
  ⟨4475140,4704767⟩,
  ⟨4474823,4704464⟩,
  ⟨4474506,4704162⟩,
  ⟨4474190,4703860⟩,
  ⟨4473874,4703558⟩,
  ⟨4473558,4703256⟩,
  ⟨4473243,4702955⟩,
  ⟨4472927,4702653⟩,
  ⟨4472612,4702352⟩,
  ⟨4472297,4702051⟩,
  ⟨4471983,4701750⟩,
  ⟨4471668,4701450⟩,
  ⟨4471354,4701149⟩,
  ⟨4471040,4700849⟩,
  ⟨4470726,4700549⟩,
  ⟨4470412,4700250⟩,
  ⟨4470099,4699950⟩,
  ⟨4469785,4699651⟩,
  ⟨4469472,4699352⟩,
  ⟨4469159,4699053⟩,
  ⟨4468847,4698754⟩,
  ⟨4468534,4698455⟩,
  ⟨4468222,4698157⟩,
  ⟨4467910,4697859⟩,
  ⟨4467598,4697561⟩,
  ⟨4467287,4697263⟩,
  ⟨4466975,4696966⟩,
  ⟨4466664,4696668⟩
]

theorem screenA247400Block01344_01376 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01344 screenA247400Boundary01376 screenA247400Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1344 screenA247400Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01376_01408 : List CellEndpoint := [
  ⟨4466353,4696371⟩,
  ⟨4466042,4696074⟩,
  ⟨4465732,4695778⟩,
  ⟨4465421,4695481⟩,
  ⟨4465111,4695185⟩,
  ⟨4464801,4694889⟩,
  ⟨4464492,4694593⟩,
  ⟨4464182,4694297⟩,
  ⟨4463873,4694001⟩,
  ⟨4463563,4693706⟩,
  ⟨4463255,4693411⟩,
  ⟨4462946,4693116⟩,
  ⟨4462637,4692821⟩,
  ⟨4462329,4692526⟩,
  ⟨4462021,4692232⟩,
  ⟨4461713,4691938⟩,
  ⟨4461405,4691644⟩,
  ⟨4461098,4691350⟩,
  ⟨4460790,4691057⟩,
  ⟨4460483,4690763⟩,
  ⟨4460176,4690470⟩,
  ⟨4459870,4690177⟩,
  ⟨4459563,4689884⟩,
  ⟨4459257,4689591⟩,
  ⟨4458951,4689299⟩,
  ⟨4458645,4689007⟩,
  ⟨4458339,4688715⟩,
  ⟨4458033,4688423⟩,
  ⟨4457728,4688131⟩,
  ⟨4457423,4687840⟩,
  ⟨4457118,4687548⟩,
  ⟨4456813,4687257⟩
]

theorem screenA247400Block01376_01408 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01376 screenA247400Boundary01408 screenA247400Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1376 screenA247400Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01408_01440 : List CellEndpoint := [
  ⟨4456509,4686966⟩,
  ⟨4456204,4686676⟩,
  ⟨4455900,4686385⟩,
  ⟨4455596,4686095⟩,
  ⟨4455293,4685804⟩,
  ⟨4454989,4685515⟩,
  ⟨4454686,4685225⟩,
  ⟨4454383,4684935⟩,
  ⟨4454080,4684646⟩,
  ⟨4453777,4684357⟩,
  ⟨4453474,4684067⟩,
  ⟨4453172,4683779⟩,
  ⟨4452870,4683490⟩,
  ⟨4452568,4683202⟩,
  ⟨4452266,4682913⟩,
  ⟨4451964,4682625⟩,
  ⟨4451663,4682337⟩,
  ⟨4451362,4682049⟩,
  ⟨4451061,4681762⟩,
  ⟨4450760,4681475⟩,
  ⟨4450459,4681187⟩,
  ⟨4450159,4680900⟩,
  ⟨4449858,4680614⟩,
  ⟨4449558,4680327⟩,
  ⟨4449258,4680041⟩,
  ⟨4448959,4679754⟩,
  ⟨4448659,4679468⟩,
  ⟨4448360,4679182⟩,
  ⟨4448061,4678897⟩,
  ⟨4447762,4678611⟩,
  ⟨4447463,4678326⟩,
  ⟨4447165,4678041⟩
]

theorem screenA247400Block01408_01440 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01408 screenA247400Boundary01440 screenA247400Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1408 screenA247400Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01440_01472 : List CellEndpoint := [
  ⟨4446866,4677756⟩,
  ⟨4446568,4677471⟩,
  ⟨4446270,4677186⟩,
  ⟨4445972,4676902⟩,
  ⟨4445675,4676618⟩,
  ⟨4445377,4676334⟩,
  ⟨4445080,4676050⟩,
  ⟨4444783,4675766⟩,
  ⟨4444486,4675483⟩,
  ⟨4444189,4675199⟩,
  ⟨4443893,4674916⟩,
  ⟨4443597,4674633⟩,
  ⟨4443301,4674350⟩,
  ⟨4443005,4674068⟩,
  ⟨4442709,4673785⟩,
  ⟨4442413,4673503⟩,
  ⟨4442118,4673221⟩,
  ⟨4441823,4672939⟩,
  ⟨4441528,4672657⟩,
  ⟨4441233,4672376⟩,
  ⟨4440938,4672094⟩,
  ⟨4440644,4671813⟩,
  ⟨4440350,4671532⟩,
  ⟨4440055,4671251⟩,
  ⟨4439762,4670970⟩,
  ⟨4439468,4670690⟩,
  ⟨4439174,4670410⟩,
  ⟨4438881,4670130⟩,
  ⟨4438588,4669850⟩,
  ⟨4438295,4669570⟩,
  ⟨4438002,4669290⟩,
  ⟨4437709,4669011⟩
]

theorem screenA247400Block01440_01472 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01440 screenA247400Boundary01472 screenA247400Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1440 screenA247400Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01472_01504 : List CellEndpoint := [
  ⟨4437417,4668731⟩,
  ⟨4437125,4668452⟩,
  ⟨4436832,4668173⟩,
  ⟨4436541,4667895⟩,
  ⟨4436249,4667616⟩,
  ⟨4435957,4667338⟩,
  ⟨4435666,4667059⟩,
  ⟨4435375,4666781⟩,
  ⟨4435084,4666504⟩,
  ⟨4434793,4666226⟩,
  ⟨4434502,4665948⟩,
  ⟨4434212,4665671⟩,
  ⟨4433921,4665394⟩,
  ⟨4433631,4665117⟩,
  ⟨4433341,4664840⟩,
  ⟨4433052,4664563⟩,
  ⟨4432762,4664287⟩,
  ⟨4432473,4664010⟩,
  ⟨4432183,4663734⟩,
  ⟨4431894,4663458⟩,
  ⟨4431606,4663182⟩,
  ⟨4431317,4662907⟩,
  ⟨4431028,4662631⟩,
  ⟨4430740,4662356⟩,
  ⟨4430452,4662081⟩,
  ⟨4430164,4661806⟩,
  ⟨4429876,4661531⟩,
  ⟨4429588,4661256⟩,
  ⟨4429301,4660982⟩,
  ⟨4429014,4660707⟩,
  ⟨4428726,4660433⟩,
  ⟨4428439,4660159⟩
]

theorem screenA247400Block01472_01504 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01472 screenA247400Boundary01504 screenA247400Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1472 screenA247400Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01504_01536 : List CellEndpoint := [
  ⟨4428153,4659886⟩,
  ⟨4427866,4659612⟩,
  ⟨4427580,4659338⟩,
  ⟨4427293,4659065⟩,
  ⟨4427007,4658792⟩,
  ⟨4426721,4658519⟩,
  ⟨4426436,4658246⟩,
  ⟨4426150,4657974⟩,
  ⟨4425865,4657701⟩,
  ⟨4425579,4657429⟩,
  ⟨4425294,4657157⟩,
  ⟨4425009,4656885⟩,
  ⟨4424725,4656613⟩,
  ⟨4424440,4656341⟩,
  ⟨4424156,4656070⟩,
  ⟨4423872,4655798⟩,
  ⟨4423588,4655527⟩,
  ⟨4423304,4655256⟩,
  ⟨4423020,4654985⟩,
  ⟨4422737,4654715⟩,
  ⟨4422453,4654444⟩,
  ⟨4422170,4654174⟩,
  ⟨4421887,4653904⟩,
  ⟨4421604,4653634⟩,
  ⟨4421321,4653364⟩,
  ⟨4421039,4653094⟩,
  ⟨4420757,4652825⟩,
  ⟨4420474,4652555⟩,
  ⟨4420192,4652286⟩,
  ⟨4419911,4652017⟩,
  ⟨4419629,4651748⟩,
  ⟨4419347,4651479⟩
]

theorem screenA247400Block01504_01536 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01504 screenA247400Boundary01536 screenA247400Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 193000 150 138 2000000 1504 screenA247400Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA247400Rows01024_01088 : List CellEndpoint := screenA247400Rows01024_01056++screenA247400Rows01056_01088
theorem screenA247400Block01024_01088 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01024 screenA247400Boundary01088 screenA247400Rows01024_01088 :=
  screenA247400Block01024_01056.append screenA247400Block01056_01088

def screenA247400Rows01088_01152 : List CellEndpoint := screenA247400Rows01088_01120++screenA247400Rows01120_01152
theorem screenA247400Block01088_01152 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01088 screenA247400Boundary01152 screenA247400Rows01088_01152 :=
  screenA247400Block01088_01120.append screenA247400Block01120_01152

def screenA247400Rows01024_01152 : List CellEndpoint := screenA247400Rows01024_01088++screenA247400Rows01088_01152
theorem screenA247400Block01024_01152 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01024 screenA247400Boundary01152 screenA247400Rows01024_01152 :=
  screenA247400Block01024_01088.append screenA247400Block01088_01152

def screenA247400Rows01152_01216 : List CellEndpoint := screenA247400Rows01152_01184++screenA247400Rows01184_01216
theorem screenA247400Block01152_01216 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01152 screenA247400Boundary01216 screenA247400Rows01152_01216 :=
  screenA247400Block01152_01184.append screenA247400Block01184_01216

def screenA247400Rows01216_01280 : List CellEndpoint := screenA247400Rows01216_01248++screenA247400Rows01248_01280
theorem screenA247400Block01216_01280 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01216 screenA247400Boundary01280 screenA247400Rows01216_01280 :=
  screenA247400Block01216_01248.append screenA247400Block01248_01280

def screenA247400Rows01152_01280 : List CellEndpoint := screenA247400Rows01152_01216++screenA247400Rows01216_01280
theorem screenA247400Block01152_01280 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01152 screenA247400Boundary01280 screenA247400Rows01152_01280 :=
  screenA247400Block01152_01216.append screenA247400Block01216_01280

def screenA247400Rows01024_01280 : List CellEndpoint := screenA247400Rows01024_01152++screenA247400Rows01152_01280
theorem screenA247400Block01024_01280 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01024 screenA247400Boundary01280 screenA247400Rows01024_01280 :=
  screenA247400Block01024_01152.append screenA247400Block01152_01280

def screenA247400Rows01280_01344 : List CellEndpoint := screenA247400Rows01280_01312++screenA247400Rows01312_01344
theorem screenA247400Block01280_01344 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01280 screenA247400Boundary01344 screenA247400Rows01280_01344 :=
  screenA247400Block01280_01312.append screenA247400Block01312_01344

def screenA247400Rows01344_01408 : List CellEndpoint := screenA247400Rows01344_01376++screenA247400Rows01376_01408
theorem screenA247400Block01344_01408 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01344 screenA247400Boundary01408 screenA247400Rows01344_01408 :=
  screenA247400Block01344_01376.append screenA247400Block01376_01408

def screenA247400Rows01280_01408 : List CellEndpoint := screenA247400Rows01280_01344++screenA247400Rows01344_01408
theorem screenA247400Block01280_01408 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01280 screenA247400Boundary01408 screenA247400Rows01280_01408 :=
  screenA247400Block01280_01344.append screenA247400Block01344_01408

def screenA247400Rows01408_01472 : List CellEndpoint := screenA247400Rows01408_01440++screenA247400Rows01440_01472
theorem screenA247400Block01408_01472 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01408 screenA247400Boundary01472 screenA247400Rows01408_01472 :=
  screenA247400Block01408_01440.append screenA247400Block01440_01472

def screenA247400Rows01472_01536 : List CellEndpoint := screenA247400Rows01472_01504++screenA247400Rows01504_01536
theorem screenA247400Block01472_01536 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01472 screenA247400Boundary01536 screenA247400Rows01472_01536 :=
  screenA247400Block01472_01504.append screenA247400Block01504_01536

def screenA247400Rows01408_01536 : List CellEndpoint := screenA247400Rows01408_01472++screenA247400Rows01472_01536
theorem screenA247400Block01408_01536 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01408 screenA247400Boundary01536 screenA247400Rows01408_01536 :=
  screenA247400Block01408_01472.append screenA247400Block01472_01536

def screenA247400Rows01280_01536 : List CellEndpoint := screenA247400Rows01280_01408++screenA247400Rows01408_01536
theorem screenA247400Block01280_01536 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01280 screenA247400Boundary01536 screenA247400Rows01280_01536 :=
  screenA247400Block01280_01408.append screenA247400Block01408_01536

def screenA247400Rows01024_01536 : List CellEndpoint := screenA247400Rows01024_01280++screenA247400Rows01280_01536
theorem screenA247400Block01024_01536 : GridCertificateBlock screenA247400Parameters screenA247400Boundary01024 screenA247400Boundary01536 screenA247400Rows01024_01536 :=
  screenA247400Block01024_01280.append screenA247400Block01280_01536

end V8.RealModel.ScreenGrid
