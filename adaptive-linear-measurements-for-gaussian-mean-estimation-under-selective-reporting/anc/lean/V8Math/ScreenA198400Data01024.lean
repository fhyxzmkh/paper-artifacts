import V8Math.ScreenA198400Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA198400Rows01024_01056 : List CellEndpoint := [
  ⟨4542423,4769149⟩,
  ⟨4542012,4768755⟩,
  ⟨4541601,4768362⟩,
  ⟨4541191,4767970⟩,
  ⟨4540781,4767577⟩,
  ⟨4540371,4767185⟩,
  ⟨4539962,4766794⟩,
  ⟨4539553,4766403⟩,
  ⟨4539145,4766012⟩,
  ⟨4538737,4765621⟩,
  ⟨4538329,4765231⟩,
  ⟨4537921,4764841⟩,
  ⟨4537514,4764452⟩,
  ⟨4537108,4764063⟩,
  ⟨4536701,4763674⟩,
  ⟨4536296,4763286⟩,
  ⟨4535890,4762897⟩,
  ⟨4535485,4762510⟩,
  ⟨4535080,4762122⟩,
  ⟨4534675,4761735⟩,
  ⟨4534271,4761349⟩,
  ⟨4533867,4760962⟩,
  ⟨4533464,4760576⟩,
  ⟨4533061,4760190⟩,
  ⟨4532658,4759805⟩,
  ⟨4532255,4759420⟩,
  ⟨4531853,4759035⟩,
  ⟨4531452,4758651⟩,
  ⟨4531050,4758267⟩,
  ⟨4530649,4757883⟩,
  ⟨4530249,4757500⟩,
  ⟨4529848,4757117⟩
]

theorem screenA198400Block01024_01056 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01024 screenA198400Boundary01056 screenA198400Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1024 screenA198400Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01056_01088 : List CellEndpoint := [
  ⟨4529448,4756734⟩,
  ⟨4529049,4756352⟩,
  ⟨4528649,4755970⟩,
  ⟨4528250,4755588⟩,
  ⟨4527852,4755207⟩,
  ⟨4527454,4754826⟩,
  ⟨4527056,4754445⟩,
  ⟨4526658,4754065⟩,
  ⟨4526261,4753685⟩,
  ⟨4525864,4753305⟩,
  ⟨4525467,4752926⟩,
  ⟨4525071,4752547⟩,
  ⟨4524675,4752168⟩,
  ⟨4524280,4751790⟩,
  ⟨4523885,4751412⟩,
  ⟨4523490,4751034⟩,
  ⟨4523095,4750657⟩,
  ⟨4522701,4750280⟩,
  ⟨4522307,4749903⟩,
  ⟨4521914,4749527⟩,
  ⟨4521520,4749150⟩,
  ⟨4521128,4748775⟩,
  ⟨4520735,4748399⟩,
  ⟨4520343,4748024⟩,
  ⟨4519951,4747649⟩,
  ⟨4519559,4747275⟩,
  ⟨4519168,4746901⟩,
  ⟨4518777,4746527⟩,
  ⟨4518387,4746153⟩,
  ⟨4517997,4745780⟩,
  ⟨4517607,4745407⟩,
  ⟨4517217,4745034⟩
]

theorem screenA198400Block01056_01088 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01056 screenA198400Boundary01088 screenA198400Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1056 screenA198400Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01088_01120 : List CellEndpoint := [
  ⟨4516828,4744662⟩,
  ⟨4516439,4744290⟩,
  ⟨4516051,4743918⟩,
  ⟨4515662,4743547⟩,
  ⟨4515274,4743176⟩,
  ⟨4514887,4742805⟩,
  ⟨4514500,4742435⟩,
  ⟨4514113,4742065⟩,
  ⟨4513726,4741695⟩,
  ⟨4513340,4741326⟩,
  ⟨4512954,4740957⟩,
  ⟨4512568,4740588⟩,
  ⟨4512183,4740219⟩,
  ⟨4511798,4739851⟩,
  ⟨4511413,4739483⟩,
  ⟨4511029,4739115⟩,
  ⟨4510645,4738748⟩,
  ⟨4510261,4738381⟩,
  ⟨4509877,4738014⟩,
  ⟨4509494,4737648⟩,
  ⟨4509111,4737282⟩,
  ⟨4508729,4736916⟩,
  ⟨4508347,4736551⟩,
  ⟨4507965,4736186⟩,
  ⟨4507583,4735821⟩,
  ⟨4507202,4735456⟩,
  ⟨4506821,4735092⟩,
  ⟨4506441,4734728⟩,
  ⟨4506060,4734364⟩,
  ⟨4505680,4734001⟩,
  ⟨4505301,4733638⟩,
  ⟨4504921,4733275⟩
]

theorem screenA198400Block01088_01120 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01088 screenA198400Boundary01120 screenA198400Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1088 screenA198400Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01120_01152 : List CellEndpoint := [
  ⟨4504542,4732913⟩,
  ⟨4504164,4732550⟩,
  ⟨4503785,4732188⟩,
  ⟨4503407,4731827⟩,
  ⟨4503029,4731466⟩,
  ⟨4502652,4731105⟩,
  ⟨4502274,4730744⟩,
  ⟨4501897,4730384⟩,
  ⟨4501521,4730023⟩,
  ⟨4501145,4729664⟩,
  ⟨4500769,4729304⟩,
  ⟨4500393,4728945⟩,
  ⟨4500018,4728586⟩,
  ⟨4499642,4728227⟩,
  ⟨4499268,4727869⟩,
  ⟨4498893,4727511⟩,
  ⟨4498519,4727153⟩,
  ⟨4498145,4726796⟩,
  ⟨4497772,4726438⟩,
  ⟨4497398,4726082⟩,
  ⟨4497025,4725725⟩,
  ⟨4496653,4725369⟩,
  ⟨4496280,4725013⟩,
  ⟨4495908,4724657⟩,
  ⟨4495536,4724301⟩,
  ⟨4495165,4723946⟩,
  ⟨4494794,4723591⟩,
  ⟨4494423,4723237⟩,
  ⟨4494052,4722882⟩,
  ⟨4493682,4722528⟩,
  ⟨4493312,4722175⟩,
  ⟨4492942,4721821⟩
]

theorem screenA198400Block01120_01152 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01120 screenA198400Boundary01152 screenA198400Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1120 screenA198400Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01152_01184 : List CellEndpoint := [
  ⟨4492573,4721468⟩,
  ⟨4492204,4721115⟩,
  ⟨4491835,4720762⟩,
  ⟨4491466,4720410⟩,
  ⟨4491098,4720058⟩,
  ⟨4490730,4719706⟩,
  ⟨4490362,4719355⟩,
  ⟨4489995,4719004⟩,
  ⟨4489628,4718653⟩,
  ⟨4489261,4718302⟩,
  ⟨4488894,4717952⟩,
  ⟨4488528,4717601⟩,
  ⟨4488162,4717252⟩,
  ⟨4487796,4716902⟩,
  ⟨4487431,4716553⟩,
  ⟨4487066,4716204⟩,
  ⟨4486701,4715855⟩,
  ⟨4486337,4715507⟩,
  ⟨4485972,4715158⟩,
  ⟨4485608,4714810⟩,
  ⟨4485245,4714463⟩,
  ⟨4484881,4714115⟩,
  ⟨4484518,4713768⟩,
  ⟨4484155,4713422⟩,
  ⟨4483793,4713075⟩,
  ⟨4483431,4712729⟩,
  ⟨4483069,4712383⟩,
  ⟨4482707,4712037⟩,
  ⟨4482346,4711692⟩,
  ⟨4481984,4711346⟩,
  ⟨4481623,4711001⟩,
  ⟨4481263,4710657⟩
]

theorem screenA198400Block01152_01184 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01152 screenA198400Boundary01184 screenA198400Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1152 screenA198400Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01184_01216 : List CellEndpoint := [
  ⟨4480903,4710312⟩,
  ⟨4480543,4709968⟩,
  ⟨4480183,4709624⟩,
  ⟨4479823,4709281⟩,
  ⟨4479464,4708937⟩,
  ⟨4479105,4708594⟩,
  ⟨4478747,4708252⟩,
  ⟨4478388,4707909⟩,
  ⟨4478030,4707567⟩,
  ⟨4477672,4707225⟩,
  ⟨4477315,4706883⟩,
  ⟨4476957,4706542⟩,
  ⟨4476600,4706200⟩,
  ⟨4476244,4705859⟩,
  ⟨4475887,4705519⟩,
  ⟨4475531,4705178⟩,
  ⟨4475175,4704838⟩,
  ⟨4474819,4704498⟩,
  ⟨4474464,4704159⟩,
  ⟨4474109,4703819⟩,
  ⟨4473754,4703480⟩,
  ⟨4473399,4703141⟩,
  ⟨4473045,4702803⟩,
  ⟨4472691,4702464⟩,
  ⟨4472337,4702126⟩,
  ⟨4471984,4701788⟩,
  ⟨4471631,4701451⟩,
  ⟨4471278,4701114⟩,
  ⟨4470925,4700776⟩,
  ⟨4470572,4700440⟩,
  ⟨4470220,4700103⟩,
  ⟨4469868,4699767⟩
]

theorem screenA198400Block01184_01216 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01184 screenA198400Boundary01216 screenA198400Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1184 screenA198400Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01216_01248 : List CellEndpoint := [
  ⟨4469517,4699431⟩,
  ⟨4469165,4699095⟩,
  ⟨4468814,4698759⟩,
  ⟨4468463,4698424⟩,
  ⟨4468113,4698089⟩,
  ⟨4467762,4697754⟩,
  ⟨4467412,4697420⟩,
  ⟨4467062,4697086⟩,
  ⟨4466713,4696752⟩,
  ⟨4466364,4696418⟩,
  ⟨4466014,4696084⟩,
  ⟨4465666,4695751⟩,
  ⟨4465317,4695418⟩,
  ⟨4464969,4695085⟩,
  ⟨4464621,4694753⟩,
  ⟨4464273,4694420⟩,
  ⟨4463926,4694088⟩,
  ⟨4463578,4693757⟩,
  ⟨4463231,4693425⟩,
  ⟨4462885,4693094⟩,
  ⟨4462538,4692763⟩,
  ⟨4462192,4692432⟩,
  ⟨4461846,4692101⟩,
  ⟨4461500,4691771⟩,
  ⟨4461155,4691441⟩,
  ⟨4460810,4691111⟩,
  ⟨4460465,4690782⟩,
  ⟨4460120,4690452⟩,
  ⟨4459776,4690123⟩,
  ⟨4459432,4689794⟩,
  ⟨4459088,4689466⟩,
  ⟨4458744,4689137⟩
]

theorem screenA198400Block01216_01248 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01216 screenA198400Boundary01248 screenA198400Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1216 screenA198400Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01248_01280 : List CellEndpoint := [
  ⟨4458400,4688809⟩,
  ⟨4458057,4688481⟩,
  ⟨4457714,4688154⟩,
  ⟨4457372,4687826⟩,
  ⟨4457029,4687499⟩,
  ⟨4456687,4687172⟩,
  ⟨4456345,4686846⟩,
  ⟨4456003,4686519⟩,
  ⟨4455662,4686193⟩,
  ⟨4455321,4685867⟩,
  ⟨4454980,4685541⟩,
  ⟨4454639,4685216⟩,
  ⟨4454299,4684891⟩,
  ⟨4453959,4684566⟩,
  ⟨4453619,4684241⟩,
  ⟨4453279,4683916⟩,
  ⟨4452939,4683592⟩,
  ⟨4452600,4683268⟩,
  ⟨4452261,4682944⟩,
  ⟨4451923,4682621⟩,
  ⟨4451584,4682297⟩,
  ⟨4451246,4681974⟩,
  ⟨4450908,4681651⟩,
  ⟨4450570,4681329⟩,
  ⟨4450233,4681006⟩,
  ⟨4449895,4680684⟩,
  ⟨4449558,4680362⟩,
  ⟨4449221,4680040⟩,
  ⟨4448885,4679719⟩,
  ⟨4448549,4679398⟩,
  ⟨4448212,4679077⟩,
  ⟨4447877,4678756⟩
]

theorem screenA198400Block01248_01280 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01248 screenA198400Boundary01280 screenA198400Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1248 screenA198400Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01280_01312 : List CellEndpoint := [
  ⟨4447541,4678435⟩,
  ⟨4447206,4678115⟩,
  ⟨4446871,4677795⟩,
  ⟨4446536,4677475⟩,
  ⟨4446201,4677155⟩,
  ⟨4445867,4676836⟩,
  ⟨4445532,4676517⟩,
  ⟨4445199,4676198⟩,
  ⟨4444865,4675879⟩,
  ⟨4444531,4675561⟩,
  ⟨4444198,4675242⟩,
  ⟨4443865,4674924⟩,
  ⟨4443532,4674607⟩,
  ⟨4443200,4674289⟩,
  ⟨4442868,4673972⟩,
  ⟨4442536,4673654⟩,
  ⟨4442204,4673337⟩,
  ⟨4441872,4673021⟩,
  ⟨4441541,4672704⟩,
  ⟨4441210,4672388⟩,
  ⟨4440879,4672072⟩,
  ⟨4440548,4671756⟩,
  ⟨4440218,4671441⟩,
  ⟨4439887,4671125⟩,
  ⟨4439558,4670810⟩,
  ⟨4439228,4670495⟩,
  ⟨4438898,4670181⟩,
  ⟨4438569,4669866⟩,
  ⟨4438240,4669552⟩,
  ⟨4437911,4669238⟩,
  ⟨4437583,4668924⟩,
  ⟨4437254,4668610⟩
]

theorem screenA198400Block01280_01312 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01280 screenA198400Boundary01312 screenA198400Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1280 screenA198400Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01312_01344 : List CellEndpoint := [
  ⟨4436926,4668297⟩,
  ⟨4436598,4667984⟩,
  ⟨4436270,4667671⟩,
  ⟨4435943,4667358⟩,
  ⟨4435616,4667046⟩,
  ⟨4435289,4666734⟩,
  ⟨4434962,4666421⟩,
  ⟨4434635,4666110⟩,
  ⟨4434309,4665798⟩,
  ⟨4433983,4665487⟩,
  ⟨4433657,4665175⟩,
  ⟨4433332,4664864⟩,
  ⟨4433006,4664554⟩,
  ⟨4432681,4664243⟩,
  ⟨4432356,4663933⟩,
  ⟨4432031,4663623⟩,
  ⟨4431707,4663313⟩,
  ⟨4431382,4663003⟩,
  ⟨4431058,4662694⟩,
  ⟨4430734,4662384⟩,
  ⟨4430411,4662075⟩,
  ⟨4430087,4661767⟩,
  ⟨4429764,4661458⟩,
  ⟨4429441,4661150⟩,
  ⟨4429118,4660841⟩,
  ⟨4428796,4660533⟩,
  ⟨4428474,4660226⟩,
  ⟨4428151,4659918⟩,
  ⟨4427830,4659611⟩,
  ⟨4427508,4659304⟩,
  ⟨4427186,4658997⟩,
  ⟨4426865,4658690⟩
]

theorem screenA198400Block01312_01344 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01312 screenA198400Boundary01344 screenA198400Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1312 screenA198400Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01344_01376 : List CellEndpoint := [
  ⟨4426544,4658383⟩,
  ⟨4426223,4658077⟩,
  ⟨4425903,4657771⟩,
  ⟨4425582,4657465⟩,
  ⟨4425262,4657160⟩,
  ⟨4424942,4656854⟩,
  ⟨4424623,4656549⟩,
  ⟨4424303,4656244⟩,
  ⟨4423984,4655939⟩,
  ⟨4423665,4655634⟩,
  ⟨4423346,4655330⟩,
  ⟨4423027,4655026⟩,
  ⟨4422709,4654722⟩,
  ⟨4422391,4654418⟩,
  ⟨4422073,4654114⟩,
  ⟨4421755,4653811⟩,
  ⟨4421437,4653508⟩,
  ⟨4421120,4653205⟩,
  ⟨4420803,4652902⟩,
  ⟨4420486,4652599⟩,
  ⟨4420169,4652297⟩,
  ⟨4419853,4651995⟩,
  ⟨4419536,4651693⟩,
  ⟨4419220,4651391⟩,
  ⟨4418904,4651089⟩,
  ⟨4418589,4650788⟩,
  ⟨4418273,4650487⟩,
  ⟨4417958,4650186⟩,
  ⟨4417643,4649885⟩,
  ⟨4417328,4649585⟩,
  ⟨4417013,4649284⟩,
  ⟨4416699,4648984⟩
]

theorem screenA198400Block01344_01376 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01344 screenA198400Boundary01376 screenA198400Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1344 screenA198400Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01376_01408 : List CellEndpoint := [
  ⟨4416385,4648684⟩,
  ⟨4416071,4648385⟩,
  ⟨4415757,4648085⟩,
  ⟨4415443,4647786⟩,
  ⟨4415130,4647486⟩,
  ⟨4414817,4647188⟩,
  ⟨4414504,4646889⟩,
  ⟨4414191,4646590⟩,
  ⟨4413879,4646292⟩,
  ⟨4413566,4645994⟩,
  ⟨4413254,4645696⟩,
  ⟨4412942,4645398⟩,
  ⟨4412630,4645100⟩,
  ⟨4412319,4644803⟩,
  ⟨4412008,4644506⟩,
  ⟨4411696,4644209⟩,
  ⟨4411385,4643912⟩,
  ⟨4411075,4643615⟩,
  ⟨4410764,4643319⟩,
  ⟨4410454,4643023⟩,
  ⟨4410144,4642727⟩,
  ⟨4409834,4642431⟩,
  ⟨4409524,4642135⟩,
  ⟨4409215,4641840⟩,
  ⟨4408905,4641545⟩,
  ⟨4408596,4641250⟩,
  ⟨4408287,4640955⟩,
  ⟨4407979,4640660⟩,
  ⟨4407670,4640366⟩,
  ⟨4407362,4640072⟩,
  ⟨4407054,4639778⟩,
  ⟨4406746,4639484⟩
]

theorem screenA198400Block01376_01408 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01376 screenA198400Boundary01408 screenA198400Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1376 screenA198400Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01408_01440 : List CellEndpoint := [
  ⟨4406438,4639190⟩,
  ⟨4406131,4638896⟩,
  ⟨4405823,4638603⟩,
  ⟨4405516,4638310⟩,
  ⟨4405209,4638017⟩,
  ⟨4404903,4637724⟩,
  ⟨4404596,4637432⟩,
  ⟨4404290,4637140⟩,
  ⟨4403984,4636847⟩,
  ⟨4403678,4636555⟩,
  ⟨4403372,4636264⟩,
  ⟨4403066,4635972⟩,
  ⟨4402761,4635681⟩,
  ⟨4402456,4635389⟩,
  ⟨4402151,4635098⟩,
  ⟨4401846,4634808⟩,
  ⟨4401542,4634517⟩,
  ⟨4401237,4634226⟩,
  ⟨4400933,4633936⟩,
  ⟨4400629,4633646⟩,
  ⟨4400325,4633356⟩,
  ⟨4400022,4633066⟩,
  ⟨4399718,4632777⟩,
  ⟨4399415,4632488⟩,
  ⟨4399112,4632198⟩,
  ⟨4398809,4631909⟩,
  ⟨4398507,4631621⟩,
  ⟨4398204,4631332⟩,
  ⟨4397902,4631044⟩,
  ⟨4397600,4630755⟩,
  ⟨4397298,4630467⟩,
  ⟨4396996,4630179⟩
]

theorem screenA198400Block01408_01440 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01408 screenA198400Boundary01440 screenA198400Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1408 screenA198400Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01440_01472 : List CellEndpoint := [
  ⟨4396695,4629892⟩,
  ⟨4396394,4629604⟩,
  ⟨4396092,4629317⟩,
  ⟨4395792,4629030⟩,
  ⟨4395491,4628743⟩,
  ⟨4395190,4628456⟩,
  ⟨4394890,4628169⟩,
  ⟨4394590,4627883⟩,
  ⟨4394290,4627597⟩,
  ⟨4393990,4627311⟩,
  ⟨4393690,4627025⟩,
  ⟨4393391,4626739⟩,
  ⟨4393092,4626454⟩,
  ⟨4392793,4626168⟩,
  ⟨4392494,4625883⟩,
  ⟨4392195,4625598⟩,
  ⟨4391897,4625313⟩,
  ⟨4391599,4625029⟩,
  ⟨4391300,4624744⟩,
  ⟨4391003,4624460⟩,
  ⟨4390705,4624176⟩,
  ⟨4390407,4623892⟩,
  ⟨4390110,4623608⟩,
  ⟨4389813,4623325⟩,
  ⟨4389516,4623042⟩,
  ⟨4389219,4622758⟩,
  ⟨4388922,4622475⟩,
  ⟨4388626,4622193⟩,
  ⟨4388330,4621910⟩,
  ⟨4388034,4621627⟩,
  ⟨4387738,4621345⟩,
  ⟨4387442,4621063⟩
]

theorem screenA198400Block01440_01472 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01440 screenA198400Boundary01472 screenA198400Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1440 screenA198400Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01472_01504 : List CellEndpoint := [
  ⟨4387146,4620781⟩,
  ⟨4386851,4620499⟩,
  ⟨4386556,4620218⟩,
  ⟨4386261,4619936⟩,
  ⟨4385966,4619655⟩,
  ⟨4385672,4619374⟩,
  ⟨4385377,4619093⟩,
  ⟨4385083,4618812⟩,
  ⟨4384789,4618532⟩,
  ⟨4384495,4618251⟩,
  ⟨4384201,4617971⟩,
  ⟨4383908,4617691⟩,
  ⟨4383614,4617411⟩,
  ⟨4383321,4617132⟩,
  ⟨4383028,4616852⟩,
  ⟨4382735,4616573⟩,
  ⟨4382443,4616294⟩,
  ⟨4382150,4616015⟩,
  ⟨4381858,4615736⟩,
  ⟨4381566,4615457⟩,
  ⟨4381274,4615179⟩,
  ⟨4380982,4614900⟩,
  ⟨4380691,4614622⟩,
  ⟨4380399,4614344⟩,
  ⟨4380108,4614067⟩,
  ⟨4379817,4613789⟩,
  ⟨4379526,4613511⟩,
  ⟨4379236,4613234⟩,
  ⟨4378945,4612957⟩,
  ⟨4378655,4612680⟩,
  ⟨4378365,4612403⟩,
  ⟨4378075,4612127⟩
]

theorem screenA198400Block01472_01504 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01472 screenA198400Boundary01504 screenA198400Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1472 screenA198400Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01504_01536 : List CellEndpoint := [
  ⟨4377785,4611850⟩,
  ⟨4377495,4611574⟩,
  ⟨4377206,4611298⟩,
  ⟨4376916,4611022⟩,
  ⟨4376627,4610746⟩,
  ⟨4376338,4610471⟩,
  ⟨4376050,4610195⟩,
  ⟨4375761,4609920⟩,
  ⟨4375473,4609645⟩,
  ⟨4375184,4609370⟩,
  ⟨4374896,4609095⟩,
  ⟨4374609,4608821⟩,
  ⟨4374321,4608546⟩,
  ⟨4374033,4608272⟩,
  ⟨4373746,4607998⟩,
  ⟨4373459,4607724⟩,
  ⟨4373172,4607450⟩,
  ⟨4372885,4607176⟩,
  ⟨4372598,4606903⟩,
  ⟨4372312,4606630⟩,
  ⟨4372025,4606357⟩,
  ⟨4371739,4606084⟩,
  ⟨4371453,4605811⟩,
  ⟨4371167,4605538⟩,
  ⟨4370882,4605266⟩,
  ⟨4370596,4604994⟩,
  ⟨4370311,4604721⟩,
  ⟨4370026,4604449⟩,
  ⟨4369741,4604178⟩,
  ⟨4369456,4603906⟩,
  ⟨4369171,4603635⟩,
  ⟨4368887,4603363⟩
]

theorem screenA198400Block01504_01536 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01504 screenA198400Boundary01536 screenA198400Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 153000 125 115 1950000 1504 screenA198400Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA198400Rows01024_01088 : List CellEndpoint := screenA198400Rows01024_01056++screenA198400Rows01056_01088
theorem screenA198400Block01024_01088 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01024 screenA198400Boundary01088 screenA198400Rows01024_01088 :=
  screenA198400Block01024_01056.append screenA198400Block01056_01088

def screenA198400Rows01088_01152 : List CellEndpoint := screenA198400Rows01088_01120++screenA198400Rows01120_01152
theorem screenA198400Block01088_01152 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01088 screenA198400Boundary01152 screenA198400Rows01088_01152 :=
  screenA198400Block01088_01120.append screenA198400Block01120_01152

def screenA198400Rows01024_01152 : List CellEndpoint := screenA198400Rows01024_01088++screenA198400Rows01088_01152
theorem screenA198400Block01024_01152 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01024 screenA198400Boundary01152 screenA198400Rows01024_01152 :=
  screenA198400Block01024_01088.append screenA198400Block01088_01152

def screenA198400Rows01152_01216 : List CellEndpoint := screenA198400Rows01152_01184++screenA198400Rows01184_01216
theorem screenA198400Block01152_01216 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01152 screenA198400Boundary01216 screenA198400Rows01152_01216 :=
  screenA198400Block01152_01184.append screenA198400Block01184_01216

def screenA198400Rows01216_01280 : List CellEndpoint := screenA198400Rows01216_01248++screenA198400Rows01248_01280
theorem screenA198400Block01216_01280 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01216 screenA198400Boundary01280 screenA198400Rows01216_01280 :=
  screenA198400Block01216_01248.append screenA198400Block01248_01280

def screenA198400Rows01152_01280 : List CellEndpoint := screenA198400Rows01152_01216++screenA198400Rows01216_01280
theorem screenA198400Block01152_01280 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01152 screenA198400Boundary01280 screenA198400Rows01152_01280 :=
  screenA198400Block01152_01216.append screenA198400Block01216_01280

def screenA198400Rows01024_01280 : List CellEndpoint := screenA198400Rows01024_01152++screenA198400Rows01152_01280
theorem screenA198400Block01024_01280 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01024 screenA198400Boundary01280 screenA198400Rows01024_01280 :=
  screenA198400Block01024_01152.append screenA198400Block01152_01280

def screenA198400Rows01280_01344 : List CellEndpoint := screenA198400Rows01280_01312++screenA198400Rows01312_01344
theorem screenA198400Block01280_01344 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01280 screenA198400Boundary01344 screenA198400Rows01280_01344 :=
  screenA198400Block01280_01312.append screenA198400Block01312_01344

def screenA198400Rows01344_01408 : List CellEndpoint := screenA198400Rows01344_01376++screenA198400Rows01376_01408
theorem screenA198400Block01344_01408 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01344 screenA198400Boundary01408 screenA198400Rows01344_01408 :=
  screenA198400Block01344_01376.append screenA198400Block01376_01408

def screenA198400Rows01280_01408 : List CellEndpoint := screenA198400Rows01280_01344++screenA198400Rows01344_01408
theorem screenA198400Block01280_01408 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01280 screenA198400Boundary01408 screenA198400Rows01280_01408 :=
  screenA198400Block01280_01344.append screenA198400Block01344_01408

def screenA198400Rows01408_01472 : List CellEndpoint := screenA198400Rows01408_01440++screenA198400Rows01440_01472
theorem screenA198400Block01408_01472 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01408 screenA198400Boundary01472 screenA198400Rows01408_01472 :=
  screenA198400Block01408_01440.append screenA198400Block01440_01472

def screenA198400Rows01472_01536 : List CellEndpoint := screenA198400Rows01472_01504++screenA198400Rows01504_01536
theorem screenA198400Block01472_01536 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01472 screenA198400Boundary01536 screenA198400Rows01472_01536 :=
  screenA198400Block01472_01504.append screenA198400Block01504_01536

def screenA198400Rows01408_01536 : List CellEndpoint := screenA198400Rows01408_01472++screenA198400Rows01472_01536
theorem screenA198400Block01408_01536 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01408 screenA198400Boundary01536 screenA198400Rows01408_01536 :=
  screenA198400Block01408_01472.append screenA198400Block01472_01536

def screenA198400Rows01280_01536 : List CellEndpoint := screenA198400Rows01280_01408++screenA198400Rows01408_01536
theorem screenA198400Block01280_01536 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01280 screenA198400Boundary01536 screenA198400Rows01280_01536 :=
  screenA198400Block01280_01408.append screenA198400Block01408_01536

def screenA198400Rows01024_01536 : List CellEndpoint := screenA198400Rows01024_01280++screenA198400Rows01280_01536
theorem screenA198400Block01024_01536 : GridCertificateBlock screenA198400Parameters screenA198400Boundary01024 screenA198400Boundary01536 screenA198400Rows01024_01536 :=
  screenA198400Block01024_01280.append screenA198400Block01280_01536

end V8.RealModel.ScreenGrid
