import V8Math.ScreenA230300Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA230300Rows01024_01056 : List CellEndpoint := [
  ⟨4574215,4799550⟩,
  ⟨4573807,4799159⟩,
  ⟨4573399,4798769⟩,
  ⟨4572991,4798378⟩,
  ⟨4572584,4797989⟩,
  ⟨4572177,4797599⟩,
  ⟨4571770,4797210⟩,
  ⟨4571364,4796821⟩,
  ⟨4570958,4796432⟩,
  ⟨4570553,4796044⟩,
  ⟨4570148,4795656⟩,
  ⟨4569743,4795269⟩,
  ⟨4569339,4794881⟩,
  ⟨4568934,4794495⟩,
  ⟨4568531,4794108⟩,
  ⟨4568127,4793722⟩,
  ⟨4567724,4793336⟩,
  ⟨4567322,4792951⟩,
  ⟨4566919,4792566⟩,
  ⟨4566518,4792181⟩,
  ⟨4566116,4791796⟩,
  ⟨4565715,4791412⟩,
  ⟨4565314,4791028⟩,
  ⟨4564913,4790645⟩,
  ⟨4564513,4790262⟩,
  ⟨4564113,4789879⟩,
  ⟨4563714,4789497⟩,
  ⟨4563315,4789115⟩,
  ⟨4562916,4788733⟩,
  ⟨4562517,4788352⟩,
  ⟨4562119,4787971⟩,
  ⟨4561722,4787590⟩
]

theorem screenA230300Block01024_01056 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01024 screenA230300Boundary01056 screenA230300Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1024 screenA230300Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01056_01088 : List CellEndpoint := [
  ⟨4561324,4787209⟩,
  ⟨4560927,4786829⟩,
  ⟨4560530,4786450⟩,
  ⟨4560134,4786070⟩,
  ⟨4559738,4785691⟩,
  ⟨4559342,4785312⟩,
  ⟨4558947,4784934⟩,
  ⟨4558552,4784556⟩,
  ⟨4558157,4784178⟩,
  ⟨4557763,4783801⟩,
  ⟨4557369,4783424⟩,
  ⟨4556975,4783047⟩,
  ⟨4556582,4782670⟩,
  ⟨4556189,4782294⟩,
  ⟨4555796,4781918⟩,
  ⟨4555404,4781543⟩,
  ⟨4555012,4781168⟩,
  ⟨4554620,4780793⟩,
  ⟨4554229,4780418⟩,
  ⟨4553838,4780044⟩,
  ⟨4553447,4779670⟩,
  ⟨4553057,4779297⟩,
  ⟨4552667,4778923⟩,
  ⟨4552277,4778551⟩,
  ⟨4551888,4778178⟩,
  ⟨4551499,4777806⟩,
  ⟨4551111,4777434⟩,
  ⟨4550722,4777062⟩,
  ⟨4550334,4776691⟩,
  ⟨4549946,4776320⟩,
  ⟨4549559,4775949⟩,
  ⟨4549172,4775579⟩
]

theorem screenA230300Block01056_01088 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01056 screenA230300Boundary01088 screenA230300Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1056 screenA230300Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01088_01120 : List CellEndpoint := [
  ⟨4548785,4775209⟩,
  ⟨4548399,4774839⟩,
  ⟨4548013,4774469⟩,
  ⟨4547627,4774100⟩,
  ⟨4547242,4773731⟩,
  ⟨4546857,4773363⟩,
  ⟨4546472,4772995⟩,
  ⟨4546088,4772627⟩,
  ⟨4545703,4772259⟩,
  ⟨4545320,4771892⟩,
  ⟨4544936,4771525⟩,
  ⟨4544553,4771158⟩,
  ⟨4544170,4770792⟩,
  ⟨4543788,4770426⟩,
  ⟨4543405,4770060⟩,
  ⟨4543023,4769695⟩,
  ⟨4542642,4769330⟩,
  ⟨4542261,4768965⟩,
  ⟨4541880,4768600⟩,
  ⟨4541499,4768236⟩,
  ⟨4541119,4767872⟩,
  ⟨4540739,4767509⟩,
  ⟨4540359,4767145⟩,
  ⟨4539980,4766782⟩,
  ⟨4539601,4766420⟩,
  ⟨4539222,4766057⟩,
  ⟨4538843,4765695⟩,
  ⟨4538465,4765333⟩,
  ⟨4538087,4764972⟩,
  ⟨4537710,4764611⟩,
  ⟨4537333,4764250⟩,
  ⟨4536956,4763889⟩
]

theorem screenA230300Block01088_01120 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01088 screenA230300Boundary01120 screenA230300Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1088 screenA230300Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01120_01152 : List CellEndpoint := [
  ⟨4536579,4763529⟩,
  ⟨4536203,4763169⟩,
  ⟨4535827,4762809⟩,
  ⟨4535451,4762450⟩,
  ⟨4535076,4762090⟩,
  ⟨4534701,4761732⟩,
  ⟨4534326,4761373⟩,
  ⟨4533952,4761015⟩,
  ⟨4533578,4760657⟩,
  ⟨4533204,4760299⟩,
  ⟨4532830,4759942⟩,
  ⟨4532457,4759585⟩,
  ⟨4532084,4759228⟩,
  ⟨4531711,4758871⟩,
  ⟨4531339,4758515⟩,
  ⟨4530967,4758159⟩,
  ⟨4530595,4757804⟩,
  ⟨4530224,4757448⟩,
  ⟨4529853,4757093⟩,
  ⟨4529482,4756739⟩,
  ⟨4529111,4756384⟩,
  ⟨4528741,4756030⟩,
  ⟨4528371,4755676⟩,
  ⟨4528001,4755322⟩,
  ⟨4527632,4754969⟩,
  ⟨4527263,4754616⟩,
  ⟨4526894,4754263⟩,
  ⟨4526526,4753911⟩,
  ⟨4526157,4753559⟩,
  ⟨4525790,4753207⟩,
  ⟨4525422,4752855⟩,
  ⟨4525055,4752504⟩
]

theorem screenA230300Block01120_01152 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01120 screenA230300Boundary01152 screenA230300Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1120 screenA230300Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01152_01184 : List CellEndpoint := [
  ⟨4524688,4752153⟩,
  ⟨4524321,4751802⟩,
  ⟨4523954,4751451⟩,
  ⟨4523588,4751101⟩,
  ⟨4523222,4750751⟩,
  ⟨4522857,4750401⟩,
  ⟨4522492,4750052⟩,
  ⟨4522127,4749703⟩,
  ⟨4521762,4749354⟩,
  ⟨4521397,4749005⟩,
  ⟨4521033,4748657⟩,
  ⟨4520670,4748309⟩,
  ⟨4520306,4747961⟩,
  ⟨4519943,4747614⟩,
  ⟨4519580,4747267⟩,
  ⟨4519217,4746920⟩,
  ⟨4518855,4746573⟩,
  ⟨4518492,4746227⟩,
  ⟨4518131,4745881⟩,
  ⟨4517769,4745535⟩,
  ⟨4517408,4745189⟩,
  ⟨4517047,4744844⟩,
  ⟨4516686,4744499⟩,
  ⟨4516325,4744154⟩,
  ⟨4515965,4743810⟩,
  ⟨4515605,4743466⟩,
  ⟨4515246,4743122⟩,
  ⟨4514886,4742778⟩,
  ⟨4514527,4742435⟩,
  ⟨4514169,4742092⟩,
  ⟨4513810,4741749⟩,
  ⟨4513452,4741406⟩
]

theorem screenA230300Block01152_01184 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01152 screenA230300Boundary01184 screenA230300Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1152 screenA230300Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01184_01216 : List CellEndpoint := [
  ⟨4513094,4741064⟩,
  ⟨4512736,4740722⟩,
  ⟨4512379,4740380⟩,
  ⟨4512022,4740038⟩,
  ⟨4511665,4739697⟩,
  ⟨4511308,4739356⟩,
  ⟨4510952,4739015⟩,
  ⟨4510596,4738675⟩,
  ⟨4510240,4738335⟩,
  ⟨4509885,4737995⟩,
  ⟨4509530,4737655⟩,
  ⟨4509175,4737316⟩,
  ⟨4508820,4736977⟩,
  ⟨4508466,4736638⟩,
  ⟨4508111,4736299⟩,
  ⟨4507758,4735961⟩,
  ⟨4507404,4735623⟩,
  ⟨4507051,4735285⟩,
  ⟨4506698,4734947⟩,
  ⟨4506345,4734610⟩,
  ⟨4505992,4734273⟩,
  ⟨4505640,4733936⟩,
  ⟨4505288,4733599⟩,
  ⟨4504936,4733263⟩,
  ⟨4504585,4732927⟩,
  ⟨4504234,4732591⟩,
  ⟨4503883,4732256⟩,
  ⟨4503532,4731920⟩,
  ⟨4503182,4731585⟩,
  ⟨4502832,4731250⟩,
  ⟨4502482,4730916⟩,
  ⟨4502132,4730582⟩
]

theorem screenA230300Block01184_01216 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01184 screenA230300Boundary01216 screenA230300Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1184 screenA230300Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01216_01248 : List CellEndpoint := [
  ⟨4501783,4730248⟩,
  ⟨4501434,4729914⟩,
  ⟨4501085,4729580⟩,
  ⟨4500736,4729247⟩,
  ⟨4500388,4728914⟩,
  ⟨4500040,4728581⟩,
  ⟨4499692,4728249⟩,
  ⟨4499345,4727917⟩,
  ⟨4498997,4727585⟩,
  ⟨4498650,4727253⟩,
  ⟨4498304,4726921⟩,
  ⟨4497957,4726590⟩,
  ⟨4497611,4726259⟩,
  ⟨4497265,4725928⟩,
  ⟨4496919,4725598⟩,
  ⟨4496574,4725267⟩,
  ⟨4496229,4724937⟩,
  ⟨4495884,4724608⟩,
  ⟨4495539,4724278⟩,
  ⟨4495195,4723949⟩,
  ⟨4494851,4723620⟩,
  ⟨4494507,4723291⟩,
  ⟨4494163,4722963⟩,
  ⟨4493819,4722634⟩,
  ⟨4493476,4722306⟩,
  ⟨4493133,4721978⟩,
  ⟨4492791,4721651⟩,
  ⟨4492448,4721323⟩,
  ⟨4492106,4720996⟩,
  ⟨4491764,4720669⟩,
  ⟨4491423,4720343⟩,
  ⟨4491081,4720017⟩
]

theorem screenA230300Block01216_01248 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01216 screenA230300Boundary01248 screenA230300Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1216 screenA230300Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01248_01280 : List CellEndpoint := [
  ⟨4490740,4719690⟩,
  ⟨4490399,4719365⟩,
  ⟨4490059,4719039⟩,
  ⟨4489718,4718713⟩,
  ⟨4489378,4718388⟩,
  ⟨4489038,4718063⟩,
  ⟨4488698,4717739⟩,
  ⟨4488359,4717414⟩,
  ⟨4488020,4717090⟩,
  ⟨4487681,4716766⟩,
  ⟨4487342,4716442⟩,
  ⟨4487004,4716119⟩,
  ⟨4486666,4715796⟩,
  ⟨4486328,4715473⟩,
  ⟨4485990,4715150⟩,
  ⟨4485652,4714827⟩,
  ⟨4485315,4714505⟩,
  ⟨4484978,4714183⟩,
  ⟨4484642,4713861⟩,
  ⟨4484305,4713539⟩,
  ⟨4483969,4713218⟩,
  ⟨4483633,4712897⟩,
  ⟨4483297,4712576⟩,
  ⟨4482962,4712255⟩,
  ⟨4482626,4711935⟩,
  ⟨4482291,4711615⟩,
  ⟨4481956,4711295⟩,
  ⟨4481622,4710975⟩,
  ⟨4481288,4710655⟩,
  ⟨4480953,4710336⟩,
  ⟨4480620,4710017⟩,
  ⟨4480286,4709698⟩
]

theorem screenA230300Block01248_01280 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01248 screenA230300Boundary01280 screenA230300Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1248 screenA230300Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01280_01312 : List CellEndpoint := [
  ⟨4479953,4709379⟩,
  ⟨4479620,4709061⟩,
  ⟨4479287,4708743⟩,
  ⟨4478954,4708425⟩,
  ⟨4478622,4708107⟩,
  ⟨4478289,4707790⟩,
  ⟨4477957,4707473⟩,
  ⟨4477626,4707156⟩,
  ⟨4477294,4706839⟩,
  ⟨4476963,4706522⟩,
  ⟨4476632,4706206⟩,
  ⟨4476301,4705890⟩,
  ⟨4475971,4705574⟩,
  ⟨4475640,4705258⟩,
  ⟨4475310,4704943⟩,
  ⟨4474980,4704628⟩,
  ⟨4474651,4704313⟩,
  ⟨4474321,4703998⟩,
  ⟨4473992,4703683⟩,
  ⟨4473663,4703369⟩,
  ⟨4473335,4703055⟩,
  ⟨4473006,4702741⟩,
  ⟨4472678,4702427⟩,
  ⟨4472350,4702114⟩,
  ⟨4472022,4701801⟩,
  ⟨4471695,4701488⟩,
  ⟨4471367,4701175⟩,
  ⟨4471040,4700862⟩,
  ⟨4470714,4700550⟩,
  ⟨4470387,4700238⟩,
  ⟨4470060,4699926⟩,
  ⟨4469734,4699614⟩
]

theorem screenA230300Block01280_01312 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01280 screenA230300Boundary01312 screenA230300Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1280 screenA230300Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01312_01344 : List CellEndpoint := [
  ⟨4469408,4699303⟩,
  ⟨4469083,4698992⟩,
  ⟨4468757,4698681⟩,
  ⟨4468432,4698370⟩,
  ⟨4468107,4698059⟩,
  ⟨4467782,4697749⟩,
  ⟨4467457,4697439⟩,
  ⟨4467133,4697129⟩,
  ⟨4466809,4696819⟩,
  ⟨4466485,4696510⟩,
  ⟨4466161,4696200⟩,
  ⟨4465838,4695891⟩,
  ⟨4465515,4695582⟩,
  ⟨4465192,4695274⟩,
  ⟨4464869,4694965⟩,
  ⟨4464546,4694657⟩,
  ⟨4464224,4694349⟩,
  ⟨4463902,4694041⟩,
  ⟨4463580,4693734⟩,
  ⟨4463258,4693426⟩,
  ⟨4462937,4693119⟩,
  ⟨4462615,4692812⟩,
  ⟨4462294,4692506⟩,
  ⟨4461973,4692199⟩,
  ⟨4461653,4691893⟩,
  ⟨4461333,4691587⟩,
  ⟨4461012,4691281⟩,
  ⟨4460692,4690975⟩,
  ⟨4460373,4690670⟩,
  ⟨4460053,4690364⟩,
  ⟨4459734,4690059⟩,
  ⟨4459415,4689754⟩
]

theorem screenA230300Block01312_01344 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01312 screenA230300Boundary01344 screenA230300Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1312 screenA230300Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01344_01376 : List CellEndpoint := [
  ⟨4459096,4689450⟩,
  ⟨4458777,4689145⟩,
  ⟨4458459,4688841⟩,
  ⟨4458141,4688537⟩,
  ⟨4457823,4688233⟩,
  ⟨4457505,4687930⟩,
  ⟨4457187,4687626⟩,
  ⟨4456870,4687323⟩,
  ⟨4456553,4687020⟩,
  ⟨4456236,4686718⟩,
  ⟨4455919,4686415⟩,
  ⟨4455603,4686113⟩,
  ⟨4455286,4685810⟩,
  ⟨4454970,4685509⟩,
  ⟨4454654,4685207⟩,
  ⟨4454339,4684905⟩,
  ⟨4454023,4684604⟩,
  ⟨4453708,4684303⟩,
  ⟨4453393,4684002⟩,
  ⟨4453078,4683701⟩,
  ⟨4452764,4683401⟩,
  ⟨4452449,4683100⟩,
  ⟨4452135,4682800⟩,
  ⟨4451821,4682500⟩,
  ⟨4451507,4682201⟩,
  ⟨4451194,4681901⟩,
  ⟨4450880,4681602⟩,
  ⟨4450567,4681303⟩,
  ⟨4450254,4681004⟩,
  ⟨4449942,4680705⟩,
  ⟨4449629,4680407⟩,
  ⟨4449317,4680108⟩
]

theorem screenA230300Block01344_01376 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01344 screenA230300Boundary01376 screenA230300Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1344 screenA230300Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01376_01408 : List CellEndpoint := [
  ⟨4449005,4679810⟩,
  ⟨4448693,4679512⟩,
  ⟨4448381,4679215⟩,
  ⟨4448070,4678917⟩,
  ⟨4447758,4678620⟩,
  ⟨4447447,4678323⟩,
  ⟨4447137,4678026⟩,
  ⟨4446826,4677729⟩,
  ⟨4446515,4677432⟩,
  ⟨4446205,4677136⟩,
  ⟨4445895,4676840⟩,
  ⟨4445585,4676544⟩,
  ⟨4445276,4676248⟩,
  ⟨4444966,4675953⟩,
  ⟨4444657,4675657⟩,
  ⟨4444348,4675362⟩,
  ⟨4444039,4675067⟩,
  ⟨4443731,4674773⟩,
  ⟨4443422,4674478⟩,
  ⟨4443114,4674184⟩,
  ⟨4442806,4673889⟩,
  ⟨4442498,4673595⟩,
  ⟨4442190,4673302⟩,
  ⟨4441883,4673008⟩,
  ⟨4441576,4672715⟩,
  ⟨4441269,4672421⟩,
  ⟨4440962,4672128⟩,
  ⟨4440655,4671836⟩,
  ⟨4440349,4671543⟩,
  ⟨4440043,4671251⟩,
  ⟨4439737,4670958⟩,
  ⟨4439431,4670666⟩
]

theorem screenA230300Block01376_01408 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01376 screenA230300Boundary01408 screenA230300Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1376 screenA230300Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01408_01440 : List CellEndpoint := [
  ⟨4439125,4670374⟩,
  ⟨4438820,4670083⟩,
  ⟨4438514,4669791⟩,
  ⟨4438209,4669500⟩,
  ⟨4437905,4669209⟩,
  ⟨4437600,4668918⟩,
  ⟨4437296,4668627⟩,
  ⟨4436991,4668337⟩,
  ⟨4436687,4668046⟩,
  ⟨4436383,4667756⟩,
  ⟨4436080,4667466⟩,
  ⟨4435776,4667176⟩,
  ⟨4435473,4666887⟩,
  ⟨4435170,4666597⟩,
  ⟨4434867,4666308⟩,
  ⟨4434564,4666019⟩,
  ⟨4434262,4665730⟩,
  ⟨4433959,4665441⟩,
  ⟨4433657,4665153⟩,
  ⟨4433355,4664865⟩,
  ⟨4433054,4664577⟩,
  ⟨4432752,4664289⟩,
  ⟨4432451,4664001⟩,
  ⟨4432150,4663713⟩,
  ⟨4431849,4663426⟩,
  ⟨4431548,4663139⟩,
  ⟨4431247,4662852⟩,
  ⟨4430947,4662565⟩,
  ⟨4430647,4662278⟩,
  ⟨4430347,4661992⟩,
  ⟨4430047,4661706⟩,
  ⟨4429747,4661419⟩
]

theorem screenA230300Block01408_01440 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01408 screenA230300Boundary01440 screenA230300Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1408 screenA230300Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01440_01472 : List CellEndpoint := [
  ⟨4429448,4661134⟩,
  ⟨4429149,4660848⟩,
  ⟨4428850,4660562⟩,
  ⟨4428551,4660277⟩,
  ⟨4428252,4659992⟩,
  ⟨4427953,4659707⟩,
  ⟨4427655,4659422⟩,
  ⟨4427357,4659137⟩,
  ⟨4427059,4658853⟩,
  ⟨4426761,4658569⟩,
  ⟨4426464,4658284⟩,
  ⟨4426166,4658001⟩,
  ⟨4425869,4657717⟩,
  ⟨4425572,4657433⟩,
  ⟨4425275,4657150⟩,
  ⟨4424979,4656867⟩,
  ⟨4424682,4656584⟩,
  ⟨4424386,4656301⟩,
  ⟨4424090,4656018⟩,
  ⟨4423794,4655736⟩,
  ⟨4423498,4655453⟩,
  ⟨4423203,4655171⟩,
  ⟨4422908,4654889⟩,
  ⟨4422612,4654607⟩,
  ⟨4422317,4654326⟩,
  ⟨4422023,4654044⟩,
  ⟨4421728,4653763⟩,
  ⟨4421434,4653482⟩,
  ⟨4421139,4653201⟩,
  ⟨4420845,4652921⟩,
  ⟨4420552,4652640⟩,
  ⟨4420258,4652360⟩
]

theorem screenA230300Block01440_01472 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01440 screenA230300Boundary01472 screenA230300Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1440 screenA230300Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01472_01504 : List CellEndpoint := [
  ⟨4419964,4652079⟩,
  ⟨4419671,4651799⟩,
  ⟨4419378,4651520⟩,
  ⟨4419085,4651240⟩,
  ⟨4418792,4650960⟩,
  ⟨4418500,4650681⟩,
  ⟨4418207,4650402⟩,
  ⟨4417915,4650123⟩,
  ⟨4417623,4649844⟩,
  ⟨4417331,4649565⟩,
  ⟨4417039,4649287⟩,
  ⟨4416748,4649009⟩,
  ⟨4416456,4648731⟩,
  ⟨4416165,4648453⟩,
  ⟨4415874,4648175⟩,
  ⟨4415583,4647897⟩,
  ⟨4415293,4647620⟩,
  ⟨4415002,4647343⟩,
  ⟨4414712,4647066⟩,
  ⟨4414422,4646789⟩,
  ⟨4414132,4646512⟩,
  ⟨4413842,4646235⟩,
  ⟨4413553,4645959⟩,
  ⟨4413263,4645683⟩,
  ⟨4412974,4645407⟩,
  ⟨4412685,4645131⟩,
  ⟨4412396,4644855⟩,
  ⟨4412107,4644579⟩,
  ⟨4411819,4644304⟩,
  ⟨4411531,4644029⟩,
  ⟨4411242,4643754⟩,
  ⟨4410954,4643479⟩
]

theorem screenA230300Block01472_01504 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01472 screenA230300Boundary01504 screenA230300Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1472 screenA230300Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01504_01536 : List CellEndpoint := [
  ⟨4410667,4643204⟩,
  ⟨4410379,4642930⟩,
  ⟨4410091,4642655⟩,
  ⟨4409804,4642381⟩,
  ⟨4409517,4642107⟩,
  ⟨4409230,4641833⟩,
  ⟨4408943,4641559⟩,
  ⟨4408657,4641286⟩,
  ⟨4408370,4641013⟩,
  ⟨4408084,4640739⟩,
  ⟨4407798,4640466⟩,
  ⟨4407512,4640193⟩,
  ⟨4407226,4639921⟩,
  ⟨4406941,4639648⟩,
  ⟨4406655,4639376⟩,
  ⟨4406370,4639104⟩,
  ⟨4406085,4638831⟩,
  ⟨4405800,4638560⟩,
  ⟨4405515,4638288⟩,
  ⟨4405231,4638016⟩,
  ⟨4404946,4637745⟩,
  ⟨4404662,4637474⟩,
  ⟨4404378,4637203⟩,
  ⟨4404094,4636932⟩,
  ⟨4403811,4636661⟩,
  ⟨4403527,4636390⟩,
  ⟨4403244,4636120⟩,
  ⟨4402960,4635850⟩,
  ⟨4402677,4635580⟩,
  ⟨4402394,4635310⟩,
  ⟨4402112,4635040⟩,
  ⟨4401829,4634770⟩
]

theorem screenA230300Block01504_01536 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01504 screenA230300Boundary01536 screenA230300Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain125Cap115 178000 125 115 1950000 1504 screenA230300Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA230300Rows01024_01088 : List CellEndpoint := screenA230300Rows01024_01056++screenA230300Rows01056_01088
theorem screenA230300Block01024_01088 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01024 screenA230300Boundary01088 screenA230300Rows01024_01088 :=
  screenA230300Block01024_01056.append screenA230300Block01056_01088

def screenA230300Rows01088_01152 : List CellEndpoint := screenA230300Rows01088_01120++screenA230300Rows01120_01152
theorem screenA230300Block01088_01152 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01088 screenA230300Boundary01152 screenA230300Rows01088_01152 :=
  screenA230300Block01088_01120.append screenA230300Block01120_01152

def screenA230300Rows01024_01152 : List CellEndpoint := screenA230300Rows01024_01088++screenA230300Rows01088_01152
theorem screenA230300Block01024_01152 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01024 screenA230300Boundary01152 screenA230300Rows01024_01152 :=
  screenA230300Block01024_01088.append screenA230300Block01088_01152

def screenA230300Rows01152_01216 : List CellEndpoint := screenA230300Rows01152_01184++screenA230300Rows01184_01216
theorem screenA230300Block01152_01216 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01152 screenA230300Boundary01216 screenA230300Rows01152_01216 :=
  screenA230300Block01152_01184.append screenA230300Block01184_01216

def screenA230300Rows01216_01280 : List CellEndpoint := screenA230300Rows01216_01248++screenA230300Rows01248_01280
theorem screenA230300Block01216_01280 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01216 screenA230300Boundary01280 screenA230300Rows01216_01280 :=
  screenA230300Block01216_01248.append screenA230300Block01248_01280

def screenA230300Rows01152_01280 : List CellEndpoint := screenA230300Rows01152_01216++screenA230300Rows01216_01280
theorem screenA230300Block01152_01280 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01152 screenA230300Boundary01280 screenA230300Rows01152_01280 :=
  screenA230300Block01152_01216.append screenA230300Block01216_01280

def screenA230300Rows01024_01280 : List CellEndpoint := screenA230300Rows01024_01152++screenA230300Rows01152_01280
theorem screenA230300Block01024_01280 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01024 screenA230300Boundary01280 screenA230300Rows01024_01280 :=
  screenA230300Block01024_01152.append screenA230300Block01152_01280

def screenA230300Rows01280_01344 : List CellEndpoint := screenA230300Rows01280_01312++screenA230300Rows01312_01344
theorem screenA230300Block01280_01344 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01280 screenA230300Boundary01344 screenA230300Rows01280_01344 :=
  screenA230300Block01280_01312.append screenA230300Block01312_01344

def screenA230300Rows01344_01408 : List CellEndpoint := screenA230300Rows01344_01376++screenA230300Rows01376_01408
theorem screenA230300Block01344_01408 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01344 screenA230300Boundary01408 screenA230300Rows01344_01408 :=
  screenA230300Block01344_01376.append screenA230300Block01376_01408

def screenA230300Rows01280_01408 : List CellEndpoint := screenA230300Rows01280_01344++screenA230300Rows01344_01408
theorem screenA230300Block01280_01408 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01280 screenA230300Boundary01408 screenA230300Rows01280_01408 :=
  screenA230300Block01280_01344.append screenA230300Block01344_01408

def screenA230300Rows01408_01472 : List CellEndpoint := screenA230300Rows01408_01440++screenA230300Rows01440_01472
theorem screenA230300Block01408_01472 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01408 screenA230300Boundary01472 screenA230300Rows01408_01472 :=
  screenA230300Block01408_01440.append screenA230300Block01440_01472

def screenA230300Rows01472_01536 : List CellEndpoint := screenA230300Rows01472_01504++screenA230300Rows01504_01536
theorem screenA230300Block01472_01536 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01472 screenA230300Boundary01536 screenA230300Rows01472_01536 :=
  screenA230300Block01472_01504.append screenA230300Block01504_01536

def screenA230300Rows01408_01536 : List CellEndpoint := screenA230300Rows01408_01472++screenA230300Rows01472_01536
theorem screenA230300Block01408_01536 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01408 screenA230300Boundary01536 screenA230300Rows01408_01536 :=
  screenA230300Block01408_01472.append screenA230300Block01472_01536

def screenA230300Rows01280_01536 : List CellEndpoint := screenA230300Rows01280_01408++screenA230300Rows01408_01536
theorem screenA230300Block01280_01536 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01280 screenA230300Boundary01536 screenA230300Rows01280_01536 :=
  screenA230300Block01280_01408.append screenA230300Block01408_01536

def screenA230300Rows01024_01536 : List CellEndpoint := screenA230300Rows01024_01280++screenA230300Rows01280_01536
theorem screenA230300Block01024_01536 : GridCertificateBlock screenA230300Parameters screenA230300Boundary01024 screenA230300Boundary01536 screenA230300Rows01024_01536 :=
  screenA230300Block01024_01280.append screenA230300Block01280_01536

end V8.RealModel.ScreenGrid
