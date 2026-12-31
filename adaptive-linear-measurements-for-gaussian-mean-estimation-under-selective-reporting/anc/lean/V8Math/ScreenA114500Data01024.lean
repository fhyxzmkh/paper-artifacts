import V8Math.ScreenA114500Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA114500Rows01024_01056 : List CellEndpoint := [
  ⟨4416956,4649332⟩,
  ⟨4416535,4648930⟩,
  ⟨4416113,4648527⟩,
  ⟨4415692,4648125⟩,
  ⟨4415272,4647724⟩,
  ⟨4414851,4647323⟩,
  ⟨4414431,4646922⟩,
  ⟨4414012,4646521⟩,
  ⟨4413593,4646121⟩,
  ⟨4413174,4645721⟩,
  ⟨4412756,4645322⟩,
  ⟨4412338,4644922⟩,
  ⟨4411920,4644524⟩,
  ⟨4411503,4644125⟩,
  ⟨4411086,4643727⟩,
  ⟨4410669,4643330⟩,
  ⟨4410253,4642932⟩,
  ⟨4409837,4642535⟩,
  ⟨4409422,4642139⟩,
  ⟨4409007,4641742⟩,
  ⟨4408592,4641346⟩,
  ⟨4408177,4640951⟩,
  ⟨4407763,4640555⟩,
  ⟨4407350,4640160⟩,
  ⟨4406936,4639766⟩,
  ⟨4406523,4639372⟩,
  ⟨4406111,4638978⟩,
  ⟨4405699,4638584⟩,
  ⟨4405287,4638191⟩,
  ⟨4404875,4637798⟩,
  ⟨4404464,4637406⟩,
  ⟨4404053,4637014⟩
]

theorem screenA114500Block01024_01056 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01024 screenA114500Boundary01056 screenA114500Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1024 screenA114500Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01056_01088 : List CellEndpoint := [
  ⟨4403643,4636622⟩,
  ⟨4403233,4636230⟩,
  ⟨4402823,4635839⟩,
  ⟨4402413,4635448⟩,
  ⟨4402004,4635058⟩,
  ⟨4401596,4634668⟩,
  ⟨4401187,4634278⟩,
  ⟨4400779,4633888⟩,
  ⟨4400372,4633499⟩,
  ⟨4399964,4633111⟩,
  ⟨4399557,4632722⟩,
  ⟨4399151,4632334⟩,
  ⟨4398745,4631946⟩,
  ⟨4398339,4631559⟩,
  ⟨4397933,4631172⟩,
  ⟨4397528,4630785⟩,
  ⟨4397123,4630398⟩,
  ⟨4396718,4630012⟩,
  ⟨4396314,4629627⟩,
  ⟨4395910,4629241⟩,
  ⟨4395507,4628856⟩,
  ⟨4395104,4628471⟩,
  ⟨4394701,4628087⟩,
  ⟨4394298,4627703⟩,
  ⟨4393896,4627319⟩,
  ⟨4393494,4626935⟩,
  ⟨4393093,4626552⟩,
  ⟨4392692,4626169⟩,
  ⟨4392291,4625787⟩,
  ⟨4391890,4625404⟩,
  ⟨4391490,4625023⟩,
  ⟨4391090,4624641⟩
]

theorem screenA114500Block01056_01088 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01056 screenA114500Boundary01088 screenA114500Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1056 screenA114500Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01088_01120 : List CellEndpoint := [
  ⟨4390691,4624260⟩,
  ⟨4390292,4623879⟩,
  ⟨4389893,4623498⟩,
  ⟨4389494,4623118⟩,
  ⟨4389096,4622738⟩,
  ⟨4388699,4622358⟩,
  ⟨4388301,4621979⟩,
  ⟨4387904,4621600⟩,
  ⟨4387507,4621221⟩,
  ⟨4387111,4620843⟩,
  ⟨4386714,4620465⟩,
  ⟨4386319,4620087⟩,
  ⟨4385923,4619710⟩,
  ⟨4385528,4619333⟩,
  ⟨4385133,4618956⟩,
  ⟨4384738,4618580⟩,
  ⟨4384344,4618203⟩,
  ⟨4383950,4617828⟩,
  ⟨4383557,4617452⟩,
  ⟨4383164,4617077⟩,
  ⟨4382771,4616702⟩,
  ⟨4382378,4616327⟩,
  ⟨4381986,4615953⟩,
  ⟨4381594,4615579⟩,
  ⟨4381202,4615205⟩,
  ⟨4380811,4614832⟩,
  ⟨4380420,4614459⟩,
  ⟨4380029,4614086⟩,
  ⟨4379639,4613714⟩,
  ⟨4379249,4613342⟩,
  ⟨4378859,4612970⟩,
  ⟨4378470,4612598⟩
]

theorem screenA114500Block01088_01120 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01088 screenA114500Boundary01120 screenA114500Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1088 screenA114500Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01120_01152 : List CellEndpoint := [
  ⟨4378081,4612227⟩,
  ⟨4377692,4611856⟩,
  ⟨4377303,4611485⟩,
  ⟨4376915,4611115⟩,
  ⟨4376527,4610745⟩,
  ⟨4376140,4610375⟩,
  ⟨4375753,4610006⟩,
  ⟨4375366,4609637⟩,
  ⟨4374979,4609268⟩,
  ⟨4374593,4608900⟩,
  ⟨4374207,4608531⟩,
  ⟨4373821,4608163⟩,
  ⟨4373436,4607796⟩,
  ⟨4373051,4607428⟩,
  ⟨4372666,4607061⟩,
  ⟨4372282,4606695⟩,
  ⟨4371898,4606328⟩,
  ⟨4371514,4605962⟩,
  ⟨4371130,4605596⟩,
  ⟨4370747,4605231⟩,
  ⟨4370364,4604866⟩,
  ⟨4369982,4604501⟩,
  ⟨4369599,4604136⟩,
  ⟨4369218,4603772⟩,
  ⟨4368836,4603407⟩,
  ⟨4368454,4603044⟩,
  ⟨4368073,4602680⟩,
  ⟨4367693,4602317⟩,
  ⟨4367312,4601954⟩,
  ⟨4366932,4601591⟩,
  ⟨4366552,4601229⟩,
  ⟨4366173,4600867⟩
]

theorem screenA114500Block01120_01152 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01120 screenA114500Boundary01152 screenA114500Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1120 screenA114500Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01152_01184 : List CellEndpoint := [
  ⟨4365793,4600505⟩,
  ⟨4365414,4600144⟩,
  ⟨4365036,4599783⟩,
  ⟨4364657,4599422⟩,
  ⟨4364279,4599061⟩,
  ⟨4363902,4598701⟩,
  ⟨4363524,4598341⟩,
  ⟨4363147,4597981⟩,
  ⟨4362770,4597622⟩,
  ⟨4362393,4597262⟩,
  ⟨4362017,4596903⟩,
  ⟨4361641,4596545⟩,
  ⟨4361265,4596186⟩,
  ⟨4360890,4595828⟩,
  ⟨4360515,4595471⟩,
  ⟨4360140,4595113⟩,
  ⟨4359765,4594756⟩,
  ⟨4359391,4594399⟩,
  ⟨4359017,4594042⟩,
  ⟨4358644,4593686⟩,
  ⟨4358270,4593330⟩,
  ⟨4357897,4592974⟩,
  ⟨4357524,4592619⟩,
  ⟨4357152,4592263⟩,
  ⟨4356780,4591908⟩,
  ⟨4356408,4591554⟩,
  ⟨4356036,4591199⟩,
  ⟨4355665,4590845⟩,
  ⟨4355294,4590491⟩,
  ⟨4354923,4590137⟩,
  ⟨4354552,4589784⟩,
  ⟨4354182,4589431⟩
]

theorem screenA114500Block01152_01184 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01152 screenA114500Boundary01184 screenA114500Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1152 screenA114500Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01184_01216 : List CellEndpoint := [
  ⟨4353812,4589078⟩,
  ⟨4353442,4588726⟩,
  ⟨4353073,4588374⟩,
  ⟨4352704,4588022⟩,
  ⟨4352335,4587670⟩,
  ⟨4351967,4587318⟩,
  ⟨4351598,4586967⟩,
  ⟨4351230,4586616⟩,
  ⟨4350863,4586266⟩,
  ⟨4350495,4585915⟩,
  ⟨4350128,4585565⟩,
  ⟨4349761,4585216⟩,
  ⟨4349395,4584866⟩,
  ⟨4349028,4584517⟩,
  ⟨4348662,4584168⟩,
  ⟨4348297,4583819⟩,
  ⟨4347931,4583471⟩,
  ⟨4347566,4583122⟩,
  ⟨4347201,4582774⟩,
  ⟨4346836,4582427⟩,
  ⟨4346472,4582079⟩,
  ⟨4346108,4581732⟩,
  ⟨4345744,4581385⟩,
  ⟨4345381,4581039⟩,
  ⟨4345017,4580692⟩,
  ⟨4344654,4580346⟩,
  ⟨4344292,4580000⟩,
  ⟨4343929,4579655⟩,
  ⟨4343567,4579309⟩,
  ⟨4343205,4578964⟩,
  ⟨4342843,4578620⟩,
  ⟨4342482,4578275⟩
]

theorem screenA114500Block01184_01216 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01184 screenA114500Boundary01216 screenA114500Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1184 screenA114500Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01216_01248 : List CellEndpoint := [
  ⟨4342121,4577931⟩,
  ⟨4341760,4577587⟩,
  ⟨4341400,4577243⟩,
  ⟨4341039,4576900⟩,
  ⟨4340679,4576556⟩,
  ⟨4340320,4576213⟩,
  ⟨4339960,4575871⟩,
  ⟨4339601,4575528⟩,
  ⟨4339242,4575186⟩,
  ⟨4338883,4574844⟩,
  ⟨4338525,4574502⟩,
  ⟨4338167,4574161⟩,
  ⟨4337809,4573820⟩,
  ⟨4337451,4573479⟩,
  ⟨4337094,4573138⟩,
  ⟨4336737,4572798⟩,
  ⟨4336380,4572457⟩,
  ⟨4336023,4572118⟩,
  ⟨4335667,4571778⟩,
  ⟨4335311,4571438⟩,
  ⟨4334955,4571099⟩,
  ⟨4334599,4570760⟩,
  ⟨4334244,4570422⟩,
  ⟨4333889,4570083⟩,
  ⟨4333534,4569745⟩,
  ⟨4333180,4569407⟩,
  ⟨4332826,4569070⟩,
  ⟨4332472,4568732⟩,
  ⟨4332118,4568395⟩,
  ⟨4331764,4568058⟩,
  ⟨4331411,4567721⟩,
  ⟨4331058,4567385⟩
]

theorem screenA114500Block01216_01248 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01216 screenA114500Boundary01248 screenA114500Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1216 screenA114500Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01248_01280 : List CellEndpoint := [
  ⟨4330706,4567049⟩,
  ⟨4330353,4566713⟩,
  ⟨4330001,4566377⟩,
  ⟨4329649,4566042⟩,
  ⟨4329297,4565707⟩,
  ⟨4328946,4565372⟩,
  ⟨4328595,4565037⟩,
  ⟨4328244,4564702⟩,
  ⟨4327893,4564368⟩,
  ⟨4327543,4564034⟩,
  ⟨4327193,4563701⟩,
  ⟨4326843,4563367⟩,
  ⟨4326493,4563034⟩,
  ⟨4326144,4562701⟩,
  ⟨4325795,4562368⟩,
  ⟨4325446,4562036⟩,
  ⟨4325097,4561703⟩,
  ⟨4324749,4561371⟩,
  ⟨4324401,4561039⟩,
  ⟨4324053,4560708⟩,
  ⟨4323705,4560377⟩,
  ⟨4323358,4560046⟩,
  ⟨4323010,4559715⟩,
  ⟨4322664,4559384⟩,
  ⟨4322317,4559054⟩,
  ⟨4321970,4558724⟩,
  ⟨4321624,4558394⟩,
  ⟨4321278,4558064⟩,
  ⟨4320933,4557735⟩,
  ⟨4320587,4557405⟩,
  ⟨4320242,4557077⟩,
  ⟨4319897,4556748⟩
]

theorem screenA114500Block01248_01280 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01248 screenA114500Boundary01280 screenA114500Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1248 screenA114500Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01280_01312 : List CellEndpoint := [
  ⟨4319552,4556419⟩,
  ⟨4319208,4556091⟩,
  ⟨4318864,4555763⟩,
  ⟨4318520,4555435⟩,
  ⟨4318176,4555108⟩,
  ⟨4317833,4554780⟩,
  ⟨4317489,4554453⟩,
  ⟨4317146,4554127⟩,
  ⟨4316804,4553800⟩,
  ⟨4316461,4553474⟩,
  ⟨4316119,4553147⟩,
  ⟨4315777,4552822⟩,
  ⟨4315435,4552496⟩,
  ⟨4315094,4552170⟩,
  ⟨4314752,4551845⟩,
  ⟨4314411,4551520⟩,
  ⟨4314070,4551195⟩,
  ⟨4313730,4550871⟩,
  ⟨4313389,4550547⟩,
  ⟨4313049,4550223⟩,
  ⟨4312709,4549899⟩,
  ⟨4312370,4549575⟩,
  ⟨4312030,4549252⟩,
  ⟨4311691,4548929⟩,
  ⟨4311352,4548606⟩,
  ⟨4311014,4548283⟩,
  ⟨4310675,4547960⟩,
  ⟨4310337,4547638⟩,
  ⟨4309999,4547316⟩,
  ⟨4309661,4546994⟩,
  ⟨4309324,4546673⟩,
  ⟨4308986,4546351⟩
]

theorem screenA114500Block01280_01312 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01280 screenA114500Boundary01312 screenA114500Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1280 screenA114500Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01312_01344 : List CellEndpoint := [
  ⟨4308649,4546030⟩,
  ⟨4308312,4545709⟩,
  ⟨4307976,4545389⟩,
  ⟨4307639,4545068⟩,
  ⟨4307303,4544748⟩,
  ⟨4306967,4544428⟩,
  ⟨4306632,4544108⟩,
  ⟨4306296,4543789⟩,
  ⟨4305961,4543469⟩,
  ⟨4305626,4543150⟩,
  ⟨4305291,4542831⟩,
  ⟨4304957,4542512⟩,
  ⟨4304622,4542194⟩,
  ⟨4304288,4541876⟩,
  ⟨4303955,4541558⟩,
  ⟨4303621,4541240⟩,
  ⟨4303288,4540922⟩,
  ⟨4302954,4540605⟩,
  ⟨4302621,4540288⟩,
  ⟨4302289,4539971⟩,
  ⟨4301956,4539654⟩,
  ⟨4301624,4539338⟩,
  ⟨4301292,4539021⟩,
  ⟨4300960,4538705⟩,
  ⟨4300629,4538389⟩,
  ⟨4300297,4538074⟩,
  ⟨4299966,4537758⟩,
  ⟨4299635,4537443⟩,
  ⟨4299305,4537128⟩,
  ⟨4298974,4536813⟩,
  ⟨4298644,4536499⟩,
  ⟨4298314,4536185⟩
]

theorem screenA114500Block01312_01344 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01312 screenA114500Boundary01344 screenA114500Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1312 screenA114500Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01344_01376 : List CellEndpoint := [
  ⟨4297984,4535870⟩,
  ⟨4297655,4535557⟩,
  ⟨4297325,4535243⟩,
  ⟨4296996,4534929⟩,
  ⟨4296667,4534616⟩,
  ⟨4296338,4534303⟩,
  ⟨4296010,4533990⟩,
  ⟨4295682,4533677⟩,
  ⟨4295354,4533365⟩,
  ⟨4295026,4533053⟩,
  ⟨4294698,4532741⟩,
  ⟨4294371,4532429⟩,
  ⟨4294044,4532117⟩,
  ⟨4293717,4531806⟩,
  ⟨4293390,4531495⟩,
  ⟨4293064,4531184⟩,
  ⟨4292737,4530873⟩,
  ⟨4292411,4530563⟩,
  ⟨4292086,4530252⟩,
  ⟨4291760,4529942⟩,
  ⟨4291435,4529632⟩,
  ⟨4291109,4529323⟩,
  ⟨4290784,4529013⟩,
  ⟨4290460,4528704⟩,
  ⟨4290135,4528395⟩,
  ⟨4289811,4528086⟩,
  ⟨4289487,4527777⟩,
  ⟨4289163,4527469⟩,
  ⟨4288839,4527160⟩,
  ⟨4288516,4526852⟩,
  ⟨4288192,4526545⟩,
  ⟨4287869,4526237⟩
]

theorem screenA114500Block01344_01376 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01344 screenA114500Boundary01376 screenA114500Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1344 screenA114500Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01376_01408 : List CellEndpoint := [
  ⟨4287546,4525929⟩,
  ⟨4287224,4525622⟩,
  ⟨4286901,4525315⟩,
  ⟨4286579,4525008⟩,
  ⟨4286257,4524702⟩,
  ⟨4285935,4524395⟩,
  ⟨4285614,4524089⟩,
  ⟨4285292,4523783⟩,
  ⟨4284971,4523477⟩,
  ⟨4284650,4523172⟩,
  ⟨4284330,4522866⟩,
  ⟨4284009,4522561⟩,
  ⟨4283689,4522256⟩,
  ⟨4283369,4521951⟩,
  ⟨4283049,4521647⟩,
  ⟨4282729,4521342⟩,
  ⟨4282410,4521038⟩,
  ⟨4282090,4520734⟩,
  ⟨4281771,4520430⟩,
  ⟨4281452,4520126⟩,
  ⟨4281134,4519823⟩,
  ⟨4280815,4519520⟩,
  ⟨4280497,4519217⟩,
  ⟨4280179,4518914⟩,
  ⟨4279861,4518611⟩,
  ⟨4279544,4518309⟩,
  ⟨4279226,4518007⟩,
  ⟨4278909,4517705⟩,
  ⟨4278592,4517403⟩,
  ⟨4278275,4517101⟩,
  ⟨4277959,4516800⟩,
  ⟨4277642,4516499⟩
]

theorem screenA114500Block01376_01408 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01376 screenA114500Boundary01408 screenA114500Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1376 screenA114500Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01408_01440 : List CellEndpoint := [
  ⟨4277326,4516198⟩,
  ⟨4277010,4515897⟩,
  ⟨4276694,4515596⟩,
  ⟨4276379,4515296⟩,
  ⟨4276063,4514995⟩,
  ⟨4275748,4514695⟩,
  ⟨4275433,4514395⟩,
  ⟨4275118,4514096⟩,
  ⟨4274804,4513796⟩,
  ⟨4274489,4513497⟩,
  ⟨4274175,4513198⟩,
  ⟨4273861,4512899⟩,
  ⟨4273547,4512600⟩,
  ⟨4273234,4512302⟩,
  ⟨4272921,4512003⟩,
  ⟨4272607,4511705⟩,
  ⟨4272294,4511407⟩,
  ⟨4271982,4511109⟩,
  ⟨4271669,4510812⟩,
  ⟨4271357,4510514⟩,
  ⟨4271044,4510217⟩,
  ⟨4270732,4509920⟩,
  ⟨4270421,4509623⟩,
  ⟨4270109,4509327⟩,
  ⟨4269798,4509030⟩,
  ⟨4269487,4508734⟩,
  ⟨4269176,4508438⟩,
  ⟨4268865,4508142⟩,
  ⟨4268554,4507846⟩,
  ⟨4268244,4507551⟩,
  ⟨4267933,4507256⟩,
  ⟨4267623,4506961⟩
]

theorem screenA114500Block01408_01440 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01408 screenA114500Boundary01440 screenA114500Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1408 screenA114500Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01440_01472 : List CellEndpoint := [
  ⟨4267314,4506666⟩,
  ⟨4267004,4506371⟩,
  ⟨4266695,4506076⟩,
  ⟨4266385,4505782⟩,
  ⟨4266076,4505488⟩,
  ⟨4265767,4505194⟩,
  ⟨4265459,4504900⟩,
  ⟨4265150,4504606⟩,
  ⟨4264842,4504313⟩,
  ⟨4264534,4504020⟩,
  ⟨4264226,4503727⟩,
  ⟨4263918,4503434⟩,
  ⟨4263611,4503141⟩,
  ⟨4263303,4502848⟩,
  ⟨4262996,4502556⟩,
  ⟨4262689,4502264⟩,
  ⟨4262383,4501972⟩,
  ⟨4262076,4501680⟩,
  ⟨4261770,4501389⟩,
  ⟨4261464,4501097⟩,
  ⟨4261158,4500806⟩,
  ⟨4260852,4500515⟩,
  ⟨4260546,4500224⟩,
  ⟨4260241,4499933⟩,
  ⟨4259935,4499643⟩,
  ⟨4259630,4499353⟩,
  ⟨4259326,4499062⟩,
  ⟨4259021,4498772⟩,
  ⟨4258716,4498483⟩,
  ⟨4258412,4498193⟩,
  ⟨4258108,4497904⟩,
  ⟨4257804,4497614⟩
]

theorem screenA114500Block01440_01472 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01440 screenA114500Boundary01472 screenA114500Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1440 screenA114500Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01472_01504 : List CellEndpoint := [
  ⟨4257500,4497325⟩,
  ⟨4257197,4497036⟩,
  ⟨4256893,4496748⟩,
  ⟨4256590,4496459⟩,
  ⟨4256287,4496171⟩,
  ⟨4255984,4495883⟩,
  ⟨4255682,4495595⟩,
  ⟨4255379,4495307⟩,
  ⟨4255077,4495019⟩,
  ⟨4254775,4494732⟩,
  ⟨4254473,4494444⟩,
  ⟨4254172,4494157⟩,
  ⟨4253870,4493870⟩,
  ⟨4253569,4493584⟩,
  ⟨4253268,4493297⟩,
  ⟨4252967,4493011⟩,
  ⟨4252666,4492724⟩,
  ⟨4252365,4492438⟩,
  ⟨4252065,4492153⟩,
  ⟨4251765,4491867⟩,
  ⟨4251465,4491581⟩,
  ⟨4251165,4491296⟩,
  ⟨4250865,4491011⟩,
  ⟨4250565,4490726⟩,
  ⟨4250266,4490441⟩,
  ⟨4249967,4490156⟩,
  ⟨4249668,4489872⟩,
  ⟨4249369,4489588⟩,
  ⟨4249071,4489303⟩,
  ⟨4248772,4489019⟩,
  ⟨4248474,4488736⟩,
  ⟨4248176,4488452⟩
]

theorem screenA114500Block01472_01504 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01472 screenA114500Boundary01504 screenA114500Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1472 screenA114500Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01504_01536 : List CellEndpoint := [
  ⟨4247878,4488169⟩,
  ⟨4247580,4487885⟩,
  ⟨4247283,4487602⟩,
  ⟨4246985,4487319⟩,
  ⟨4246688,4487036⟩,
  ⟨4246391,4486754⟩,
  ⟨4246094,4486471⟩,
  ⟨4245798,4486189⟩,
  ⟨4245501,4485907⟩,
  ⟨4245205,4485625⟩,
  ⟨4244909,4485344⟩,
  ⟨4244613,4485062⟩,
  ⟨4244317,4484781⟩,
  ⟨4244022,4484499⟩,
  ⟨4243726,4484218⟩,
  ⟨4243431,4483937⟩,
  ⟨4243136,4483657⟩,
  ⟨4242841,4483376⟩,
  ⟨4242546,4483096⟩,
  ⟨4242252,4482816⟩,
  ⟨4241958,4482535⟩,
  ⟨4241663,4482256⟩,
  ⟨4241369,4481976⟩,
  ⟨4241076,4481696⟩,
  ⟨4240782,4481417⟩,
  ⟨4240488,4481138⟩,
  ⟨4240195,4480859⟩,
  ⟨4239902,4480580⟩,
  ⟨4239609,4480301⟩,
  ⟨4239316,4480023⟩,
  ⟨4239024,4479744⟩,
  ⟨4238731,4479466⟩
]

theorem screenA114500Block01504_01536 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01504 screenA114500Boundary01536 screenA114500Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain100Cap92 85000 100 92 1800000 1504 screenA114500Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA114500Rows01024_01088 : List CellEndpoint := screenA114500Rows01024_01056++screenA114500Rows01056_01088
theorem screenA114500Block01024_01088 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01024 screenA114500Boundary01088 screenA114500Rows01024_01088 :=
  screenA114500Block01024_01056.append screenA114500Block01056_01088

def screenA114500Rows01088_01152 : List CellEndpoint := screenA114500Rows01088_01120++screenA114500Rows01120_01152
theorem screenA114500Block01088_01152 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01088 screenA114500Boundary01152 screenA114500Rows01088_01152 :=
  screenA114500Block01088_01120.append screenA114500Block01120_01152

def screenA114500Rows01024_01152 : List CellEndpoint := screenA114500Rows01024_01088++screenA114500Rows01088_01152
theorem screenA114500Block01024_01152 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01024 screenA114500Boundary01152 screenA114500Rows01024_01152 :=
  screenA114500Block01024_01088.append screenA114500Block01088_01152

def screenA114500Rows01152_01216 : List CellEndpoint := screenA114500Rows01152_01184++screenA114500Rows01184_01216
theorem screenA114500Block01152_01216 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01152 screenA114500Boundary01216 screenA114500Rows01152_01216 :=
  screenA114500Block01152_01184.append screenA114500Block01184_01216

def screenA114500Rows01216_01280 : List CellEndpoint := screenA114500Rows01216_01248++screenA114500Rows01248_01280
theorem screenA114500Block01216_01280 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01216 screenA114500Boundary01280 screenA114500Rows01216_01280 :=
  screenA114500Block01216_01248.append screenA114500Block01248_01280

def screenA114500Rows01152_01280 : List CellEndpoint := screenA114500Rows01152_01216++screenA114500Rows01216_01280
theorem screenA114500Block01152_01280 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01152 screenA114500Boundary01280 screenA114500Rows01152_01280 :=
  screenA114500Block01152_01216.append screenA114500Block01216_01280

def screenA114500Rows01024_01280 : List CellEndpoint := screenA114500Rows01024_01152++screenA114500Rows01152_01280
theorem screenA114500Block01024_01280 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01024 screenA114500Boundary01280 screenA114500Rows01024_01280 :=
  screenA114500Block01024_01152.append screenA114500Block01152_01280

def screenA114500Rows01280_01344 : List CellEndpoint := screenA114500Rows01280_01312++screenA114500Rows01312_01344
theorem screenA114500Block01280_01344 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01280 screenA114500Boundary01344 screenA114500Rows01280_01344 :=
  screenA114500Block01280_01312.append screenA114500Block01312_01344

def screenA114500Rows01344_01408 : List CellEndpoint := screenA114500Rows01344_01376++screenA114500Rows01376_01408
theorem screenA114500Block01344_01408 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01344 screenA114500Boundary01408 screenA114500Rows01344_01408 :=
  screenA114500Block01344_01376.append screenA114500Block01376_01408

def screenA114500Rows01280_01408 : List CellEndpoint := screenA114500Rows01280_01344++screenA114500Rows01344_01408
theorem screenA114500Block01280_01408 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01280 screenA114500Boundary01408 screenA114500Rows01280_01408 :=
  screenA114500Block01280_01344.append screenA114500Block01344_01408

def screenA114500Rows01408_01472 : List CellEndpoint := screenA114500Rows01408_01440++screenA114500Rows01440_01472
theorem screenA114500Block01408_01472 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01408 screenA114500Boundary01472 screenA114500Rows01408_01472 :=
  screenA114500Block01408_01440.append screenA114500Block01440_01472

def screenA114500Rows01472_01536 : List CellEndpoint := screenA114500Rows01472_01504++screenA114500Rows01504_01536
theorem screenA114500Block01472_01536 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01472 screenA114500Boundary01536 screenA114500Rows01472_01536 :=
  screenA114500Block01472_01504.append screenA114500Block01504_01536

def screenA114500Rows01408_01536 : List CellEndpoint := screenA114500Rows01408_01472++screenA114500Rows01472_01536
theorem screenA114500Block01408_01536 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01408 screenA114500Boundary01536 screenA114500Rows01408_01536 :=
  screenA114500Block01408_01472.append screenA114500Block01472_01536

def screenA114500Rows01280_01536 : List CellEndpoint := screenA114500Rows01280_01408++screenA114500Rows01408_01536
theorem screenA114500Block01280_01536 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01280 screenA114500Boundary01536 screenA114500Rows01280_01536 :=
  screenA114500Block01280_01408.append screenA114500Block01408_01536

def screenA114500Rows01024_01536 : List CellEndpoint := screenA114500Rows01024_01280++screenA114500Rows01280_01536
theorem screenA114500Block01024_01536 : GridCertificateBlock screenA114500Parameters screenA114500Boundary01024 screenA114500Boundary01536 screenA114500Rows01024_01536 :=
  screenA114500Block01024_01280.append screenA114500Block01280_01536

end V8.RealModel.ScreenGrid
