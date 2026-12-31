import V8Math.ScreenExample100000Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenExample100000Rows01024_01056 : List CellEndpoint := [
  ⟨4386895,4620665⟩,
  ⟨4386471,4620260⟩,
  ⟨4386047,4619855⟩,
  ⟨4385623,4619451⟩,
  ⟨4385200,4619047⟩,
  ⟨4384777,4618643⟩,
  ⟨4384354,4618240⟩,
  ⟨4383932,4617837⟩,
  ⟨4383510,4617435⟩,
  ⟨4383089,4617033⟩,
  ⟨4382668,4616631⟩,
  ⟨4382247,4616229⟩,
  ⟨4381827,4615828⟩,
  ⟨4381407,4615428⟩,
  ⟨4380988,4615027⟩,
  ⟨4380568,4614627⟩,
  ⟨4380150,4614228⟩,
  ⟨4379731,4613828⟩,
  ⟨4379313,4613429⟩,
  ⟨4378895,4613031⟩,
  ⟨4378478,4612633⟩,
  ⟨4378061,4612235⟩,
  ⟨4377644,4611837⟩,
  ⟨4377228,4611440⟩,
  ⟨4376812,4611043⟩,
  ⟨4376396,4610647⟩,
  ⟨4375981,4610251⟩,
  ⟨4375566,4609855⟩,
  ⟨4375152,4609459⟩,
  ⟨4374738,4609064⟩,
  ⟨4374324,4608669⟩,
  ⟨4373911,4608275⟩
]

theorem screenExample100000Block01024_01056 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01024 screenExample100000Boundary01056 screenExample100000Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1024 screenExample100000Rows01024_01056 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01056_01088 : List CellEndpoint := [
  ⟨4373498,4607881⟩,
  ⟨4373085,4607487⟩,
  ⟨4372673,4607094⟩,
  ⟨4372261,4606701⟩,
  ⟨4371849,4606308⟩,
  ⟨4371438,4605916⟩,
  ⟨4371027,4605524⟩,
  ⟨4370616,4605132⟩,
  ⟨4370206,4604741⟩,
  ⟨4369796,4604350⟩,
  ⟨4369386,4603959⟩,
  ⟨4368977,4603568⟩,
  ⟨4368568,4603178⟩,
  ⟨4368160,4602789⟩,
  ⟨4367752,4602399⟩,
  ⟨4367344,4602010⟩,
  ⟨4366937,4601622⟩,
  ⟨4366529,4601233⟩,
  ⟨4366123,4600845⟩,
  ⟨4365716,4600458⟩,
  ⟨4365310,4600070⟩,
  ⟨4364904,4599683⟩,
  ⟨4364499,4599297⟩,
  ⟨4364094,4598910⟩,
  ⟨4363689,4598524⟩,
  ⟨4363285,4598139⟩,
  ⟨4362881,4597753⟩,
  ⟨4362477,4597368⟩,
  ⟨4362074,4596983⟩,
  ⟨4361671,4596599⟩,
  ⟨4361268,4596215⟩,
  ⟨4360866,4595831⟩
]

theorem screenExample100000Block01056_01088 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01056 screenExample100000Boundary01088 screenExample100000Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1056 screenExample100000Rows01056_01088 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01088_01120 : List CellEndpoint := [
  ⟨4360464,4595448⟩,
  ⟨4360062,4595065⟩,
  ⟨4359661,4594682⟩,
  ⟨4359260,4594299⟩,
  ⟨4358859,4593917⟩,
  ⟨4358459,4593535⟩,
  ⟨4358059,4593154⟩,
  ⟨4357659,4592773⟩,
  ⟨4357260,4592392⟩,
  ⟨4356861,4592011⟩,
  ⟨4356462,4591631⟩,
  ⟨4356064,4591251⟩,
  ⟨4355666,4590871⟩,
  ⟨4355268,4590492⟩,
  ⟨4354871,4590113⟩,
  ⟨4354474,4589735⟩,
  ⟨4354077,4589356⟩,
  ⟨4353680,4588978⟩,
  ⟨4353284,4588600⟩,
  ⟨4352889,4588223⟩,
  ⟨4352493,4587846⟩,
  ⟨4352098,4587469⟩,
  ⟨4351703,4587093⟩,
  ⟨4351309,4586717⟩,
  ⟨4350915,4586341⟩,
  ⟨4350521,4585965⟩,
  ⟨4350128,4585590⟩,
  ⟨4349734,4585215⟩,
  ⟨4349342,4584840⟩,
  ⟨4348949,4584466⟩,
  ⟨4348557,4584092⟩,
  ⟨4348165,4583718⟩
]

theorem screenExample100000Block01088_01120 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01088 screenExample100000Boundary01120 screenExample100000Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1088 screenExample100000Rows01088_01120 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01120_01152 : List CellEndpoint := [
  ⟨4347773,4583345⟩,
  ⟨4347382,4582972⟩,
  ⟨4346991,4582599⟩,
  ⟨4346601,4582227⟩,
  ⟨4346210,4581855⟩,
  ⟨4345820,4581483⟩,
  ⟨4345431,4581111⟩,
  ⟨4345041,4580740⟩,
  ⟨4344652,4580369⟩,
  ⟨4344263,4579998⟩,
  ⟨4343875,4579628⟩,
  ⟨4343487,4579258⟩,
  ⟨4343099,4578888⟩,
  ⟨4342712,4578519⟩,
  ⟨4342324,4578149⟩,
  ⟨4341938,4577781⟩,
  ⟨4341551,4577412⟩,
  ⟨4341165,4577044⟩,
  ⟨4340779,4576676⟩,
  ⟨4340393,4576308⟩,
  ⟨4340008,4575941⟩,
  ⟨4339623,4575574⟩,
  ⟨4339238,4575207⟩,
  ⟨4338854,4574840⟩,
  ⟨4338470,4574474⟩,
  ⟨4338086,4574108⟩,
  ⟨4337702,4573743⟩,
  ⟨4337319,4573377⟩,
  ⟨4336936,4573012⟩,
  ⟨4336554,4572648⟩,
  ⟨4336171,4572283⟩,
  ⟨4335789,4571919⟩
]

theorem screenExample100000Block01120_01152 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01120 screenExample100000Boundary01152 screenExample100000Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1120 screenExample100000Rows01120_01152 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01152_01184 : List CellEndpoint := [
  ⟨4335408,4571555⟩,
  ⟨4335026,4571192⟩,
  ⟨4334645,4570828⟩,
  ⟨4334264,4570465⟩,
  ⟨4333884,4570103⟩,
  ⟨4333504,4569740⟩,
  ⟨4333124,4569378⟩,
  ⟨4332744,4569016⟩,
  ⟨4332365,4568655⟩,
  ⟨4331986,4568293⟩,
  ⟨4331607,4567932⟩,
  ⟨4331229,4567572⟩,
  ⟨4330851,4567211⟩,
  ⟨4330473,4566851⟩,
  ⟨4330095,4566491⟩,
  ⟨4329718,4566131⟩,
  ⟨4329341,4565772⟩,
  ⟨4328964,4565413⟩,
  ⟨4328588,4565054⟩,
  ⟨4328212,4564696⟩,
  ⟨4327836,4564338⟩,
  ⟨4327461,4563980⟩,
  ⟨4327085,4563622⟩,
  ⟨4326710,4563265⟩,
  ⟨4326336,4562908⟩,
  ⟨4325962,4562551⟩,
  ⟨4325587,4562195⟩,
  ⟨4325214,4561838⟩,
  ⟨4324840,4561482⟩,
  ⟨4324467,4561127⟩,
  ⟨4324094,4560771⟩,
  ⟨4323722,4560416⟩
]

theorem screenExample100000Block01152_01184 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01152 screenExample100000Boundary01184 screenExample100000Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1152 screenExample100000Rows01152_01184 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01184_01216 : List CellEndpoint := [
  ⟨4323349,4560061⟩,
  ⟨4322977,4559707⟩,
  ⟨4322605,4559352⟩,
  ⟨4322234,4558998⟩,
  ⟨4321863,4558645⟩,
  ⟨4321492,4558291⟩,
  ⟨4321121,4557938⟩,
  ⟨4320751,4557585⟩,
  ⟨4320381,4557232⟩,
  ⟨4320011,4556880⟩,
  ⟨4319642,4556528⟩,
  ⟨4319272,4556176⟩,
  ⟨4318903,4555824⟩,
  ⟨4318535,4555473⟩,
  ⟨4318166,4555122⟩,
  ⟨4317798,4554771⟩,
  ⟨4317430,4554421⟩,
  ⟨4317063,4554070⟩,
  ⟨4316696,4553720⟩,
  ⟨4316329,4553371⟩,
  ⟨4315962,4553021⟩,
  ⟨4315595,4552672⟩,
  ⟨4315229,4552323⟩,
  ⟨4314863,4551974⟩,
  ⟨4314498,4551626⟩,
  ⟨4314132,4551278⟩,
  ⟨4313767,4550930⟩,
  ⟨4313403,4550582⟩,
  ⟨4313038,4550235⟩,
  ⟨4312674,4549888⟩,
  ⟨4312310,4549541⟩,
  ⟨4311946,4549195⟩
]

theorem screenExample100000Block01184_01216 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01184 screenExample100000Boundary01216 screenExample100000Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1184 screenExample100000Rows01184_01216 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01216_01248 : List CellEndpoint := [
  ⟨4311583,4548848⟩,
  ⟨4311219,4548502⟩,
  ⟨4310857,4548157⟩,
  ⟨4310494,4547811⟩,
  ⟨4310132,4547466⟩,
  ⟨4309770,4547121⟩,
  ⟨4309408,4546776⟩,
  ⟨4309046,4546432⟩,
  ⟨4308685,4546087⟩,
  ⟨4308324,4545743⟩,
  ⟨4307963,4545400⟩,
  ⟨4307603,4545056⟩,
  ⟨4307242,4544713⟩,
  ⟨4306882,4544370⟩,
  ⟨4306523,4544027⟩,
  ⟨4306163,4543685⟩,
  ⟨4305804,4543343⟩,
  ⟨4305445,4543001⟩,
  ⟨4305087,4542659⟩,
  ⟨4304728,4542318⟩,
  ⟨4304370,4541977⟩,
  ⟨4304012,4541636⟩,
  ⟨4303655,4541295⟩,
  ⟨4303297,4540955⟩,
  ⟨4302940,4540614⟩,
  ⟨4302584,4540274⟩,
  ⟨4302227,4539935⟩,
  ⟨4301871,4539595⟩,
  ⟨4301515,4539256⟩,
  ⟨4301159,4538917⟩,
  ⟨4300803,4538579⟩,
  ⟨4300448,4538240⟩
]

theorem screenExample100000Block01216_01248 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01216 screenExample100000Boundary01248 screenExample100000Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1216 screenExample100000Rows01216_01248 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01248_01280 : List CellEndpoint := [
  ⟨4300093,4537902⟩,
  ⟨4299739,4537564⟩,
  ⟨4299384,4537227⟩,
  ⟨4299030,4536889⟩,
  ⟨4298676,4536552⟩,
  ⟨4298322,4536215⟩,
  ⟨4297969,4535878⟩,
  ⟨4297616,4535542⟩,
  ⟨4297263,4535206⟩,
  ⟨4296910,4534870⟩,
  ⟨4296557,4534534⟩,
  ⟨4296205,4534199⟩,
  ⟨4295853,4533863⟩,
  ⟨4295502,4533528⟩,
  ⟨4295150,4533194⟩,
  ⟨4294799,4532859⟩,
  ⟨4294448,4532525⟩,
  ⟨4294098,4532191⟩,
  ⟨4293747,4531857⟩,
  ⟨4293397,4531524⟩,
  ⟨4293047,4531190⟩,
  ⟨4292697,4530857⟩,
  ⟨4292348,4530525⟩,
  ⟨4291999,4530192⟩,
  ⟨4291650,4529860⟩,
  ⟨4291301,4529528⟩,
  ⟨4290953,4529196⟩,
  ⟨4290605,4528864⟩,
  ⟨4290257,4528533⟩,
  ⟨4289909,4528202⟩,
  ⟨4289562,4527871⟩,
  ⟨4289214,4527540⟩
]

theorem screenExample100000Block01248_01280 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01248 screenExample100000Boundary01280 screenExample100000Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells balancedTailMicros balancedGain100Cap92 74000 100 92 1800000 1248 screenExample100000Rows01248_01280 = true
    rw [← scanCheckCells_rapid_eq_balanced]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenExample100000Rows01024_01088 : List CellEndpoint := screenExample100000Rows01024_01056++screenExample100000Rows01056_01088
theorem screenExample100000Block01024_01088 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01024 screenExample100000Boundary01088 screenExample100000Rows01024_01088 :=
  screenExample100000Block01024_01056.append screenExample100000Block01056_01088

def screenExample100000Rows01088_01152 : List CellEndpoint := screenExample100000Rows01088_01120++screenExample100000Rows01120_01152
theorem screenExample100000Block01088_01152 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01088 screenExample100000Boundary01152 screenExample100000Rows01088_01152 :=
  screenExample100000Block01088_01120.append screenExample100000Block01120_01152

def screenExample100000Rows01024_01152 : List CellEndpoint := screenExample100000Rows01024_01088++screenExample100000Rows01088_01152
theorem screenExample100000Block01024_01152 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01024 screenExample100000Boundary01152 screenExample100000Rows01024_01152 :=
  screenExample100000Block01024_01088.append screenExample100000Block01088_01152

def screenExample100000Rows01152_01216 : List CellEndpoint := screenExample100000Rows01152_01184++screenExample100000Rows01184_01216
theorem screenExample100000Block01152_01216 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01152 screenExample100000Boundary01216 screenExample100000Rows01152_01216 :=
  screenExample100000Block01152_01184.append screenExample100000Block01184_01216

def screenExample100000Rows01216_01280 : List CellEndpoint := screenExample100000Rows01216_01248++screenExample100000Rows01248_01280
theorem screenExample100000Block01216_01280 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01216 screenExample100000Boundary01280 screenExample100000Rows01216_01280 :=
  screenExample100000Block01216_01248.append screenExample100000Block01248_01280

def screenExample100000Rows01152_01280 : List CellEndpoint := screenExample100000Rows01152_01216++screenExample100000Rows01216_01280
theorem screenExample100000Block01152_01280 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01152 screenExample100000Boundary01280 screenExample100000Rows01152_01280 :=
  screenExample100000Block01152_01216.append screenExample100000Block01216_01280

def screenExample100000Rows01024_01280 : List CellEndpoint := screenExample100000Rows01024_01152++screenExample100000Rows01152_01280
theorem screenExample100000Block01024_01280 : GridCertificateBlock screenExample100000Parameters screenExample100000Boundary01024 screenExample100000Boundary01280 screenExample100000Rows01024_01280 :=
  screenExample100000Block01024_01152.append screenExample100000Block01152_01280

end V8.RealModel.ScreenGrid
