import V8Math.ScreenA294200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA294200Rows01024_01056 : List CellEndpoint := [
  ⟨4627595,4850631⟩,
  ⟨4627191,4850244⟩,
  ⟨4626787,4849857⟩,
  ⟨4626384,4849470⟩,
  ⟨4625981,4849084⟩,
  ⟨4625578,4848699⟩,
  ⟨4625176,4848313⟩,
  ⟨4624774,4847928⟩,
  ⟨4624373,4847543⟩,
  ⟨4623971,4847159⟩,
  ⟨4623571,4846775⟩,
  ⟨4623170,4846391⟩,
  ⟨4622770,4846008⟩,
  ⟨4622370,4845625⟩,
  ⟨4621971,4845242⟩,
  ⟨4621572,4844860⟩,
  ⟨4621173,4844478⟩,
  ⟨4620775,4844096⟩,
  ⟨4620377,4843714⟩,
  ⟨4619979,4843333⟩,
  ⟨4619582,4842953⟩,
  ⟨4619185,4842572⟩,
  ⟨4618788,4842192⟩,
  ⟨4618392,4841813⟩,
  ⟨4617996,4841434⟩,
  ⟨4617601,4841055⟩,
  ⟨4617205,4840676⟩,
  ⟨4616811,4840298⟩,
  ⟨4616416,4839920⟩,
  ⟨4616022,4839542⟩,
  ⟨4615628,4839165⟩,
  ⟨4615234,4838788⟩
]

theorem screenA294200Block01024_01056 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01024 screenA294200Boundary01056 screenA294200Rows01024_01056 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1024 screenA294200Rows01024_01056 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01056_01088 : List CellEndpoint := [
  ⟨4614841,4838411⟩,
  ⟨4614449,4838035⟩,
  ⟨4614056,4837659⟩,
  ⟨4613664,4837283⟩,
  ⟨4613272,4836908⟩,
  ⟨4612881,4836532⟩,
  ⟨4612490,4836158⟩,
  ⟨4612099,4835783⟩,
  ⟨4611708,4835409⟩,
  ⟨4611318,4835036⟩,
  ⟨4610928,4834662⟩,
  ⟨4610539,4834289⟩,
  ⟨4610150,4833916⟩,
  ⟨4609761,4833544⟩,
  ⟨4609373,4833172⟩,
  ⟨4608985,4832800⟩,
  ⟨4608597,4832429⟩,
  ⟨4608209,4832057⟩,
  ⟨4607822,4831687⟩,
  ⟨4607435,4831316⟩,
  ⟨4607049,4830946⟩,
  ⟨4606663,4830576⟩,
  ⟨4606277,4830206⟩,
  ⟨4605892,4829837⟩,
  ⟨4605506,4829468⟩,
  ⟨4605122,4829100⟩,
  ⟨4604737,4828731⟩,
  ⟨4604353,4828363⟩,
  ⟨4603969,4827996⟩,
  ⟨4603586,4827628⟩,
  ⟨4603202,4827261⟩,
  ⟨4602820,4826895⟩
]

theorem screenA294200Block01056_01088 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01056 screenA294200Boundary01088 screenA294200Rows01056_01088 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1056 screenA294200Rows01056_01088 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01088_01120 : List CellEndpoint := [
  ⟨4602437,4826528⟩,
  ⟨4602055,4826162⟩,
  ⟨4601673,4825796⟩,
  ⟨4601291,4825431⟩,
  ⟨4600910,4825066⟩,
  ⟨4600529,4824701⟩,
  ⟨4600148,4824336⟩,
  ⟨4599768,4823972⟩,
  ⟨4599388,4823608⟩,
  ⟨4599008,4823244⟩,
  ⟨4598629,4822881⟩,
  ⟨4598250,4822518⟩,
  ⟨4597871,4822155⟩,
  ⟨4597493,4821793⟩,
  ⟨4597115,4821431⟩,
  ⟨4596737,4821069⟩,
  ⟨4596360,4820707⟩,
  ⟨4595982,4820346⟩,
  ⟨4595606,4819985⟩,
  ⟨4595229,4819625⟩,
  ⟨4594853,4819264⟩,
  ⟨4594477,4818904⟩,
  ⟨4594101,4818545⟩,
  ⟨4593726,4818185⟩,
  ⟨4593351,4817826⟩,
  ⟨4592976,4817467⟩,
  ⟨4592602,4817109⟩,
  ⟨4592228,4816751⟩,
  ⟨4591854,4816393⟩,
  ⟨4591481,4816035⟩,
  ⟨4591108,4815678⟩,
  ⟨4590735,4815321⟩
]

theorem screenA294200Block01088_01120 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01088 screenA294200Boundary01120 screenA294200Rows01088_01120 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1088 screenA294200Rows01088_01120 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01120_01152 : List CellEndpoint := [
  ⟨4590362,4814964⟩,
  ⟨4589990,4814607⟩,
  ⟨4589618,4814251⟩,
  ⟨4589247,4813895⟩,
  ⟨4588875,4813540⟩,
  ⟨4588504,4813185⟩,
  ⟨4588134,4812830⟩,
  ⟨4587763,4812475⟩,
  ⟨4587393,4812121⟩,
  ⟨4587023,4811766⟩,
  ⟨4586654,4811413⟩,
  ⟨4586285,4811059⟩,
  ⟨4585916,4810706⟩,
  ⟨4585547,4810353⟩,
  ⟨4585179,4810000⟩,
  ⟨4584811,4809648⟩,
  ⟨4584443,4809296⟩,
  ⟨4584076,4808944⟩,
  ⟨4583708,4808592⟩,
  ⟨4583342,4808241⟩,
  ⟨4582975,4807890⟩,
  ⟨4582609,4807539⟩,
  ⟨4582243,4807189⟩,
  ⟨4581877,4806839⟩,
  ⟨4581512,4806489⟩,
  ⟨4581147,4806140⟩,
  ⟨4580782,4805790⟩,
  ⟨4580418,4805441⟩,
  ⟨4580053,4805093⟩,
  ⟨4579689,4804744⟩,
  ⟨4579326,4804396⟩,
  ⟨4578962,4804048⟩
]

theorem screenA294200Block01120_01152 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01120 screenA294200Boundary01152 screenA294200Rows01120_01152 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1120 screenA294200Rows01120_01152 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01152_01184 : List CellEndpoint := [
  ⟨4578599,4803701⟩,
  ⟨4578237,4803353⟩,
  ⟨4577874,4803006⟩,
  ⟨4577512,4802660⟩,
  ⟨4577150,4802313⟩,
  ⟨4576789,4801967⟩,
  ⟨4576427,4801621⟩,
  ⟨4576066,4801275⟩,
  ⟨4575705,4800930⟩,
  ⟨4575345,4800585⟩,
  ⟨4574985,4800240⟩,
  ⟨4574625,4799896⟩,
  ⟨4574265,4799551⟩,
  ⟨4573906,4799207⟩,
  ⟨4573547,4798864⟩,
  ⟨4573188,4798520⟩,
  ⟨4572830,4798177⟩,
  ⟨4572472,4797834⟩,
  ⟨4572114,4797491⟩,
  ⟨4571756,4797149⟩,
  ⟨4571399,4796807⟩,
  ⟨4571041,4796465⟩,
  ⟨4570685,4796123⟩,
  ⟨4570328,4795782⟩,
  ⟨4569972,4795441⟩,
  ⟨4569616,4795100⟩,
  ⟨4569260,4794760⟩,
  ⟨4568905,4794420⟩,
  ⟨4568550,4794080⟩,
  ⟨4568195,4793740⟩,
  ⟨4567840,4793401⟩,
  ⟨4567486,4793061⟩
]

theorem screenA294200Block01152_01184 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01152 screenA294200Boundary01184 screenA294200Rows01152_01184 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1152 screenA294200Rows01152_01184 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01184_01216 : List CellEndpoint := [
  ⟨4567132,4792723⟩,
  ⟨4566778,4792384⟩,
  ⟨4566425,4792045⟩,
  ⟨4566071,4791707⟩,
  ⟨4565718,4791370⟩,
  ⟨4565366,4791032⟩,
  ⟨4565013,4790695⟩,
  ⟨4564661,4790358⟩,
  ⟨4564309,4790021⟩,
  ⟨4563958,4789684⟩,
  ⟨4563606,4789348⟩,
  ⟨4563255,4789012⟩,
  ⟨4562904,4788676⟩,
  ⟨4562554,4788341⟩,
  ⟨4562204,4788005⟩,
  ⟨4561854,4787670⟩,
  ⟨4561504,4787336⟩,
  ⟨4561154,4787001⟩,
  ⟨4560805,4786667⟩,
  ⟨4560456,4786333⟩,
  ⟨4560108,4785999⟩,
  ⟨4559759,4785666⟩,
  ⟨4559411,4785333⟩,
  ⟨4559063,4785000⟩,
  ⟨4558716,4784667⟩,
  ⟨4558368,4784335⟩,
  ⟨4558021,4784002⟩,
  ⟨4557674,4783671⟩,
  ⟨4557328,4783339⟩,
  ⟨4556982,4783007⟩,
  ⟨4556636,4782676⟩,
  ⟨4556290,4782345⟩
]

theorem screenA294200Block01184_01216 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01184 screenA294200Boundary01216 screenA294200Rows01184_01216 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1184 screenA294200Rows01184_01216 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01216_01248 : List CellEndpoint := [
  ⟨4555944,4782015⟩,
  ⟨4555599,4781684⟩,
  ⟨4555254,4781354⟩,
  ⟨4554909,4781024⟩,
  ⟨4554565,4780695⟩,
  ⟨4554221,4780365⟩,
  ⟨4553877,4780036⟩,
  ⟨4553533,4779707⟩,
  ⟨4553189,4779378⟩,
  ⟨4552846,4779050⟩,
  ⟨4552503,4778722⟩,
  ⟨4552161,4778394⟩,
  ⟨4551818,4778066⟩,
  ⟨4551476,4777739⟩,
  ⟨4551134,4777412⟩,
  ⟨4550792,4777085⟩,
  ⟨4550451,4776758⟩,
  ⟨4550110,4776431⟩,
  ⟨4549769,4776105⟩,
  ⟨4549428,4775779⟩,
  ⟨4549088,4775453⟩,
  ⟨4548748,4775128⟩,
  ⟨4548408,4774803⟩,
  ⟨4548068,4774478⟩,
  ⟨4547729,4774153⟩,
  ⟨4547390,4773828⟩,
  ⟨4547051,4773504⟩,
  ⟨4546712,4773180⟩,
  ⟨4546374,4772856⟩,
  ⟨4546036,4772533⟩,
  ⟨4545698,4772210⟩,
  ⟨4545360,4771886⟩
]

theorem screenA294200Block01216_01248 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01216 screenA294200Boundary01248 screenA294200Rows01216_01248 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1216 screenA294200Rows01216_01248 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01248_01280 : List CellEndpoint := [
  ⟨4545023,4771564⟩,
  ⟨4544685,4771241⟩,
  ⟨4544349,4770919⟩,
  ⟨4544012,4770597⟩,
  ⟨4543675,4770275⟩,
  ⟨4543339,4769953⟩,
  ⟨4543003,4769632⟩,
  ⟨4542668,4769310⟩,
  ⟨4542332,4768989⟩,
  ⟨4541997,4768669⟩,
  ⟨4541662,4768348⟩,
  ⟨4541327,4768028⟩,
  ⟨4540993,4767708⟩,
  ⟨4540659,4767388⟩,
  ⟨4540325,4767069⟩,
  ⟨4539991,4766749⟩,
  ⟨4539657,4766430⟩,
  ⟨4539324,4766112⟩,
  ⟨4538991,4765793⟩,
  ⟨4538658,4765475⟩,
  ⟨4538326,4765156⟩,
  ⟨4537994,4764839⟩,
  ⟨4537662,4764521⟩,
  ⟨4537330,4764203⟩,
  ⟨4536998,4763886⟩,
  ⟨4536667,4763569⟩,
  ⟨4536336,4763252⟩,
  ⟨4536005,4762936⟩,
  ⟨4535674,4762620⟩,
  ⟨4535344,4762304⟩,
  ⟨4535014,4761988⟩,
  ⟨4534684,4761672⟩
]

theorem screenA294200Block01248_01280 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01248 screenA294200Boundary01280 screenA294200Rows01248_01280 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1248 screenA294200Rows01248_01280 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01280_01312 : List CellEndpoint := [
  ⟨4534354,4761357⟩,
  ⟨4534025,4761042⟩,
  ⟨4533695,4760727⟩,
  ⟨4533366,4760412⟩,
  ⟨4533038,4760097⟩,
  ⟨4532709,4759783⟩,
  ⟨4532381,4759469⟩,
  ⟨4532053,4759155⟩,
  ⟨4531725,4758842⟩,
  ⟨4531397,4758528⟩,
  ⟨4531070,4758215⟩,
  ⟨4530743,4757902⟩,
  ⟨4530416,4757590⟩,
  ⟨4530089,4757277⟩,
  ⟨4529763,4756965⟩,
  ⟨4529437,4756653⟩,
  ⟨4529111,4756341⟩,
  ⟨4528785,4756030⟩,
  ⟨4528460,4755718⟩,
  ⟨4528134,4755407⟩,
  ⟨4527809,4755096⟩,
  ⟨4527484,4754785⟩,
  ⟨4527160,4754475⟩,
  ⟨4526835,4754165⟩,
  ⟨4526511,4753855⟩,
  ⟨4526187,4753545⟩,
  ⟨4525864,4753235⟩,
  ⟨4525540,4752926⟩,
  ⟨4525217,4752617⟩,
  ⟨4524894,4752308⟩,
  ⟨4524571,4751999⟩,
  ⟨4524249,4751691⟩
]

theorem screenA294200Block01280_01312 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01280 screenA294200Boundary01312 screenA294200Rows01280_01312 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1280 screenA294200Rows01280_01312 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01312_01344 : List CellEndpoint := [
  ⟨4523926,4751382⟩,
  ⟨4523604,4751074⟩,
  ⟨4523282,4750766⟩,
  ⟨4522961,4750459⟩,
  ⟨4522639,4750151⟩,
  ⟨4522318,4749844⟩,
  ⟨4521997,4749537⟩,
  ⟨4521676,4749230⟩,
  ⟨4521356,4748924⟩,
  ⟨4521035,4748617⟩,
  ⟨4520715,4748311⟩,
  ⟨4520395,4748005⟩,
  ⟨4520076,4747699⟩,
  ⟨4519756,4747394⟩,
  ⟨4519437,4747089⟩,
  ⟨4519118,4746784⟩,
  ⟨4518799,4746479⟩,
  ⟨4518481,4746174⟩,
  ⟨4518162,4745870⟩,
  ⟨4517844,4745565⟩,
  ⟨4517526,4745261⟩,
  ⟨4517209,4744958⟩,
  ⟨4516891,4744654⟩,
  ⟨4516574,4744351⟩,
  ⟨4516257,4744047⟩,
  ⟨4515940,4743744⟩,
  ⟨4515624,4743442⟩,
  ⟨4515307,4743139⟩,
  ⟨4514991,4742837⟩,
  ⟨4514675,4742535⟩,
  ⟨4514359,4742233⟩,
  ⟨4514044,4741931⟩
]

theorem screenA294200Block01312_01344 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01312 screenA294200Boundary01344 screenA294200Rows01312_01344 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1312 screenA294200Rows01312_01344 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01344_01376 : List CellEndpoint := [
  ⟨4513728,4741629⟩,
  ⟨4513413,4741328⟩,
  ⟨4513098,4741027⟩,
  ⟨4512784,4740726⟩,
  ⟨4512469,4740425⟩,
  ⟨4512155,4740125⟩,
  ⟨4511841,4739825⟩,
  ⟨4511527,4739525⟩,
  ⟨4511214,4739225⟩,
  ⟨4510900,4738925⟩,
  ⟨4510587,4738625⟩,
  ⟨4510274,4738326⟩,
  ⟨4509961,4738027⟩,
  ⟨4509649,4737728⟩,
  ⟨4509336,4737430⟩,
  ⟨4509024,4737131⟩,
  ⟨4508712,4736833⟩,
  ⟨4508401,4736535⟩,
  ⟨4508089,4736237⟩,
  ⟨4507778,4735939⟩,
  ⟨4507467,4735642⟩,
  ⟨4507156,4735345⟩,
  ⟨4506845,4735048⟩,
  ⟨4506535,4734751⟩,
  ⟨4506225,4734454⟩,
  ⟨4505914,4734158⟩,
  ⟨4505605,4733861⟩,
  ⟨4505295,4733565⟩,
  ⟨4504986,4733270⟩,
  ⟨4504676,4732974⟩,
  ⟨4504367,4732678⟩,
  ⟨4504058,4732383⟩
]

theorem screenA294200Block01344_01376 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01344 screenA294200Boundary01376 screenA294200Rows01344_01376 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1344 screenA294200Rows01344_01376 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01376_01408 : List CellEndpoint := [
  ⟨4503750,4732088⟩,
  ⟨4503441,4731793⟩,
  ⟨4503133,4731499⟩,
  ⟨4502825,4731204⟩,
  ⟨4502517,4730910⟩,
  ⟨4502210,4730616⟩,
  ⟨4501902,4730322⟩,
  ⟨4501595,4730028⟩,
  ⟨4501288,4729735⟩,
  ⟨4500982,4729441⟩,
  ⟨4500675,4729148⟩,
  ⟨4500369,4728855⟩,
  ⟨4500062,4728563⟩,
  ⟨4499756,4728270⟩,
  ⟨4499451,4727978⟩,
  ⟨4499145,4727686⟩,
  ⟨4498840,4727394⟩,
  ⟨4498535,4727102⟩,
  ⟨4498230,4726811⟩,
  ⟨4497925,4726519⟩,
  ⟨4497620,4726228⟩,
  ⟨4497316,4725937⟩,
  ⟨4497012,4725646⟩,
  ⟨4496708,4725356⟩,
  ⟨4496404,4725065⟩,
  ⟨4496100,4724775⟩,
  ⟨4495797,4724485⟩,
  ⟨4495494,4724195⟩,
  ⟨4495191,4723906⟩,
  ⟨4494888,4723616⟩,
  ⟨4494585,4723327⟩,
  ⟨4494283,4723038⟩
]

theorem screenA294200Block01376_01408 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01376 screenA294200Boundary01408 screenA294200Rows01376_01408 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1376 screenA294200Rows01376_01408 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01408_01440 : List CellEndpoint := [
  ⟨4493981,4722749⟩,
  ⟨4493679,4722460⟩,
  ⟨4493377,4722172⟩,
  ⟨4493075,4721883⟩,
  ⟨4492774,4721595⟩,
  ⟨4492473,4721307⟩,
  ⟨4492172,4721020⟩,
  ⟨4491871,4720732⟩,
  ⟨4491570,4720445⟩,
  ⟨4491270,4720158⟩,
  ⟨4490970,4719871⟩,
  ⟨4490669,4719584⟩,
  ⟨4490370,4719297⟩,
  ⟨4490070,4719011⟩,
  ⟨4489770,4718724⟩,
  ⟨4489471,4718438⟩,
  ⟨4489172,4718152⟩,
  ⟨4488873,4717867⟩,
  ⟨4488574,4717581⟩,
  ⟨4488276,4717296⟩,
  ⟨4487978,4717011⟩,
  ⟨4487679,4716726⟩,
  ⟨4487381,4716441⟩,
  ⟨4487084,4716156⟩,
  ⟨4486786,4715872⟩,
  ⟨4486489,4715588⟩,
  ⟨4486192,4715304⟩,
  ⟨4485895,4715020⟩,
  ⟨4485598,4714736⟩,
  ⟨4485301,4714453⟩,
  ⟨4485005,4714169⟩,
  ⟨4484708,4713886⟩
]

theorem screenA294200Block01408_01440 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01408 screenA294200Boundary01440 screenA294200Rows01408_01440 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1408 screenA294200Rows01408_01440 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01440_01472 : List CellEndpoint := [
  ⟨4484412,4713603⟩,
  ⟨4484116,4713320⟩,
  ⟨4483821,4713038⟩,
  ⟨4483525,4712755⟩,
  ⟨4483230,4712473⟩,
  ⟨4482935,4712191⟩,
  ⟨4482640,4711909⟩,
  ⟨4482345,4711627⟩,
  ⟨4482050,4711346⟩,
  ⟨4481756,4711065⟩,
  ⟨4481462,4710783⟩,
  ⟨4481168,4710502⟩,
  ⟨4480874,4710222⟩,
  ⟨4480580,4709941⟩,
  ⟨4480287,4709661⟩,
  ⟨4479994,4709380⟩,
  ⟨4479701,4709100⟩,
  ⟨4479408,4708820⟩,
  ⟨4479115,4708540⟩,
  ⟨4478822,4708261⟩,
  ⟨4478530,4707981⟩,
  ⟨4478238,4707702⟩,
  ⟨4477946,4707423⟩,
  ⟨4477654,4707144⟩,
  ⟨4477362,4706866⟩,
  ⟨4477071,4706587⟩,
  ⟨4476780,4706309⟩,
  ⟨4476488,4706031⟩,
  ⟨4476198,4705753⟩,
  ⟨4475907,4705475⟩,
  ⟨4475616,4705197⟩,
  ⟨4475326,4704920⟩
]

theorem screenA294200Block01440_01472 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01440 screenA294200Boundary01472 screenA294200Rows01440_01472 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1440 screenA294200Rows01440_01472 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01472_01504 : List CellEndpoint := [
  ⟨4475036,4704642⟩,
  ⟨4474746,4704365⟩,
  ⟨4474456,4704088⟩,
  ⟨4474166,4703812⟩,
  ⟨4473877,4703535⟩,
  ⟨4473587,4703259⟩,
  ⟨4473298,4702982⟩,
  ⟨4473009,4702706⟩,
  ⟨4472721,4702430⟩,
  ⟨4472432,4702155⟩,
  ⟨4472144,4701879⟩,
  ⟨4471855,4701604⟩,
  ⟨4471567,4701328⟩,
  ⟨4471280,4701053⟩,
  ⟨4470992,4700778⟩,
  ⟨4470704,4700504⟩,
  ⟨4470417,4700229⟩,
  ⟨4470130,4699955⟩,
  ⟨4469843,4699680⟩,
  ⟨4469556,4699406⟩,
  ⟨4469269,4699133⟩,
  ⟨4468983,4698859⟩,
  ⟨4468697,4698585⟩,
  ⟨4468410,4698312⟩,
  ⟨4468124,4698039⟩,
  ⟨4467839,4697766⟩,
  ⟨4467553,4697493⟩,
  ⟨4467268,4697220⟩,
  ⟨4466982,4696948⟩,
  ⟨4466697,4696675⟩,
  ⟨4466412,4696403⟩,
  ⟨4466128,4696131⟩
]

theorem screenA294200Block01472_01504 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01472 screenA294200Boundary01504 screenA294200Rows01472_01504 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1472 screenA294200Rows01472_01504 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01504_01536 : List CellEndpoint := [
  ⟨4465843,4695859⟩,
  ⟨4465559,4695587⟩,
  ⟨4465275,4695316⟩,
  ⟨4464991,4695045⟩,
  ⟨4464707,4694773⟩,
  ⟨4464423,4694502⟩,
  ⟨4464139,4694231⟩,
  ⟨4463856,4693961⟩,
  ⟨4463573,4693690⟩,
  ⟨4463290,4693420⟩,
  ⟨4463007,4693150⟩,
  ⟨4462724,4692880⟩,
  ⟨4462442,4692610⟩,
  ⟨4462160,4692340⟩,
  ⟨4461877,4692070⟩,
  ⟨4461595,4691801⟩,
  ⟨4461314,4691532⟩,
  ⟨4461032,4691263⟩,
  ⟨4460750,4690994⟩,
  ⟨4460469,4690725⟩,
  ⟨4460188,4690456⟩,
  ⟨4459907,4690188⟩,
  ⟨4459626,4689920⟩,
  ⟨4459346,4689652⟩,
  ⟨4459065,4689384⟩,
  ⟨4458785,4689116⟩,
  ⟨4458505,4688848⟩,
  ⟨4458225,4688581⟩,
  ⟨4457945,4688314⟩,
  ⟨4457665,4688046⟩,
  ⟨4457386,4687779⟩,
  ⟨4457106,4687513⟩
]

theorem screenA294200Block01504_01536 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01504 screenA294200Boundary01536 screenA294200Rows01504_01536 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain150 230000 150 138 2000000 1504 screenA294200Rows01504_01536 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA294200Rows01024_01088 : List CellEndpoint := screenA294200Rows01024_01056++screenA294200Rows01056_01088
theorem screenA294200Block01024_01088 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01024 screenA294200Boundary01088 screenA294200Rows01024_01088 :=
  screenA294200Block01024_01056.append screenA294200Block01056_01088

def screenA294200Rows01088_01152 : List CellEndpoint := screenA294200Rows01088_01120++screenA294200Rows01120_01152
theorem screenA294200Block01088_01152 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01088 screenA294200Boundary01152 screenA294200Rows01088_01152 :=
  screenA294200Block01088_01120.append screenA294200Block01120_01152

def screenA294200Rows01024_01152 : List CellEndpoint := screenA294200Rows01024_01088++screenA294200Rows01088_01152
theorem screenA294200Block01024_01152 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01024 screenA294200Boundary01152 screenA294200Rows01024_01152 :=
  screenA294200Block01024_01088.append screenA294200Block01088_01152

def screenA294200Rows01152_01216 : List CellEndpoint := screenA294200Rows01152_01184++screenA294200Rows01184_01216
theorem screenA294200Block01152_01216 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01152 screenA294200Boundary01216 screenA294200Rows01152_01216 :=
  screenA294200Block01152_01184.append screenA294200Block01184_01216

def screenA294200Rows01216_01280 : List CellEndpoint := screenA294200Rows01216_01248++screenA294200Rows01248_01280
theorem screenA294200Block01216_01280 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01216 screenA294200Boundary01280 screenA294200Rows01216_01280 :=
  screenA294200Block01216_01248.append screenA294200Block01248_01280

def screenA294200Rows01152_01280 : List CellEndpoint := screenA294200Rows01152_01216++screenA294200Rows01216_01280
theorem screenA294200Block01152_01280 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01152 screenA294200Boundary01280 screenA294200Rows01152_01280 :=
  screenA294200Block01152_01216.append screenA294200Block01216_01280

def screenA294200Rows01024_01280 : List CellEndpoint := screenA294200Rows01024_01152++screenA294200Rows01152_01280
theorem screenA294200Block01024_01280 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01024 screenA294200Boundary01280 screenA294200Rows01024_01280 :=
  screenA294200Block01024_01152.append screenA294200Block01152_01280

def screenA294200Rows01280_01344 : List CellEndpoint := screenA294200Rows01280_01312++screenA294200Rows01312_01344
theorem screenA294200Block01280_01344 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01280 screenA294200Boundary01344 screenA294200Rows01280_01344 :=
  screenA294200Block01280_01312.append screenA294200Block01312_01344

def screenA294200Rows01344_01408 : List CellEndpoint := screenA294200Rows01344_01376++screenA294200Rows01376_01408
theorem screenA294200Block01344_01408 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01344 screenA294200Boundary01408 screenA294200Rows01344_01408 :=
  screenA294200Block01344_01376.append screenA294200Block01376_01408

def screenA294200Rows01280_01408 : List CellEndpoint := screenA294200Rows01280_01344++screenA294200Rows01344_01408
theorem screenA294200Block01280_01408 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01280 screenA294200Boundary01408 screenA294200Rows01280_01408 :=
  screenA294200Block01280_01344.append screenA294200Block01344_01408

def screenA294200Rows01408_01472 : List CellEndpoint := screenA294200Rows01408_01440++screenA294200Rows01440_01472
theorem screenA294200Block01408_01472 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01408 screenA294200Boundary01472 screenA294200Rows01408_01472 :=
  screenA294200Block01408_01440.append screenA294200Block01440_01472

def screenA294200Rows01472_01536 : List CellEndpoint := screenA294200Rows01472_01504++screenA294200Rows01504_01536
theorem screenA294200Block01472_01536 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01472 screenA294200Boundary01536 screenA294200Rows01472_01536 :=
  screenA294200Block01472_01504.append screenA294200Block01504_01536

def screenA294200Rows01408_01536 : List CellEndpoint := screenA294200Rows01408_01472++screenA294200Rows01472_01536
theorem screenA294200Block01408_01536 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01408 screenA294200Boundary01536 screenA294200Rows01408_01536 :=
  screenA294200Block01408_01472.append screenA294200Block01472_01536

def screenA294200Rows01280_01536 : List CellEndpoint := screenA294200Rows01280_01408++screenA294200Rows01408_01536
theorem screenA294200Block01280_01536 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01280 screenA294200Boundary01536 screenA294200Rows01280_01536 :=
  screenA294200Block01280_01408.append screenA294200Block01408_01536

def screenA294200Rows01024_01536 : List CellEndpoint := screenA294200Rows01024_01280++screenA294200Rows01280_01536
theorem screenA294200Block01024_01536 : GridCertificateBlock screenA294200Parameters screenA294200Boundary01024 screenA294200Boundary01536 screenA294200Rows01024_01536 :=
  screenA294200Block01024_01280.append screenA294200Block01280_01536

end V8.RealModel.ScreenGrid
