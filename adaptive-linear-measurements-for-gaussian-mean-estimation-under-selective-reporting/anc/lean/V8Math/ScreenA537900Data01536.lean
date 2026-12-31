import V8Math.ScreenA537900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA537900Rows01536_01568 : List CellEndpoint := [
  ⟨4594008,4818355⟩,
  ⟨4593737,4818096⟩,
  ⟨4593465,4817836⟩,
  ⟨4593194,4817577⟩,
  ⟨4592924,4817317⟩,
  ⟨4592653,4817058⟩,
  ⟨4592382,4816799⟩,
  ⟨4592112,4816540⟩,
  ⟨4591842,4816282⟩,
  ⟨4591572,4816023⟩,
  ⟨4591302,4815765⟩,
  ⟨4591032,4815507⟩,
  ⟨4590763,4815249⟩,
  ⟨4590493,4814991⟩,
  ⟨4590224,4814733⟩,
  ⟨4589955,4814475⟩,
  ⟨4589686,4814218⟩,
  ⟨4589417,4813960⟩,
  ⟨4589149,4813703⟩,
  ⟨4588880,4813446⟩,
  ⟨4588612,4813190⟩,
  ⟨4588344,4812933⟩,
  ⟨4588076,4812676⟩,
  ⟨4587808,4812420⟩,
  ⟨4587541,4812164⟩,
  ⟨4587273,4811908⟩,
  ⟨4587006,4811652⟩,
  ⟨4586739,4811396⟩,
  ⟨4586472,4811140⟩,
  ⟨4586205,4810885⟩,
  ⟨4585938,4810629⟩,
  ⟨4585672,4810374⟩
]

theorem screenA537900Block01536_01568 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01536 screenA537900Boundary01568 screenA537900Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1536 screenA537900Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01568_01600 : List CellEndpoint := [
  ⟨4585405,4810119⟩,
  ⟨4585139,4809864⟩,
  ⟨4584873,4809610⟩,
  ⟨4584607,4809355⟩,
  ⟨4584341,4809101⟩,
  ⟨4584076,4808846⟩,
  ⟨4583810,4808592⟩,
  ⟨4583545,4808338⟩,
  ⟨4583280,4808085⟩,
  ⟨4583015,4807831⟩,
  ⟨4582750,4807577⟩,
  ⟨4582485,4807324⟩,
  ⟨4582221,4807071⟩,
  ⟨4581956,4806818⟩,
  ⟨4581692,4806565⟩,
  ⟨4581428,4806312⟩,
  ⟨4581164,4806059⟩,
  ⟨4580900,4805807⟩,
  ⟨4580637,4805554⟩,
  ⟨4580373,4805302⟩,
  ⟨4580110,4805050⟩,
  ⟨4579847,4804798⟩,
  ⟨4579584,4804546⟩,
  ⟨4579321,4804295⟩,
  ⟨4579058,4804043⟩,
  ⟨4578795,4803792⟩,
  ⟨4578533,4803541⟩,
  ⟨4578271,4803290⟩,
  ⟨4578009,4803039⟩,
  ⟨4577747,4802788⟩,
  ⟨4577485,4802538⟩,
  ⟨4577223,4802287⟩
]

theorem screenA537900Block01568_01600 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01568 screenA537900Boundary01600 screenA537900Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1568 screenA537900Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01600_01632 : List CellEndpoint := [
  ⟨4576962,4802037⟩,
  ⟨4576700,4801787⟩,
  ⟨4576439,4801537⟩,
  ⟨4576178,4801287⟩,
  ⟨4575917,4801037⟩,
  ⟨4575656,4800787⟩,
  ⟨4575396,4800538⟩,
  ⟨4575135,4800289⟩,
  ⟨4574875,4800040⟩,
  ⟨4574615,4799790⟩,
  ⟨4574355,4799542⟩,
  ⟨4574095,4799293⟩,
  ⟨4573835,4799044⟩,
  ⟨4573576,4798796⟩,
  ⟨4573316,4798548⟩,
  ⟨4573057,4798299⟩,
  ⟨4572798,4798051⟩,
  ⟨4572539,4797803⟩,
  ⟨4572280,4797556⟩,
  ⟨4572021,4797308⟩,
  ⟨4571763,4797061⟩,
  ⟨4571504,4796813⟩,
  ⟨4571246,4796566⟩,
  ⟨4570988,4796319⟩,
  ⟨4570730,4796072⟩,
  ⟨4570472,4795825⟩,
  ⟨4570214,4795579⟩,
  ⟨4569957,4795332⟩,
  ⟨4569700,4795086⟩,
  ⟨4569442,4794840⟩,
  ⟨4569185,4794594⟩,
  ⟨4568928,4794348⟩
]

theorem screenA537900Block01600_01632 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01600 screenA537900Boundary01632 screenA537900Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1600 screenA537900Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01632_01664 : List CellEndpoint := [
  ⟨4568671,4794102⟩,
  ⟨4568415,4793856⟩,
  ⟨4568158,4793611⟩,
  ⟨4567902,4793366⟩,
  ⟨4567646,4793120⟩,
  ⟨4567390,4792875⟩,
  ⟨4567134,4792630⟩,
  ⟨4566878,4792386⟩,
  ⟨4566622,4792141⟩,
  ⟨4566367,4791896⟩,
  ⟨4566111,4791652⟩,
  ⟨4565856,4791408⟩,
  ⟨4565601,4791164⟩,
  ⟨4565346,4790920⟩,
  ⟨4565091,4790676⟩,
  ⟨4564836,4790432⟩,
  ⟨4564582,4790188⟩,
  ⟨4564328,4789945⟩,
  ⟨4564073,4789702⟩,
  ⟨4563819,4789459⟩,
  ⟨4563565,4789215⟩,
  ⟨4563311,4788973⟩,
  ⟨4563058,4788730⟩,
  ⟨4562804,4788487⟩,
  ⟨4562551,4788245⟩,
  ⟨4562297,4788002⟩,
  ⟨4562044,4787760⟩,
  ⟨4561791,4787518⟩,
  ⟨4561539,4787276⟩,
  ⟨4561286,4787034⟩,
  ⟨4561033,4786793⟩,
  ⟨4560781,4786551⟩
]

theorem screenA537900Block01632_01664 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01632 screenA537900Boundary01664 screenA537900Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1632 screenA537900Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01664_01696 : List CellEndpoint := [
  ⟨4560529,4786310⟩,
  ⟨4560276,4786068⟩,
  ⟨4560024,4785827⟩,
  ⟨4559772,4785586⟩,
  ⟨4559521,4785345⟩,
  ⟨4559269,4785105⟩,
  ⟨4559018,4784864⟩,
  ⟨4558766,4784623⟩,
  ⟨4558515,4784383⟩,
  ⟨4558264,4784143⟩,
  ⟨4558013,4783903⟩,
  ⟨4557762,4783663⟩,
  ⟨4557512,4783423⟩,
  ⟨4557261,4783183⟩,
  ⟨4557011,4782944⟩,
  ⟨4556761,4782704⟩,
  ⟨4556511,4782465⟩,
  ⟨4556261,4782226⟩,
  ⟨4556011,4781987⟩,
  ⟨4555761,4781748⟩,
  ⟨4555512,4781509⟩,
  ⟨4555262,4781271⟩,
  ⟨4555013,4781032⟩,
  ⟨4554764,4780794⟩,
  ⟨4554515,4780555⟩,
  ⟨4554266,4780317⟩,
  ⟨4554017,4780079⟩,
  ⟨4553769,4779842⟩,
  ⟨4553520,4779604⟩,
  ⟨4553272,4779366⟩,
  ⟨4553024,4779129⟩,
  ⟨4552776,4778891⟩
]

theorem screenA537900Block01664_01696 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01664 screenA537900Boundary01696 screenA537900Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1664 screenA537900Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01696_01728 : List CellEndpoint := [
  ⟨4552528,4778654⟩,
  ⟨4552280,4778417⟩,
  ⟨4552032,4778180⟩,
  ⟨4551785,4777943⟩,
  ⟨4551537,4777707⟩,
  ⟨4551290,4777470⟩,
  ⟨4551043,4777234⟩,
  ⟨4550796,4776997⟩,
  ⟨4550549,4776761⟩,
  ⟨4550302,4776525⟩,
  ⟨4550056,4776289⟩,
  ⟨4549809,4776053⟩,
  ⟨4549563,4775818⟩,
  ⟨4549317,4775582⟩,
  ⟨4549071,4775347⟩,
  ⟨4548825,4775111⟩,
  ⟨4548579,4774876⟩,
  ⟨4548333,4774641⟩,
  ⟨4548088,4774406⟩,
  ⟨4547842,4774172⟩,
  ⟨4547597,4773937⟩,
  ⟨4547352,4773702⟩,
  ⟨4547107,4773468⟩,
  ⟨4546862,4773234⟩,
  ⟨4546617,4772999⟩,
  ⟨4546372,4772765⟩,
  ⟨4546128,4772532⟩,
  ⟨4545884,4772298⟩,
  ⟨4545639,4772064⟩,
  ⟨4545395,4771831⟩,
  ⟨4545151,4771597⟩,
  ⟨4544907,4771364⟩
]

theorem screenA537900Block01696_01728 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01696 screenA537900Boundary01728 screenA537900Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1696 screenA537900Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01728_01760 : List CellEndpoint := [
  ⟨4544664,4771131⟩,
  ⟨4544420,4770898⟩,
  ⟨4544177,4770665⟩,
  ⟨4543933,4770432⟩,
  ⟨4543690,4770199⟩,
  ⟨4543447,4769967⟩,
  ⟨4543204,4769734⟩,
  ⟨4542961,4769502⟩,
  ⟨4542718,4769270⟩,
  ⟨4542476,4769038⟩,
  ⟨4542233,4768806⟩,
  ⟨4541991,4768574⟩,
  ⟨4541749,4768343⟩,
  ⟨4541507,4768111⟩,
  ⟨4541265,4767880⟩,
  ⟨4541023,4767648⟩,
  ⟨4540781,4767417⟩,
  ⟨4540540,4767186⟩,
  ⟨4540298,4766955⟩,
  ⟨4540057,4766724⟩,
  ⟨4539816,4766494⟩,
  ⟨4539575,4766263⟩,
  ⟨4539334,4766033⟩,
  ⟨4539093,4765802⟩,
  ⟨4538852,4765572⟩,
  ⟨4538612,4765342⟩,
  ⟨4538371,4765112⟩,
  ⟨4538131,4764882⟩,
  ⟨4537891,4764652⟩,
  ⟨4537651,4764423⟩,
  ⟨4537411,4764193⟩,
  ⟨4537171,4763964⟩
]

theorem screenA537900Block01728_01760 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01728 screenA537900Boundary01760 screenA537900Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1728 screenA537900Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01760_01792 : List CellEndpoint := [
  ⟨4536932,4763735⟩,
  ⟨4536692,4763506⟩,
  ⟨4536453,4763277⟩,
  ⟨4536213,4763048⟩,
  ⟨4535974,4762819⟩,
  ⟨4535735,4762590⟩,
  ⟨4535496,4762362⟩,
  ⟨4535257,4762133⟩,
  ⟨4535019,4761905⟩,
  ⟨4534780,4761677⟩,
  ⟨4534542,4761449⟩,
  ⟨4534303,4761221⟩,
  ⟨4534065,4760993⟩,
  ⟨4533827,4760765⟩,
  ⟨4533589,4760538⟩,
  ⟨4533351,4760310⟩,
  ⟨4533114,4760083⟩,
  ⟨4532876,4759856⟩,
  ⟨4532639,4759629⟩,
  ⟨4532401,4759402⟩,
  ⟨4532164,4759175⟩,
  ⟨4531927,4758948⟩,
  ⟨4531690,4758721⟩,
  ⟨4531453,4758495⟩,
  ⟨4531216,4758268⟩,
  ⟨4530980,4758042⟩,
  ⟨4530743,4757816⟩,
  ⟨4530507,4757590⟩,
  ⟨4530271,4757364⟩,
  ⟨4530035,4757138⟩,
  ⟨4529799,4756913⟩,
  ⟨4529563,4756687⟩
]

theorem screenA537900Block01760_01792 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01760 screenA537900Boundary01792 screenA537900Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1760 screenA537900Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01792_01824 : List CellEndpoint := [
  ⟨4529327,4756461⟩,
  ⟨4529091,4756236⟩,
  ⟨4528856,4756011⟩,
  ⟨4528620,4755786⟩,
  ⟨4528385,4755561⟩,
  ⟨4528150,4755336⟩,
  ⟨4527915,4755111⟩,
  ⟨4527680,4754886⟩,
  ⟨4527445,4754662⟩,
  ⟨4527211,4754437⟩,
  ⟨4526976,4754213⟩,
  ⟨4526742,4753989⟩,
  ⟨4526507,4753765⟩,
  ⟨4526273,4753541⟩,
  ⟨4526039,4753317⟩,
  ⟨4525805,4753093⟩,
  ⟨4525571,4752870⟩,
  ⟨4525337,4752646⟩,
  ⟨4525104,4752423⟩,
  ⟨4524870,4752199⟩,
  ⟨4524637,4751976⟩,
  ⟨4524404,4751753⟩,
  ⟨4524170,4751530⟩,
  ⟨4523937,4751307⟩,
  ⟨4523704,4751085⟩,
  ⟨4523472,4750862⟩,
  ⟨4523239,4750640⟩,
  ⟨4523006,4750417⟩,
  ⟨4522774,4750195⟩,
  ⟨4522542,4749973⟩,
  ⟨4522309,4749751⟩,
  ⟨4522077,4749529⟩
]

theorem screenA537900Block01792_01824 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01792 screenA537900Boundary01824 screenA537900Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1792 screenA537900Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01824_01856 : List CellEndpoint := [
  ⟨4521845,4749307⟩,
  ⟨4521614,4749085⟩,
  ⟨4521382,4748864⟩,
  ⟨4521150,4748642⟩,
  ⟨4520919,4748421⟩,
  ⟨4520687,4748200⟩,
  ⟨4520456,4747978⟩,
  ⟨4520225,4747757⟩,
  ⟨4519994,4747536⟩,
  ⟨4519763,4747316⟩,
  ⟨4519532,4747095⟩,
  ⟨4519301,4746874⟩,
  ⟨4519071,4746654⟩,
  ⟨4518840,4746433⟩,
  ⟨4518610,4746213⟩,
  ⟨4518380,4745993⟩,
  ⟨4518149,4745773⟩,
  ⟨4517919,4745553⟩,
  ⟨4517690,4745333⟩,
  ⟨4517460,4745113⟩,
  ⟨4517230,4744894⟩,
  ⟨4517001,4744674⟩,
  ⟨4516771,4744455⟩,
  ⟨4516542,4744236⟩,
  ⟨4516313,4744017⟩,
  ⟨4516083,4743797⟩,
  ⟨4515854,4743579⟩,
  ⟨4515626,4743360⟩,
  ⟨4515397,4743141⟩,
  ⟨4515168,4742922⟩,
  ⟨4514940,4742704⟩,
  ⟨4514711,4742485⟩
]

theorem screenA537900Block01824_01856 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01824 screenA537900Boundary01856 screenA537900Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1824 screenA537900Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01856_01888 : List CellEndpoint := [
  ⟨4514483,4742267⟩,
  ⟨4514255,4742049⟩,
  ⟨4514027,4741831⟩,
  ⟨4513799,4741613⟩,
  ⟨4513571,4741395⟩,
  ⟨4513343,4741177⟩,
  ⟨4513115,4740960⟩,
  ⟨4512888,4740742⟩,
  ⟨4512660,4740525⟩,
  ⟨4512433,4740307⟩,
  ⟨4512206,4740090⟩,
  ⟨4511979,4739873⟩,
  ⟨4511752,4739656⟩,
  ⟨4511525,4739439⟩,
  ⟨4511298,4739222⟩,
  ⟨4511071,4739006⟩,
  ⟨4510845,4738789⟩,
  ⟨4510618,4738573⟩,
  ⟨4510392,4738356⟩,
  ⟨4510166,4738140⟩,
  ⟨4509940,4737924⟩,
  ⟨4509714,4737708⟩,
  ⟨4509488,4737492⟩,
  ⟨4509262,4737276⟩,
  ⟨4509037,4737060⟩,
  ⟨4508811,4736845⟩,
  ⟨4508586,4736629⟩,
  ⟨4508360,4736414⟩,
  ⟨4508135,4736198⟩,
  ⟨4507910,4735983⟩,
  ⟨4507685,4735768⟩,
  ⟨4507460,4735553⟩
]

theorem screenA537900Block01856_01888 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01856 screenA537900Boundary01888 screenA537900Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1856 screenA537900Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01888_01920 : List CellEndpoint := [
  ⟨4507235,4735338⟩,
  ⟨4507011,4735123⟩,
  ⟨4506786,4734909⟩,
  ⟨4506562,4734694⟩,
  ⟨4506337,4734480⟩,
  ⟨4506113,4734265⟩,
  ⟨4505889,4734051⟩,
  ⟨4505665,4733837⟩,
  ⟨4505441,4733623⟩,
  ⟨4505217,4733409⟩,
  ⟨4504993,4733195⟩,
  ⟨4504770,4732981⟩,
  ⟨4504546,4732768⟩,
  ⟨4504323,4732554⟩,
  ⟨4504100,4732341⟩,
  ⟨4503876,4732127⟩,
  ⟨4503653,4731914⟩,
  ⟨4503430,4731701⟩,
  ⟨4503208,4731488⟩,
  ⟨4502985,4731275⟩,
  ⟨4502762,4731062⟩,
  ⟨4502540,4730850⟩,
  ⟨4502317,4730637⟩,
  ⟨4502095,4730425⟩,
  ⟨4501873,4730212⟩,
  ⟨4501651,4730000⟩,
  ⟨4501429,4729788⟩,
  ⟨4501207,4729576⟩,
  ⟨4500985,4729364⟩,
  ⟨4500763,4729152⟩,
  ⟨4500542,4728940⟩,
  ⟨4500320,4728728⟩
]

theorem screenA537900Block01888_01920 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01888 screenA537900Boundary01920 screenA537900Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1888 screenA537900Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01920_01952 : List CellEndpoint := [
  ⟨4500099,4728517⟩,
  ⟨4499878,4728305⟩,
  ⟨4499657,4728094⟩,
  ⟨4499435,4727882⟩,
  ⟨4499215,4727671⟩,
  ⟨4498994,4727460⟩,
  ⟨4498773,4727249⟩,
  ⟨4498552,4727038⟩,
  ⟨4498332,4726828⟩,
  ⟨4498111,4726617⟩,
  ⟨4497891,4726406⟩,
  ⟨4497671,4726196⟩,
  ⟨4497451,4725985⟩,
  ⟨4497231,4725775⟩,
  ⟨4497011,4725565⟩,
  ⟨4496791,4725355⟩,
  ⟨4496571,4725145⟩,
  ⟨4496352,4724935⟩,
  ⟨4496132,4724725⟩,
  ⟨4495913,4724516⟩,
  ⟨4495694,4724306⟩,
  ⟨4495475,4724097⟩,
  ⟨4495255,4723887⟩,
  ⟨4495036,4723678⟩,
  ⟨4494818,4723469⟩,
  ⟨4494599,4723260⟩,
  ⟨4494380,4723051⟩,
  ⟨4494162,4722842⟩,
  ⟨4493943,4722633⟩,
  ⟨4493725,4722424⟩,
  ⟨4493507,4722216⟩,
  ⟨4493288,4722007⟩
]

theorem screenA537900Block01920_01952 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01920 screenA537900Boundary01952 screenA537900Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1920 screenA537900Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01952_01984 : List CellEndpoint := [
  ⟨4493070,4721799⟩,
  ⟨4492852,4721591⟩,
  ⟨4492635,4721382⟩,
  ⟨4492417,4721174⟩,
  ⟨4492199,4720966⟩,
  ⟨4491982,4720758⟩,
  ⟨4491764,4720551⟩,
  ⟨4491547,4720343⟩,
  ⟨4491330,4720135⟩,
  ⟨4491113,4719928⟩,
  ⟨4490896,4719720⟩,
  ⟨4490679,4719513⟩,
  ⟨4490462,4719306⟩,
  ⟨4490245,4719099⟩,
  ⟨4490028,4718892⟩,
  ⟨4489812,4718685⟩,
  ⟨4489595,4718478⟩,
  ⟨4489379,4718271⟩,
  ⟨4489163,4718064⟩,
  ⟨4488947,4717858⟩,
  ⟨4488731,4717652⟩,
  ⟨4488515,4717445⟩,
  ⟨4488299,4717239⟩,
  ⟨4488083,4717033⟩,
  ⟨4487868,4716827⟩,
  ⟨4487652,4716621⟩,
  ⟨4487437,4716415⟩,
  ⟨4487221,4716209⟩,
  ⟨4487006,4716003⟩,
  ⟨4486791,4715798⟩,
  ⟨4486576,4715592⟩,
  ⟨4486361,4715387⟩
]

theorem screenA537900Block01952_01984 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01952 screenA537900Boundary01984 screenA537900Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1952 screenA537900Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01984_02016 : List CellEndpoint := [
  ⟨4486146,4715182⟩,
  ⟨4485931,4714976⟩,
  ⟨4485717,4714771⟩,
  ⟨4485502,4714566⟩,
  ⟨4485288,4714361⟩,
  ⟨4485073,4714157⟩,
  ⟨4484859,4713952⟩,
  ⟨4484645,4713747⟩,
  ⟨4484431,4713543⟩,
  ⟨4484217,4713338⟩,
  ⟨4484003,4713134⟩,
  ⟨4483789,4712930⟩,
  ⟨4483576,4712726⟩,
  ⟨4483362,4712521⟩,
  ⟨4483149,4712317⟩,
  ⟨4482935,4712114⟩,
  ⟨4482722,4711910⟩,
  ⟨4482509,4711706⟩,
  ⟨4482296,4711503⟩,
  ⟨4482083,4711299⟩,
  ⟨4481870,4711096⟩,
  ⟨4481657,4710892⟩,
  ⟨4481445,4710689⟩,
  ⟨4481232,4710486⟩,
  ⟨4481020,4710283⟩,
  ⟨4480807,4710080⟩,
  ⟨4480595,4709877⟩,
  ⟨4480383,4709674⟩,
  ⟨4480171,4709472⟩,
  ⟨4479959,4709269⟩,
  ⟨4479747,4709067⟩,
  ⟨4479535,4708864⟩
]

theorem screenA537900Block01984_02016 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01984 screenA537900Boundary02016 screenA537900Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 1984 screenA537900Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows02016_02048 : List CellEndpoint := [
  ⟨4479323,4708662⟩,
  ⟨4479111,4708460⟩,
  ⟨4478900,4708258⟩,
  ⟨4478689,4708056⟩,
  ⟨4478477,4707854⟩,
  ⟨4478266,4707652⟩,
  ⟨4478055,4707450⟩,
  ⟨4477844,4707248⟩,
  ⟨4477633,4707047⟩,
  ⟨4477422,4706845⟩,
  ⟨4477211,4706644⟩,
  ⟨4477000,4706443⟩,
  ⟨4476790,4706242⟩,
  ⟨4476579,4706041⟩,
  ⟨4476369,4705839⟩,
  ⟨4476159,4705639⟩,
  ⟨4475949,4705438⟩,
  ⟨4475738,4705237⟩,
  ⟨4475528,4705036⟩,
  ⟨4475319,4704836⟩,
  ⟨4475109,4704635⟩,
  ⟨4474899,4704435⟩,
  ⟨4474689,4704235⟩,
  ⟨4474480,4704034⟩,
  ⟨4474270,4703834⟩,
  ⟨4474061,4703634⟩,
  ⟨4473852,4703434⟩,
  ⟨4473643,4703235⟩,
  ⟨4473433,4703035⟩,
  ⟨4473224,4702835⟩,
  ⟨4473016,4702636⟩,
  ⟨4472807,4702436⟩
]

theorem screenA537900Block02016_02048 : GridCertificateBlock screenA537900Parameters screenA537900Boundary02016 screenA537900Boundary02048 screenA537900Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 440000 200 184 2200000 2016 screenA537900Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA537900Rows01536_01600 : List CellEndpoint := screenA537900Rows01536_01568++screenA537900Rows01568_01600
theorem screenA537900Block01536_01600 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01536 screenA537900Boundary01600 screenA537900Rows01536_01600 :=
  screenA537900Block01536_01568.append screenA537900Block01568_01600

def screenA537900Rows01600_01664 : List CellEndpoint := screenA537900Rows01600_01632++screenA537900Rows01632_01664
theorem screenA537900Block01600_01664 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01600 screenA537900Boundary01664 screenA537900Rows01600_01664 :=
  screenA537900Block01600_01632.append screenA537900Block01632_01664

def screenA537900Rows01536_01664 : List CellEndpoint := screenA537900Rows01536_01600++screenA537900Rows01600_01664
theorem screenA537900Block01536_01664 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01536 screenA537900Boundary01664 screenA537900Rows01536_01664 :=
  screenA537900Block01536_01600.append screenA537900Block01600_01664

def screenA537900Rows01664_01728 : List CellEndpoint := screenA537900Rows01664_01696++screenA537900Rows01696_01728
theorem screenA537900Block01664_01728 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01664 screenA537900Boundary01728 screenA537900Rows01664_01728 :=
  screenA537900Block01664_01696.append screenA537900Block01696_01728

def screenA537900Rows01728_01792 : List CellEndpoint := screenA537900Rows01728_01760++screenA537900Rows01760_01792
theorem screenA537900Block01728_01792 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01728 screenA537900Boundary01792 screenA537900Rows01728_01792 :=
  screenA537900Block01728_01760.append screenA537900Block01760_01792

def screenA537900Rows01664_01792 : List CellEndpoint := screenA537900Rows01664_01728++screenA537900Rows01728_01792
theorem screenA537900Block01664_01792 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01664 screenA537900Boundary01792 screenA537900Rows01664_01792 :=
  screenA537900Block01664_01728.append screenA537900Block01728_01792

def screenA537900Rows01536_01792 : List CellEndpoint := screenA537900Rows01536_01664++screenA537900Rows01664_01792
theorem screenA537900Block01536_01792 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01536 screenA537900Boundary01792 screenA537900Rows01536_01792 :=
  screenA537900Block01536_01664.append screenA537900Block01664_01792

def screenA537900Rows01792_01856 : List CellEndpoint := screenA537900Rows01792_01824++screenA537900Rows01824_01856
theorem screenA537900Block01792_01856 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01792 screenA537900Boundary01856 screenA537900Rows01792_01856 :=
  screenA537900Block01792_01824.append screenA537900Block01824_01856

def screenA537900Rows01856_01920 : List CellEndpoint := screenA537900Rows01856_01888++screenA537900Rows01888_01920
theorem screenA537900Block01856_01920 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01856 screenA537900Boundary01920 screenA537900Rows01856_01920 :=
  screenA537900Block01856_01888.append screenA537900Block01888_01920

def screenA537900Rows01792_01920 : List CellEndpoint := screenA537900Rows01792_01856++screenA537900Rows01856_01920
theorem screenA537900Block01792_01920 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01792 screenA537900Boundary01920 screenA537900Rows01792_01920 :=
  screenA537900Block01792_01856.append screenA537900Block01856_01920

def screenA537900Rows01920_01984 : List CellEndpoint := screenA537900Rows01920_01952++screenA537900Rows01952_01984
theorem screenA537900Block01920_01984 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01920 screenA537900Boundary01984 screenA537900Rows01920_01984 :=
  screenA537900Block01920_01952.append screenA537900Block01952_01984

def screenA537900Rows01984_02048 : List CellEndpoint := screenA537900Rows01984_02016++screenA537900Rows02016_02048
theorem screenA537900Block01984_02048 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01984 screenA537900Boundary02048 screenA537900Rows01984_02048 :=
  screenA537900Block01984_02016.append screenA537900Block02016_02048

def screenA537900Rows01920_02048 : List CellEndpoint := screenA537900Rows01920_01984++screenA537900Rows01984_02048
theorem screenA537900Block01920_02048 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01920 screenA537900Boundary02048 screenA537900Rows01920_02048 :=
  screenA537900Block01920_01984.append screenA537900Block01984_02048

def screenA537900Rows01792_02048 : List CellEndpoint := screenA537900Rows01792_01920++screenA537900Rows01920_02048
theorem screenA537900Block01792_02048 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01792 screenA537900Boundary02048 screenA537900Rows01792_02048 :=
  screenA537900Block01792_01920.append screenA537900Block01920_02048

def screenA537900Rows01536_02048 : List CellEndpoint := screenA537900Rows01536_01792++screenA537900Rows01792_02048
theorem screenA537900Block01536_02048 : GridCertificateBlock screenA537900Parameters screenA537900Boundary01536 screenA537900Boundary02048 screenA537900Rows01536_02048 :=
  screenA537900Block01536_01792.append screenA537900Block01792_02048

end V8.RealModel.ScreenGrid
