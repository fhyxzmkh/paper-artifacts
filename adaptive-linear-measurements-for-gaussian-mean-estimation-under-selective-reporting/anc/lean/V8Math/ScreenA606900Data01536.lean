import V8Math.ScreenA606900Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA606900Rows01536_01568 : List CellEndpoint := [
  ⟨4619349,4842608⟩,
  ⟨4619079,4842350⟩,
  ⟨4618810,4842092⟩,
  ⟨4618540,4841833⟩,
  ⟨4618271,4841575⟩,
  ⟨4618001,4841317⟩,
  ⟨4617732,4841059⟩,
  ⟨4617463,4840802⟩,
  ⟨4617194,4840544⟩,
  ⟨4616926,4840287⟩,
  ⟨4616657,4840030⟩,
  ⟨4616389,4839773⟩,
  ⟨4616121,4839516⟩,
  ⟨4615853,4839259⟩,
  ⟨4615585,4839003⟩,
  ⟨4615317,4838746⟩,
  ⟨4615050,4838490⟩,
  ⟨4614782,4838234⟩,
  ⟨4614515,4837978⟩,
  ⟨4614248,4837722⟩,
  ⟨4613981,4837467⟩,
  ⟨4613714,4837211⟩,
  ⟨4613448,4836956⟩,
  ⟨4613181,4836701⟩,
  ⟨4612915,4836446⟩,
  ⟨4612649,4836191⟩,
  ⟨4612383,4835936⟩,
  ⟨4612117,4835681⟩,
  ⟨4611851,4835427⟩,
  ⟨4611586,4835173⟩,
  ⟨4611321,4834918⟩,
  ⟨4611055,4834665⟩
]

theorem screenA606900Block01536_01568 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01536 screenA606900Boundary01568 screenA606900Rows01536_01568 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1536 screenA606900Rows01536_01568 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01568_01600 : List CellEndpoint := [
  ⟨4610790,4834411⟩,
  ⟨4610525,4834157⟩,
  ⟨4610261,4833903⟩,
  ⟨4609996,4833650⟩,
  ⟨4609732,4833397⟩,
  ⟨4609467,4833144⟩,
  ⟨4609203,4832891⟩,
  ⟨4608939,4832638⟩,
  ⟨4608676,4832385⟩,
  ⟨4608412,4832133⟩,
  ⟨4608148,4831881⟩,
  ⟨4607885,4831628⟩,
  ⟨4607622,4831376⟩,
  ⟨4607359,4831124⟩,
  ⟨4607096,4830873⟩,
  ⟨4606833,4830621⟩,
  ⟨4606571,4830370⟩,
  ⟨4606308,4830118⟩,
  ⟨4606046,4829867⟩,
  ⟨4605784,4829616⟩,
  ⟨4605522,4829365⟩,
  ⟨4605260,4829114⟩,
  ⟨4604998,4828864⟩,
  ⟨4604737,4828613⟩,
  ⟨4604475,4828363⟩,
  ⟨4604214,4828113⟩,
  ⟨4603953,4827863⟩,
  ⟨4603692,4827613⟩,
  ⟨4603431,4827363⟩,
  ⟨4603171,4827114⟩,
  ⟨4602910,4826864⟩,
  ⟨4602650,4826615⟩
]

theorem screenA606900Block01568_01600 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01568 screenA606900Boundary01600 screenA606900Rows01568_01600 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1568 screenA606900Rows01568_01600 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01600_01632 : List CellEndpoint := [
  ⟨4602390,4826366⟩,
  ⟨4602130,4826117⟩,
  ⟨4601870,4825868⟩,
  ⟨4601610,4825619⟩,
  ⟨4601351,4825371⟩,
  ⟨4601091,4825122⟩,
  ⟨4600832,4824874⟩,
  ⟨4600573,4824626⟩,
  ⟨4600314,4824378⟩,
  ⟨4600055,4824130⟩,
  ⟨4599796,4823882⟩,
  ⟨4599538,4823635⟩,
  ⟨4599279,4823387⟩,
  ⟨4599021,4823140⟩,
  ⟨4598763,4822893⟩,
  ⟨4598505,4822646⟩,
  ⟨4598247,4822399⟩,
  ⟨4597989,4822152⟩,
  ⟨4597732,4821906⟩,
  ⟨4597475,4821659⟩,
  ⟨4597217,4821413⟩,
  ⟨4596960,4821167⟩,
  ⟨4596703,4820921⟩,
  ⟨4596447,4820675⟩,
  ⟨4596190,4820429⟩,
  ⟨4595933,4820184⟩,
  ⟨4595677,4819938⟩,
  ⟨4595421,4819693⟩,
  ⟨4595165,4819448⟩,
  ⟨4594909,4819203⟩,
  ⟨4594653,4818958⟩,
  ⟨4594397,4818713⟩
]

theorem screenA606900Block01600_01632 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01600 screenA606900Boundary01632 screenA606900Rows01600_01632 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1600 screenA606900Rows01600_01632 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01632_01664 : List CellEndpoint := [
  ⟨4594142,4818468⟩,
  ⟨4593887,4818224⟩,
  ⟨4593631,4817980⟩,
  ⟨4593376,4817735⟩,
  ⟨4593121,4817491⟩,
  ⟨4592867,4817247⟩,
  ⟨4592612,4817004⟩,
  ⟨4592357,4816760⟩,
  ⟨4592103,4816516⟩,
  ⟨4591849,4816273⟩,
  ⟨4591595,4816030⟩,
  ⟨4591341,4815787⟩,
  ⟨4591087,4815544⟩,
  ⟨4590833,4815301⟩,
  ⟨4590580,4815058⟩,
  ⟨4590326,4814816⟩,
  ⟨4590073,4814573⟩,
  ⟨4589820,4814331⟩,
  ⟨4589567,4814089⟩,
  ⟨4589314,4813847⟩,
  ⟨4589062,4813605⟩,
  ⟨4588809,4813363⟩,
  ⟨4588557,4813121⟩,
  ⟨4588305,4812880⟩,
  ⟨4588052,4812639⟩,
  ⟨4587801,4812397⟩,
  ⟨4587549,4812156⟩,
  ⟨4587297,4811915⟩,
  ⟨4587045,4811675⟩,
  ⟨4586794,4811434⟩,
  ⟨4586543,4811193⟩,
  ⟨4586292,4810953⟩
]

theorem screenA606900Block01632_01664 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01632 screenA606900Boundary01664 screenA606900Rows01632_01664 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1632 screenA606900Rows01632_01664 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01664_01696 : List CellEndpoint := [
  ⟨4586041,4810713⟩,
  ⟨4585790,4810472⟩,
  ⟨4585539,4810232⟩,
  ⟨4585289,4809993⟩,
  ⟨4585038,4809753⟩,
  ⟨4584788,4809513⟩,
  ⟨4584538,4809274⟩,
  ⟨4584288,4809034⟩,
  ⟨4584038,4808795⟩,
  ⟨4583788,4808556⟩,
  ⟨4583538,4808317⟩,
  ⟨4583289,4808078⟩,
  ⟨4583039,4807840⟩,
  ⟨4582790,4807601⟩,
  ⟨4582541,4807363⟩,
  ⟨4582292,4807124⟩,
  ⟨4582043,4806886⟩,
  ⟨4581795,4806648⟩,
  ⟨4581546,4806410⟩,
  ⟨4581298,4806172⟩,
  ⟨4581050,4805935⟩,
  ⟨4580801,4805697⟩,
  ⟨4580553,4805460⟩,
  ⟨4580306,4805223⟩,
  ⟨4580058,4804986⟩,
  ⟨4579810,4804749⟩,
  ⟨4579563,4804512⟩,
  ⟨4579315,4804275⟩,
  ⟨4579068,4804038⟩,
  ⟨4578821,4803802⟩,
  ⟨4578574,4803566⟩,
  ⟨4578328,4803329⟩
]

theorem screenA606900Block01664_01696 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01664 screenA606900Boundary01696 screenA606900Rows01664_01696 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1664 screenA606900Rows01664_01696 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01696_01728 : List CellEndpoint := [
  ⟨4578081,4803093⟩,
  ⟨4577834,4802857⟩,
  ⟨4577588,4802621⟩,
  ⟨4577342,4802386⟩,
  ⟨4577096,4802150⟩,
  ⟨4576850,4801915⟩,
  ⟨4576604,4801679⟩,
  ⟨4576358,4801444⟩,
  ⟨4576112,4801209⟩,
  ⟨4575867,4800974⟩,
  ⟨4575622,4800739⟩,
  ⟨4575376,4800505⟩,
  ⟨4575131,4800270⟩,
  ⟨4574886,4800036⟩,
  ⟨4574642,4799801⟩,
  ⟨4574397,4799567⟩,
  ⟨4574152,4799333⟩,
  ⟨4573908,4799099⟩,
  ⟨4573664,4798865⟩,
  ⟨4573420,4798632⟩,
  ⟨4573175,4798398⟩,
  ⟨4572932,4798165⟩,
  ⟨4572688,4797931⟩,
  ⟨4572444,4797698⟩,
  ⟨4572201,4797465⟩,
  ⟨4571957,4797232⟩,
  ⟨4571714,4797000⟩,
  ⟨4571471,4796767⟩,
  ⟨4571228,4796534⟩,
  ⟨4570985,4796302⟩,
  ⟨4570742,4796070⟩,
  ⟨4570500,4795837⟩
]

theorem screenA606900Block01696_01728 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01696 screenA606900Boundary01728 screenA606900Rows01696_01728 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1696 screenA606900Rows01696_01728 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01728_01760 : List CellEndpoint := [
  ⟨4570257,4795605⟩,
  ⟨4570015,4795373⟩,
  ⟨4569773,4795142⟩,
  ⟨4569531,4794910⟩,
  ⟨4569289,4794678⟩,
  ⟨4569047,4794447⟩,
  ⟨4568805,4794216⟩,
  ⟨4568564,4793984⟩,
  ⟨4568322,4793753⟩,
  ⟨4568081,4793522⟩,
  ⟨4567840,4793292⟩,
  ⟨4567599,4793061⟩,
  ⟨4567358,4792830⟩,
  ⟨4567117,4792600⟩,
  ⟨4566876,4792370⟩,
  ⟨4566636,4792139⟩,
  ⟨4566395,4791909⟩,
  ⟨4566155,4791679⟩,
  ⟨4565915,4791449⟩,
  ⟨4565675,4791220⟩,
  ⟨4565435,4790990⟩,
  ⟨4565195,4790761⟩,
  ⟨4564955,4790531⟩,
  ⟨4564716,4790302⟩,
  ⟨4564476,4790073⟩,
  ⟨4564237,4789844⟩,
  ⟨4563998,4789615⟩,
  ⟨4563759,4789386⟩,
  ⟨4563520,4789158⟩,
  ⟨4563281,4788929⟩,
  ⟨4563042,4788701⟩,
  ⟨4562804,4788472⟩
]

theorem screenA606900Block01728_01760 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01728 screenA606900Boundary01760 screenA606900Rows01728_01760 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1728 screenA606900Rows01728_01760 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01760_01792 : List CellEndpoint := [
  ⟨4562565,4788244⟩,
  ⟨4562327,4788016⟩,
  ⟨4562089,4787788⟩,
  ⟨4561851,4787561⟩,
  ⟨4561613,4787333⟩,
  ⟨4561375,4787105⟩,
  ⟨4561137,4786878⟩,
  ⟨4560900,4786651⟩,
  ⟨4560662,4786423⟩,
  ⟨4560425,4786196⟩,
  ⟨4560188,4785969⟩,
  ⟨4559951,4785742⟩,
  ⟨4559714,4785516⟩,
  ⟨4559477,4785289⟩,
  ⟨4559240,4785063⟩,
  ⟨4559004,4784836⟩,
  ⟨4558767,4784610⟩,
  ⟨4558531,4784384⟩,
  ⟨4558294,4784158⟩,
  ⟨4558058,4783932⟩,
  ⟨4557822,4783706⟩,
  ⟨4557587,4783480⟩,
  ⟨4557351,4783255⟩,
  ⟨4557115,4783029⟩,
  ⟨4556880,4782804⟩,
  ⟨4556644,4782579⟩,
  ⟨4556409,4782354⟩,
  ⟨4556174,4782129⟩,
  ⟨4555939,4781904⟩,
  ⟨4555704,4781679⟩,
  ⟨4555469,4781455⟩,
  ⟨4555235,4781230⟩
]

theorem screenA606900Block01760_01792 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01760 screenA606900Boundary01792 screenA606900Rows01760_01792 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1760 screenA606900Rows01760_01792 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01792_01824 : List CellEndpoint := [
  ⟨4555000,4781006⟩,
  ⟨4554766,4780781⟩,
  ⟨4554531,4780557⟩,
  ⟨4554297,4780333⟩,
  ⟨4554063,4780109⟩,
  ⟨4553829,4779885⟩,
  ⟨4553595,4779662⟩,
  ⟨4553362,4779438⟩,
  ⟨4553128,4779215⟩,
  ⟨4552895,4778991⟩,
  ⟨4552661,4778768⟩,
  ⟨4552428,4778545⟩,
  ⟨4552195,4778322⟩,
  ⟨4551962,4778099⟩,
  ⟨4551729,4777876⟩,
  ⟨4551496,4777653⟩,
  ⟨4551264,4777431⟩,
  ⟨4551031,4777208⟩,
  ⟨4550799,4776986⟩,
  ⟨4550566,4776764⟩,
  ⟨4550334,4776542⟩,
  ⟨4550102,4776320⟩,
  ⟨4549870,4776098⟩,
  ⟨4549638,4775876⟩,
  ⟨4549407,4775654⟩,
  ⟨4549175,4775433⟩,
  ⟨4548944,4775212⟩,
  ⟨4548712,4774990⟩,
  ⟨4548481,4774769⟩,
  ⟨4548250,4774548⟩,
  ⟨4548019,4774327⟩,
  ⟨4547788,4774106⟩
]

theorem screenA606900Block01792_01824 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01792 screenA606900Boundary01824 screenA606900Rows01792_01824 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1792 screenA606900Rows01792_01824 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01824_01856 : List CellEndpoint := [
  ⟨4547557,4773885⟩,
  ⟨4547327,4773665⟩,
  ⟨4547096,4773444⟩,
  ⟨4546866,4773224⟩,
  ⟨4546635,4773003⟩,
  ⟨4546405,4772783⟩,
  ⟨4546175,4772563⟩,
  ⟨4545945,4772343⟩,
  ⟨4545715,4772123⟩,
  ⟨4545486,4771903⟩,
  ⟨4545256,4771684⟩,
  ⟨4545027,4771464⟩,
  ⟨4544797,4771245⟩,
  ⟨4544568,4771025⟩,
  ⟨4544339,4770806⟩,
  ⟨4544110,4770587⟩,
  ⟨4543881,4770368⟩,
  ⟨4543652,4770149⟩,
  ⟨4543423,4769930⟩,
  ⟨4543195,4769712⟩,
  ⟨4542966,4769493⟩,
  ⟨4542738,4769275⟩,
  ⟨4542510,4769056⟩,
  ⟨4542281,4768838⟩,
  ⟨4542053,4768620⟩,
  ⟨4541825,4768402⟩,
  ⟨4541598,4768184⟩,
  ⟨4541370,4767966⟩,
  ⟨4541142,4767749⟩,
  ⟨4540915,4767531⟩,
  ⟨4540688,4767314⟩,
  ⟨4540460,4767096⟩
]

theorem screenA606900Block01824_01856 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01824 screenA606900Boundary01856 screenA606900Rows01824_01856 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1824 screenA606900Rows01824_01856 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01856_01888 : List CellEndpoint := [
  ⟨4540233,4766879⟩,
  ⟨4540006,4766662⟩,
  ⟨4539779,4766445⟩,
  ⟨4539552,4766228⟩,
  ⟨4539326,4766011⟩,
  ⟨4539099,4765794⟩,
  ⟨4538873,4765578⟩,
  ⟨4538646,4765361⟩,
  ⟨4538420,4765145⟩,
  ⟨4538194,4764929⟩,
  ⟨4537968,4764712⟩,
  ⟨4537742,4764496⟩,
  ⟨4537516,4764280⟩,
  ⟨4537291,4764065⟩,
  ⟨4537065,4763849⟩,
  ⟨4536840,4763633⟩,
  ⟨4536614,4763418⟩,
  ⟨4536389,4763202⟩,
  ⟨4536164,4762987⟩,
  ⟨4535939,4762772⟩,
  ⟨4535714,4762557⟩,
  ⟨4535489,4762342⟩,
  ⟨4535264,4762127⟩,
  ⟨4535040,4761912⟩,
  ⟨4534815,4761697⟩,
  ⟨4534591,4761483⟩,
  ⟨4534367,4761268⟩,
  ⟨4534143,4761054⟩,
  ⟨4533919,4760839⟩,
  ⟨4533695,4760625⟩,
  ⟨4533471,4760411⟩,
  ⟨4533247,4760197⟩
]

theorem screenA606900Block01856_01888 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01856 screenA606900Boundary01888 screenA606900Rows01856_01888 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1856 screenA606900Rows01856_01888 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01888_01920 : List CellEndpoint := [
  ⟨4533023,4759983⟩,
  ⟨4532800,4759770⟩,
  ⟨4532577,4759556⟩,
  ⟨4532353,4759342⟩,
  ⟨4532130,4759129⟩,
  ⟨4531907,4758916⟩,
  ⟨4531684,4758702⟩,
  ⟨4531461,4758489⟩,
  ⟨4531239,4758276⟩,
  ⟨4531016,4758063⟩,
  ⟨4530793,4757851⟩,
  ⟨4530571,4757638⟩,
  ⟨4530349,4757425⟩,
  ⟨4530126,4757213⟩,
  ⟨4529904,4757000⟩,
  ⟨4529682,4756788⟩,
  ⟨4529460,4756576⟩,
  ⟨4529239,4756364⟩,
  ⟨4529017,4756152⟩,
  ⟨4528795,4755940⟩,
  ⟨4528574,4755728⟩,
  ⟨4528353,4755516⟩,
  ⟨4528131,4755305⟩,
  ⟨4527910,4755093⟩,
  ⟨4527689,4754882⟩,
  ⟨4527468,4754671⟩,
  ⟨4527247,4754459⟩,
  ⟨4527027,4754248⟩,
  ⟨4526806,4754037⟩,
  ⟨4526586,4753826⟩,
  ⟨4526365,4753616⟩,
  ⟨4526145,4753405⟩
]

theorem screenA606900Block01888_01920 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01888 screenA606900Boundary01920 screenA606900Rows01888_01920 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1888 screenA606900Rows01888_01920 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01920_01952 : List CellEndpoint := [
  ⟨4525925,4753194⟩,
  ⟨4525705,4752984⟩,
  ⟨4525485,4752774⟩,
  ⟨4525265,4752563⟩,
  ⟨4525045,4752353⟩,
  ⟨4524825,4752143⟩,
  ⟨4524606,4751933⟩,
  ⟨4524386,4751723⟩,
  ⟨4524167,4751514⟩,
  ⟨4523948,4751304⟩,
  ⟨4523728,4751094⟩,
  ⟨4523509,4750885⟩,
  ⟨4523290,4750676⟩,
  ⟨4523072,4750466⟩,
  ⟨4522853,4750257⟩,
  ⟨4522634,4750048⟩,
  ⟨4522416,4749839⟩,
  ⟨4522197,4749630⟩,
  ⟨4521979,4749421⟩,
  ⟨4521761,4749213⟩,
  ⟨4521542,4749004⟩,
  ⟨4521324,4748796⟩,
  ⟨4521107,4748587⟩,
  ⟨4520889,4748379⟩,
  ⟨4520671,4748171⟩,
  ⟨4520453,4747963⟩,
  ⟨4520236,4747755⟩,
  ⟨4520019,4747547⟩,
  ⟨4519801,4747339⟩,
  ⟨4519584,4747132⟩,
  ⟨4519367,4746924⟩,
  ⟨4519150,4746716⟩
]

theorem screenA606900Block01920_01952 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01920 screenA606900Boundary01952 screenA606900Rows01920_01952 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1920 screenA606900Rows01920_01952 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01952_01984 : List CellEndpoint := [
  ⟨4518933,4746509⟩,
  ⟨4518716,4746302⟩,
  ⟨4518500,4746095⟩,
  ⟨4518283,4745888⟩,
  ⟨4518066,4745681⟩,
  ⟨4517850,4745474⟩,
  ⟨4517634,4745267⟩,
  ⟨4517418,4745060⟩,
  ⟨4517201,4744853⟩,
  ⟨4516985,4744647⟩,
  ⟨4516770,4744441⟩,
  ⟨4516554,4744234⟩,
  ⟨4516338,4744028⟩,
  ⟨4516123,4743822⟩,
  ⟨4515907,4743616⟩,
  ⟨4515692,4743410⟩,
  ⟨4515476,4743204⟩,
  ⟨4515261,4742998⟩,
  ⟨4515046,4742793⟩,
  ⟨4514831,4742587⟩,
  ⟨4514616,4742382⟩,
  ⟨4514401,4742176⟩,
  ⟨4514187,4741971⟩,
  ⟨4513972,4741766⟩,
  ⟨4513758,4741561⟩,
  ⟨4513543,4741356⟩,
  ⟨4513329,4741151⟩,
  ⟨4513115,4740946⟩,
  ⟨4512901,4740742⟩,
  ⟨4512687,4740537⟩,
  ⟨4512473,4740333⟩,
  ⟨4512259,4740128⟩
]

theorem screenA606900Block01952_01984 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01952 screenA606900Boundary01984 screenA606900Rows01952_01984 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1952 screenA606900Rows01952_01984 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01984_02016 : List CellEndpoint := [
  ⟨4512045,4739924⟩,
  ⟨4511832,4739720⟩,
  ⟨4511618,4739516⟩,
  ⟨4511405,4739312⟩,
  ⟨4511191,4739108⟩,
  ⟨4510978,4738904⟩,
  ⟨4510765,4738700⟩,
  ⟨4510552,4738496⟩,
  ⟨4510339,4738293⟩,
  ⟨4510126,4738089⟩,
  ⟨4509914,4737886⟩,
  ⟨4509701,4737683⟩,
  ⟨4509489,4737480⟩,
  ⟨4509276,4737277⟩,
  ⟨4509064,4737074⟩,
  ⟨4508852,4736871⟩,
  ⟨4508639,4736668⟩,
  ⟨4508427,4736465⟩,
  ⟨4508215,4736263⟩,
  ⟨4508004,4736060⟩,
  ⟨4507792,4735858⟩,
  ⟨4507580,4735655⟩,
  ⟨4507369,4735453⟩,
  ⟨4507157,4735251⟩,
  ⟨4506946,4735049⟩,
  ⟨4506735,4734847⟩,
  ⟨4506523,4734645⟩,
  ⟨4506312,4734443⟩,
  ⟨4506101,4734242⟩,
  ⟨4505890,4734040⟩,
  ⟨4505680,4733838⟩,
  ⟨4505469,4733637⟩
]

theorem screenA606900Block01984_02016 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01984 screenA606900Boundary02016 screenA606900Rows01984_02016 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 1984 screenA606900Rows01984_02016 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows02016_02048 : List CellEndpoint := [
  ⟨4505258,4733436⟩,
  ⟨4505048,4733234⟩,
  ⟨4504837,4733033⟩,
  ⟨4504627,4732832⟩,
  ⟨4504417,4732631⟩,
  ⟨4504207,4732431⟩,
  ⟨4503997,4732230⟩,
  ⟨4503787,4732029⟩,
  ⟨4503577,4731828⟩,
  ⟨4503367,4731628⟩,
  ⟨4503158,4731428⟩,
  ⟨4502948,4731227⟩,
  ⟨4502738,4731027⟩,
  ⟨4502529,4730827⟩,
  ⟨4502320,4730627⟩,
  ⟨4502111,4730427⟩,
  ⟨4501902,4730227⟩,
  ⟨4501693,4730027⟩,
  ⟨4501484,4729828⟩,
  ⟨4501275,4729628⟩,
  ⟨4501066,4729429⟩,
  ⟨4500858,4729229⟩,
  ⟨4500649,4729030⟩,
  ⟨4500441,4728831⟩,
  ⟨4500232,4728632⟩,
  ⟨4500024,4728432⟩,
  ⟨4499816,4728234⟩,
  ⟨4499608,4728035⟩,
  ⟨4499400,4727836⟩,
  ⟨4499192,4727637⟩,
  ⟨4498984,4727439⟩,
  ⟨4498777,4727240⟩
]

theorem screenA606900Block02016_02048 : GridCertificateBlock screenA606900Parameters screenA606900Boundary02016 screenA606900Boundary02048 screenA606900Rows02016_02048 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 497000 200 184 2200000 2016 screenA606900Rows02016_02048 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA606900Rows01536_01600 : List CellEndpoint := screenA606900Rows01536_01568++screenA606900Rows01568_01600
theorem screenA606900Block01536_01600 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01536 screenA606900Boundary01600 screenA606900Rows01536_01600 :=
  screenA606900Block01536_01568.append screenA606900Block01568_01600

def screenA606900Rows01600_01664 : List CellEndpoint := screenA606900Rows01600_01632++screenA606900Rows01632_01664
theorem screenA606900Block01600_01664 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01600 screenA606900Boundary01664 screenA606900Rows01600_01664 :=
  screenA606900Block01600_01632.append screenA606900Block01632_01664

def screenA606900Rows01536_01664 : List CellEndpoint := screenA606900Rows01536_01600++screenA606900Rows01600_01664
theorem screenA606900Block01536_01664 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01536 screenA606900Boundary01664 screenA606900Rows01536_01664 :=
  screenA606900Block01536_01600.append screenA606900Block01600_01664

def screenA606900Rows01664_01728 : List CellEndpoint := screenA606900Rows01664_01696++screenA606900Rows01696_01728
theorem screenA606900Block01664_01728 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01664 screenA606900Boundary01728 screenA606900Rows01664_01728 :=
  screenA606900Block01664_01696.append screenA606900Block01696_01728

def screenA606900Rows01728_01792 : List CellEndpoint := screenA606900Rows01728_01760++screenA606900Rows01760_01792
theorem screenA606900Block01728_01792 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01728 screenA606900Boundary01792 screenA606900Rows01728_01792 :=
  screenA606900Block01728_01760.append screenA606900Block01760_01792

def screenA606900Rows01664_01792 : List CellEndpoint := screenA606900Rows01664_01728++screenA606900Rows01728_01792
theorem screenA606900Block01664_01792 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01664 screenA606900Boundary01792 screenA606900Rows01664_01792 :=
  screenA606900Block01664_01728.append screenA606900Block01728_01792

def screenA606900Rows01536_01792 : List CellEndpoint := screenA606900Rows01536_01664++screenA606900Rows01664_01792
theorem screenA606900Block01536_01792 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01536 screenA606900Boundary01792 screenA606900Rows01536_01792 :=
  screenA606900Block01536_01664.append screenA606900Block01664_01792

def screenA606900Rows01792_01856 : List CellEndpoint := screenA606900Rows01792_01824++screenA606900Rows01824_01856
theorem screenA606900Block01792_01856 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01792 screenA606900Boundary01856 screenA606900Rows01792_01856 :=
  screenA606900Block01792_01824.append screenA606900Block01824_01856

def screenA606900Rows01856_01920 : List CellEndpoint := screenA606900Rows01856_01888++screenA606900Rows01888_01920
theorem screenA606900Block01856_01920 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01856 screenA606900Boundary01920 screenA606900Rows01856_01920 :=
  screenA606900Block01856_01888.append screenA606900Block01888_01920

def screenA606900Rows01792_01920 : List CellEndpoint := screenA606900Rows01792_01856++screenA606900Rows01856_01920
theorem screenA606900Block01792_01920 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01792 screenA606900Boundary01920 screenA606900Rows01792_01920 :=
  screenA606900Block01792_01856.append screenA606900Block01856_01920

def screenA606900Rows01920_01984 : List CellEndpoint := screenA606900Rows01920_01952++screenA606900Rows01952_01984
theorem screenA606900Block01920_01984 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01920 screenA606900Boundary01984 screenA606900Rows01920_01984 :=
  screenA606900Block01920_01952.append screenA606900Block01952_01984

def screenA606900Rows01984_02048 : List CellEndpoint := screenA606900Rows01984_02016++screenA606900Rows02016_02048
theorem screenA606900Block01984_02048 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01984 screenA606900Boundary02048 screenA606900Rows01984_02048 :=
  screenA606900Block01984_02016.append screenA606900Block02016_02048

def screenA606900Rows01920_02048 : List CellEndpoint := screenA606900Rows01920_01984++screenA606900Rows01984_02048
theorem screenA606900Block01920_02048 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01920 screenA606900Boundary02048 screenA606900Rows01920_02048 :=
  screenA606900Block01920_01984.append screenA606900Block01984_02048

def screenA606900Rows01792_02048 : List CellEndpoint := screenA606900Rows01792_01920++screenA606900Rows01920_02048
theorem screenA606900Block01792_02048 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01792 screenA606900Boundary02048 screenA606900Rows01792_02048 :=
  screenA606900Block01792_01920.append screenA606900Block01920_02048

def screenA606900Rows01536_02048 : List CellEndpoint := screenA606900Rows01536_01792++screenA606900Rows01792_02048
theorem screenA606900Block01536_02048 : GridCertificateBlock screenA606900Parameters screenA606900Boundary01536 screenA606900Boundary02048 screenA606900Rows01536_02048 :=
  screenA606900Block01536_01792.append screenA606900Block01792_02048

end V8.RealModel.ScreenGrid
