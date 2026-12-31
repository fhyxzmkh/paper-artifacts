import V8Math.ScreenA482200Parameters
import V8Math.ScreenGridScanMoments
import V8Math.ScreenGridScanQuantiles
import V8Math.ScreenGridGroupedQuantiles
import V8Math.ScreenGridBinaryGain200

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 150000000

namespace V8.RealModel.ScreenGrid

def screenA482200Rows02048_02080 : List CellEndpoint := [
  ⟨4446743,4677554⟩,
  ⟨4446533,4677354⟩,
  ⟨4446324,4677153⟩,
  ⟨4446114,4676953⟩,
  ⟨4445905,4676753⟩,
  ⟨4445695,4676553⟩,
  ⟨4445486,4676354⟩,
  ⟨4445277,4676154⟩,
  ⟨4445068,4675954⟩,
  ⟨4444859,4675755⟩,
  ⟨4444650,4675555⟩,
  ⟨4444441,4675356⟩,
  ⟨4444233,4675156⟩,
  ⟨4444024,4674957⟩,
  ⟨4443816,4674758⟩,
  ⟨4443607,4674559⟩,
  ⟨4443399,4674360⟩,
  ⟨4443191,4674161⟩,
  ⟨4442982,4673963⟩,
  ⟨4442774,4673764⟩,
  ⟨4442566,4673565⟩,
  ⟨4442358,4673367⟩,
  ⟨4442151,4673168⟩,
  ⟨4441943,4672970⟩,
  ⟨4441735,4672772⟩,
  ⟨4441528,4672574⟩,
  ⟨4441320,4672376⟩,
  ⟨4441113,4672178⟩,
  ⟨4440906,4671980⟩,
  ⟨4440699,4671782⟩,
  ⟨4440492,4671584⟩,
  ⟨4440285,4671387⟩
]

theorem screenA482200Block02048_02080 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02048 screenA482200Boundary02080 screenA482200Rows02048_02080 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2048 screenA482200Rows02048_02080 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02080_02112 : List CellEndpoint := [
  ⟨4440078,4671189⟩,
  ⟨4439871,4670992⟩,
  ⟨4439664,4670795⟩,
  ⟨4439458,4670597⟩,
  ⟨4439251,4670400⟩,
  ⟨4439045,4670203⟩,
  ⟨4438839,4670006⟩,
  ⟨4438632,4669809⟩,
  ⟨4438426,4669612⟩,
  ⟨4438220,4669416⟩,
  ⟨4438014,4669219⟩,
  ⟨4437808,4669022⟩,
  ⟨4437602,4668826⟩,
  ⟨4437397,4668629⟩,
  ⟨4437191,4668433⟩,
  ⟨4436986,4668237⟩,
  ⟨4436780,4668041⟩,
  ⟨4436575,4667845⟩,
  ⟨4436370,4667649⟩,
  ⟨4436164,4667453⟩,
  ⟨4435959,4667257⟩,
  ⟨4435754,4667061⟩,
  ⟨4435549,4666866⟩,
  ⟨4435345,4666670⟩,
  ⟨4435140,4666475⟩,
  ⟨4434935,4666279⟩,
  ⟨4434731,4666084⟩,
  ⟨4434526,4665889⟩,
  ⟨4434322,4665694⟩,
  ⟨4434118,4665499⟩,
  ⟨4433913,4665304⟩,
  ⟨4433709,4665109⟩
]

theorem screenA482200Block02080_02112 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02080 screenA482200Boundary02112 screenA482200Rows02080_02112 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2080 screenA482200Rows02080_02112 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02112_02144 : List CellEndpoint := [
  ⟨4433505,4664914⟩,
  ⟨4433301,4664720⟩,
  ⟨4433098,4664525⟩,
  ⟨4432894,4664330⟩,
  ⟨4432690,4664136⟩,
  ⟨4432487,4663942⟩,
  ⟨4432283,4663747⟩,
  ⟨4432080,4663553⟩,
  ⟨4431876,4663359⟩,
  ⟨4431673,4663165⟩,
  ⟨4431470,4662971⟩,
  ⟨4431267,4662777⟩,
  ⟨4431064,4662584⟩,
  ⟨4430861,4662390⟩,
  ⟨4430658,4662196⟩,
  ⟨4430456,4662003⟩,
  ⟨4430253,4661809⟩,
  ⟨4430050,4661616⟩,
  ⟨4429848,4661423⟩,
  ⟨4429646,4661230⟩,
  ⟨4429443,4661036⟩,
  ⟨4429241,4660843⟩,
  ⟨4429039,4660651⟩,
  ⟨4428837,4660458⟩,
  ⟨4428635,4660265⟩,
  ⟨4428433,4660072⟩,
  ⟨4428231,4659880⟩,
  ⟨4428030,4659687⟩,
  ⟨4427828,4659495⟩,
  ⟨4427627,4659302⟩,
  ⟨4427425,4659110⟩,
  ⟨4427224,4658918⟩
]

theorem screenA482200Block02112_02144 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02112 screenA482200Boundary02144 screenA482200Rows02112_02144 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2112 screenA482200Rows02112_02144 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02144_02176 : List CellEndpoint := [
  ⟨4427023,4658726⟩,
  ⟨4426822,4658534⟩,
  ⟨4426621,4658342⟩,
  ⟨4426420,4658150⟩,
  ⟨4426219,4657958⟩,
  ⟨4426018,4657767⟩,
  ⟨4425817,4657575⟩,
  ⟨4425616,4657383⟩,
  ⟨4425416,4657192⟩,
  ⟨4425215,4657001⟩,
  ⟨4425015,4656809⟩,
  ⟨4424815,4656618⟩,
  ⟨4424614,4656427⟩,
  ⟨4424414,4656236⟩,
  ⟨4424214,4656045⟩,
  ⟨4424014,4655854⟩,
  ⟨4423814,4655663⟩,
  ⟨4423615,4655473⟩,
  ⟨4423415,4655282⟩,
  ⟨4423215,4655091⟩,
  ⟨4423016,4654901⟩,
  ⟨4422816,4654711⟩,
  ⟨4422617,4654520⟩,
  ⟨4422418,4654330⟩,
  ⟨4422218,4654140⟩,
  ⟨4422019,4653950⟩,
  ⟨4421820,4653760⟩,
  ⟨4421621,4653570⟩,
  ⟨4421422,4653380⟩,
  ⟨4421224,4653190⟩,
  ⟨4421025,4653001⟩,
  ⟨4420826,4652811⟩
]

theorem screenA482200Block02144_02176 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02144 screenA482200Boundary02176 screenA482200Rows02144_02176 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2144 screenA482200Rows02144_02176 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02176_02208 : List CellEndpoint := [
  ⟨4420628,4652622⟩,
  ⟨4420429,4652432⟩,
  ⟨4420231,4652243⟩,
  ⟨4420033,4652054⟩,
  ⟨4419834,4651864⟩,
  ⟨4419636,4651675⟩,
  ⟨4419438,4651486⟩,
  ⟨4419240,4651297⟩,
  ⟨4419042,4651109⟩,
  ⟨4418845,4650920⟩,
  ⟨4418647,4650731⟩,
  ⟨4418449,4650542⟩,
  ⟨4418252,4650354⟩,
  ⟨4418054,4650165⟩,
  ⟨4417857,4649977⟩,
  ⟨4417659,4649789⟩,
  ⟨4417462,4649600⟩,
  ⟨4417265,4649412⟩,
  ⟨4417068,4649224⟩,
  ⟨4416871,4649036⟩,
  ⟨4416674,4648848⟩,
  ⟨4416477,4648660⟩,
  ⟨4416281,4648473⟩,
  ⟨4416084,4648285⟩,
  ⟨4415887,4648097⟩,
  ⟨4415691,4647910⟩,
  ⟨4415494,4647722⟩,
  ⟨4415298,4647535⟩,
  ⟨4415102,4647348⟩,
  ⟨4414906,4647161⟩,
  ⟨4414710,4646973⟩,
  ⟨4414514,4646786⟩
]

theorem screenA482200Block02176_02208 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02176 screenA482200Boundary02208 screenA482200Rows02176_02208 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2176 screenA482200Rows02176_02208 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02208_02240 : List CellEndpoint := [
  ⟨4414318,4646599⟩,
  ⟨4414122,4646413⟩,
  ⟨4413926,4646226⟩,
  ⟨4413730,4646039⟩,
  ⟨4413535,4645852⟩,
  ⟨4413339,4645666⟩,
  ⟨4413144,4645479⟩,
  ⟨4412948,4645293⟩,
  ⟨4412753,4645106⟩,
  ⟨4412558,4644920⟩,
  ⟨4412363,4644734⟩,
  ⟨4412168,4644548⟩,
  ⟨4411973,4644362⟩,
  ⟨4411778,4644176⟩,
  ⟨4411583,4643990⟩,
  ⟨4411388,4643804⟩,
  ⟨4411194,4643618⟩,
  ⟨4410999,4643433⟩,
  ⟨4410805,4643247⟩,
  ⟨4410610,4643061⟩,
  ⟨4410416,4642876⟩,
  ⟨4410222,4642691⟩,
  ⟨4410028,4642505⟩,
  ⟨4409833,4642320⟩,
  ⟨4409639,4642135⟩,
  ⟨4409446,4641950⟩,
  ⟨4409252,4641765⟩,
  ⟨4409058,4641580⟩,
  ⟨4408864,4641395⟩,
  ⟨4408671,4641211⟩,
  ⟨4408477,4641026⟩,
  ⟨4408284,4640841⟩
]

theorem screenA482200Block02208_02240 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02208 screenA482200Boundary02240 screenA482200Rows02208_02240 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2208 screenA482200Rows02208_02240 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02240_02272 : List CellEndpoint := [
  ⟨4408090,4640657⟩,
  ⟨4407897,4640472⟩,
  ⟨4407704,4640288⟩,
  ⟨4407511,4640104⟩,
  ⟨4407318,4639919⟩,
  ⟨4407125,4639735⟩,
  ⟨4406932,4639551⟩,
  ⟨4406739,4639367⟩,
  ⟨4406546,4639183⟩,
  ⟨4406353,4638999⟩,
  ⟨4406161,4638816⟩,
  ⟨4405968,4638632⟩,
  ⟨4405776,4638448⟩,
  ⟨4405583,4638265⟩,
  ⟨4405391,4638081⟩,
  ⟨4405199,4637898⟩,
  ⟨4405007,4637715⟩,
  ⟨4404815,4637531⟩,
  ⟨4404623,4637348⟩,
  ⟨4404431,4637165⟩,
  ⟨4404239,4636982⟩,
  ⟨4404047,4636799⟩,
  ⟨4403856,4636616⟩,
  ⟨4403664,4636433⟩,
  ⟨4403473,4636251⟩,
  ⟨4403281,4636068⟩,
  ⟨4403090,4635885⟩,
  ⟨4402898,4635703⟩,
  ⟨4402707,4635520⟩,
  ⟨4402516,4635338⟩,
  ⟨4402325,4635156⟩,
  ⟨4402134,4634974⟩
]

theorem screenA482200Block02240_02272 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02240 screenA482200Boundary02272 screenA482200Rows02240_02272 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2240 screenA482200Rows02240_02272 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02272_02304 : List CellEndpoint := [
  ⟨4401943,4634791⟩,
  ⟨4401752,4634609⟩,
  ⟨4401562,4634427⟩,
  ⟨4401371,4634246⟩,
  ⟨4401180,4634064⟩,
  ⟨4400990,4633882⟩,
  ⟨4400799,4633700⟩,
  ⟨4400609,4633519⟩,
  ⟨4400419,4633337⟩,
  ⟨4400229,4633156⟩,
  ⟨4400038,4632974⟩,
  ⟨4399848,4632793⟩,
  ⟨4399658,4632612⟩,
  ⟨4399468,4632430⟩,
  ⟨4399279,4632249⟩,
  ⟨4399089,4632068⟩,
  ⟨4398899,4631887⟩,
  ⟨4398710,4631706⟩,
  ⟨4398520,4631525⟩,
  ⟨4398331,4631345⟩,
  ⟨4398141,4631164⟩,
  ⟨4397952,4630983⟩,
  ⟨4397763,4630803⟩,
  ⟨4397574,4630622⟩,
  ⟨4397384,4630442⟩,
  ⟨4397195,4630262⟩,
  ⟨4397006,4630081⟩,
  ⟨4396818,4629901⟩,
  ⟨4396629,4629721⟩,
  ⟨4396440,4629541⟩,
  ⟨4396251,4629361⟩,
  ⟨4396063,4629181⟩
]

theorem screenA482200Block02272_02304 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02272 screenA482200Boundary02304 screenA482200Rows02272_02304 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2272 screenA482200Rows02272_02304 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02304_02336 : List CellEndpoint := [
  ⟨4395874,4629002⟩,
  ⟨4395686,4628822⟩,
  ⟨4395498,4628642⟩,
  ⟨4395309,4628463⟩,
  ⟨4395121,4628283⟩,
  ⟨4394933,4628104⟩,
  ⟨4394745,4627924⟩,
  ⟨4394557,4627745⟩,
  ⟨4394369,4627566⟩,
  ⟨4394181,4627386⟩,
  ⟨4393994,4627207⟩,
  ⟨4393806,4627028⟩,
  ⟨4393618,4626849⟩,
  ⟨4393431,4626670⟩,
  ⟨4393243,4626492⟩,
  ⟨4393056,4626313⟩,
  ⟨4392869,4626134⟩,
  ⟨4392682,4625956⟩,
  ⟨4392494,4625777⟩,
  ⟨4392307,4625599⟩,
  ⟨4392120,4625420⟩,
  ⟨4391933,4625242⟩,
  ⟨4391746,4625064⟩,
  ⟨4391560,4624885⟩,
  ⟨4391373,4624707⟩,
  ⟨4391186,4624529⟩,
  ⟨4391000,4624351⟩,
  ⟨4390813,4624173⟩,
  ⟨4390627,4623996⟩,
  ⟨4390440,4623818⟩,
  ⟨4390254,4623640⟩,
  ⟨4390068,4623462⟩
]

theorem screenA482200Block02304_02336 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02304 screenA482200Boundary02336 screenA482200Rows02304_02336 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2304 screenA482200Rows02304_02336 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02336_02368 : List CellEndpoint := [
  ⟨4389882,4623285⟩,
  ⟨4389696,4623107⟩,
  ⟨4389510,4622930⟩,
  ⟨4389324,4622753⟩,
  ⟨4389138,4622575⟩,
  ⟨4388952,4622398⟩,
  ⟨4388767,4622221⟩,
  ⟨4388581,4622044⟩,
  ⟨4388395,4621867⟩,
  ⟨4388210,4621690⟩,
  ⟨4388024,4621513⟩,
  ⟨4387839,4621336⟩,
  ⟨4387654,4621160⟩,
  ⟨4387469,4620983⟩,
  ⟨4387283,4620806⟩,
  ⟨4387098,4620630⟩,
  ⟨4386913,4620453⟩,
  ⟨4386729,4620277⟩,
  ⟨4386544,4620101⟩,
  ⟨4386359,4619925⟩,
  ⟨4386174,4619748⟩,
  ⟨4385990,4619572⟩,
  ⟨4385805,4619396⟩,
  ⟨4385621,4619220⟩,
  ⟨4385436,4619044⟩,
  ⟨4385252,4618869⟩,
  ⟨4385067,4618693⟩,
  ⟨4384883,4618517⟩,
  ⟨4384699,4618341⟩,
  ⟨4384515,4618166⟩,
  ⟨4384331,4617990⟩,
  ⟨4384147,4617815⟩
]

theorem screenA482200Block02336_02368 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02336 screenA482200Boundary02368 screenA482200Rows02336_02368 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2336 screenA482200Rows02336_02368 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02368_02400 : List CellEndpoint := [
  ⟨4383963,4617640⟩,
  ⟨4383780,4617464⟩,
  ⟨4383596,4617289⟩,
  ⟨4383412,4617114⟩,
  ⟨4383229,4616939⟩,
  ⟨4383045,4616764⟩,
  ⟨4382862,4616589⟩,
  ⟨4382678,4616414⟩,
  ⟨4382495,4616239⟩,
  ⟨4382312,4616064⟩,
  ⟨4382129,4615890⟩,
  ⟨4381946,4615715⟩,
  ⟨4381763,4615541⟩,
  ⟨4381580,4615366⟩,
  ⟨4381397,4615192⟩,
  ⟨4381214,4615017⟩,
  ⟨4381031,4614843⟩,
  ⟨4380849,4614669⟩,
  ⟨4380666,4614495⟩,
  ⟨4380484,4614321⟩,
  ⟨4380301,4614147⟩,
  ⟨4380119,4613973⟩,
  ⟨4379936,4613799⟩,
  ⟨4379754,4613625⟩,
  ⟨4379572,4613451⟩,
  ⟨4379390,4613278⟩,
  ⟨4379208,4613104⟩,
  ⟨4379026,4612931⟩,
  ⟨4378844,4612757⟩,
  ⟨4378662,4612584⟩,
  ⟨4378480,4612410⟩,
  ⟨4378299,4612237⟩
]

theorem screenA482200Block02368_02400 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02368 screenA482200Boundary02400 screenA482200Rows02368_02400 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2368 screenA482200Rows02368_02400 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02400_02432 : List CellEndpoint := [
  ⟨4378117,4612064⟩,
  ⟨4377936,4611891⟩,
  ⟨4377754,4611718⟩,
  ⟨4377573,4611545⟩,
  ⟨4377391,4611372⟩,
  ⟨4377210,4611199⟩,
  ⟨4377029,4611026⟩,
  ⟨4376848,4610853⟩,
  ⟨4376667,4610681⟩,
  ⟨4376486,4610508⟩,
  ⟨4376305,4610335⟩,
  ⟨4376124,4610163⟩,
  ⟨4375943,4609991⟩,
  ⟨4375762,4609818⟩,
  ⟨4375582,4609646⟩,
  ⟨4375401,4609474⟩,
  ⟨4375220,4609302⟩,
  ⟨4375040,4609129⟩,
  ⟨4374860,4608957⟩,
  ⟨4374679,4608785⟩,
  ⟨4374499,4608614⟩,
  ⟨4374319,4608442⟩,
  ⟨4374139,4608270⟩,
  ⟨4373959,4608098⟩,
  ⟨4373779,4607927⟩,
  ⟨4373599,4607755⟩,
  ⟨4373419,4607584⟩,
  ⟨4373239,4607412⟩,
  ⟨4373059,4607241⟩,
  ⟨4372880,4607069⟩,
  ⟨4372700,4606898⟩,
  ⟨4372521,4606727⟩
]

theorem screenA482200Block02400_02432 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02400 screenA482200Boundary02432 screenA482200Rows02400_02432 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2400 screenA482200Rows02400_02432 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02432_02464 : List CellEndpoint := [
  ⟨4372341,4606556⟩,
  ⟨4372162,4606385⟩,
  ⟨4371982,4606214⟩,
  ⟨4371803,4606043⟩,
  ⟨4371624,4605872⟩,
  ⟨4371445,4605701⟩,
  ⟨4371266,4605531⟩,
  ⟨4371087,4605360⟩,
  ⟨4370908,4605189⟩,
  ⟨4370729,4605019⟩,
  ⟨4370550,4604848⟩,
  ⟨4370372,4604678⟩,
  ⟨4370193,4604508⟩,
  ⟨4370014,4604337⟩,
  ⟨4369836,4604167⟩,
  ⟨4369657,4603997⟩,
  ⟨4369479,4603827⟩,
  ⟨4369301,4603657⟩,
  ⟨4369123,4603487⟩,
  ⟨4368944,4603317⟩,
  ⟨4368766,4603147⟩,
  ⟨4368588,4602977⟩,
  ⟨4368410,4602808⟩,
  ⟨4368232,4602638⟩,
  ⟨4368054,4602468⟩,
  ⟨4367877,4602299⟩,
  ⟨4367699,4602129⟩,
  ⟨4367521,4601960⟩,
  ⟨4367344,4601791⟩,
  ⟨4367166,4601621⟩,
  ⟨4366989,4601452⟩,
  ⟨4366811,4601283⟩
]

theorem screenA482200Block02432_02464 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02432 screenA482200Boundary02464 screenA482200Rows02432_02464 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2432 screenA482200Rows02432_02464 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02464_02496 : List CellEndpoint := [
  ⟨4366634,4601114⟩,
  ⟨4366457,4600945⟩,
  ⟨4366279,4600776⟩,
  ⟨4366102,4600607⟩,
  ⟨4365925,4600438⟩,
  ⟨4365748,4600270⟩,
  ⟨4365571,4600101⟩,
  ⟨4365394,4599932⟩,
  ⟨4365218,4599764⟩,
  ⟨4365041,4599595⟩,
  ⟨4364864,4599427⟩,
  ⟨4364688,4599258⟩,
  ⟨4364511,4599090⟩,
  ⟨4364335,4598922⟩,
  ⟨4364158,4598753⟩,
  ⟨4363982,4598585⟩,
  ⟨4363806,4598417⟩,
  ⟨4363629,4598249⟩,
  ⟨4363453,4598081⟩,
  ⟨4363277,4597913⟩,
  ⟨4363101,4597746⟩,
  ⟨4362925,4597578⟩,
  ⟨4362749,4597410⟩,
  ⟨4362573,4597242⟩,
  ⟨4362398,4597075⟩,
  ⟨4362222,4596907⟩,
  ⟨4362046,4596740⟩,
  ⟨4361871,4596572⟩,
  ⟨4361695,4596405⟩,
  ⟨4361520,4596238⟩,
  ⟨4361344,4596071⟩,
  ⟨4361169,4595904⟩
]

theorem screenA482200Block02464_02496 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02464 screenA482200Boundary02496 screenA482200Rows02464_02496 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2464 screenA482200Rows02464_02496 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02496_02528 : List CellEndpoint := [
  ⟨4360994,4595736⟩,
  ⟨4360818,4595569⟩,
  ⟨4360643,4595402⟩,
  ⟨4360468,4595236⟩,
  ⟨4360293,4595069⟩,
  ⟨4360118,4594902⟩,
  ⟨4359943,4594735⟩,
  ⟨4359769,4594569⟩,
  ⟨4359594,4594402⟩,
  ⟨4359419,4594235⟩,
  ⟨4359244,4594069⟩,
  ⟨4359070,4593902⟩,
  ⟨4358895,4593736⟩,
  ⟨4358721,4593570⟩,
  ⟨4358547,4593404⟩,
  ⟨4358372,4593237⟩,
  ⟨4358198,4593071⟩,
  ⟨4358024,4592905⟩,
  ⟨4357850,4592739⟩,
  ⟨4357676,4592573⟩,
  ⟨4357502,4592407⟩,
  ⟨4357328,4592242⟩,
  ⟨4357154,4592076⟩,
  ⟨4356980,4591910⟩,
  ⟨4356806,4591745⟩,
  ⟨4356633,4591579⟩,
  ⟨4356459,4591413⟩,
  ⟨4356285,4591248⟩,
  ⟨4356112,4591083⟩,
  ⟨4355938,4590917⟩,
  ⟨4355765,4590752⟩,
  ⟨4355592,4590587⟩
]

theorem screenA482200Block02496_02528 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02496 screenA482200Boundary02528 screenA482200Rows02496_02528 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2496 screenA482200Rows02496_02528 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02528_02560 : List CellEndpoint := [
  ⟨4355419,4590422⟩,
  ⟨4355245,4590257⟩,
  ⟨4355072,4590092⟩,
  ⟨4354899,4589927⟩,
  ⟨4354726,4589762⟩,
  ⟨4354553,4589597⟩,
  ⟨4354380,4589432⟩,
  ⟨4354208,4589267⟩,
  ⟨4354035,4589103⟩,
  ⟨4353862,4588938⟩,
  ⟨4353689,4588773⟩,
  ⟨4353517,4588609⟩,
  ⟨4353344,4588445⟩,
  ⟨4353172,4588280⟩,
  ⟨4353000,4588116⟩,
  ⟨4352827,4587952⟩,
  ⟨4352655,4587787⟩,
  ⟨4352483,4587623⟩,
  ⟨4352311,4587459⟩,
  ⟨4352139,4587295⟩,
  ⟨4351967,4587131⟩,
  ⟨4351795,4586967⟩,
  ⟨4351623,4586803⟩,
  ⟨4351451,4586640⟩,
  ⟨4351279,4586476⟩,
  ⟨4351107,4586312⟩,
  ⟨4350936,4586149⟩,
  ⟨4350764,4585985⟩,
  ⟨4350593,4585822⟩,
  ⟨4350421,4585658⟩,
  ⟨4350250,4585495⟩,
  ⟨4350078,4585331⟩
]

theorem screenA482200Block02528_02560 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02528 screenA482200Boundary02560 screenA482200Rows02528_02560 := by
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · change checkCells (inflateTail directSmallTail) balancedGain200Cap184 390000 200 184 2150000 2528 screenA482200Rows02528_02560 = true
    rw [← checkSmallCells_eq _ _ _ _ _ _ _ _ inflatedDirectSmallTail_order]
    rw [← checkGroupedCells_eq, ← fastGain200Cap184_eq]
    decide +kernel
  · decide +kernel
  · rw [← scanRoundedRows_eq]
    apply GridCutBounds.checkBlock_sound
    decide +kernel

def screenA482200Rows02048_02112 : List CellEndpoint := screenA482200Rows02048_02080++screenA482200Rows02080_02112
theorem screenA482200Block02048_02112 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02048 screenA482200Boundary02112 screenA482200Rows02048_02112 :=
  screenA482200Block02048_02080.append screenA482200Block02080_02112

def screenA482200Rows02112_02176 : List CellEndpoint := screenA482200Rows02112_02144++screenA482200Rows02144_02176
theorem screenA482200Block02112_02176 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02112 screenA482200Boundary02176 screenA482200Rows02112_02176 :=
  screenA482200Block02112_02144.append screenA482200Block02144_02176

def screenA482200Rows02048_02176 : List CellEndpoint := screenA482200Rows02048_02112++screenA482200Rows02112_02176
theorem screenA482200Block02048_02176 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02048 screenA482200Boundary02176 screenA482200Rows02048_02176 :=
  screenA482200Block02048_02112.append screenA482200Block02112_02176

def screenA482200Rows02176_02240 : List CellEndpoint := screenA482200Rows02176_02208++screenA482200Rows02208_02240
theorem screenA482200Block02176_02240 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02176 screenA482200Boundary02240 screenA482200Rows02176_02240 :=
  screenA482200Block02176_02208.append screenA482200Block02208_02240

def screenA482200Rows02240_02304 : List CellEndpoint := screenA482200Rows02240_02272++screenA482200Rows02272_02304
theorem screenA482200Block02240_02304 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02240 screenA482200Boundary02304 screenA482200Rows02240_02304 :=
  screenA482200Block02240_02272.append screenA482200Block02272_02304

def screenA482200Rows02176_02304 : List CellEndpoint := screenA482200Rows02176_02240++screenA482200Rows02240_02304
theorem screenA482200Block02176_02304 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02176 screenA482200Boundary02304 screenA482200Rows02176_02304 :=
  screenA482200Block02176_02240.append screenA482200Block02240_02304

def screenA482200Rows02048_02304 : List CellEndpoint := screenA482200Rows02048_02176++screenA482200Rows02176_02304
theorem screenA482200Block02048_02304 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02048 screenA482200Boundary02304 screenA482200Rows02048_02304 :=
  screenA482200Block02048_02176.append screenA482200Block02176_02304

def screenA482200Rows02304_02368 : List CellEndpoint := screenA482200Rows02304_02336++screenA482200Rows02336_02368
theorem screenA482200Block02304_02368 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02304 screenA482200Boundary02368 screenA482200Rows02304_02368 :=
  screenA482200Block02304_02336.append screenA482200Block02336_02368

def screenA482200Rows02368_02432 : List CellEndpoint := screenA482200Rows02368_02400++screenA482200Rows02400_02432
theorem screenA482200Block02368_02432 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02368 screenA482200Boundary02432 screenA482200Rows02368_02432 :=
  screenA482200Block02368_02400.append screenA482200Block02400_02432

def screenA482200Rows02304_02432 : List CellEndpoint := screenA482200Rows02304_02368++screenA482200Rows02368_02432
theorem screenA482200Block02304_02432 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02304 screenA482200Boundary02432 screenA482200Rows02304_02432 :=
  screenA482200Block02304_02368.append screenA482200Block02368_02432

def screenA482200Rows02432_02496 : List CellEndpoint := screenA482200Rows02432_02464++screenA482200Rows02464_02496
theorem screenA482200Block02432_02496 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02432 screenA482200Boundary02496 screenA482200Rows02432_02496 :=
  screenA482200Block02432_02464.append screenA482200Block02464_02496

def screenA482200Rows02496_02560 : List CellEndpoint := screenA482200Rows02496_02528++screenA482200Rows02528_02560
theorem screenA482200Block02496_02560 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02496 screenA482200Boundary02560 screenA482200Rows02496_02560 :=
  screenA482200Block02496_02528.append screenA482200Block02528_02560

def screenA482200Rows02432_02560 : List CellEndpoint := screenA482200Rows02432_02496++screenA482200Rows02496_02560
theorem screenA482200Block02432_02560 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02432 screenA482200Boundary02560 screenA482200Rows02432_02560 :=
  screenA482200Block02432_02496.append screenA482200Block02496_02560

def screenA482200Rows02304_02560 : List CellEndpoint := screenA482200Rows02304_02432++screenA482200Rows02432_02560
theorem screenA482200Block02304_02560 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02304 screenA482200Boundary02560 screenA482200Rows02304_02560 :=
  screenA482200Block02304_02432.append screenA482200Block02432_02560

def screenA482200Rows02048_02560 : List CellEndpoint := screenA482200Rows02048_02304++screenA482200Rows02304_02560
theorem screenA482200Block02048_02560 : GridCertificateBlock screenA482200Parameters screenA482200Boundary02048 screenA482200Boundary02560 screenA482200Rows02048_02560 :=
  screenA482200Block02048_02304.append screenA482200Block02304_02560

end V8.RealModel.ScreenGrid
